import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s35351 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 8707908139066776682552) (lf 57349)) (node (lf 2214797329) (lf 1135030262339436640) (lf 2214797329) (lf 2214797329)) (node (lf 1613957) (lf 11275272232) (lf 1613957) (lf 1613957)) (node (lf 13429788193594314408036) (lf 990868890009862156) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1812045835) (lf 3252619) (lf 1812045835) (lf 1812045835)) (node (lf 11745452171) (lf 8855274904083629555728) (lf 11745452171) (lf 11745452171)) (node (lf 113813078204559) (lf 7600923351756606799930) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 7969885233938512265236) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072136) (lf 138549404860440) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7852204053) (lf 12214255640) (lf 7852204053) (lf 7852204053)) (node (lf 138003542139035) (lf 138554572243056) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224719085) (lf 129754720993336) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550643867) (lf 927843788759089210) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 7600923335263932383260) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 7969624018563054534664) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 1044928579018031146) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3211601) (lf 8560280149878373056580) (lf 1204363)) (node (lf 417827) (lf 963849490866044944) (lf 417827) (lf 417827)) (node (lf 13356277897) (lf 819750797746552878) (lf 13356277897) (lf 13356277897)) (node (lf 1941733) (lf 91269397528596) (lf 1941733) (lf 1941733))) (node (node (lf 15944059559941) (lf 3359103) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941189349415) (lf 123154966773776) (lf 26941189349415) (lf 26941189349415)) (node (lf 12470512451469747699730) (lf 113262583201856) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986798647) (lf 118758396592166) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 1135012667535654936) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218715) (lf 9127583752) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056831) (lf 127556503011396) (lf 1056831) (lf 1056831))) (node (node (lf 85837127663781805736280084) (lf 13087801408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557187741) (lf 138548935098396) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443613413) (lf 134149546344456) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 101160438923312) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 702640714760290320) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519692063694914) (lf 119858445107246) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974385) (lf 7969741118750436147220) (lf 1974385) (lf 1974385))) (node (node (lf 10537279629) (lf 927831143100301328) (lf 10537279629) (lf 10537279629)) (node (lf 26941189333009) (lf 1134986279257047056) (lf 26941189333009) (lf 26941189333009)) (node (lf 103367511432038939215151126) (lf 9298140903429819285568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 11945787440) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1237015) (lf 1008898686447255592) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 1080987063388209176) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 13154902084) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 15838576720) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730829) (lf 113260637388878) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564855) (lf 7084369471799921393704) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 7969840191345168711688) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 1098987168514752560) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 95667175669776) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906611397) (lf 105565330604086) (lf 15906611397) (lf 15906611397)) (node (lf 140753663541484) (lf 1062930883168043028) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892706439) (lf 105564055535640) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 981877083783626776) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882073) (lf 1008919574282502222) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846119099) (lf 108863597101106) (lf 16846119099) (lf 16846119099))) (node (node (lf 48929945329673) (lf 878304194132918326) (lf 48929945329673) (lf 48929945329673)) (node (lf 12886417576) (lf 6715398554930970476572) (lf 12886417576) (lf 12886417576)) (node (lf 1153045214564941984) (lf 16376127604) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050817) (lf 846767993437683750) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319055) (lf 983107) (lf 1319055) (lf 1319055)) (node (lf 1597507) (lf 105564391079976) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 97865930522636) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 8707709980683172020280) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 90119) (lf 3227975) (lf 990895278289190972) (lf 90119)) (node (lf 6509830161) (lf 1135039058432458864) (lf 6509830161) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 9298122875837170237480) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639378441600868452) (lf 828739302619283468) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 102816082649227) (lf 7896071233846752313360) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998018190) (lf 8265069188806141919290) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389599349) (lf 1044916484390387732) (lf 8389599349) (lf 8389599349))) (node (node (lf 720655664502898824) (lf 819744752848519196) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1387172460663029780) (lf 864793387331960856) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 9224371956933029675162) (lf 8855446079352376918102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 111063291478076) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550627467) (lf 963877535123947578) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 8855301932278463594524) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 666607517010395144) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 7969840210036866383914) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3162451) (lf 1098997064119550032) (lf 1597587)) (node (lf 1368103) (lf 1134986279256260624) (lf 1368103) (lf 1368103)) (node (lf 15638143173) (lf 8264979110216524578862) (lf 15638143173) (lf 15638143173)) (node (lf 7584210991) (lf 101165002326036) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206980094371930122) (lf 3473791) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 91277957943850287122137102) (lf 8265105194513416765456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605092909203) (lf 9298086860234290741312) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 134151559610406) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 107212853674012) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 1080977167783411736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 12818939916) (lf 16980386013) (lf 16980386013)) (node (lf 974943) (lf 118760544075846) (lf 974943) (lf 974943))) (node (node (lf 103914386186389) (lf 1080971125838446656) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 1080949680529866780) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 846751500763267080) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 1062950674377408560) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 8486322021408760414342) (lf 6862945479326081286160) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772278987) (lf 138550143057966) (lf 15772278987) (lf 15772278987)) (node (lf 70926084186161) (lf 7969759133148945661972) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1286285) (lf 1008895936393117712) (lf 1286285) (lf 1286285)) (node (lf 62125695688721) (lf 864776894657298456) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804250415303) (lf 1080969471739166784) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615731) (lf 13288128560) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838675991) (lf 1134999473395925027) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 1135039055815114776) (lf 3825541145) (lf 3825541145)) (node (lf 70925010280529) (lf 13556768842) (lf 70925010280529) (lf 70925010280529)) (node (lf 8658067577) (lf 129756465823826) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615939724) (lf 14362632278) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96716463925156082222497824) (lf 8855256902879259574312) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 66528037642281) (lf 1062924286098538504) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244337) (lf 118753162035248) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9739988966106397196292) (lf 3195245) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128105521160329) (lf 783705508053106704) (lf 128105521160329) (lf 128105521160329)) (node (lf 129757137682628) (lf 113261912113206) (lf 129757137682628) (lf 129757137682628)) (node (lf 7852679251) (lf 828743700665794580) (lf 7852679251) (lf 7852679251))) (node (node (lf 26939175854093) (lf 1335320) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089973376620322978) (lf 1134999473395925016) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15034163414) (lf 119861129461846) (lf 15034163414) (lf 15034163414)) (node (lf 68727732019293) (lf 127555295051826) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 84628054144109948558278664) (lf 12215148598) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 67623924949035) (lf 8043564128240474112028) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 127550328922160) (lf 876647) (lf 876647)) (node (lf 1157563658807279808) (lf 1098969576328527910) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1269903) (lf 981902379597906006) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 864783495485456424) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 108861046964236) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 8560262131081817030716) (lf 1138821)) (node (lf 15100813469) (lf 702640708586242064) (lf 15100813469) (lf 15100813469)) (node (lf 13893165191) (lf 1080956277599633448) (lf 13893165191) (lf 13893165191)) (node (lf 16980484331) (lf 7305793435686459179020) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 15906201741) (lf 9298023783451228373008) (lf 15906201741) (lf 15906201741)) (node (lf 62127843434513) (lf 12483231802) (lf 62127843434513) (lf 62127843434513)) (node (lf 16913441010) (lf 9003056024455457079316) (lf 16913441010) (lf 16913441010))) (node (node (lf 87970662154376) (lf 864780749122306076) (lf 87970662154376) (lf 87970662154376)) (node (lf 65424633258023) (lf 102262634922008) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057755) (lf 8855446081551400173658) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 127555966140476) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286173) (lf 1080966176089964602) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 7896134290838605381660) (lf 4094124061) (lf 4094124061)) (node (lf 7852597349) (lf 97865662087176) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 828760191729549360) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1099005860212703312) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 6862891436130552741904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127557845958852) (lf 105564793733166) (lf 127557845958852) (lf 127557845958852)) (node (lf 16175194319) (lf 111060607123476) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940491) (lf 89619861536784) (lf 9731940491) (lf 9731940491)) (node (lf 131403384971407) (lf 8265123208911926280208) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089988771729391762) (lf 131954281152576) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393833) (lf 103365502009386) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1946361877) (lf 837761900606865448) (lf 1946361877) (lf 1946361877)) (node (lf 1515577) (lf 15033171992) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 1098959680724262932) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 13556645962) (lf 2105583) (lf 2105583))) (node (node (lf 88521223348365) (lf 13825761358) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091037) (lf 6862972514117985091624) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 1098953083654111240) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 103359462211632) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 7895963147455695224848) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314800843) (lf 8265123225404600696878) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991999184944) (lf 828743699055116308) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5301985295) (lf 107212048367632) (lf 5301985295) (lf 5301985295)) (node (lf 62126769446929) (lf 1080949679992307736) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798002144061571270) (lf 119860592590926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599027) (lf 14496235568) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 878307492130979886) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023593) (lf 7084306414808068325404) (lf 66524816023593) (lf 66524816023593)) (node (lf 106390194929471084095537184) (lf 14497079384) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034801) (lf 134154915053656) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 15033720928) (lf 778273) (lf 778273)) (node (lf 106115557171361) (lf 7600896320263237877800) (lf 106115557171361) (lf 106115557171361)) (node (lf 13282196226605860028456) (lf 666609713886167052) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391797) (lf 1044953867785797680) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740061028098951421956) (lf 3285391) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1044936279962468488) (lf 7896026197850478526480) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062970471896088716) (lf 131953610063926) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577896691) (lf 9002839851673342902292) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175837705) (lf 119857706909720) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094107699) (lf 11677319192) (lf 4094107699) (lf 4094107699)) (node (lf 67626206978123) (lf 138552827412566) (lf 67626206978123) (lf 67626206978123)) (node (lf 68726792364093) (lf 107764488110136) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84628054252200188107194376) (lf 1008913531129298998) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 94905178124558541550665754) (lf 9297942725255005323292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 972878680487878712) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 8560136018197622521894) (lf 3285391) (lf 3285391))) (node (node (lf 1564823) (lf 1080983768276009050) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 8265069178910537269288) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 127552744914956) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 972878680488017976) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1044942872669454404) (lf 1138823)) (node (lf 1008911880453062800) (lf 837748699420622864) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 118211393151111) (lf 100067235512366) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980517101) (lf 1044912086343876620) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 15839084684) (lf 927820696129224720) (lf 15839084684) (lf 15839084684)) (node (lf 1513271052884099088) (lf 8855446063959214129210) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2023543) (lf 103365233573926) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 963875879145439256) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846489067610) (lf 1080987063925211232) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445872510601273245884) (lf 13153992772) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51131384569877) (lf 1135009371618508858) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389140541) (lf 117658213859356) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 9127460872) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 846777889042399280) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 9003074085033454960744) (lf 4630683653)) (node (lf 100616656707719) (lf 7895909104260166680592) (lf 100616656707719) (lf 100616656707719)) (node (lf 127557845942408) (lf 864786794020339758) (lf 127557845942408) (lf 127557845942408)) (node (lf 16040911055) (lf 129752305074196) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155211) (lf 819744752043212816) (lf 1155211) (lf 1155211)) (node (lf 1071961176664260750) (lf 1008885489422041104) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 8265105220901695832128) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305946681) (lf 118758665027626) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10470203538) (lf 927848736896958504) (lf 10470203538) (lf 10470203538)) (node (lf 8120639543) (lf 981902372551442456) (lf 8120639543) (lf 8120639543)) (node (lf 778327) (lf 778288) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 14093533264) (lf 2056431) (lf 2056431))) (node (node (lf 121508719763613) (lf 1008919577168183374) (lf 121508719763613) (lf 121508719763613)) (node (lf 516151) (lf 8264925063722461151272) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 828737103596027912) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 1062952873400696880) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 9297915697060171284496) (lf 57727112241161) (lf 57727112241161)) (node (lf 13624713357) (lf 1080959576134516782) (lf 13624713357) (lf 13624713357)) (node (lf 141303419347177) (lf 81369229557780) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892722831) (lf 100066497314840) (lf 13892722831) (lf 13892722831)) (node (lf 11216124835161333628944) (lf 837761893560287256) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9076798001593970114710) (lf 138552290541646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 16375513136) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 1008901984982138926) (lf 14429642887) (lf 14429642887)) (node (lf 105565532897448) (lf 8264898035527627112476) (lf 105565532897448) (lf 105565532897448)) (node (lf 123709890961569) (lf 15570108511) (lf 123709890961569) (lf 123709890961569)) (node (lf 8657969217) (lf 129757942218856) (lf 8657969217) (lf 8657969217))) (node (node (lf 778263) (lf 16107044931) (lf 778263) (lf 778263)) (node (lf 1153027620231151800) (lf 8855274917277769089064) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789388457) (lf 8559955859918876213260) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 6936804531906789441586) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11342520453) (lf 3482023) (lf 11342520453) (lf 11342520453)) (node (lf 10994736881380318601250) (lf 9297978747454954586128) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 43435743043599) (lf 8855446061760190873654) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 9002857866071852417044) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509529617) (lf 131952334995480) (lf 44533509529617) (lf 44533509529617)) (node (lf 7852236851) (lf 95665565057048) (lf 7852236851) (lf 7852236851)) (node (lf 121510733439179) (lf 131956428636256) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 115461069619256) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107144219) (lf 107214598504502) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393267) (lf 102265050841116) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925351) (lf 1062977062656868447) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 828755793683021866) (lf 3211529) (lf 3211529))) (node (node (lf 2214830105) (lf 1080987066810892384) (lf 2214830105) (lf 2214830105)) (node (lf 1459221259480481796) (lf 117659019165736) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 7231889365801174908940) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 8560262128882793775160) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 9003074058645175894072) (lf 90117)) (node (lf 4362346521) (lf 1135030264486920288) (lf 4362346521) (lf 4362346521)) (node (lf 1630279) (lf 138549740404776) (lf 1630279) (lf 1630279)) (node (lf 1639371844329750628) (lf 801717704855011340) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 2885787659) (lf 3277175) (lf 2885787659) (lf 2885787659)) (node (lf 15772016811) (lf 837748703581650960) (lf 15772016811) (lf 15772016811)) (node (lf 1071978770998051014) (lf 105565599039546) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056519836713138) (lf 909808493958610964) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 138551552344088) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852236821) (lf 1008906378532012056) (lf 7852236821) (lf 7852236821)) (node (lf 120410684874907) (lf 8265123247394833252438) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 134152767569976) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698127515) (lf 927848738104918074) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 105563585773596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 81372987424776) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 1098971775351783466) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3244369) (lf 8707908145663846449220) (lf 1335435)) (node (lf 1368227) (lf 1008885487810838544) (lf 1368227) (lf 1368227)) (node (lf 15638143175) (lf 9297978763947629002798) (lf 15638143175) (lf 15638143175)) (node (lf 2072813) (lf 93468420816916) (lf 2072813) (lf 2072813))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 61026184060971) (lf 131951059927056) (lf 61026184060971) (lf 61026184060971)) (node (lf 12470512453668770955282) (lf 8265069192104676802624) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986667575) (lf 120957419880486) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1080953531236483100) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 13825064984) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890977949) (lf 990866691188293640) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007735) (lf 129755526299716) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280076) (lf 963875884313002048) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139101174472891) (lf 8855401011470265925660) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676933) (lf 6789149491433807593480) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 972878680487821360) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 9297861653864642740240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328513094792527882) (lf 123156980039726) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856946281) (lf 9002758786880050085908) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187981) (lf 10939924496) (lf 1187981) (lf 1187981)) (node (lf 62125695688745) (lf 756690501989793816) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215052822) (lf 8855446067257749012544) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 12348489776) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1677910035) (lf 1008913530189774888) (lf 1677910035) (lf 1677910035)) (node (lf 4362543145) (lf 123153356161048) (lf 4362543145) (lf 4362543145)) (node (lf 1827023) (lf 13154115652) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 16375513168) (lf 1958079) (lf 1958079))) (node (node (lf 6936696433977169445004) (lf 113262784872526) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564847) (lf 7600878305864728363048) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 9002857859474782650376) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 972888576092618800) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 7895990169053459496976) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832672909) (lf 8265006136212335362102) (lf 14832672909) (lf 14832672909)) (node (lf 140753663541480) (lf 9002812830075578630164) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892968591) (lf 107215269134360) (lf 13892968591) (lf 13892968591)) (node (lf 133602945163411) (lf 1008898681950502936) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526963769369) (lf 9298167932724164952142) (lf 66526963769369) (lf 66526963769369)) (node (lf 9298289549712696230074) (lf 111062620389426) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48932092846101) (lf 864791194952532022) (lf 48932092846101) (lf 48932092846101)) (node (lf 1531963) (lf 7084333436405832597532) (lf 1531963) (lf 1531963)) (node (lf 1153045214564909216) (lf 16375513183) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17248952545) (lf 91264834207782) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564833) (lf 1597560) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 7896071247040891846696) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 101164465455116) (lf 7449976939) (lf 7449976939)) (node (lf 3440955) (lf 9002857885863061717048) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 1044938474622943292) (lf 155659)) (node (lf 6510092321) (lf 1135039060579942512) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504384708614) (lf 8855446054063609479208) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091627) (lf 8560117989505461846028) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 8265006115321614434320) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 8855364999165921312826) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 1062930883168305172) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 79724123619464) (lf 878301993364799516) (lf 79724123619464) (lf 79724123619464)) (node (lf 1387172460931514388) (lf 12482723864) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 9224371956933029609626) (lf 1008923972329013334) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 12617121852) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698111115) (lf 981891933633462330) (lf 14698111115) (lf 14698111115)) (node (lf 4362575931) (lf 864776898415689756) (lf 4362575931) (lf 4362575931)) (node (lf 8929278100447367282850) (lf 7969660047360073564168) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 9002857878166480322602) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3227987) (lf 1062970465587003472) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 6198808649475800924176) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564237449) (lf 837765196256067630) (lf 14564237449) (lf 14564237449)) (node (lf 7449731119) (lf 103364025614356) (lf 7449731119) (lf 7449731119))) (node (node (lf 1206980094170578948) (lf 3506559) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 91277957943849737030778894) (lf 8855401004873196158992) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605361344659) (lf 117660629778496) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781975) (lf 11408900138) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1134996726765027356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 113257751363608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 9396019212) (lf 15101304989) (lf 15101304989)) (node (lf 115457138689183988937637950) (lf 127556637229126) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572230805) (lf 105564055994432) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953559197) (lf 9298239962830412316700) (lf 12953559197) (lf 12953559197)) (node (lf 7047274567) (lf 891787497708060680) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 1098979471933243440) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 7084306408210998558736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893197963) (lf 8265105211006091182126) (lf 13893197963) (lf 13893197963)) (node (lf 62129722499121) (lf 8560054943508725055508) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171471) (lf 1080953530431176720) (lf 1171471) (lf 1171471)) (node (lf 35737416572945) (lf 10469212184) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311441649815) (lf 9298239982621621616704) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615707) (lf 13556596784) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691175955) (lf 1134999476013858856) (lf 3691175955) (lf 3691175955)) (node (lf 8120639529) (lf 138546787581976) (lf 8120639529) (lf 8120639529)) (node (lf 53332287299617) (lf 655423) (lf 53332287299617) (lf 53332287299617)) (node (lf 8658067569) (lf 120960775323736) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414155484147122316) (lf 14362894422) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 819747499211669544) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044900) (lf 8117540244724680163336) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309873) (lf 134148203872304) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061023700435124228) (lf 3244397) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101166412513416) (lf 9297942718657935556624) (lf 101166412513416) (lf 101166412513416)) (node (lf 120959836651660) (lf 8855364996966898057270) (lf 120959836651660) (lf 120959836651660)) (node (lf 7852679219) (lf 7969822183543728963604) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361898509) (lf 1597464) (lf 44531361898509) (lf 44531361898509)) (node (lf 1089971177395601554) (lf 819750793317302296) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1794139) (lf 123159664394326) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 129754318340146) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054252200188107210772) (lf 13087719478) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67623924883483) (lf 8264925057125391384604) (lf 67623924883483) (lf 67623924883483)) (node (lf 942187) (lf 129749620613168) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 801731998506172454) (lf 3162371) (lf 3162371))) (node (node (lf 1564827) (lf 1080981569252753494) (lf 1564827) (lf 1564827)) (node (lf 1614019) (lf 9298023796645367906344) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 111060070252556) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 7969885253729721565240) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 9002983988851651575868) (lf 1204357)) (node (lf 12953329809) (lf 756683904919994384) (lf 12953329809) (lf 12953329809)) (node (lf 15503909063) (lf 9298239969427482083368) (lf 15503909063) (lf 15503909063)) (node (lf 1941739) (lf 7453367388276404027404) (lf 1941739) (lf 1941739))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 15906349197) (lf 113259361976336) (lf 15906349197) (lf 15906349197)) (node (lf 62128917192721) (lf 138550948364346) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443654372) (lf 93469628776486) (lf 16443654372) (lf 16443654372))) (node (node (lf 1204243) (lf 927831143905607708) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 1135009369000722456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555816989) (lf 1008926171352268890) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345000124) (lf 129754989428796) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15944730714125) (lf 1080971125435793466) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107771) (lf 8265069172313467502620) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 101164197019656) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 846774590507466800) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 1099008059235991632) (lf 4630585349)) (node (lf 100617059377319) (lf 7084252365015470014480) (lf 100617059377319) (lf 100617059377319)) (node (lf 118760544960648) (lf 7896071250339426730030) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175194287) (lf 9932767252) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940491) (lf 734172510832263184) (lf 9731940491) (lf 9731940491)) (node (lf 131403384938639) (lf 981863891657768976) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089990970752647314) (lf 12885884992) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440393785) (lf 107763548586026) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10182728842672787832836) (lf 878304193193394216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362543159) (lf 16107044888) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 12819152934) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 118760812511306) (lf 2105567) (lf 2105567))) (node (node (lf 103914654638229) (lf 13826023502) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135012671898730652) (lf 7084333443002902364200) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040927463) (lf 801715505831755784) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 972880879511109680) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128487) (lf 8264898028930557345808) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634058124478159274122) (lf 8855446057362144362542) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111225898279995991998988336) (lf 846758097833033748) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731956875) (lf 1134996725959720976) (lf 9731956875) (lf 9731956875)) (node (lf 11215908654132681310224) (lf 1134992876326060056) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8191327264458147414166) (lf 123159127523406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599019) (lf 14764703792) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 11677319203) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 7600815248872875294748) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095471648) (lf 14967046232) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034785) (lf 127558113624156) (lf 8658034785) (lf 8658034785))) (node (node (lf 221207) (lf 15033983072) (lf 221207) (lf 221207)) (node (lf 141300197728441) (lf 102265856147496) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175145191) (lf 6789068428839538032652) (lf 16175145191) (lf 16175145191)) (node (lf 3424565) (lf 1062968266563715120) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9731907719) (lf 3375473) (lf 9731907719) (lf 9731907719)) (node (lf 127555698237576) (lf 8264961079325340647440) (lf 127555698237576) (lf 127555698237576)) (node (lf 129757137633420) (lf 12214796342) (lf 129757137633420) (lf 129757137633420)) (node (lf 16846332147) (lf 7453331363877431509012) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361882121) (lf 119859854393368) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825623061) (lf 963865983540641816) (lf 3825623061) (lf 3825623061)) (node (lf 51133398212635) (lf 123159932829786) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658419804) (lf 108863999754296) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 1080963977066709046) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 100066027552796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 909835982755938374) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 9002857875967457067046) (lf 3293443) (lf 3293443))) (node (node (lf 1564815) (lf 119859854639194) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 8855364989270316662824) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 129751768203276) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 990893079265935416) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1062957271447371844) (lf 1204359)) (node (lf 1335331) (lf 864770297587499024) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 7896026214343152943150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517101) (lf 1062926485121794060) (lf 16980517101) (lf 16980517101))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129754989936780) (lf 9298086833846011674640) (lf 129754989936780) (lf 129754989936780)) (node (lf 1513271053890756624) (lf 1080966173204283450) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8121147479) (lf 107763280150566) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 963877533110681628) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 1008911876090232856) (lf 101717107957911) (lf 101717107957911)) (node (lf 1567305453124927516) (lf 9298240000213807661152) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1056891) (lf 115461874925636) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569869) (lf 1135014320964337722) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311901) (lf 123155772080156) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906709733) (lf 118756383326216) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 882806686598234160) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 127005875314855) (lf 8043483056850111528976) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 9298023799943902789678) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 134150351650836) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940485) (lf 837759150552727568) (lf 9731940485) (lf 9731940485)) (node (lf 1071961176664227982) (lf 9298167898639304491024) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003799) (lf 8855401031261475225664) (lf 65426781003799) (lf 65426781003799)) (node (lf 66527500640313) (lf 127554758180906) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10000416900) (lf 963877533915988008) (lf 10000416900) (lf 10000416900)) (node (lf 35737953558553) (lf 1080981565829988376) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 12819251250) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 14496235600) (lf 2056415) (lf 2056415))) (node (node (lf 103914386137229) (lf 1008919579315667022) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 8855220874082240544808) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 7969822176946659196936) (lf 16040911047) (lf 16040911047)) (node (lf 3195179) (lf 1098981670956531760) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061833) (lf 6715398548333900709904) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906611403) (lf 9298239972726016966702) (lf 15906611403) (lf 15906611403)) (node (lf 1153054011731837160) (lf 972858889278455828) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222795) (lf 107214597963800) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 864783491727163416) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 8265105228598277226574) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 101167015591986) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 1008913530592428078) (lf 14429905047) (lf 14429905047)) (node (lf 12886417590) (lf 8855193845887406506012) (lf 12886417590) (lf 12886417590)) (node (lf 1153045214564942040) (lf 15571083368) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8657838145) (lf 134155988795496) (lf 8657838145) (lf 8657838145))) (node (node (lf 86441664369572614215221262) (lf 16107724912) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9445602264933595545760) (lf 837761897721184296) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638241449) (lf 91268860657676) (lf 15638241449) (lf 15638241449)) (node (lf 3506487) (lf 882803388868755506) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11342585993) (lf 3506545) (lf 11342585993) (lf 11342585993)) (node (lf 10994736874783047434250) (lf 7084387473004291375120) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100949364644900102929465358) (lf 1008906380142968886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 882786896194338836) (lf 16577880243) (lf 16577880243))) (node (node (lf 82208726765350394861289480) (lf 131954482479128) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7852154901) (lf 1135002771930857496) (lf 7852154901) (lf 7852154901)) (node (lf 138003542139091) (lf 15033368672) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 118759604551736) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107389979) (lf 1135007172595253302) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 8855274910680699322396) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 76974940848136) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 846770192460939306) (lf 3227913) (lf 3227913))) (node (node (lf 2214830097) (lf 1080987068958376032) (lf 2214830097) (lf 2214830097)) (node (lf 1459221259480481796) (lf 119858042454056) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 828739301008605196) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 8707836081472738623544) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 7969876248729490063420) (lf 286725)) (node (lf 6509830169) (lf 131952335061104) (lf 6509830169) (lf 6509830169)) (node (lf 47834057990151) (lf 8265105207707556298792) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639378441600868458) (lf 7305739392490930634764) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 5033271307) (lf 3375481) (lf 5033271307) (lf 5033271307)) (node (lf 12550758539) (lf 7600923328666862616592) (lf 12550758539) (lf 12550758539)) (node (lf 999912930287337614) (lf 8855301948771138011194) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 9002920916466635718676) (lf 2007157) (lf 2007157))) (node (node (lf 88520417976457) (lf 756694358065217564) (lf 88520417976457) (lf 88520417976457)) (node (lf 1387172460931514418) (lf 1080963973643681816) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 9224371956933029675210) (lf 8855419057754612645974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719037) (lf 107764756545596) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550627475) (lf 12483584058) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 8043645193033766928412) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 666607514862911496) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 801734197529428010) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3293521) (lf 9002983994349209714758) (lf 1597579)) (node (lf 1400995) (lf 1080943082922508304) (lf 1400995) (lf 1400995)) (node (lf 14564253833) (lf 7084387489496965791790) (lf 14564253833) (lf 14564253833)) (node (lf 1957999) (lf 9932505108) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 3408255) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941189316623) (lf 9664659472) (lf 26941189316623) (lf 26941189316623)) (node (lf 133605361377491) (lf 8855365002464456196160) (lf 133605361377491) (lf 133605361377491)) (node (lf 113038991888536552793096246) (lf 127554489745446) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12013756563) (lf 1080971123422527516) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 963883575726948376) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 1044909887320743944) (lf 16980353243) (lf 16980353243)) (node (lf 1007711) (lf 134153572876356) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736230924) (lf 1008911880586788928) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 8855419025868775440412) (lf 12685107357) (lf 12685107357)) (node (lf 16443547845) (lf 7969741112153366380552) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 990893079265738800) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 6420223621556246741008) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328519691862294538) (lf 131953073193006) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722695761) (lf 6936741465019331723284) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537246853) (lf 13087408144) (lf 10537246853) (lf 10537246853)) (node (lf 35737416622097) (lf 783712100156669976) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311441748167) (lf 1008911877701107776) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 12616958000) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1677910023) (lf 1080956280485314600) (lf 1677910023) (lf 1677910023)) (node (lf 4362543129) (lf 1135030259721961496) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 13289119814) (lf 1843297) (lf 1843297)) (node (lf 9445859000902036996286) (lf 118761349382226) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117288054694580748428) (lf 1135020366734786638) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581121) (lf 7896026211044618059816) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 972852292208951304) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457327) (lf 1044946171204288560) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 8264925050528321617936) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906414733) (lf 8855301946572114755638) (lf 15906414733) (lf 15906414733)) (node (lf 140753663525096) (lf 6936804515414115024916) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7600842263877932630150) (lf 113260637044760) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 1080956277062172696) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549304248486510616) (lf 1080977168320561230) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2072701) (lf 11946033202) (lf 2072701) (lf 2072701))) (node (node (lf 48932092846089) (lf 878307492667850806) (lf 48932092846089) (lf 48932092846089)) (node (lf 33539064487979) (lf 95667980976156) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 122606687223846) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 972868784883105830) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826977) (lf 16912769148) (lf 1826977) (lf 1826977)) (node (lf 581699) (lf 8265006128515753967656) (lf 581699) (lf 581699)) (node (lf 8255283307) (lf 103363488743436) (lf 8255283307) (lf 8255283307)) (node (lf 3506491) (lf 882806687403638840) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 1062952873400860732) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 138549404860536) (lf 10805813393) (lf 10805813393)) (node (lf 14430101703) (lf 1008898683561574440) (lf 14430101703) (lf 14430101703)) (node (lf 16175177963) (lf 846753701128798220) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476770955) (lf 3506553) (lf 11476770955) (lf 11476770955)) (node (lf 12684976269) (lf 8855301925681393827856) (lf 12684976269) (lf 12684976269)) (node (lf 62128917192783) (lf 9298086856935755857978) (lf 62128917192783) (lf 62128917192783)) (node (lf 138554908754148) (lf 1098959680724140052) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 87970662170764) (lf 837759151358033948) (lf 87970662170764) (lf 87970662170764)) (node (lf 1499191) (lf 1008908577555300376) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1080981566367072342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104127525053) (lf 118759872987196) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698373275) (lf 1008908582051905594) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 9298023790048298139676) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 91268592222216) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 9002983978956046925866) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3277139) (lf 1098999263142838352) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 6420169578360718196752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15637979273) (lf 9297996778346138517550) (lf 15637979273) (lf 15637979273)) (node (lf 16175194347) (lf 107762072190996) (lf 16175194347) (lf 16175194347))) (node (node (lf 1206980094371930116) (lf 3539327) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 96218744414351) (lf 963849493148254224) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970954113218) (lf 119859653066816) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781943) (lf 97867943788586) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1135014318951071772) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 14362001432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218653) (lf 12819005460) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105595) (lf 129755660517446) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230797) (lf 107215269593152) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980123837) (lf 1134992876326813724) (lf 16980123837) (lf 16980123837)) (node (lf 7047274535) (lf 972852292208689160) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 891816085010481200) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 7600815242275805528080) (lf 1384489) (lf 1384489)) (node (lf 15772377291) (lf 8855401021365870575662) (lf 15772377291) (lf 15772377291)) (node (lf 62129454063665) (lf 9002776801278559600660) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3154255887) (lf 1080971122617221136) (lf 3154255887) (lf 3154255887)) (node (lf 62126769446953) (lf 981870486713761816) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804116164807) (lf 1135012667536113728) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 655408) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691175943) (lf 1134999473396146216) (lf 3691175943) (lf 3691175943)) (node (lf 8120639513) (lf 6420223628153316507676) (lf 8120639513) (lf 8120639513)) (node (lf 106390194929471084095537232) (lf 1564752) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067553) (lf 127557845188696) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615890572) (lf 14631067738) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268288176160) (lf 9297978760649094119464) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13282160193960349040680) (lf 8707908112678497615880) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326257) (lf 972892974139195440) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740061028098481635332) (lf 3309933) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127555698237606) (lf 7084369458605781860368) (lf 127555698237606) (lf 127555698237606)) (node (lf 129755929673868) (lf 927841586850152502) (lf 129755929673868) (lf 129755929673868)) (node (lf 8255332435) (lf 8560117993903508357140) (lf 8255332435) (lf 8255332435))) (node (node (lf 26939175854089) (lf 117658683621400) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089973376418857106) (lf 837765192095219736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398278219) (lf 131955757547606) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 134152364916786) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84628054252196339615170568) (lf 981891933365026870) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94902964506261946789871642) (lf 8855220867485170778140) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106994141370981130044981282) (lf 134148203995184) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 7969822193439333613606) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 1135024766928781398) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 113260972589096) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 9395896332) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 7969903268128231079992) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 8707908141265799938108) (lf 1335429)) (node (lf 15100813457) (lf 783705503086870544) (lf 15100813457) (lf 15100813457)) (node (lf 14430036103) (lf 1134999473396580392) (lf 14430036103) (lf 14430036103)) (node (lf 16175177957) (lf 882782498147827724) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 12617859212) (lf 8265069165716397735952) (lf 12617859212) (lf 12617859212)) (node (lf 1513271053890756686) (lf 8855401027962940342330) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 138554908754148) (lf 11140464678) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570207763) (lf 927848736091652124) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 927847081589604376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 1080983765390327898) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513899808129212) (lf 134153036005436) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33537050976269) (lf 102265521111098) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 8855364982673246896156) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 103363220307976) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 97861903990832) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 8707908156658962727000) (lf 1409392645)) (node (lf 96218610196615) (lf 7600761199080276983824) (lf 96218610196615) (lf 96218610196615)) (node (lf 127556637982856) (lf 8265006131814288850990) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943823) (lf 118757188632596) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537246859) (lf 756694357259911184) (lf 10537246859) (lf 10537246859)) (node (lf 855780147877691534) (lf 9298140877041540218896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 138551351017536) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077785) (lf 111062083518506) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85771907383428) (lf 864783498371137576) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825655849) (lf 983064) (lf 3825655849) (lf 3825655849)) (node (lf 794719) (lf 12819185706) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 127556905664586) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682645) (lf 981897979403911246) (lf 121506840682645) (lf 121506840682645)) (node (lf 532543) (lf 95668786282536) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 7231952413996934955016) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 990895278289027120) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174537) (lf 8855193839290336739344) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832722117) (lf 1008901982096457774) (lf 14832722117) (lf 14832722117)) (node (lf 111225898279995991730552880) (lf 882786895388868628) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9731956871) (lf 107212852920344) (lf 9731956871) (lf 9731956871)) (node (lf 11216124835161333678120) (lf 783718697226534936) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9076798002144061571222) (lf 131955220676686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599003) (lf 15570108464) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 11678277678) (lf 14429642899) (lf 14429642899)) (node (lf 66524279021593) (lf 92369446043676) (lf 66524279021593) (lf 66524279021593)) (node (lf 106390194929471083827036192) (lf 14765514844) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658034753) (lf 129757136912476) (lf 8658034753) (lf 8658034753))) (node (node (lf 778267) (lf 16107044899) (lf 778267) (lf 778267)) (node (lf 141300197695649) (lf 7896044225443127574568) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638257833) (lf 666609716033650700) (lf 15638257833) (lf 15638257833)) (node (lf 3359031) (lf 1098997064119550000) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11342520455) (lf 3441009) (lf 11342520455) (lf 11342520455)) (node (lf 1400875) (lf 8855256889685120040976) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8855401025763917086774) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 7748479269057321205780) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398541) (lf 123156241842200) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852204083) (lf 1008901980485435416) (lf 7852204083) (lf 7852204083)) (node (lf 104576584825608357357961242) (lf 131956025983066) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 111063023042616) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1946378259) (lf 1080971125167358006) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648939) (lf 8855256896282189807644) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876163) (lf 945864779774967878) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 8707836071577133973542) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627507527822) (lf 1135026963804553306) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 178127595151426) (lf 927833890268758056) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040943819) (lf 134149814779916) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 1044936275599687736) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 1098986069003206724) (lf 1335431)) (node (lf 319523) (lf 927820693310210064) (lf 319523) (lf 319523)) (node (lf 14564253893) (lf 8264961095818015064110) (lf 14564253893) (lf 14564253893)) (node (lf 1974509) (lf 1098955282677628940) (lf 1974509) (lf 1974509))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 15839232140) (lf 117657408552976) (lf 15839232140) (lf 15839232140)) (node (lf 1728595) (lf 9298239979323086733370) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 111061815083046) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 981891931620196380) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 1080969471201902616) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567320846287716380) (lf 1135039055815180400) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1056887) (lf 118760409858116) (lf 1056887) (lf 1056887))) (node (node (lf 85835946946058649289785356) (lf 927847087293972544) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107741) (lf 131951865233436) (lf 8389107741) (lf 8389107741)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 891813885987192880) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 10000343173) (lf 10000343173)) (node (lf 127004935774343) (lf 8264843985735028801552) (lf 127004935774343) (lf 127004935774343)) (node (lf 58829979639883) (lf 113261375242286) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 6936723450620822208532) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940485) (lf 864780748316999696) (lf 9731940485) (lf 9731940485)) (node (lf 8781505959233624260750) (lf 1080943083460100112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 963875881427320896) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445950943288) (lf 129753781469226) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85771907383428) (lf 981877088682983464) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023607) (lf 1008926169741606936) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 12819300408) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 14764703824) (lf 2023663) (lf 2023663))) (node (node (lf 121506572181645) (lf 1080977171206242382) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581247) (lf 783718702192640040) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 8707691939896383438856) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 972886377069330480) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 57728186064937) (lf 7084333429808762830864) (lf 57728186064937) (lf 57728186064937)) (node (lf 14832722061) (lf 1135002771931463726) (lf 14832722061) (lf 14832722061)) (node (lf 1153054011731837160) (lf 990873288056373268) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706443) (lf 102265520603160) (lf 13892706443) (lf 13892706443)) (node (lf 3959873587) (lf 927833887449874456) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 8855401038958056620110) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250203) (lf 103366038880306) (lf 16846250203) (lf 16846250203))) (node (node (lf 48929945346069) (lf 1080971124630487086) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416630952) (lf 756690507358601244) (lf 12416630952) (lf 12416630952)) (node (lf 1013431976714764448) (lf 15839256684) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249050865) (lf 134156257230956) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319067) (lf 983075) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151776) (lf 9297996775047603634216) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175145129) (lf 93467883945996) (lf 16175145129) (lf 16175145129)) (node (lf 3522871) (lf 990889780731052082) (lf 3522871) (lf 3522871)))) (node (node (node (lf 756683911430455428) (lf 3539313) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994736881380117200906) (lf 102264245534736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929432590) (lf 1080963974181027894) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 8560172037099036901396) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907356971112272592904) (lf 10939727896) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094107669) (lf 864791188308672536) (lf 4094107669) (lf 4094107669)) (node (lf 121510733439131) (lf 138553498501216) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245805) (lf 120958627840056) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361555) (lf 1135014320695902262) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 837755300651417628) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 6789032397843495747592) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 93463857463338) (lf 3293449) (lf 3293449))) (node (node (lf 4362346525) (lf 123156242038880) (lf 4362346525) (lf 4362346525)) (node (lf 1459221259480481796) (lf 123156577386536) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224444023324234301610) (lf 846753699786522636) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227973) (lf 8707854095871248138296) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 972880879511273532) (lf 548869)) (node (lf 4362346513) (lf 131954482544752) (lf 4362346513) (lf 4362346513)) (node (lf 12027664488512300269574) (lf 8855401018067335692328) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441399517284) (lf 7453313345080875483148) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5033517067) (lf 3408249) (lf 5033517067) (lf 5033517067)) (node (lf 15772115115) (lf 105562780467216) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998050958) (lf 864793391090106426) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389566579) (lf 972858889278717972) (lf 8389566579) (lf 8389566579))) (node (node (lf 720655664502898824) (lf 878294296783290396) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11363716799950966112276) (lf 100063611633688) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8191345281055680184474) (lf 981902374564741206) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527069) (lf 108864268189756) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698111123) (lf 13087752250) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 8265006121918684200988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 6789068426640514777096) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 7969822195638356869162) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335443) (lf 3342673) (lf 1062968266563715152) (lf 1335443)) (node (lf 1466531) (lf 79172890460176) (lf 1466531) (lf 1466531)) (node (lf 15637995657) (lf 102266258800686) (lf 15637995657) (lf 15637995657)) (node (lf 7584211023) (lf 97866467393556) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206973497100812292) (lf 3441023) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 91277957943850287122169870) (lf 138548129792016) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120410953375891) (lf 927847084408291392) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 129753513033766) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 89620667629596) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 1008919572671741976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 1062924286098661384) (lf 14832853149) (lf 14832853149)) (node (lf 974959) (lf 13288210502) (lf 974959) (lf 974959))) (node (node (lf 86322065875085) (lf 1080969474624847936) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091067) (lf 8855446047466539712540) (lf 16980091067) (lf 16980091067)) (node (lf 1099008067021611204) (lf 828737101985349640) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3408159) (lf 1044936275599491120) (lf 3408159) (lf 3408159)))) (node (node (node (lf 882786900221427845) (lf 3408225) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8486285992611741450374) (lf 6715371526736136437776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698537163) (lf 11677925422) (lf 14698537163) (lf 14698537163)) (node (lf 62129722695729) (lf 765693305882492948) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1155205) (lf 981891930814890000) (lf 1155205) (lf 1155205)) (node (lf 62126769446959) (lf 837755296490422296) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748119) (lf 9298167925027583557696) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 13153894448) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 107213658980392) (lf 3691192343) (lf 3691192343)) (node (lf 8120705081) (lf 131949449314328) (lf 8120705081) (lf 8120705081)) (node (lf 53332555800657) (lf 13557555274) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105473) (lf 127557442535506) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939732) (lf 1135020368882270286) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738222010417) (lf 8264961092519480180776) (lf 35738222010417) (lf 35738222010417)) (node (lf 1908841) (lf 1044909887320621064) (lf 1908841) (lf 1908841)) (node (lf 3506479) (lf 1098989367538040880) (lf 3506479) (lf 3506479)))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402121) (lf 8855220860888101011472) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906611341) (lf 864791192066850870) (lf 15906611341) (lf 15906611341)) (node (lf 1990771) (lf 7305739396888977145876) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 113262784528408) (lf 1187857) (lf 1187857)) (node (lf 837769598262853778) (lf 92367030124568) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101272279) (lf 9298239990318203011150) (lf 15101272279) (lf 15101272279)) (node (lf 68727732084845) (lf 118759201898546) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84626873552489231146975240) (lf 927841589735833654) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 32439015923739) (lf 7895990175650529263644) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 120952655151152) (lf 876645) (lf 876645)) (node (lf 17248821441) (lf 1044926379994775590) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269911) (lf 16913031292) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 8855301938875533361192) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 107761535320076) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 7969876246530466807864) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1098981670956695612) (lf 1106053)) (node (lf 12953329821) (lf 138551552344184) (lf 12953329821) (lf 12953329821)) (node (lf 15503843527) (lf 9298167911833444024360) (lf 15503843527) (lf 15503843527)) (node (lf 16175177963) (lf 7969840193544191967244) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 15906349227) (lf 864770301345923088) (lf 15906349227) (lf 15906349227)) (node (lf 53331750412305) (lf 131953878499386) (lf 53331750412305) (lf 53331750412305)) (node (lf 138554908754148) (lf 8707908119275567382548) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 87970662170760) (lf 878304192388087836) (lf 87970662170760) (lf 87970662170760)) (node (lf 30239992635415) (lf 1080966172666970136) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 9298239994716249522262) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 120958896275516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8043618171440365453450) (lf 1008913531397734458) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 113260167282716) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 9127198728) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 8560280135584721895466) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3359063) (lf 1062977062656868432) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 6715317483540607893520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143113) (lf 7600923345159537033262) (lf 15638143113) (lf 15638143113)) (node (lf 16175194343) (lf 108861583835156) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720907) (lf 92369916026920) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971431) (lf 9298122862643030704144) (lf 131403384971431) (lf 131403384971431)) (node (lf 981902380672499858) (lf 123158187999296) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 101166478721066) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946329107) (lf 783718705078321192) (lf 1946329107) (lf 1946329107)) (node (lf 9076653868811560468630) (lf 14630469656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 9932890132) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 134153707094086) (lf 2105591) (lf 2105591))) (node (node (lf 121508719730843) (lf 1135012670153392192) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472861) (lf 6715398561528040243240) (lf 139101174472861) (lf 139101174472861)) (node (lf 7986798631) (lf 1062924286098276360) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 909830483788398640) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061863) (lf 92368640737296) (lf 31339370061863) (lf 31339370061863)) (node (lf 14698504331) (lf 963865985822670894) (lf 14698504331) (lf 14698504331)) (node (lf 111225898279995991999184976) (lf 801722100888240148) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301739535) (lf 89619862323216) (lf 5301739535) (lf 5301739535)) (node (lf 62125695639569) (lf 1008892084880637976) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211661586583) (lf 117661569302606) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 14093533232) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838659591) (lf 1135014319756378152) (lf 5838659591) (lf 5838659591)) (node (lf 35737953443865) (lf 6715371533333206204444) (lf 35737953443865) (lf 35737953443865)) (node (lf 106389051217826615441096736) (lf 778320) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658067521) (lf 129756868477016) (lf 8658067521) (lf 8658067521))) (node (node (lf 270359) (lf 14631329882) (lf 270359) (lf 270359)) (node (lf 96718788228421268019740704) (lf 7084387486198430908456) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13282196222757368004648) (lf 81373255860236) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375413) (lf 990910671452045360) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740061028098951421958) (lf 3342701) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127554691580040) (lf 100065222246416) (lf 127554691580040) (lf 127554691580040)) (node (lf 129757137682572) (lf 123157516910646) (lf 129757137682572) (lf 129757137682572)) (node (lf 7718199347) (lf 8707691946493453205524) (lf 7718199347) (lf 7718199347))) (node (node (lf 44533509398543) (lf 117660831105048) (lf 44533509398543) (lf 44533509398543)) (node (lf 8929061901273685835922) (lf 864786790262095896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978131) (lf 14362280022) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727329235005) (lf 103366441533496) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84628054252200188107210760) (lf 1008906383028650038) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665770) (lf 783712105122873372) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892581) (lf 846777891391242296) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 7969840207837843128358) (lf 3219847) (lf 3219847))) (node (node (lf 1237135) (lf 1008926176385433690) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 8043708250025619996712) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 118756651761676) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 8560199078488010473528) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 945863679390908484) (lf 1597573)) (node (lf 15101075617) (lf 819734300642705424) (lf 15101075617) (lf 15101075617)) (node (lf 127008023109831) (lf 7084369475098456277038) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 972854491232206860) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (node (lf 15839232170) (lf 8855364976076177129488) (lf 15839232170) (lf 15839232170)) (node (lf 1513262256791076880) (lf 981886981401952314) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16913440996) (lf 101166210285606) (lf 16913440996) (lf 16913440996))) (node (node (lf 5570453523) (lf 10940022812) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 12885426200) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 9298239996915272777818) (lf 68725987057693) (lf 68725987057693)) (node (lf 9335178535360133824700) (lf 111063828348996) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51129237020685) (lf 107214866939962) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362575901) (lf 927827293198991388) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 107761266884616) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 1044932977064558640) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 9003056061838852423768) (lf 4630618117)) (node (lf 127005338443943) (lf 85771570872336) (lf 127005338443943) (lf 127005338443943)) (node (lf 127557845958792) (lf 8855301942174068244526) (lf 127557845958792) (lf 127557845958792)) (node (lf 16040943791) (lf 127553281785876) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246859) (lf 878297594512916496) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260774) (lf 8855446040869469945872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 8043744292016778559552) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 11409162282) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85771907383428) (lf 927833893154439208) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825655833) (lf 16912449560) (lf 3825655833) (lf 3825655833)) (node (lf 778331) (lf 1564720) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 134153975529546) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682637) (lf 981897981551394894) (lf 121506840682637) (lf 121506840682637)) (node (lf 516155) (lf 7895990182247599030312) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 7305739390291907379208) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 1044938474622779440) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3260771) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999399) (lf 756683910288834576) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906463941) (lf 9298167915131978907694) (lf 15906463941) (lf 15906463941)) (node (lf 132507192107241) (lf 909808493555744788) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745239183) (lf 92369915805720) (lf 11745239183) (lf 11745239183)) (node (lf 11216124826914795094032) (lf 819747494782369816) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061472918) (lf 13825409102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598971) (lf 15838576688) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 13087653934) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719529) (lf 7895963154052764991516) (lf 106115288719529) (lf 106115288719529)) (node (lf 141302345474265) (lf 15570821224) (lf 141302345474265) (lf 141302345474265)) (node (lf 8657969249) (lf 134155183489116) (lf 8657969249) (lf 8657969249))) (node (node (lf 188431) (lf 16107462768) (lf 188431) (lf 188431)) (node (lf 869299194305118368) (lf 8264979106917989695528) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175145189) (lf 7969660049559096819724) (lf 16175145189) (lf 16175145189)) (node (lf 3408183) (lf 1099005860212703280) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9731907717) (lf 3457393) (lf 9731907717) (lf 9731907717)) (node (lf 58827831894059) (lf 819734305072136208) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523139655) (lf 8265123229802647207990) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 8117414150532183326740) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398537) (lf 123158389325848) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094058517) (lf 1080959575597105176) (lf 4094058517) (lf 4094058517)) (node (lf 104576584825608357357895706) (lf 14630715482) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 12348686392) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959660571) (lf 100066497855542) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648923) (lf 7084387479601361141788) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876131) (lf 990900776048754758) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 9002983976757023670310) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 1135026965952036954) (lf 1318945) (lf 1318945)) (node (lf 178125514752004) (lf 9298086847040151207976) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040943787) (lf 7231871351402665394188) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 1062950674377605176) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 8707836088069808390212) (lf 1597575)) (node (lf 352291) (lf 9663873040) (lf 352291) (lf 352291)) (node (lf 15637995717) (lf 8855256906177794457646) (lf 15637995717) (lf 15637995717)) (node (lf 16980484325) (lf 8560280119092047478796) (lf 16980484325) (lf 16980484325))) (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (node (lf 1433647) (lf 119856431841296) (lf 1433647) (lf 1433647)) (node (lf 12470512453668972421186) (lf 1135009369001230394) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986896951) (lf 11140726822) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161191059) (lf 1008895937198424092) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 105561169854488) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 12818907144) (lf 15101305051) (lf 15101305051)) (node (lf 1056863) (lf 120959433146436) (lf 1056863) (lf 1056863))) (node (node (lf 85837127537679366701088780) (lf 12886237248) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559227) (lf 10469965852) (lf 12953559227) (lf 12953559227)) (node (lf 15638241477) (lf 129751499767816) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 909828284765110320) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3244381) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360903) (lf 8855139796094808195088) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033081278475) (lf 117659421818926) (lf 50033081278475) (lf 50033081278475)) (node (lf 8855513644349823500462) (lf 747678907372978196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537279629) (lf 878307490117713936) (lf 10537279629) (lf 10537279629)) (node (lf 35737416622121) (lf 9298239956233342550032) (lf 35737416622121) (lf 35737416622121)) (node (lf 103366625961301253300994070) (lf 8265123235300205346880) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445950812216) (lf 134151828045866) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10470203524) (lf 981891932425502760) (lf 10470203524) (lf 10470203524)) (node (lf 66524279136297) (lf 1135026961187029016) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 12819333180) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 15570108496) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730837) (lf 1080977173353726030) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564859) (lf 9297942731852075089960) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 846751502105542664) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 1044943972181000240) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 13355901063) (lf 13355901063)) (node (lf 57727649128457) (lf 7600842263873569800208) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906463885) (lf 7600923349557583544374) (lf 15906463885) (lf 15906463885)) (node (lf 132507124990184) (lf 1044916484390125588) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745222791) (lf 107214866432024) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 11274616856) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332287348761) (lf 963883578008715342) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250171) (lf 107764085456946) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 107214061633582) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565532897448) (lf 9297915703657241051164) (lf 105565532897448) (lf 105565532897448)) (node (lf 9445746397716005191840) (lf 15838576735) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050849) (lf 828753594659766310) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319063) (lf 1335416) (lf 1319063) (lf 1319063)) (node (lf 1153027620231119008) (lf 7600923341861002149928) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1080992019110461608) (lf 9395634188) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359035) (lf 8117414170323392626744) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1138699) (lf 3309941) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 8264979093723850162192) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644899552838074382) (lf 9298239977124063477814) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315699) (lf 8707745989688981749780) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849072140) (lf 13087211544) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7852236857) (lf 927841584031383576) (lf 7852236857) (lf 7852236857)) (node (lf 121510733373595) (lf 16107110512) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245757) (lf 127555697705016) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361547) (lf 864793393975787578) (lf 10537361547) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 9297996768450533867548) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892515) (lf 6936606350433440595976) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 972870983906361386) (lf 3326217) (lf 3326217))) (node (node (lf 6509830173) (lf 123158389522528) (lf 6509830173) (lf 6509830173)) (node (lf 1876165) (lf 131952670539816) (lf 1876165) (lf 1876165)) (node (lf 1941613) (lf 972854491231944716) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 9003002001051137835064) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p35351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x222c3ca42b9848609242de82b8a2a30ad406f80d700f91e9e3d381daa29f00e41fd514d8b3a177c8a5c57b0d1d20ce42788328fb3222c3ec51498c6619728a3c27f06fd45160c081c290ff200443f5143841e0f728a0c745056607d289fc0610b86106a7dac0df01b600aa1fdc3e307f5397629a875b0aa1380672e8fb5032a38024d4c189135112c61f884b0a27b0f0c06b9074a27707fc42881a10f471fdc3d145558a6a155289cc62f0c5a162a89bc8491113222c44451358b72177a899c055007a01f2898c72f0e6e1c3a258c681096144be0bf80b5038544b63ae861b0e2144ae2a086ab0826135a894c5410f12446435584d6896304a4258494798022cd40338aa491a3251c47f806711a1449e1f785fb0b150e0e1df8382a24b015403e47c18fd21f02891c11f0965007e00b801f00f9448688b9118a23f00f409b911d803601f288dc5410a7a13a288cc0550491445e2e085bd0e8944561648c38a2270fc408f84b0a2231b5c1c150ad8eba42b2887c3f109614436431877d90861df27e5cfc11f8e11dc7e55069844616e412247c3a0d21f0a154c0cd05510e161df8384a2170efc36b8384a21306040e451078e921a2437b5105841a02fc08642bb87860aea881c3bd041e0f5a880c5930b9d43fe5228a4b058e295287ec2b70c6f18ec31b858a8ac71d8c2b143df8ece0f7a6becd7d1b4e03cc6fd4d7d81ea03dc6be50fb8e961bda1fcc03707f109f610f808704f920064218800a1f31684384868ea0a71c2c34847bd90061e3e3f4878e8e77084439d872d0a561582371c5790af61b8a3c4c5c320a51b1e3b385608d3f1d8438a414b892608243ab85350c520eec0668363108a212c45188790f4a1f0c450878910ee43d415480ff0202194c32a82750b5a012c041802f0bd2163c13e87bf0f7a210c440877310aa1ed4006856d045e052c34f81db0e5605cc3638384a1ef1d9c10b83dca1eb18a41dd82c9019a0a9a879c0d7021943c61d790ef8ec20f72876c74f079543ae29a87570926154a874c21307b9439e1f183f98b2e0fe2872c3ed0a86150420d50e18ece4382088c08704f5042e08881e10215438e16182cd14b9438629e82170ac5437e79185951e4943761288e9a896b04a425a431587720c52034c03307f201a43bcc7790ff542d61da90b4a1b700cc1fc50bb87da016c071841a9acb0fb42a190bb1ac9436618c9052a1af00ac82b82e3065543562a09059005605f40fa50d391461f0a868c5350aa6067c867c847219b22643cd50cb89c641ca368c6d30da2162a864c0d7021d431e2fa863e848f088c12350538446414a862c3bd07bd430e2ce85dea183084c08850bf82f213da85ec62905861952115c62904560aa2243c54301c6121a85dc061083542e63f9884d909e213285bc3ad0e2142d610583cea1670ee411586290552075c18b50b18d9e05ec1b850af877e1b7c856c62d0e8942ae29f83bf0dc21d12854c68102520baa0e6c6710d25072e0e581dd039942562b690950c0d429e2d8804f0815429604a857f0afa15e4145818500551de64498778a14718cc33050a1823a427e020909d837604d284dc75d0e1d426641788a30f21425e3b687f8a12b219c4488852a127191c30150918c8a423e2f38602a11b17a4301508b87f2181c843c7fd10d7220443547b9a10e1ee2844c6af02b60caa843c8910ff10fd61f183f487fb166401c83fca10b19fc37082eca1071abc0ad84d4a10307fc0ed85510f4a228c422480f901e22443c0507f832e02b283ec1490d3605bc361907b8f2e213c44650798c62198283bc1e103be0aec39e832ca0eb18cc15d50738772051c34e83170d8641c63ea88a3110904fe36a8508827304fc0098138a0df14f42b146098b72099418f805d0491181630485670c09199683681348cbf197c3988664a0db046c08c81f4890f18f4243506587860ae238cc5430c7a122a38bc7170e5a1c62003c00700064192835c543090d2036421880c902b20543dc5069914621ca402c891101d1db63b68804800b001400085ad04593ad6402889110b920b62f485e71d69204644887b8900f201c40847718ee220b2833c0070002217e2d584088edf1dbc42f48078ede201a832c5e70885418e0178deca0c3203c40ac89110cd1eee3a58654856b0f0c15a47758eea20523d9c7b311261eea3d8c8910f61417e08f813ca0bb212c82dc8790f1141660aa81590055415e0ab815300550f761de83dca0ab19842cd8662a0a7018412450518a7e111c243504f8742083c1ee46978fbe228c44a43cd876a0f32348c6970ae61a42633cc67068e0ccc1a18bca98cf413c633833517d1413e19c834b17814136826904f069a0ce457e504fa09a319c19b8b1ea09b0d1c1998345160d4006326864b2001412e0ef81e7039141260f081e90391411e18c835a92bb088c2bd82e1049522fe4ae88bf208d405677b8f0b05e23b9245fc8bf1e2926a639a872d050a0e124aed01505fe0bc477649519d860bfc76c48cd8e6a1cb40c08382917f0bd476e48b7916e26a445f82c912a122de45b895d058a2332823ceef202b3c0c17c8eda9f733ee432586451f6d3ee67dc864d202922de16382d1116d411602c805d03e9410e16382d114d14106020813c87ef0f8c1fb503fa07a40fc0178dcea07f360c81ec031006a35ea81dc20b0795) (ReplayFast.packedGroup 6 0x964080414b8592052a8ffd1d10e720e128fec6cd06e51a96352856ca3f71d8c8d751f9879a1be48fbc8710fd946f63af91bca3eb14ac10886c6a317462c32951f38aaa454c0b751798eae45e487551f18ede21a28f7c43b08f547b6032822904dd47ae3af8529231d46ce294875f236547a61e591e7a31205ba8f2d0570659478e068847ca3c31b8428651df8bba198a0bac1750341477630b858a817702ec058802aa3b7415c19351d982a2130a8ebc61d0cbd475624982d12329474e36d818505ca0e1a8e8c27f20c9473e3ce879502d51e9e86687a6a39b18748e5c5dd0cbd4726229846c913f1be43d1c7a3113d471e03d810aa243177489051c585160a62882c0d72209470e02a8246a38316e412351bf829205ba8dec2110a5a15828ddc5290ac146e60c1850aa36f05e428a86cb09ed46d6223850aa33707fc8cd51b3842e15828d8c447090d46be10887c0a35b111c8d5c18d0dc2142a8d4c40d09121cf426b51a7818604328d2c7590799468e06c810ca3431e2c3f9519f81ae41928cec75b0799466e8759199a19e068a8cbc0d7230146563ad83cd232742e42a9519190ee195243ec7f510f9463e10a8560a31b43343c9518ba30a15528c4c7970fe5461e2a99185909a21ea8c1c0d704fe46063199064a2ff18f4832517d8202459432a517b8d9613d28bcc6f922ef21c4423517584b23b521efc3bd07bd45ce06081c48f8314ac2b047ad90021eb23d7c7c10f5d45c642b8844a2df1dcc422516d80a2014c0fa400d801a1eb28b5c59b0bbd45a60ed885aa2cf03fc32991658f1a21f28b1c6310911458600c807ca2b3166c89a51478c62196a8a0c40d09ad44a60678100a24318c433150fd9d8e166476c50ed8e9a438e28b8550a1bb0aec83a863b0bbd436e30e90a2a1af18cc15b50d18fbe0dc2865c1290d020bb285fc00f003604f2859c8710df542b637b85950df1052e1df814aa1170f0c8a050818782435a83fc535210141f61f1908a8573088c15c5077878643f2839c223224140ee0ff90d080d30f8c0344d65858642ca456c4e120f922ae11191289153437476348a7806a41fa452c34120e508ae161822a91470d048654899841e456244bc3bf228d1b4e36990ac85530eec1544893859e438a363c53d0d8d22461da90ec911715046b2488187c6436a088c5eb022121e63b2866090bf14dc85f484f83c641da421c3e510bd0f3e1da83ce854f0eec1534279843e09e213dc21f04f5154e29a855288170f94205431787720c5a117c21d045d08b610e822c84630874118444387ce110a189c3b906250dbe1db836e85570eec155483b876a40ea1e5c3b507950f261da83c88fef00e41fb44a187d21282203c3e5080d10261f28408893f0fa424f44f78a6e13da23dc53b08f51ea63fb87a88feb1fdc3fa47e78fee1f9a3eec7f70fb91e363fb878c83b7213c0ed47a1909e1e8240ec84f10391fa6427883a8f17213c3c54797909e1e5a3e6c7e90f991e163f487848eff1fa43bf400d90860032412c84310491e0e421878290ef21e443b481b90f2206a3e2c8790f891f4e44587d29063222c41848719132225a41cc89910711f8644c87e08fa322643e848579146215a3b9c8a30ee520de4518836905f228c41748179146205a3efc8a30fbd1f5645187d48d4b21c4352484190e2210241ac871106920fe440883e9047220441148139102204a3e4c8810f912086449882090a72244429476b91221daa414c89110511cae454872a914322b43954883914a1caa42dc8ab0e552166453872a90af228439546a591061a922b6c8570ad9215642a856c90a7214c2b647af90b615b23d6c8590ad9076e3d681da8f571eac0ed47a98f5e076a3d2c7a903b51dce3d281da801b1dcc006476b8ed600323cdc1ff0a6a154c42388990f3605dc0d088970d9a1bdc42288a30fbe0bec1b8436d876e0db21b8c3b706e10dce1db837289eb14dc27a44c18a72130225fc539097d130e29c84c288ff14ec23f447d8a7611f2222c3e7088911061f3844089470fa425145518a6a15422a6c5350a99153e29a854e9cbb082c72e413f8a7e04fa2b1c53d0ac50f7e10b83dea233088c88c5127844a449a888c3bf2221448e1f89122a1b3170c86c50eb841243aa85ac75b216909f62f5827ca2bf084c87944b58d0212d21fec3e307f942161139084a1630edc85850a787ca429a83ac3c320e90ade1e182b6857b0f0c15e448b8a86122a282c53f0a09114e1f78452890b150c24244838a86120a244c54309110ca61e08328865b0f04196432f87820cba256c3f109590e1e1df838687030efc1c0437f877e0dfa124c2230491091611182448497088c12542e7844e0b9a175c22705d512be1f884ae8487088c12144d98a82136226bc54109ad13562a084d4864f0f04193432b87820caa827c3bf209d0bbe11382ee85d3089c17442ed844e0bb2145c2250515106e1f6841a89670fc425944d18a821342269c54109a50f661de83d887b70ef41ed43d7877a0f5a2afc53d0abd414631890508a1b14fc28645098a7e1422283c53f0a0d142e29f850a8abb14f42ae455b8a7a156a2b0c53d0ac144fe1f6913ea1e3083c87850838a82420a854c227215142261e090888c13088c304515d8b3a1a3a8adc6330cc5456606090f2a2af043c02c8246a2ab05ac8a9c8490f2b)) (q (ReplayFast.packedGroup 6 0x1552958c0c1041a0722957c77907ed4ab60c686e10a113e4e3a68f9281ab034c06a802aa3771d7c8dd51a1a3420f3a955c1770d9a0dc2885c3a722154a9e29492a6a553085c36352a78ebe188c1d38714a54b1ab419752a387560f72950c517034513060a4869b09814a7e28b8c02a2ef45dc37d489f872a227a94ecd931dfe097c761529b9092212c44488770d861c9c327519983fe05e428991990aa14a3e1a0928e862f0d040a3869d062d4a662708ceaa52f056c26c52958a222b4a949c20502dd4a4634d86bea51f051c8f94123824e048c0fa51f38ea6081427191f2a4731d9485150b184060e643a78345079520f60708631247120de0c1844d0a1513de365875b02f613dc41e88370fea1f9c44a883b21620bd437b522583d2100c24084bf093a141a4aec95d24492a6654c8d19157a123c6724a999532124c2488ce095332ae42468a9890ff18f407184888d1716641fd887f0d154a36210841f04dd4a2e210841f04e54a260d9906c8b9f173c1fd519d84164672943c3b10c46032414e528583024442941c33314ed488633b9220a50319dc349527f840e43d43ac90d30fd60f3a93ec0cf03f6123c901905da0ba03fa8b3c7570412459a06fc0df047e0aea3d5c7ab01fd45be29a84df029245bc2aa40ed82ee0edc0fd80ed033a03a4078927b8f4a1e540b340ed8f3a1e643ca877301da059a93cc5a10d1d49de025822e8d9318f43645275856a49ce0f7832ea4e304c40fc81a0a4df0b245b751cf8f2e1f6a352d1cf034916be2d781a0801b00343528cb2a10b0bb484286810a1149b639b86a90d5e444c284526b82a60c9a906c47b1037206c425518d81920e94884504f8d520bb267bc00901551a963528aa4992f03240e14c9185ba42c2352c6a519fe413c3a383a121ee032492a91090a1e33ec623849321d60b2490647c182a2325a352c6a50ece1f02352d18d19fe0eac93586a519f531ce08e82e68d4b03246488c7305ba1a9428785110392060c67b46a58d4a43ac293884519ee1f7c858526b86ae47fc67d84931f61498e0ad84d6a3ff0b3c600518d87560f5a7c9c55122ee1bda64bc539076e1a8c16e83150fba22824f0cfb5057527761f883ef0a0d217e16e8f928d93038c15d46a5819244240e48183087a48ac8bc400d973e2a948ff8cff001a32ca350c44f0316142a13bc44704ed10fe8c6819c86e7054435191688553061c0fa400d801a143c3638cfa84ef1cb4398850b03d241aa006c2a9001a49a442f9262801b0aa467d87670ac2147c21e8277027233dc00683731cb1003616782c91922311c4f089dd19ae3004006814d18e510f636686cb192d09de0fd843d04ee324221ec2c919221a94623414d86ae4314097c72f0e624962006c627019e14ec3668177076e1d2c0fd82dd21621f943ef87e10fd21e840ed8895110613dc09781a3029a1b2485686a1087a10fc050800c85530aa467d9269873e43da933c7a30345217e164925518a90aa624882a919f61d9c2b0851f19221b3466b81fb04ef05dc352827703420dce0988b3484ef1e643ef8373043e311c4f08cf70a6e09da352c85f19ed16be3d087e48553499c64842778c52033436683b70e961e643d090d30fbe20dc3b98857113a43d4154837109ea0c3c2d786c9215a09dc25d86a490bf05dc8bf848704ea10ec42f52678e9607ec07a864b113f05dc366889f0345497e3ca87a4a3ff497c8ff8b8b17522904249925516de0b2493151ffa3fe2a92932c247065947fe92f8cff1966145c875884703fe43344248795092647fc931c39f1f611e6e28b879aa4bf497c5cf52618502419292fc74d03fe145c92f8abd15060edc0bb86cd0f36123454c926114d218a493181ff0a6a289c09881a10f32433442b88470d32154426d84df155a056c8a0526394ee0b741b887e50f4206840988a26a4c3121c8bf843b088e09d4559837324c213da92fd25f19fd217e1b9885f24c31fa43f2525f8a2e1d34249879b192149760f4850aa4b708cc15b82b50e7a495a8ffc2c9059e0e7c1eb91ff06622ef41ab8af9184204c40a381a501e2059a92cc2330576495e0f7832ca4ab0e7c8ff5253873e0f728bfc0e322fd1b2634386c921f54946053924f8f0a200a0bac80307f504be09781748b9f173c926c76f0ff5492e0e590490392042401e807302f9479e8f383cea2db00f48b6802aa49300f4923d16d00f949168bb8550a4871e543f783cea483167434951b58daa46d291fc61b0cc1148e0c18523039146561059194a47b15c491dc5810d2548e62088488a46f10342185235830209d41c243cd879a068c919c7a10fe5459e31380cf22cd48c63b190daa45f1d7430d90a2a45b171c0328434a3ff480413f83dd03ba07848ff51fd8eca43a20bfc17723f905f60be817f005548ae2ff829ca3fb0e548fe5229842643ba913c1830391489619182ea8f57416c3d552238aaa454c0b852218b4a1a4a90fc78510dd48763af86d70e29486e3538744a43319ec3a252178eca0f72153c62b054d48561079108a4271cc415d52118fe6483e4268554a41b18a4422884b21a621dc87a865304ea17fc14d520b8daa148438a5209819a18a48b3520782ee0e340d1520587361d3c1e652038a2e1d342a9520184fe1cb4398838503d2474212cc84b10ee416c42290d3059e033431490bd0552) (q (ReplayFast.packedGroup 6 0x4d56105875b079e42e472e53538926124466953518f2220bc26144f3880610d2278c4f309e245a29a7c037015605d63c28174a69b1dbc2e5534b823a0bb29a4c88910b14a662719298a68f013c2d8840899bf138c66f5345840a1d4c2a89343a26e1b0a9a0c1bf02714cfe0c88138a67b0d54456507d8b2e41f299dc0990bf6114a99cc67705d94cde44486c2a3230b448c85335865e0d6a999c04502752cfe08e813a959b2b349998b3d0a2e2cfa999c5130a2a2d12153c0d1054d4cc619682e8a65f46142a947bd8f7a04ca996c3b10e2946463ac8627040e12448c883cea6571d5c24990eb230b461432a5191a3221fc2994c11f095d12d61f884b49a77173469d806aa64f1b840c6838496130e6c1ca8b08a3f31d3c36591f8a64b179c87fc59721fd4a56111826c959b2b3494a8acea49b49342e652e7a5ce2ab2991c04f04594c863f083709b23364417d8d82a63f1b542825319810a029a98bc1830a194c36042930ca62b16ac0268408a61b179c221465b8b56196a980c31904914bee36b8710a52f1abc94b52f98836015c21c47c9850a06241bf47b5845a0b5c3e487b4a5ef13e489152e59a521afa880d2050ee61faa833c59d1aab19d434943cd83fa0f326a0c8890fc519be08b866f094534fe972885a9a770b2411646078bd2181a696c7550d7e0f3c694c7f5111d31866aa8d291a5a34fc69d83c1077a350416e838b18c1357683391009a8334fc1df83c3077a309c641839716f202fc53e82c51a6d34d63aa83ce9a5b35546a08d3b1a520efc1de8d611a5a34d406483b29a6b00e46948d5d1a6a200497b4d61837604e26aec2fb1ac134d643683bf077a0a4c1468d5d1a6a165c2f480c907661b9430352f78e12439c6ae52f58ae24bea6aad2f51a5235041df83c107860ef41738c7305d2008469685810cee0a2c6b08d3525ee4c041d981c105264be46aa86eb1ab94c066b08d411a5a1b9497cc2931aba17a46a6cd4d10da181a97bcd611a5a0c0c69f52f5a5ea16646a052f5877e0f0496b8d60a1ff0fec84386029a9b20041fe4d4780420b9a32dc04d0cb535162d586450b9934ce2d5864d0b992a5e04385eb08ee110a32dc477081116a697a8d57152e16a42f485e7263116a669985a9152e4b349708d45049a4c546a645a98b5243fc68f802f1a5116a62d48a970bfe43fc00092f51a664b841df874303e61cd41de8d571a8a4c5c6a0930d08b234d42448d4d0cb6351c146864508ee032469f8c8b194a0e345ca45a9952e43fc00192f51a664b841e083c3259a0154126824b1aae35142d492f91a8211646a68d470bce11dc97b84431026218297ccd33259a34dc54b92f51aae191c2c783c10786015412585a9049a47c62e6906790c620041fa4a97a1fe4bd469992e11aae35146ae85ab152e4c0422f93170b26351c6a692cd08ee093469b90670c9a1db442e85cc952f43fc6ae8d3325c2351497a8d570e8607cc39a81e31a5200dc54b8d40a1ff4be48f890ff260335042328d5ca1ff4bd48f890ff049a4be469992e11aae35146a084591a9a351c2f39314a5ef163c97b85cca5db16ac2e651f1a602357414c92f51aae4bdc87f824d25ea355c69992e11a8a4bb46a385e70b1e16ac8f853158b1e16ac32291f18b9a47c43015301a5f24bd469992e10e8607cc39a81e31aae35146a08d29152f115c2448d4d1a8e11dc69b8663021a193407a8a96a1ff4be497a8d3325c20efc1e083c30486091402480190af20a2c6ab8d451a6a35049868d29010643fc22b8d4d1a8e11dc2f59300a1ff0efc1e18d33078209142bc824300320a2c97c8d3500924bd46ab92e11a8a3504966930d1a3e355c3a181f30e6a078c98a81070cba43fc69b530d88b211946a68d471aba179c23b80872603210c403c807088543fe1e183bd04be43fa97cc3f325ea34cc97c930d1aae0fec3fd876f26014c7616482d115dd4be61f992f51a664b849868d571a8a34dc68f804d04be2204401877f00d603dc6a652f59a660f041e1906904ca4be469e92f51a594c6e1df83c326214be61e08d33078616e497c53199a6a4bb46a353178066347a97ac2f325ea34ea98acd3701e234a2989c03307f61de40355311853a0a542f9828aa61f1dfc03647b98f720fea986cd570b263502985c7d90f494c260a49291260f41ec0b5530585a24c0e1648c30a6034b846a285ab259a093469b85cd0c9a353297fc4f909594bf6026806ca5f7160434751138cea444a97cc24b001e006c09d52f78c8e34da97ac3bf07820f0c979c2e905ce15ec00d824aa5e3023414552ef8106029a976c3bf07864bae2fd809905154ba62f48852a41f17ac22147dba41e1f6a405c4a10ee2202a973c4e109c62aa2556caad144e137c55c52e58a7603440ed52e3942e0cf450d52e187820f0c96fc5c300c2092a96ec16500d94b6e33a868ca5b304a434082eea127163c84952d78cee0ba296ac7070d214b4e337811709414b4601e92cf823e04ea966c3c107864b2e02a82428983138426052c987322242963c3b70d9a215a64bc1e103d2325a962c7d50fd54b0e1128223056d4b0625484d8a43319fc90c52bf8d9a1be2930c02b1f6a498295ec763231d4aee83282bb050608dc2c552b98e5e135a95bc73120dd4ad62a891370d894ace397873d0cb9024e049808908d9483610480cf241a) (ReplayFast.packedGroup 6 0x1ecc088548b831a06142595489a552414c87b548789c61d4ca42c16f20f61afaa41c15b06594c8e2d89322a903077c26b547f83be41baa3ec125286151ee0fe839b112120e641c87eca8f3083408654758262059a37dc6890e961e743d08889113a441c37d872328e9073e287871482e31a248da91370d7905b60b881cf02d951de0e981a0860f0b6c18341a58a2e46d486781a4a8eb191c35e54738ea6123c91154718e9a1e6aa37d13f21760ad2a36c4df1a192f0619b8bc0a8d73b6c17d8e28a8d309741278ea4a8cf1d547705465a8ca0d3419c8a16a8cb29dc19b8a26a8c72b941a68c10a8c31a240988e70a8bf517c1a683391609517e63e8337168d51767a183011c65293652a8a4d28b712345295459963a0d346645457869a2bba7fad0011fee191c7fa51e995ca0d4c5f34f2f80ba092275fcae517ce0cec5e44d8d84b6093c6c64ead9c463ab417d8ebe9dc3080c8f44e2f9e5e38bc17d8ee0a8ab432c197545395ca30442708c06a8a31494387544f831a0e1aa26c061048d36766c682531b39501e02e9406a897366c1288ea0a89329a450a84e314c9511e7a686471e9d5116119835aa8871f443eb4d919b223682962c75504064b12652cca5091e330aa20c203287f0f2c69486c2a87b32c472e8cf8a87705240a38c74a87333fca1bcb3309c633e2a1ac689252150ce3448d00801b003468e543186ee0bb2a17cb75285b0814271869d028e1d4c2aa884928571e543ec8889285540c68188647206550ae9e5816b05f61afa80dc647203550a69d1942782724f5674793d4a84b0b749e553f78e721cc49fb4e8f8c9a192c74753d59d16191c74453b3a7664f52a11c7490d121afaa10c0f51bdd507e8298472a83b1a740a39168a8373d341298ea0a8330154029832ea82f37b40788d98a82b1d4c10284e30aa9504e22c8484a8233d0c17a8ee4a81f054c176540d85f63b92a05c2fb1dd5502634885a6901b421c87347b78f6e20348535407863e0922a02c03320f9500e27091bea423082c90853e5a7ca192ca0153e5a7ca3d62a01c6471e7d4b1618b92c5079550060188d96a7eb080c9fa53ff82624ff68aa8554a7f705ac9fcc1d303394fde294870ea7eb138c9084e5d9cba42e441d52118eb6484441d510da21a01aa9f9c21321894fc636791708d4b07e43525343a686155299bc175263102a60548554815b1a7436140a990921a7499b4003815a000c05453efa26e15529a4d3490d8521d64448874a7db035c15a53eb909621dc32753e9868e0d145a353e78d120d1c7f153e58c9a3d029f1c2af0c7d4f8610681c2a7bf15a484940058b5a173442e88630f62200400283faa7bb00dc9edd24d07f54dde2d685cca6030c649bb93009a77012c3fc88030ff61ec43bf876f1a754f661298e9e8b9f164c2e7530989c24c22930d2c324c14aee31b92baa447081491144f7873213da8b7c20522dd48261649208a103161c84053d18d4e4f42906c48f2419257602e895ca2cf12448b352a183fe4a823cdc3930f3541ce9669072a77716cc9dd41ed824a07b29d2c1ff27494176104905ca71f144c9c7514f8b26453a9ebc03707f535162c78d44a123163c848527f85a249fa8eac20923a908ae1dd822a91471d4c45153b58eca4312960c15727694aae35392c0a54f0e5495552058dae4a9a41bc527106d480e0fe92048a47084429151b583fe480a6b2c52523690fe61f183f88d8f084c3634111843e044219fc33f0d3a359241dc75b107526660ee81e9021924369eb890d13320e34495490d871e0e6c48653d792fe26bc1ca8910a7ab4a7412e8d9ca7a716641fd53d18b12161c82c802b082a135a925c20d24954f3e22580dd0909498e3579262a79b16cc2da8744a2f3145c8bc52a3841e4a8a9e5c69d06294f2613f9326a78f023404490649037154c40d847ca78b08442ae53c3860236829e0c73d0e721a0c89c53bf8db2060c25285270a114ef62fa8452a77717b42cd858aa773149c25953b780b607d29dac23906594ece032929d04c3096c1308ed4a7630344315847e9bff4ec46c0cd8101e603dc6ff4d819b0203d46d653b19f92385e6e280f11c2d4ebe71a82f71dcd4eb62d6822c83db07b40f593aba4320bb22a1c54301b207d29d4c20302d54e9e11183ed0b861b429d2c5130aa123be47688ef0b154e2e0fe82070406284241fc4dd271520ae28e883f1055342e29a85391a154e8e5c18131162d4e8616e8306a73f0eb4914539d8c6a162a9cdc51f088e09dc2b081dd03c2142c39c906aa0bb0b24066849320ba43aa9ccc0cf0922189c23e5397842e1d9c2af453f8e621ce438742a98a7e0aa29cac2150219469e06c8213234d4e4e313932aa71f05e49c7539183fe06829c7c1ff0345481e0fe9206a71b0cf419d8b42a7171d4c948538990a21fd485a5387807a04ea9c2c19701494e0e33b868ea7032fb45fe848d17fd4dfe4178884a6fb1d4c8cc537b99aa33e42478aa2a6f306f409c413389be04ca9bbc01b05d54dd608e936ca6e7098c88c53718f621dda9b7c0c902694db6020813aa6d70c6417452e9843e163c9745369819204e29b3c16b26cb46241e55363804204f29b0c021002204ea9afc3070fa61f8a9aec11d02694d6e215846ca68f11dc9a34c25990a0b24612535981ea49429a6d34d0ff54d5e01e911d0275)))) (q (q (ReplayFast.packedGroup 6 0x52a468e55b3841607fc1028ac8a66b099499a55b199960e745c455af8bee0a2aad6c15f1d0d5696ad28b46ab0f15bcac355ab803a0064007823920ae018aad4ccb3058e311aad3cccb17120e546425589ab122e2aad2cb1f058e2be2ad1c1f9293a06740a490cd19761fb43aa954aab432b241ce8b20ab3f52d459a559d8d122cdaacdcb412b362c6a660cb8d0a263302acdc2c715e9566696090808d8b54443624b7f87160e5c1cc8b7eab2f07e4acac1310b5d564e14c829d074a0a2aac8c14926cd563e1128298997b313c1638cbc997332e46255579aaf2330aac6c0c30215562e1c1828aab132dbc1638ba8ab0f15c431f556b9cba20ec28787ef0a7e2224ab555858b2e4c4a9f3c39927cd48ce0fe83972a9648cc0ce5583872e0e2c5bd5581ab020b1c1cb839916e156061cb8399175555ee3a187390e821cc4abd557f9a3233141638c54997334241638cb88113022c04481f4aafb12ac284557ba22e092aabccccb2a5a2e22abbc4dd165955d626e8af2aae7056c427832eaae30b841ad556f83d20e1aab6c4e3195d55ae34286c0aa73077ca9c55698d2e4afaab3c61927ed559609881f90e921a24a7653f18a6a4fc49d2553d8d9614540bc953ca9ff1a243a994feaab328c451786cd0d3a5562ab1c51302f241faab0c06502dd557e0ef832aaabb138ca9d555b828e1a741028689285a03dca43555992ca2162867c517219e4a8260dd3091835555e5b28c43296e3062617c48d185d1f4642381d3219a067a3e0c8330fe51e4ea1d95570f2608045408abf15561b343a487c08f2705aca7687930e921f449d08c9caaaf29d463f8c7504021d249844b7382622dca983c1f9260d5556344864eaa0f28dc0fc8147026205ac53e879105ba541aaa9c7390e621c442338712aaa30c64a61554f894620a43bb542b8a8a50da4b2c1470d3a50aa471c8e30682259293ac2250446089c93a554d903a1fcaaa5c1fd072e0f2aaa4c4a50d05551e104848f0aa95516233865eaa87051c9d082dd29be1f3aaa0c57b0b0218faa3bc131072e07e4a3b83caaa7f147c28454778fde1fcc3ca87a128ed54f60d087a38f46441a721c2a11c8553b60a3869d29d9055e195832902ae091aa9dc74d0262145ca90525f8292497a983c131260d54e60f7810caa571ce439e82e12a560cbaa9bc447218d4b961a990b10d124b92a9ac39101d944de89b94e4aa6707741ee55318c32197aa96c7492a5954be125826aaa5b07fca8f5153a2a61542a95c1e7070d54a62238504aa4f138ca8f54b789c608140a38751285a04c432694b702d5549611182270651548e89b86c0aa3f0e74a8f552183f2154442488470f2a4334a3bd47702d5547e28b868929ff53fc2a852c7a58e1b341ca88950ded54762d985de8b5f4a9c1ca81770b5d4e7631c939caa2f056ca8b9296aa370d149b34e6f9cde191c7365427a35e509aa8cc4db21c14d9e1019366aa2f1a041975515846a018a9ffc147040a0cdc9ff5513909e4a5a9b3c131072e4d9aa88c3f107da1342427c22707e21a042c5414d86ae0534119884ea99353246c8550f86063d42a86c2fb1dcd542e41788850d851c76112822327d91b1682c84d68d831b1438e86c0aa130d0c964550181ca07d2443c6890ea6540238dc2dd0d3a0c1438d87cf03a6541a38dc3050f9e1f443ef888706e21c6c35e55078faa4f2aa82c6891805540e44a9106aa031534a7fc849108e222443886bf0e46441a748ce4304a63a42a7ec50d03ce1362a7dd099252553e63d181a0a9ef052477054f58d12311a279c06509e5491692292bea9e722244388874a7eb0d4c9fa48758d1221d2a78c13116a90c563ec8314a1671d2485883990d1242ca9ecd3d91e7d455e8e19156a9df097c1288ea4a97b52f40b654eda60e1afaa75c33106ae1afc34e8a16a9d3307416e8c28834b04c40d254e782622d92a72c4e329c71d4c2aa54df8faa537aa70c02100360392a6fc7df06260a841b754dd842e536e2738562a2ab45542a7503b82620d34271875320764ff230ac6150cbd53660ad832e82d304c41ce91b50a2e21244238795219a05a40e99390834b0e740d251778ea61a2428b91b5073a45daa6bc131173947b68f6928ea9ab019413754d3840a155442390cd02624ff491181d301e2067289dd13b0aa55346119826ca99f08141008a52a19f433c2a854cd88be1212a65c7531821532612f9322887f05dc21f54c7973650b45b954c5a9861934991ce3726463d6aa61cf43281a38caa60c17702925272a12ca751502051ca1254bf8d1252f63a487930f2e21c444688758dea1c8c35f464f8c9e21d436254bb80ae1212991c2fb1dd11ede3db9322a973051c3a8928f25261934a5bc797111a02b2a5ac131173d52ce0bb949ea963416c07e54af8a3e156aa56c2db222152ae84c816ea953145c1cd8e5ca94f12341029492a94b139c931503b83a640eaa51cf3f04be3662a50c1472795464e3ad91931075527e0a3949d826210faa4dc69b09850c5e1028316a9331d5c2aa47db828e05aa21fc1f9087e05aa18bc31709c61f6aa4bc4df19d9443688692eca92b1a741a086c2a9271d5c9f58554a923103431f525fa4be05aa9b2c20302620e5c9b2816ca91f04940fa50b3a1661fb283dd07b02dd5236246928e9fff1bc43768ffe8dcf1b9c42b47b3a646) (ReplayFast.packedGroup 6 0x16aa60ca6b058e2afaa49c21120dd016e2ee805b21c2385aa36c6892ba14c1e21f95f49c2f370470b8c329edf0b146224e17a60a3706aee95ba9a172a1c1638a60997b07f465e4c9594ba28b452d81fd0d3a32f2625ca5d14ce28b43ac8a3982624d9c0e9923289870b1c3a88a33260e1b0a02dc26504d20cc42d985c7013a577412687390e62189439e805b0bfe195c14982910bda18fc261835707ba07dc0ee81df070a450451c943914e20b2455694132aea57d2556cb731c2e312a538d2e7155a504c26e8a20947328e453894132bea57e441980f715a22c3c1c88dc094e3342c64a8c4b05923424a1d8ba7193214e45384c4b98962dac6148539029229c264ac535106613bca1d8ba314e23252685cd0b1ede0b244198c549edf50ec5d48c9b14e304c4a9a4a399472286450a8a1107223dba51cc43f147228f453f8aa90722530251cd13714720eec2604a3994e22aaca5b8a38a26f299c51694b714b510fe53b8a411506051c0988391087d130e02d86572bba410c62684c3222b138c98e4cbb8cda298ea368a628987195c1348331049a130c98e4c4d989a5762261c6570bfe171c3128205098620cc619cc45058a32c2419c493292519b661982c9058a32ea277c753040a22b434d80f7226e1b0a261c6570b6617b431f85c70c4a05c41dd84c128da1034232843289831d4c1028535115a1a6c0a484c10d862234442884d10661e5c42b8551098605ac277866d009a04b408a954f2b7905c652e8a2d2952188c535405b8bba016cac4911506ae171caee94132bea137450f81712b370b24a1b41718ea60cc457b8ac515e62bac249959b0d3a05c41d68afaa22b57742ee931c989b445416895e8986730cc1688c4cabb3576455b55bb94c22a1c1638aa2a8db2a241638aaaa22b330c1628c52a08751b48218cc9058a3162821d043222951b6a368abcab13016c13483310b8e57742ee958906ae504cafa95f92b7657ac51255f98ea602a410485551092222405695f7960a0b2457540a98ea6284450b81ff015157d65a38af90592289aac4c5dd00b6577498ed589263a286c1638a14abe72a34aa58a3eabd30b2461a5589963a28941628af6a8272bd45a082c9144532f61cb943e80b71774a09873d00b6544413495dd0e861d0465e83572b360f44ac455d994ca0b1c545546da0862a3a65ed439197a51b2acdc731052e0f7404695d8a827177402d826906625774398959b06ae02e4aec941307b9576639e81dd03be0f4426a8297215256faae0c29707ba02340ee95beab371cf402d951104d257743a187410432562605c80c72b1210cc20684152b3600ac072905902461352ac4c73d083e116426b86c503de1214acd405b84d2577402d85dd28724b9c164955796e6315470bc4df189d2dce27184e11895016e2ee87310e861d0439c93cd0662577402d835716e6107c70b829728270eb4aab4e178e6217dc146863f07ba0784a094b7380b60d5c13283311c2e0a5c1cf8b72aaaf570479d95eb2bd12dce2ee95dd027238d4a6b94b52aae0b2471a94b52a0e2dca70bc5db0bba1cc43a187410e724f3411285f7051a0234ad7863f07ba07740ef81e12b7e3e24063843307da385c2c5405b8bb61774aee873d04320d6c45b95ef052e56241d980c70172016c231853f0d264a042c490572669016e05c80c70dca176caee85dd116e57bc14b835b04ca1cc43a187410e724f3421995c11e763d3c302886d104a57ccaa0959b0836415c02d95d8abe711d4af58498abe3535c16893a2ab13176caee85dd116e57bc14b83890b8e0cc41d395892b833cecaddc64b1e9d5626ac495792b824e2ca1f95bb0d3639746878517174557be1ad87310e861d0439c93cd0e7a08942fb808d2b5e162c17095bf03ce4cd2af6c0c700553e2620880629edf3e241508f6eab5b43140ef832c9b8b3714ad68ff09c2f0b940154d819b02385aaf5c0f71b3557a655e95e7947e2afcab28a74abcb346468e85171751578e55c8ac10a2e2902688c2c92aad31465588d1105923142af0d539065d53f639c873d29f9185605895388bb3176430a4b4b91c60cf446d4b11969651c458855df85ba16ba4d6c9ad067625e2aeec07b2b19576e3118b48abb31d0c3a0873d065e07d4a4794308f6b013c3da55d7826239a2aeace6d0c9a39a2ae9d52d19cd491628b9244aba304c43669542a91f1d0c3a08121291d57365d38d1b2aca31e2996c7390e620ec4ae6452d8e721cc4296932cab9f0a1404d55cd8d261c428d1c2152345572e1958263065d572604a95aeab530814a4355a58e7a0cacabd826cab3715fc2c2863eaaff1d541e54c8d871a3232a36d5a9287132f6ab684e3058e310a65cc4e309c2342258ccb19197a32e4acd84dd167532f658c957f28da569258cccbd1972566c26e8b19058e2bca65cc4e309c232e265ed57f2b4a137c65e55c782625482ae2c5bb0835402e80686472015502ea058e389b9b373432686471b9137366e3864b1b9956c633b82eaab035604ad855c381b21212ac1d583190a0e445c45589ab123322ae0c7530eaa330aa85cd19168e2ea4a9d8d1c89831a6ca8584c0a87f1d54a1f50cf82ee433aadfc739051a0e0cad755bd80d600c471a55bbab363424ac88ba6a8831d54a2055b980ba55eaadbceb905423a82adac69b0d3a31d2ac4d57f2b12)) (q (ReplayFast.packedGroup 6 0x2ab27b7d50b09264c1a554d4d316dd02a62ee873100b6073c86281df03ee0f641d6839f07120f7c951809d2bba1cf42ed8f6f0152519419590cb1f0e18d41a694128c6b1d4c1a68a111452433c50c40a9813a1cc495183df07b20e7c1d690c503ee3dbc1c480a928262adc5328a3d14fe2aec098875102ee1a24366819d2612550c3ce8aa914e61f4c18390888153027439892a307be0f641cf83ad218a07dc7b78753015228fc55f9527144902a604e873125460f641c4839f075a43140fb83df1ede077c0ee82930b66171c39e80a90656432c7c386350c963c0231ac753197a155431a88491146290a7c3c4db210629c231ac73926fa54b455a8aaf0a1a18d486340a9813a1cc495183d9073e0eb486281f707be3dbc0ef82930b8e1cf4a1880a90c9612347fd8a7109c6450450e40a981522844a168a2e81531d4c05484e314521e6c50c40a9aa5a02a453c4f6fabea2af455c8a4115062b04af18757034a192c44f4e43869a4c7265ec7530d3613749a14a6385a20b145b68397026239920e7c5dd039e297652e9303196129761688f6e839f577463281ce945b02e4015452daa9613061638a2c839f57742ee88b700b61cf426095252582390c0e784c12bba177498e90430bb6016c2d985c70e6214b453184e72112420c865884f0252524c83785f72082077488593831a162afca308a3e8a5b410cb0084e10d3605242968a8d2aea2972296c69b09c24b9465e94c10a5a28da0e7c05b0e7a130496095252bba177445b8c4d039e390eaec93ba839f57742ee931d040a410c27184c10bb6016c2d985c7013a073c5468e4314c6422431a863f2a822a142fb848d052e53941c48849108e1e5444490cd27f61b045198689265a2a42721ca5d151a138c34d81492ae9073e27185dd2c02176c2d985c7039e1a6c53190890c6a18fc2fb8297071220ecab587ef2982228e44486890d8118d631a840d2a25073e10284e30e721cc4361944125ca22341c494c1109a073a260d5dd0bba4c74821805b0b661cc42608c4d1f0e57742ee931d150e57742ee805b2086130462685b30b8e1cc439e88a309b61384531906f03be325626b8427082a54ba451d283028e1a74b0092e5298214b4af58c9489831774b0085b30b8e0934af492831c86228c14885ed045209ac31f842f098157a65468a6d296e03245194e43840a138c39c873125061a74721896525ca0e2442494c1039f073c2a855d9aa4a02e40639080ab7304a42594c6598ca2a3c1a68a1a98cb0d141a38a26982f305c63255758192130aab0cb89299b0b245b15481a90241ba99acccb059230ea7c3c5ed0c7e119cb0184230ab5390e34e833d287d35c63cb95608983390c27186250e7a35c42608a631f0e450420695b91fd63db415087b6a5c729b4941d5fd14e9344668892e31c870d4c1a08a6c9a234a0c5474c178592305a02dc5dd00b52d9e3a6881a95671a245534793875a1a7a054d42d015119b61cc83971485016e064805a88334eec82c8419255600aa02dc05b084616cc398866d0f260a4c2f683dd0c7e0784a6647938cda0d5c02d84230bb6136c1328269066216cc2e3809d2bba189455995751a22139c95490f70a1e0e241cf83ad0f262ccc1648751158a2bcc57d8aed0a721a6c34492c68f272d9ca6b94330f252d9e10082c90ea22d9c34d81490d8622343cb94e702d5344626d85c7266a0a341d68c1b027234443488e432965306ea0995f909262b44a968b4896cf306c5b35335884616cc99a55cdaaf20b24ae65579abb22daaabad5dd0b6609a4132805b0bb6108c33683571566136c198943121ee0e7caf454318846136c2749431073e0eb4a8395bd142254b451454318e621cf414b83dd011a07740ef95bf21521362559c4db06620274559933527ff0f141988389073e0eb41e895faa66b1cc414b83dd044a02342fb92f103ba077c0f0863f2b7e3e2424283ef224e0b94af65307859231545b793ff18412aceafa873114822af453b930703f204c40a3839f02d643dc14b83dd0f2a2ae42fb81e110921d5c31f8485274a111c559466dabba410c45b805b0846176c26d8265066216cc2e3809d0e621cf498e835b2bde50c42f6863f2aea4cd433684ef2c06313299ac35b02b64a5c4279334aaeb22dc2e3873d189657fc9dd95172c0950c6aee931d2086136c19885c7052e0e24aba82012862139c33695f10d360524a20816b0f2e22343618751196150c61c4835b2bba4c7482184230bb6136c13283310b66171c39c873d189a13bc336951702b64a5c99a90cb0252213ca1883a7096617d4982850b2af2143c72e557589b6312caba8c4d09ce5816531869b029257ae26195eaaaeb136caba8a86ac07119c22f856103c21212b00c7550ea22a32affc8cb058e22f260fc2c5183d57f61638a5a8833038482c841900c543465688b0516922c3c726c69d284605dc36682dd21a22212721d43329ae390c726549da87604c4a4e879302ee1a2464e54b396da307cab28c5a983704c461186892aca306a611cc23296630b2afdd5f5001a0b245b78c21296630aaaf5ca3f197a2a32af4ca1f2a0f541c53753fb83f204c49fd55d9983a559462b55d198aa0b2468c55bd9576288c53995651479562639c8731216d4ffe3ab93feaaeb0b1caa78a3f072e55aaaa7d4c1058e52a451f405b8192) (q (ReplayFast.packedGroup 6 0x2dac3528c1c8e270eb487b8aa08d4b051c09887390e6253b40b586850f221c4c3ea850f29420be43524a77abba016c0e78731087e308c04e8739189a4c7453b830b8a524814311871507120c2c1a68a392ac204c47468c8502ee568c273855a9d1b04c4a134a39869a1d5451c4c4ba256450431f4a77abba073c6268731087e308c0cec09d0e72319429492050c461c549fb83890d0a0674185c4db0ab5067698e8d412c02312c53b8a3314f604c40bb819d0f3a1f4c1854d41840607e45194c23abba073c21f8d411d1a308ca0983df21ee0cc41ab8389073e438426d8e4d05924342726cac515f62bb47268aea98473a34aee81cf087e350404e834d12b20f7c87b90e106ae0e241cf84db16c252cc6118bab16f62dd416e86cd0d3a051ca6f88852845308e1ef835721ee0e7c5b084db0c4a0e24aee84e729392d8626d90f7071208043a882c918462dc45b0868929ce53b2611c4db1846559460c4959abba073c21f89591cdf566c6214959839e031c05c95dd087e0d3402d8959174e346cab28c7906ae39c24acc7310e7a0b244ac957912b62dac1ab905702620f64acc832b05260e7c9a58e6e9d1b57740e7843f1a824c7409c95f1260a50cc3488e8ca56b4cd41628c5a9a8357740e7843f1b822a841ef90f706ae0e7c87084db219e28945088a17145228643a8868905ba4a9c6a094eaa19f43dc1cf83df0662541a60fc1312bbd29de9c590ce887f410c21f83ad21ee574455c443fa08657d404e843f2ba20f7c87b83572a324ffa21fca4115822ae40fc813107be43dc1988357073e29dc21f8a8309b60b749cb850f0b5d2e162888b848c6b082c2aa41cf8152073a296d4c11521073e0e7805b013a5774398873d0a5a4a8c60f83d9218a0e24149839f075a07dc0ef82731ede0cac03290cb0c6a1e8c1a692b5092639c268bc34d09c61d4c09891992a3e574ca908d170a1e54a295ac4e30ea615548f9884b03ae52c231ac5451f0e18d47fa91ed8ea628fca8f8abe983f14b41988357183e47b495a849316654ad62968c1f06620d5c8f681cf0a8a4b0495a9436a5831cc410492a30ea615544248889256a2b44582951f0d3a2d2435f83ad0d0a554a95ac2c915e147b639892a3039e1ce48f680f70926123c5ce928389c608243a9813102da1e5442493a50aa2143c94188a3875a228a941c2090ea6138ca8f81310a6a574c63f8d17028e46b4a9a8c9ca3db50b48aa82c918e14556a168c18983f14b4aee81cf143e0d5c198873125461d4c2718205226e0eec60f91552bce28fc53a83ad2aa604c434294eca2ab0814271873125461d4c39c86250c9a123488583ad0c46554c34f86850a1e4ad2885c20509c61d4c29a8c95146a28bc521869d12ca556442488590aa21b2c28791ad1475325610284e30ea6547ca5b8a78983f0814271835706621cc49518753013a1ce4a728849108e1e54866942d145e547c81d93fb14f2143c1c488a28a5b073caee931d0a5a03241a6820509c61d4c04e8a392ac2307c64a452d819214b2627c61f0b1514b662795dd263a08140e784e30ea6016c04e8c651896433c5198a8d2a3e2a44296862320013dbe139826d00aa55ea627c0c90662073caee931d09c61d4c04e8c4f221628e4ab08c1f983e124c6584c1f840a138c3a987390e62534c7b7903a94730b441628a3916d9305e60b82d1183d442eaee809d00b6073c6278331263a081427187531896433c54686232851433e16395f3147e1fcc0989367072e1e849fc452d840a138c3a987390e625394424884710a21e5486687f52be614b4519903b27f63dbe28783891a2b188c38a4c4f86624c7410284e30ea6313c64a82d1058a2db4a8f8c5a992b1d4cab0951f2669313e198931d040a138c3a98c4b2a9e28cca8f8a90862f1d4c8f68316860f523c01541cf80b657740e791d72be9073e06480a9039e0c1c102854500b60274398873d0fa20cc419b83d9218a32541cf83ad03be4b047b795a48fa308142a285352bba1ce439881a5075a0f641ee835703ba313c3e88a9901ee03bc2498d6518b22ea463e8d152b3e0eec0a3817924f51f462a293070fa22ea2627c731075a0f740ef85450e7a136c26f8aa92256450431f95412b0e17b43499588955350e41648c4e8fa304c41d687d10a1e228e311869e834b08142a281a51a3a2ea41ce94392a151f46102854f0fa24552183d5dd1549073e02d95dd23ae410a054d1d700b71774054873100b6073c86281df03ba07dc1ec83ad073e0e241ef92a30b660274aee873d1146504cae8834d1552314c64c8ba71a3605dc09886890d9a0674aa1879d18f21f4c183832a95530d3439c82c916d630a462b813102ee54f40ce8c510df6143ca9b850a914702a4398805b039e43140fb83d9075a0e7c1c492a3013a2aa43d1834d11451e8e3a990c715a22c3c5a481770a2e1b343d192a0a18f0b242498ac515da1e6c57d48a38b8e228c738c13929ae50cc3488e709147138c3a982c909265264a69884911462dc2554c0a90e62016c0e790c503be07dc1ec83ad073e0e241ef92a30b660274aee873d2bea2aa419b8c9506563dbe16d81a5193634745d495e52b290696164849316de069462e4c95a8be2ab61648c209553325419590cb1552136c8418aac9553542c3ab82c909262aa264acf6f09b63254556d4390592) (ReplayFast.packedGroup 6 0xd343a984e329a603d42478d16862b0b241a68131062a315c614868926be4a9a18ac34d0ea2138c24994d2854b574409882a519360c5468e42a585921d5c2498c2b0f3631720b8cf8702e257d45088a191452504c34486cd0a2e3e4a0b8c31702e20a9455f8419156d0c5e5208a43147a0d34a7f850f0a22142451d42a582e21d441a68131054a143c2848317157654f45584317aa76144c55a42a5aa422aec2d78a7e82e32a0c56095e32b2905ae3a484e321c502a6270959080b702a4519839514f50036aee862500b60e240b5839f075a05c400683172bee0ee434e8339087e2b445878b4905ba1b343a482a4887f0ce43a882c9218e2b145768e4d15f6504c16e86cd09b64a9c9cb87df0a1e540a18bc31718e20b2460c4419869a557218bc62507720d0434e831708322eac5bd874905ba1b34a5087d70fb21f8442c81d506e1106664782ab8262051c1a082aa862f0b245b282c90682080418b94b70262559434484db08324e5c28786fb034205dc6134419868230a4a7493a12886528218bc147068230b409882ab85ba05dca9a94a10e4a4c843eb400dabea00345568c7c801b08041e282ab05922ea40068c9b1a3a04c410b82dd062b57942d742ab828e0cdc6158b6f18ba0b7409892a72a6a1f8c394831482e31894a328aa502e2289450b8a11143228a43a883b90d3a0b7436682a5a54e1f8c3f087d9110607649e5417194de2a94a328171147e299c540946d157d05c6552946502e2136c27182a5272e2a9c51b850f03f204c437d81a102ee29f2152cabb14fe28f4a368a6482e32a94a32950682d7016c1c495dd20864c744ac8dc1054a0e9c0b584db09c6313429481a482d708040a3834102e25584098816b0f221f54a5082dd18490a966e0835b2bba4c74821895906824c1473841a58e62156a056d56902fd016e02d95dd015a43dc821931d12b20d6c0d290f7263a0d0409c95f114c6374cab080f52bad0696aee90f712b2051c821834107721ce4b008d41034a57cc5468a3f14ce1fbc3f583970fb24b146b794a1284a0a943b982db02e60e0a0d2d5dd21ee342a0b8c69d068250fc2e381470682519c9628065045210fa0b4d12b0b1502b602d95dd0e620a740568f6f066205c41ee81f703be05a40d282ab282610641649439062d10662f6873d0832136c6258b728833188cabc43178c465732155c1a500b60a740568f6f066205c439883dd03ee077c0b487390ea60aac2498623062e2b445a4942b2a3d0c5e247849301ee4a0c5d5955b16e90aae39883dd03ee016c14a8275053a17fc155831715a245dcaed43178bfe0b2456291770c462bea155c7531ede0cc431284e329ca2114869915505920334a1782ab026208a4a6a9222834b016c14e80ad1ede0cc40b8873107ba07dc0ef816903ba17b4aee81a5282610645398147147a04c4ade816b0f221f54a5082db05ba444453f41a580b60a740568f6f066205c439883dd03ee077c0b485ed2bba18940d28623083247b42468a1f226e0eec88541a580b60a740568f6f066205c439883dd03ee077c0b485ed0c4657743a98f6f066210648f681a51422547c51441a5862e28ba0b4c5ed2bba1cf4afa8aa52ba21f440b484db09be130c0d28aa882d303d4078862302d1130eae884db09be45045544169aba24c1c5d481691a39106639e84db14e2130c0d2d12b0c7d05c6056835b1edd02b602d829d2bba1cc42e3817107b209a413281a50c461cc414e85ed052a08942e385b302e20f740f081df03ee0f64198863f08ea17fc39c80ad083228c441980f7092650e460d84ef25062e8a518d4132b9a32e41648b729067189441944198e7a45042068429090a4f3c09c804707de1062419ccbd1066138ca1c82c915e520ce65e8c1b106650b463a40ad853a1cc42f682950b8e16cc0b883dd03be07740fb83d9066218fc39c873d098656f43a991ed146202b4360868914f128c63a9888d110a21343ea85510a1e28c414592eb279e107c2354a318a1e0e0c8d682db159a5284517cc95145d069639895dd00b60a742e3817107b209a419886230349130e26d914114e10696afa8aa52ba2069407880f51b3105c68218c4d263a56cc3a984e312b20d0434e8147015a2234447884d0f2e1fd4a72929301ee05c426195f292b3305c97147139c820a8472446a587220e4c5c6443f86b609c2185c39d2a79073ea998384833b138494840a9871e0e6c518405b8152032438981cf013a5774398843f00b6067407c830b075a0f6487b83dd06620d5ca0981dd0d490c2e0ce805b2bba073c21f809d06160f7c87b90e125520d5c1cf905302722564a198b619c7628e6a6b8b3292b3136c87b838907be0cc41648b611c990c2e0ce805b039e57744ac9412833b016caee81cf087e2a841ef90e106ae136c8678a1e80b71cc4aee81cf087e016c04e8739189a4c7451c830b2bba073c398843f147206746264a39abba4c740e78c4d0e6210fc04e8dc104024c14ac092b51472136c2ad851f2be22e74a9e8cf4947328e465848a5828e22940568229111a35c41374c1d8c9a192c81c4a778d121d241038347259234a494847138192073c04e95dd0e6210fc6118a77075a0f6487b83dd06620d5ca0981f703ba1c4c352ce6f183a2e9c63c8131028e1a940b5871f0f2254d43ea8c99295a528260ec7510592))))) (q (q (q (ReplayFast.packedGroup 6 0x35aa1fec3ff1a860ff429d85350b1a0fd43fd8821092a193469c43fd9ac60ff4203859b0a32127c69087fb10421fe4402853b0a6a356499e849701e634ac22e8d4884f317a413c45198b1a2204690449f8ffe210424f8d270a32348a24fc7ff108216346ac8519270a03dc6b344078b1a34949c280f71ad10ff66b18d590bfe169c6ac85730b1a14ec29c8d2f0092015c1fa87f90ffe1db440288291082101c99e849f0a3235d46b98d7725ee0ff2697d38d07fa00f42ed807c87fb356429d85351a5e0ff43fd8821092a192c69c4d599abe35629c6c0e70b1a4e1224fc5370a7219a424f4d5f8b36357a9c2c53b0a6a125c9b3d2ab07e94d9608285428a3314dc29a8518a6bf023c0155343811a00aa28cc6eb0a314cf629d85370bce11028eec11f005505a61f583ff02d1464e29b853519e521ce3b1855a8ef71dec41184968f8f1d841ec44458bce11123e2c517073647523d7c21f0f5d1cae10591928dd3183c8ee46538eae124c29a87c721a61f1442688730e5643ac3748652a66b0804033933ca65f1cc42445045a08a092a996d41b1da14c8635584d69dbf38b417d8edea60f4864174530593ce1a244f1530380ce3642976c67d0cf21d12972c76522b54b8e31992c98eca4b1630e8660a58316e412446978e921b340bf86970ded4ad6366817f0d2e441a955c8230ff94a6633986710e893ad636b838690871fbc3f98831109a478caa392ed1d6a210a8c4c34f2311313e3088c4ea50b189c2488652a40b081c90252838d361384361526f842a1d9c8625223881a4504907c1ef0911203e98c880f261948168d08100a3db0b44566518980ce0b2c94991892169478e0a484e12935473e3ab91ce8f87103443f422b8b921d4406690bd0f8608aa8e7c209092615526f0c353216901c66e782fb1bc101be255850c800301c4000806e97770d149b24a45948a2eec52a82c517cd469652e95baa3173b0c76a82571d29461e2f88452976754146004a4597660b441638a4497672ecc1648a4aa2eb4b0c0158fb500aa0aea8aacbe914ae0b4460842bd84460af289bc3930732320a886c52b2789442e31187168cbb1ce4396865ca1e7174c2eb86d0a1c7056c93190831c2e5152868c0c90395433e04e829aa18f3ee47d8507b8e721cb433050398b3615e42ef4fd1809a191c2c7825f221932a63ab81ff265d2d465a68b5b058e2d42640c1970336394a5c0cb8119020e546544bcf96a22fac1ca8bce9f0f0e3c5d54cc7855e2e32617c7570e9a332a5c3c2c3185d2dc65c38cc70a2a32fa57fcb7115fd3dc6127825d1ee13dbe5de82c717d12576090895c90fb17dc43e4b4b8bfe2d2a746c341294139c635795169cdf18ac8f14e4d80664f4a724c6af2905385e2e1944c9b83055495548378dba20da6cec3a9250913c629b84f09ae31d4c2a84d6fa10e0fd235dcab50d721aec7eb4a7f94fe33ea6a0c4630539345eab990829a174f647664cef891a335c2718b2299c316cc31f4cc3881a498a657c4e119c131466288cf8995b32bc5c18513195932e68c483c8971b01545c64c9f812e140c0c74c9ba1e62e3264ac0391c65321615f82cd1889317e1a88b4298bb035c0834c578b7a0912328c65115993146a4b8b3296e32dc415f82cd18a51ebe2f587af0221308e3ab91870ca52df66118b7c95ff2bfc5f24c4b95ca2b6c1638ad498671d5c9f58552985b2b7c60084e317f930ae94b84e890fb16f49f1465190fa1942562d1a510fa2b12614c087241d30960419384984753bc6ce4c1b976a2f841638bfe982f16647ad4bad88c61c3a5d2c5970b263d625c6c5bd048d2df66c791751d292dc666182c318692dbe5ec838d16b52bfe60582c717710cf619e8afe82bf38d40af8efa96d7277c4e884dd13910c1e113830696d31a04adc4b4b8b2e437a57dc34118bd2bb6659956d162d2b463a18741024612ba471c20b040623d2450d38d11420d4c581488391c6220a566c759079d238e5a5835311c52b163ac8652956b3e8c7e886b71fa92ab63ab918a9553082c3ad855521724672328c7590ca129fe67784df166929e6223848494e716ec2744a71a53255dc5984a63850202c414c4a3b818611b2518c27f03020e941c24a2fa39e059a37cc6cd02ee1be250bc27f074e0a5a27ac6cb02f2145427a46f9a9f21be24d6c0c32729256608f868291434e3463d47b58b621ed2441c9ad11fd20ce419838f07362df2419cbad071a327a3f3c5a1270516ee2dd94908fc71a243a984dd27de20fa3f0c5dd04e11f761d9829c8faf1d0c3a085f70516572404881f48fa30edc34e833905ba22843ee87e70f474f2c0e983708f370a641ba829c8df74ad4168933489df1a2427790b0801b473400644ef9a521b02261ce0901e236e221fc61d2b1d0c5e1128294862b0e74548422fa1964a5a027c04f045d0a96975829882e3052483d9290801b1cc400692a302e230cc39892a3260905c600695dd0e624a8cadd400dabba1ce4398873d001a385c1ab83d9218a0f7c1c4839f075a07dc0ee81df06560b6c8658171054a57d4a0987530f46431c07a8ad1161e1e6c5a442a5854a0c5418b82c917562dec5d386890d9a138c7c9850f0a2214245d2431796d62dc41a684e329fe143c288850916d10c569378ba8854b0a9418a8131062e326468d85af2a7a143c2848c50862f) (ReplayFast.packedGroup 6 0x33ba44cc0bf1596145c44c8767166122662878517231e2cc2399d1fd07122c041cf8b0b060a2cd205fc0bf166908ae2b7914a817f0eac87b820f075643c459b83bd11d223ac1158a1f21d202fc39983d711320d5c58086531616060446689a9038604748b690c09133083c1d59217166608ac50f889915e20f5c87490f1077a2b7c1618733017e2cdc47488eb0d221a241ae8fbb07262c2c0c088cd1352070c16f916d2b1908ae10783ab242e2ccc8788b37045649545858d4315be0b3c348868907263eea6a1c14d1602194e1c9830484572cc4951872d041e0eac1eb9217166643c459b8af1077618a4164822b06ae1a443448b011f761a741c98653161648d487a422b841e0eac90b8b3315e20b243148b3125461cbc2498adf0b9208ac9958d271602143c26d8a71231a438a69cc2cb06a242d2697c4e3143e2c0456f8af1092608aa694cc1317d62d7c163838d177e09fc5ee4d27859218a43ab91cf09264612689c4fb0959341e5b492969a0b05b410192429a071cf45c6832c99e71cdc26c40a5a49e0292678c46b230e11ca674d24f0005305e2c98c16899f015c0be84cf03e9334601b817582ea000a667ccf109c22cda65fc5790ae2177a65bc57d0aea177a640c57f0aee177a15ec225057931de8418788967b498c70b8e4896730f0c3b186330e892ac60be81c293a303c40534195806a0654055484389c61fbc44488310f2a0d4c10585210ea6478c0a49283107e46249498591009a210a448cc4f0e2106666408dd1033237f2447d2af00d51f3e04e84728f4703c47e84729a4a22202392c74f068e22443f794f30fd9128e33484a28e3f2b940988b5a860b0ce416e86cd0d121c7c3e783048e3f1f543ef87a28d7f145c0ff8f928a43473c85c91ec88a3077c86243fda272198a0e8c3fd08a2074429d853909ce333a1fec45107fa1c7c392851f0a4216942ae81dd25b61afa392c1d11ae51c7e0e8853b0a6e334422883fd0e3e15d42bb85a10b3a1ca40ee81df111e156c35f872f0e5a142c39284a709ae11cc21c84150a65223e28f84508e53114428f855c8e4b07446a1471f83a214ec29c871f199e0ff433886750ce6114426a81e72a7d1c7e2288ce90a431d7c290855a8d7f1424396855a8d1b1494348418b83164cf2299c03b26bd11460e8925c84ef0eac90b41d9a4ce1bda0eac75d0d1907460e881d507fa09dc381869083a307540ec876703a21c9422884e7167111460ea81d90ece074439292231671101e10983d683b3075439281d10a6e14d429c8d0306621cc4397840d082e2cf45b48c7683a31c9422881d50e620ff434287290a6e07440ec871f0a7214d42038d03081a488c24484db167a036435f9485156234a444780f70d1a1fd41e78761197d101e392853903aa1d8c29b85331a0a1d9c65b89d107fa33cc2d0859d080d33ce0ea875f08a233a634683fc93a30ff4342872903a21c7c322864b1a4d1c9639285370a72341a392c5330a6e14d4689453383aa139c91144cd842a1572228c45119d207541fe86750e621cbc206841688a30ff433a81d50e621cb4223848323c241aa20bcd69091107561fe8d5903aa19d420b840d1ad5105e6bc85370a6a111c67941d59ab235e429a919308a2105c4e881d5273a111c69c41d58a6a35e41fe92f7232616842ce914719f2111c1fe85a10b4a143c342872503aa074429a85270a4a11b45cd8cfd013a0e7483844179ab20ff420b85a50b3a48da20bcd59232611446bc85330a6a274420b445187e20fbc1f68d2e882f4e7420b920f0dba162c228906b03e613343a251939af2464a97bc5370a6a35e46798d5921f7111c2068d629ab335646bccd7909ce41bc0ef81e1235135e69cd8ce8967314dc29c8cb706a62ce2203c4071af141c693390fa9aeb063437083829a531a142d2859d086210d426d8065167a0d34a424d27879e34a435e44cd8e6e13348f04ceb881a41c22c6c3ef0b4216321fecd271aea33aca57938519d635d469383fd0a761cbc396951126c64e342ae81dd03be142c284912b094a26c497b538d9aea147c67552238e621cbc91144178af615fc20b920ea70b14ec29c8ccf26c733ac9cd8d7499d7497429c853526c633ac92e8d270a7214d49c24ceba4ba35d469383fd0a7214d41f88ceb24ba14e429a936299d733ac25289d1241d4e168388ceaa6c71034675533d830e00aa97bc44d0b15497629d853519a5483e9ce8483091211440f793210b1547860f484810a1941c626984d103de1cf42444d7599d2349c8c9853b0a6e35d42068cd09aef1d7c294855a9aeb14ec29b8d7503be078426b873d091233426bad06f0e5e1cc426b920f1ae714ec29b8cd09ad7120c242873d1ad307bc26c4d638906121439c925c9abf06348f04d498a4a1412693cd491a4e0ff46b18d5e9acf52548388e8c9ac714ec29b853519a6274467989d3081a34e4a7e84a52739357e6a48d598a7214d46754d4989ce33a4273939b1a8714ec29c8cce9a73120c83584c5082e07a436e850c9a5f53f424146dd8db21b742c54d279a4e111c29c8d2f0a76333a697cd27088e14ec29a84e719a5349e6938ce89a5703642444d278a6e14d42738cf298ef0d048448c769a4b34843a24d2380224d8a690c5b50d4e162a674c5370a7233a22c6c5f10b1514664118808893f02bca3c44078c9a)) (q (ReplayFast.packedGroup 6 0x48d474982911bb600dc07a8175014e066c0428ea308b63a7291ac427084247f49ec8425265a483c6ed92350582044422f8e9ca46b3a94326849b0a8e119c751521b884e3a941478e93084247f42c983f510061e149ec82931bb6483e01b80f525dd47f674d82531e413a7679a82531d3935a62c08d68986f094c6f84a6783de0aea449c893186e299a8f7c1e1057530de16082bf1519299e53382cb186d12a61f6841302aa1354254858aa3c3164c2d693daa3bb3a5c1298efea38b19d42c651a7a1c2302a8cbc29d011a0a5a8c9c7fb0ffa1dbc43593df0b9905d62c980f502e9463e0f28b168cc71cbc39e8662a31b00dc04180a70f021e14408880304f646162b383faa2af385c3c4917f211244fa7fccff10c9a3fe28a5cf3b0c9a3d328a4c25d1e99451e2478b28a283432c84450bd89c20524a5591e2a0e313741aa814929f6478a7ecc0d705753f460ff85130aa53e4e10494e29af318643ae91489ae71abca6c4d6d89f22da26b4c28320ed350e0258d4298ef31dc89f4d4384aa4b723d1c02f0f4534be124906900b24192692c0cf0a761fbc3f987950f16076c0b38193832603ea68fc14726163a320d1c177072a068a117c22f21113456008803b238932a66548a5905a22faa654c2cd059e2a425bbcba7147e2db410b82c52ac12d9e5bf86a516ed2cde06481c88c0f181c37283b2965f012c0789312965b16042594b01875a0f72562c7f3103a124431380cf23de033c24887f30fe21e2c43b80ff250a02742ff846e8fb30b747ec43718a82486a1b7c3ad242d0c4e16e8849108a1f643ef837106de074c13a831304520ada4d6c763258922661688491158921ee06b89ac84ef083c13b47d582b61abc844832f04660d823d4d06d02751d0602682510b6201ac9b892768d7f00f48ee462f8772051c3d445d999f2334c2488aa0879b16a468f82511a6d0db63a781790a2a0f3219fc6a9054f0d8419641e5966a02fe19f8a1f0c5e176459b87610d7e2ccc30d90f7166202fc2479079164502fe05f8acb0c5e176459b87610d7e2ccc87b8b310e821d4c35e8331242e07940f0861b06da2b7c19f8a1f03f60ef447488eb0aa6211442590d320b60a9c57891490b8e32f43ea8b2c854f02fc565833f143e07ec16080cd01fe027414d827520f20a9a3eac61b0c664524832828321e6175c69246bf8bb22cdc3b0862f06da2b7c05f8acb067e287c0fd85c9059e43dc59884930d7e0f641988cbd165a1d049c987c316451d062878513165e1b5468a46bf867e287c598849315be17243a88af11a4e42f426d8a711a5e21ec357815b24c620748a0840327322c8a35ec76507b117663a486e50c5e0db456f80bf15960cfc50f81fb069656741ce86911fc60d7435e8b310a2e547c2ec84db14e22c2c357815b2282498c92a8b2308062bc4067848f0c562d9a35ed0f70c5f0db456f83ad073e2cdc585868906961b342ec8b3107be0e2456f83d106961d24317910711362224a8c86c12522172459694db166518be28792a88bb3194c5808749017e2b2c19f8a1f03f61514a8f947109b629c424786af02b64504591436d8d7a0d5c580836d07120eb41cf87d5166d0db619f8a1f017e2b2c87b8b3106da2c2c92a8af10c5e0e7459b87610dae0f740ee91110c461c443c992810a1e0a7404e905d0bb22cca317c36d1616495457890f716620cfc50f91cd1666124c1648fb086db43dc35e8357160202fc56583910c5e0b7459b836d239a2cca1b6c0bf159643dc598833f143e188c1b6850f0a261a7c36a8b2e86db05dc875919b108a02743ef829b04ea0db235ec697166e0f7c19f8a1f017e2b2c348959d073a18bc5859255073e2bc41ec8fbb0eca0b245994697875a1f1a317c0bf15960e44598833f143e1a2436694710d7e124c8e69438867f02fc5658213273e2cdc19f83d724de4ed41cf8b3116662c2c6a19470867f18bc9cf8b37166a02fc565835716020e741828b0b073e0cfc8fe8b328c5f1a5c59a939f166e1d2444c8213017e2b2c3a08b330eca47f49f98389073e0cc4344835d16161b34883889b112a22243ef92a705b61af42e386630cbe1cf4317829322ae578235ec6bd0d821a6434d84db21c62cb23a0cadf0d2e2bc459a85c9058632a4598874107bd32a634b8af10c524e7c59b8899017e2b2c6548d43891a469c591474186622b7c34b8af105862cd42e48629273e2cdc3a48899017e2b2cace839d0d220d747dd8d6d073e2c2c36692c7220e1a6434d889b165a222487184db0d811a5e59a939f166e1d2444c869704ea084c05f8acb077a23a447580d722fe465c9f6906524aa1a245918b330c4a1cc43a08b0b073a14ec86286cd060a4b1c6a18331220e2c0434d8adf113608fc59685c911121b0426d9083024602ec8af4d5985f63b624d4c61d05311cce3b293f28d2f1a5c1c4939f166e226405f8acb073e2c2c95a8b348d2f1a5c578939f166e1ccc10980bf159647f459983d7166a0d5c348868915be0e741618fba8d2f4e7c59b8899017e2b2c1ce8b350d121a5c92a8b0a854f0a9c59147338e664e7c59b4733817e2b2c1ce873316662c0459a833f0fab0c14585433f966a226410980bf15960e7c1eb90f706622cc40ff94ff073e43dc5988b35017e2b2c19f8845135246d219fd25515e22c0486987d5067e577456f49a9a34e) (q (ReplayFast.packedGroup 6 0x3fd477d84e3232e0a141d2829926ba02245bb81311c510aa62138a2d04da08cc15490191fe90aa6516842704da08cc749904d102a152475f8155145a109c13692e100f610347498421201611cc0108299055a0a0c22982a90a4e147c10c500b902a28b4213826d0466404432f842508ba0324805828d2872406e2ae855b03c21cc48324815884211b414f8427174a0324805828d1e023abc77a908d102a0442805ce93084e197c14b827f2b063bba75fc3ed00ae28b403c8f1700560a0405c8298945b10942a4840d1d7e31dc3c490890252385c78b8a2d2195298e531802a945b015c1f6827f053200ec5164ebf8a923a4c21384cf1c92197c6338ff517fd15267498f17084e109402b83ed0a921cf4ae2863d001a385c26785330026008481145499d263c5c213842500ae0fb480584cf0a6609b400980212036424475f83c123ca15240a985bf05be049420d86c926ca0a92848d00b0a66004c213826d1be5406e80585330042004c213826d099e3a4c78b865f084a015c1f6901b083616fc811d1e51d7f197c6338ebf1fea514a80dc6c920d60364522500b9d26109c32f84252016406ca238efb229247a4608501ba27e402c23a842708422e9432f901b21223fd4a1c85451de2408c77b50998e1611ca848c25d084e4f9479f84211e422e9432f94390a8a408e9b38494a037109c32f93e528a5402e213865f201608cc80890191fea33fc7dc8b32a0333a4c82650119d2610948268efaa01701ec74984270cbe1094821931d19761384803c34d1df53ee62708cec9e8f0a0c14b44bf99da32c45998cf9068a12fa78fca2505962c7278dca1315b60b445724f178446009c2994ebf8cbe511c75f8efa974b2e94791858f1e413af61d591029d27109c21290e127ca197ca1c8e93084a108478e4e93884e1094749824d27ca3af478b8427174a0fd278bcba51e9a464c7a74ebd884e109487093e50cbe50e2759ceb30c9a406a759d0190c96408a74dc01300f93a4e21290e1084e197c70794391df64524a314e0f884e4f926f9c05700f90b6603d806505b230446058c131792081434e814706821a24a434d5b989a4c7426f8cba98430cdc6104cc9a2aa332416782cd151d332655e82cb199134a65518bff059632c25e7c2cf05a22f8206dc3c301b6025c0fa4b679c1e401c80290110932164c95593d6897f052426f816f213212fa432cd2916ce0e6c5e748639f72402a430d35102dd20966038bb7058e2f8a40ccbbd0592295a2e8c72d07091736357835c8b971d8497d4549804e008400991da85b301ec57241138a66008408984cf0842109420185d10b9603d46ad8f231e3a3a6c2d685cd10ba218c432886110521e0c41287cd10d6000c24d849905b20b5c84990910c0a145c2a4847507364ec42f085e51e2e3c7c40c845310e213ac27c86f709463c6a6adc3f51e8e1fec753876f26ed174678c8e9f07ea16b492645cb899e108421285cb07ea3c8c74d8de70b5a173442e886110221ec44358e931d66174478f86050de20a3478245d18b9a218443584212122117478b45cb8ff61ff43b7886b0b9a17442b485ad1d423a9c35a8601246a3aa2299c4cf0a66172c2c9921b0c9a356c8c983f49ab714cc90d864d0b96164c2678ea70b5a1734431880127ae37cc6ad8ebd0542001290dc5330b963d042c984cf0c8e3a7c2d685cd10ba218c40887b110023a4c75b8d5b27ae37b27a3c6470b26464c9eb4ee98b260fd22e5c4210b963c8a6adc22500ae0fb401d93428b9714cc323858f084e197c26784210b9616b42e6886110d63ba41128f191ab6424478b4ee9899e14cc32385cb0b1e16b42e6885d10221ec474984211d653a4e15085e9275a002413d4d5b8842015c1f6908d1d660264015807917fd172e2108e9a8a67133c213865f0842015c1f68f2127ca3d645d283f50ffa21ac301908d0a66179c75d80771e8e3cd2299c4271e7e015c1f68603211a179c75d8f35044a0264299802b1be201e407a8a54899f1084213824d1d264f648fe8ba52436172c1fa88030ffa1e1443584cf0072356c7744f47844a02640154ee98c96109c32f805707da275c77480e700ee00ac03f80b3014e37c2774c07d1dd200ec14e4ee98c962a8c84680f51d760a346f84d5b8026109c21091fd27b23a4c90d8ba5084a4cb41fa87fb1042192c32f824d00ae01f4073849b1aaf1514a1c44cf884e10848fe93d91d26486c5d28425265a172c1fa87fb10421fe44148d571ab6192c32f824d00ae0fb471b803d00fa039c24d8545099e3d1c91b811d1dd24b4c25b8c50a46f38dc4eb81370056035424f44cf807a0fb408f905f13ae314410680d5099d172e1298425084e4cb49ec842123fa3a4c5d2921b0b963aa432583f50ffa21ac30292358dca1a422e5c64b0d6a0fd43fd87fd0ede21ac9ef85caa4373d641298ea6a41f35bc3024ea5806e0fec927920e990b321461882c319613a8e75182c1057e2a1a751cc3105962982749ce9304a6109c1268425265a4f6475182911d760a8401d9151084e10942338f530a8e1874061889321c2310a751ce9304a6109c21091fd27b237c401b83f710061e147518f11241e0a3c75d4ea381ea00dc0538003010a066c74e845b1ea53a4e213842123fa3a942c983f50ff2200c3fd88110f0a208490d8e99084e3a949ec842123fa) (ReplayFast.packedGroup 6 0x5ac154807f01463fcc81690d905f63f72051c64d1f1e387c8c6902080ff01fc0519381059a113c65640a385aa065c01a80a30f0a200c1fb8fe5203a436417d8fda85ab382470e90d905f6380a154c2a91baa39ec8c68e46855319346ec8e4b231a39f2077c07b1c2e030ca9c915f0446170c3c48005084a0aa463b848701de1634354867706c20caa077c07b084a0aa463b84750f12001470b82d5233e0a3c06b80c3021a08548af83ed0446170c0738421084e03bc1e5847f1e1a2bb41668c2c88ff420c6288b668797456c374872f0e5a0b8c34140ef884a01ec3c482a9000a385c16a919f00ee035c8e880c3021a0854a9c899922be0fb402b822325c2170c87280af027203bc03d822302560c6417186e90b16560c30f8865059a4e8c57695a1069239aa154c00500f6385c06b80210186043410a81f722be0fb402b82230b86109c201849d0d7e04a4154840d090e471430e8065298a12fa154c223000a01ec70b878901de109489f86af05510b5603d8e170446001407784250e7a18f489f82a98c4212a2057c17d041a07d408680af20ad05ae27c853081df17b42f9919e800b015c1f68f1702d6001403b8a6301de001403d82a905aa170c86c9407079604ac061899887970b5415485c300ae43940b5800501ae01ec1e1812304260d8216ace0f000a01ec213865f099e2ffa07cc02b093e04da077c16b000a441409c40059c1e03e4213842508420aa40b5854901de04b402b803d00fa098c299811d000a046416a949306b61cbcae542d5827203ba089d5a702262dec1cd8c9c82270e347c340f9884e109421082a902d61524077812d00ae00f403e82630a66001436483310cbe019455180f902261e543f78ca505aa05ac15482630a66047408d8389112e0a7406484270cbe560a16ac3312afe2a62089c113091e2d040b38149028e34245bb8c7882272ca40b38149028e33745bb8c6a800b1b24126829f06622e9432f90e106ae2a6492a8aa3078a0b543e6886f21c2074432f800518f232645a081470ca654d468d90f1174d00162478c8b165231ac32984e30c0a0012077c16b0552108402b80ef049a133c2e1940726e64394190811300fa0044009803b0786495414e829907560f441e982ad198e1d140fa818f0a0211ca089c42701de197c1268d2881df0aa407784270cbe098c5ff40ef8a9205ac14f82a90662109c2108ba5084a100c0898ba51e9a3d6471b8f210072439c99288030ff61ff479a87cd104221ac16b82d50c06181407c80f501de178c3a78df108ba3d4c2a386f1092a0f2caa6847e8a930aa4213854904c64f942138421174a044c79f454980ae3a6c2a4816b05523c5c213842100ae0fb429982290b86222c03e8011053a1e341e8865f27ca34a23c6d3730642501c1e1829d053209fc1568cc703ea0d841d583ad07a6063c3a294090db9152602b803b00f905be5f9848f1815001681a901f000a3dd20b5c42727ca0aa42a484cf084e197c5ff84270cbe1084212840300ca01ec430816b16762bdc98e8a25081a03348708b2928262d1c315848f04121d4c23e881b103e143c3c687cf01f905ae430807b1d260aa42a485330042004c1988f17084e197c212805720160ef4870816b21e2083c0b78aab1a1a342463a955b1a1d05be1f6840d01ca43520b5c2a92016109487084270cbe01ec75f88611d261524299833100ca05bc0b58d19174e31e40988147145e3a320b5d0e11d7e100c452816b18b231f46868147081a04c40b38ce515321e4440b8e6e914b2e8c2068b7482d7138c75f8021114a0a5c53a9019109235c40b5850f1a02408e36b8792a0331e5463fc13102d929d6145858105d23b9a452c389073e0eb4271952d18fe2afc1558c9c82df0b6c213865f0552402c006842521c201ec75f88611d261524299833100ae01940b78685203222942068d0d1a1250ecada9486914b4384a1c88a514e940661de901907a60eb4347857b21ca4a6280cc021052e406491d828aa03306141c191110db61a3a452c02101ca0ef42b7857121ca40641ea83d1052e229414586d70d21406683681311c6929d65ba8ba6914b0f7414b81dd2b1505be805842521c2109c32f816f28723d420b7d00b084a43844308e93084e197ca1c82a9084a43842a48331084e197c53a816f081a34344528c7494eb34645d38c792aca0be468d83ad1e1905be03d82a90662109c32f806516ea05bc53a8c7d18d604c4a39416f884a109c32f807b1d7e0aa42a48331080601940a3816f0f22205c4528c5919ca2a6473748a585520cc421284270cbe01ec75f8421174a1d4c08988a496eb2dd45d48a3f172a123c9475011947e0b145b6500b884e197c03d91a490c301ec74982a90a920cc42138421174a197c212840300ca21845a3931d160a1a6c8709439282647643a9882f110a044c361486182923afc85e904318fa4384351943910c13afe101820504022adc8708a8c9d270aa42a485330662109c32f8425080601945bb8e9300f60d5c65d9043263a42f4101820115193a4e21282a90a9214cc5bb84cf0662109c32f840300ca2b946038815217a30425bbcd73145b04a48414815840608148d38be68a93098c70b42a99e2e109c32f842500ae0fb474985490a8228b403c807b04da4b84154931d20864b7c844908302b604a4865834d0056)))) (q (q (ReplayFast.packedGroup 6 0x41fa0d1c20529fd03fe46289a1034603fa3cfc79f13fe1d5c503479f8ea21d4c4fd47998ca6236a317ca0b1336271c4fb8a0f120625f43138751076e05ec29d80cf0d9e0804a0e41a381920eac43240ff9342298c44b809d24aa241c31792a91242068c07f89e70b0e15d431183ad0d261c5a07fc91d25c603fa0d1cba3051a301a07fc1fb01fe068c499898f1306264c167927c81ff07ec3cf90cd20b6211c8da8943137627ec06782cf01fd18be92a809d029a18bc87b83df272e0e241d6833109b61e640bb81e5293e25aa3ccc96111be265cab2899a8c5f05340fd9255013a298c49088250f32260c4b080cf0c5e266c5ba88f30a26262a317c535236a211c42890cd125a0e245d188df131605e4317492da5424e3c5b748f391be40ec4cb479994c6248492a80290b0e053417781fb28e20e444798513271e1e6486687df108e32442a9875312f123ce29a88f3168e25f2479cb750d2e25b44798331285a27ca412c14d03f6495404e898f12e220945018b2903461e643ef82dd254d209601483ef07e22dd41d6904113de23dc0988391104924861f583ef08d2187448a89fb092226ea48ac48f092626fa483d25514c624544878907029a242c4968921091e30da496d0f707120eb44948305125930de0a6890b124224a446a8925868250b2483ca63122a225c1f583ef120e11a404e85ff0c3a4aa44928921059e459a603c3ef07e2277428281e90e7241925d1c3ef07e2277428281dd0e5a0f725bdc2cf15592dd61f783f1263d2dbe4c5817313b92ab63138aac96cf14ec5a3c2dd125a00a400b8903026a051c09883372a6a393a59dc761074654cc8884b29a4aa2ca248ec91d0a2a145c4f7491d9242144448e4b29829a2ca4487890b0ca624a2594c517131e25c432989fe962f246428b89d295db188c2344aab872a4afa53ac3ef07e21b546a44a638c7a0fb41f780e3091528be318848290c3218448c486f87da0fbc06680cf10dd24d627189e2925f0fb41f881470292222a38cc0e30e3122964669142912f0fac1f7846a911725ac94b89ca90df26cc38c895690c300a400b80c910c12196014801710c304ec0e548259ce639dc2768e74827f4ce48658125027d207e1688be49037206c71d82f91c4d206e17b83031dd902b61ca80ac902b4aac24c46a1840a082c58e42539e22094c74c4611a5d611c22c6c0af1815133e0c495ce85b3025c22942d5a8d24772163cc371bb50aa676f8f24842b251449782c7126902be52982c9177101fe2f685ef0e89001603f84cf084a015c032840307da02bc350858d00ee2664a9c82d5128a2b946088815000a0ef4109810d0a86035410a8b77180e106c85e83310551085603f84cf05aa02bc2c68005084a438430882d8800b01fc26780af05aa2f9c1b082d5015e01fc267806508063044212858d15ca20541a990bd180e184460980050bfe392416c90b3042a143c2ae458d8d4202bc03f84cf000a10946f9803d0c3a2b946088a550b1a2914870881b1815163640d8c0b0b1a07740f4921320dd206e271847e8b1b17fc8708be70eaa16345ad881b03c20aec15a873104ea09fc2ad8bd916de143c05686231825206e8708be70aba41bc28787310ebe0adc609827504fe0e6c0568bd88b1b524c108858d03851f3ea548a2a8f8f24d445a82c5125d1e3604495008d43015c30fc03b018601f220cc39d0831185656a82c9142502be03f84cf084a02bc8708427185a452a308c623000916868f783dc8b1b0a3c39882b6815f01fc2d080af0b19168603f84cf1ede16341b0864100fe133c6258425084e2cf441284e1069a3fe22c6c42718ce0d7c77b85338c9a3bfa154c3ed0afe16fc196861523c902be02b8361015d03e620986af1a2d02be3648e492b8a106c15d85bf24ad01fe0028425084e015c1f6822325c2170c03f8e170f12439407c8d79015e187c3088c4f274e1aa466482a9227e18f43a2875f14e2452c69442a98552420a057c4271c2e03e46bc805700fe01f401d9133000a170c872878925c2109487090f10a661634a6280ae8b1b1d8438486fd0f8e0c843a282af052914ce3b08319075a0f6207cc0f905ab187400240f98a6601fc8998005084a109c07c8c7705aa170c11183ed1a52531434085008a933c6c16782cd14350b562d092da81f314cc2128c7700ae01fc03e803b2266385c870925521961a4416a854901f250e41d593af2866404a2a4c07f2266109ca624533800a385c8bf828f0d22385c002848708b6103402b807f00fa1094899803b0396109c29990e105aa02bc538914a8a670d846648d2919524f9c9d18b17069a5752280c6210c26162a25fc53119e1127e72e8a5288ff508479d444f957e0b2c66543cb859a2a1a16ac05700fa00ec2138e1725ca1094870800522660b5405791ff15490b5670b92e519fe0eac10783d70396436496a94c48553213c3ea40f9800a1874057c07f1a5250e403f9133084a2a8c0f28b9d026202ba077c4fd0a0611aa057ce8701ea375a051cf1f15c901fe02b85c321ca4b8411180050842109421383ed01ce01dc03d8e170f12035c05780c322be2664a9c810d042a03bc015926105021cf439c86330c7a026c07c862300fe50e45ff9149173a32c467c94a91a0101fe63b816b0446170c8e2878900fe0cc419586a116d101fe63b8e17053e) (ReplayFast.packedGroup 6 0x551c42887f5239a34e449f42ef8c360bba012c56713a618641b189e3003e00942c183eb07de1d4c2ba891910b6144c42390cd08da02748cc9207071202fc14582968aeb18641f583ef0f31159e4ed89cf13a61e7c2ba88c508f2159c31389b28acf1e7c2ba88c513c60fb41f88899091a159c31ac69b0d3a222a2b3c6cf0a6e0edc00f885727e2211448c86350acd226623c89b28aeb1b3c29b83b713c6007c8e7884511321a6c2ba4899803e473c422853713c60fb41f889cb252e25ac34e857590ae189c31485751365221e9c48634910708149fe47ad8b26453c2d587ac90df0034241485b8ea64e923dfc76127e51e061d081168eeb0e641a3883a8d3305249d445878a7214dc4f4455f86a651ea23fc7630cc109f63158d3e803f11fc26d83ed07e209f426981df003e5444397855f0eea23da2b3d0f11341122e3b08b008887189c44c427d84fa272a00fc9e3003e161c4e5401f89b60fb41f892970886220c26981ef2a221cf4397801f07d6119c21884330cc232dc133807b04d20aec45b8ec28887136c8708566880b032c43743e1853a0a641cf828a803f007c13ec58713c5007e4e5801f0886159a00fc3ed09b6544439e83ef07e2134c0f7848b03ce1cdc286827d07721a642878781080a1efc00f879f07c227fc4f989c3141e281c44385350d96123442d884d1fa10f860fc83ed07de122c1dc84e3068227bc4dd89fb140614dc0bc86270d96507442b80d10fd60f844ad401f87da0fc426983eb0866007c21847bf87d60fb41f788f711ce07fc219843108da171c2ff87bf11f6007e2ee9539003d1efe246862718651e0629485668eeb24d44e946f7819e23122c3c4e111d515d653189568acf274c23fc93511d5110e26d95110e5e46bc48c440589b6544439783ed07e251fc26943e1817e51ecabf838d23a2266a13ec3ed07e24a5c4b541a183fa05e40d042598d961d3c37b421f9da2093c7504195817e255a08bc18106fd029e061846a8053052c2498258802f029c10f8f0d07da3ca41f78f3307d63c740148017022e37bc04281950f021e14402880307f6159c04288d4832b06540558e35032204d208bc1171d72029c10f8f0d07de3ccc1f58f1d0b0e15d41488f4f0bce41f437286ed0d1e3d4210fc3eb1e3a00a400b8037007237bc9b78e34814f0fac78e8029002e236c08b8eb9051a3b441f78f331bde02141f58f1d07ee200c3c2847f014d045e1f68f2907e23d141f78f3307d63c742c3802907c2087c04385eb0eea1efc13e836305da3b9c1b28f0d11be045c1fb87f9100a20a43b58443080a4b4a46fc3eb1e3a00a400b88db806e00e46f7909d1c691dd61f78f330bd6021c1f68f290eea235622184771e75234601b8085014e1e043c288051006461422140078b2e179c301886710da2014400800707f522967a8889b8b324c4a443c6290c4e270c531895e904b180c8438880809f16c402747998a5e11a2317c2d5231511e61f683ef2b8510f6060861d08d90c4e1f583ef0a560324235419d87da0fbc51740ff81860a5205fc19d01fe26844f18017005204d448c93050b0e15d43479255130e161c014925505da02fc189879912050c4e0988e6305ba25aa05fc177076e161c014925505da298c1f683ef07e24a5c71780bf069a07e40988e851a620c4c4e389ed199e11e492f4313826207e41a687492612272a07fc62301fe0bbe1f583ef1475067688280ff934203fc177819d25c6246418688c50a1e298c1f783f10a56495475e90f125460cc43968731262e18bc5318825140e27fc4cb843d21d60e4c18948258ca6237c4c98983131e1244a16457d87422292182c7510609067617789a1033a03fa182c0cf0922189c16785c922f90676462850f033a0c1446a857d1d791f8e19082488afb298c92a91f504ee23dc10489150fc615f44ba47e38c82082448a90eb108e21c42be897d12c225e43668393220d15f619885870aea160c2be83ed07e24a5c47789030fc623fa182c19d21e223520cec19d21e224620ced25514c6143c4628305029a0fb41f8929704020674487899b131224cc4cb91f50d12052434d80670692521c4c7419da4aa298c28788c5060a053400f819d1252283c46883ab072636520cec5870aea00a492a82ed14c6143c46283050d1e005c1f683f1252e067409d88da833b0d3428783930d9a1d24344910711362224412819d123520961d58f14860b242c4be8961041e47d41d5827707260f5c4b88915066225e4271888685df268407f88c50a1e161c0148017032207ec4129255060a0bbc176813511b623cc4b08393026205dc36681a10f422274883897891e7161c0fd8a630aea0fb41f89297029a007c34788f300ce234449c893312760d34270853b019e0edc0bb813124bd23ce00b8191005204d42c382ed1b21236e2c3857512fa053400f894f0d1e4c0a177c30524aa231453180290b0e0c34177819111b6271c5b3899a91b7236c4c347a7828e0ee43d3927091b707ec2878c1e860b4954462850f060a236c0a6801f11be05dc48183950d9a07ec0c88587005215d400b82ed026a23fc34787490d1236440ec80f11db10c1692a890311be0e5418288fe912f1cf415b48658e5e1362412c9a125c6268492a80ff0a5223142878a630a4a274c4d980cf03ca273c4ed8987125e24d40bc8757076e)) (q (ReplayFast.packedGroup 6 0x2554065871d1185032e4aa817b01960544961873d24ea089411182b503c21cc431290d7057a25cc4b18757218a0cc446c8977282a138c422920d102e4e6416e830f0d32088c3db8e9e861f5054424888909c620fc0a482fb11050b7634c8227044608947c287b31ed50af64aa80cb044e4b0c39c822504460ad40f48387057a1dd44bf42bda586089411182b503c21cc41ee87310b12089c0138577002a4a8c1d681350d1e530a0a8d2c30e7a49d41128223056a07843988373133a259c862833111ca50b44e040cb82f60824073853512aa0dcc11182250eb60af40a882d106ca16bc8ce82dd25860ad439e8625019649d4187896686cb25540bd82bd02a20b4411382251f2a0d947be4151844a0c4437b815107120e3c2288a0882a3033c1048223044a4b0c15a873d0c4a1ce40f481ef24ea25cc0a8833b11f105463ad83b510761cac90887f30a1e136c40e847d08f6100c21d84d70a1627ac4f886a302a213c215ec95502f60af41138223044a4b0c86b82b50e7255bc4c8431186e6088c11290d713790af63ad820906e6089c16882bd232a467416e8981031a26d42898511122636744e242dd8a1e0b4456242bd86e608941c482bd13020c5c14b809d0bfe459a0bdc17b12aa0dcc4dc86f713f2189c29d82270446089438e92c3056a23242c3873d0e621ce406581e903c249d41c3896f131a0ee418789a507ba0e2447a89fd04021d443e882dd1f0a0dac68f430f8772089c111822505a21d641038f951efa3d8c1b38369061e0c448b446f78446089486b469992aa088c11290d712aa0dcc38e86f70d32161c465848f13791a66113895525861ce41128223056a07a41c3873d24ea1c74126801522a23b3434c82cf117622e43bac2dd1dc91a6611388cb132225cc34c88f88def255438e817b13f2232416785871d991a6616e80671b65161e0bd895506e61a642c388c88d3305ec4aa8373092612444dc46359dca3bdc1798e328b5f47548ca8587891a23021c0c52b20910af6113822506fe0e040f48739057912f600e801500f9110e103844286e7038c31e82bc82f725549618731235e25549618223044a0ad40f087310ac2255438e92c304461b2411290d7056a032c0f0822703d21ce41c387310c4a143c83791bb0a3e139c4d888c30b0e02744e489552586088c11282b5044e07a439c8387130a14ec4aa92c30446089486b82b501961cf493a8625076e05ec4958a0912f627d40fd8177092212f435181510d9e1eac324916882f70edc29d895525861cf493a822504460ad4065862521ae1b344e689d7122e25a40bd874b03f60dca2c3c9c9122e2614ac785ff13ae12f64f28177076e07ec29d86cd0e962aac44e8895103a076c42b84bd2731160e098857580ce05b22afc2fb1e29153606483168a9316242bb869484b3145412c4117844e08941d281168a0b0894228c623052d0f2e19483270e5e114207fc22501fd059e100806702cd06360c683ca88f307e495385170fca16bc4268163003d10f62dc826722311016941937f23c50fc626f869887df164c76a43eb80720faa1f6c1e103d2115422c81c487d71ef41fd4199833238021e5c227044a1b841c343a9912629121b1c399072e2e82189cbfd16aa2f84a548c0285df34a45e783cb149d028e2a480a284fb124c904419d8eb6221a0cac61d052d034623b8f34817f201461440a7876a05e4880401f8e9a154200bc01f1232005c00f80a7075214bc4304017802e261a00fc017130e0fc41f78d5f017e278c4758353076a06440ce8753003e273c497827d2ac621242028795118a4a4c032958c817f0fc41f78d5f13c606743a988eb003e02fc0ca89cf125e255cab180cd01a215d20cec19d13a509f60ce89e3003e273c48c885b13a5067617780a7802e278c1f783f106c6261c4f38d5f0e92273c29b86cb032a029c4d9819d04fa274a053c9e707e20fbc00b89871abe273c29b827d032a279c1f883ef002e261c6af89cf0d9614dc4f1874906c6029c00f89d30a2211e442288510fea215c31589570eea02fa0cac3b507760652053c01713c60fac1f783f103a20d8c4c389e71abe1d244e786cb0626274c21e89b3091e0fb44628531014d10f6531819d0776255a1f6c3ef07d6123c24688c5087a276a189c9e703a209f6189891907e20fbc00b89871abe273c0bc85150d96278c3a48363003e0fac1f688eb125e07e428289b304fa255c05f839b06a650fc916946684fb0eec13e450583f224bc1f683ef14c612144ab80cb0776161a23cc7530a99009636b83a72259005e00b83130a0a246200bc02513c6005c329896a833b007c5318479033a255c46289db239e18a48b8401787da0fc494b801f09d2005a012c02513cd141601289e703220fbc1f8855f0a1e2c5c28a89cf13ba14140ee872d0ac1157e4758363072a278c3a486cd02ee0edc0fc892f0abe255c2c189b30b0e11e406688c48b0f007c1f683ef07e241fc4e9939b1ad6120c2c3862522d1160e29d827c8abf24bc0fc89e3003e298c05f89b306a639742af853b13a61fcc0ed887b0ded15d64d984791189009653a80248acf0d4c10191ec86c7278c1f683f10c69009601282ef87d60fbc2948aec804b007c2b38025002e0bbc30d89ef13c60fb41f8836313420dbc43c81df09d21cf426c43638ea6007c463819d136e) (q (ReplayFast.packedGroup 6 0x8c07f83890776089c111822511f2238447686290ea2081c1e485390d361fac3f8885710ee19541378065240a232c9cd88f10d961b3c48088bd11b9195606586290b8e09a432a8d8f01e61e6244ecec3068e0d34470436582a20c5c1b08365069a3b0a1b2c01d0446005403e836511ad054618b874b01fe0eb40a88ed8862f227407f80cb062e0b241608973128a28141ab83ad075623e41ef8a09124610644fc489d81fe032c44e88c9059228141d6839f1412194c4c848c991920ce419b88fc91930c34761835d113a03fc76683ab1191232e47c849311e9232644e8027002a04d448b80ff118e23e424983ad073e23d446588c911b922761868317209a0d6c76147998e9603fc11380271db23b046ef82fb213e38922bfc227004e005476c8ec105f61e622bbc44708dd15263ab8654827b145444e40238a92233c461813d13ae008c4d8848f0afe1d2c2bb457f81960b048e689408aef152446189b1091e04f446789d7004615dc2ee89fd0cbe186450086891db115de2a488c31362123c00e813d119e275c01188f5002a235403e80671b1d008e01192a9133d008e8fd8027002a04d42c48227003a15dc01185850afe14a428f869508a6054479b89b108ee38bc20d84e721c2267a0a8c9e50d12277a09ec8cf13ae054409e48d59282123c49b413d9186245c06582c5004e005409e88c711d1234e2ee9294919f15244618491136115262a488c2918b138434d834d284515264628548919706440138015026a231c48048c98322009c00a83df06ae04d446388d90ca623f2463c1311c49231606582c90f0122f675a81dd2375054630e81508a93275c2a491cd01960a7c07f8ecd075a1f1e46287c7057e22f2462c0cb053e0b043e345498a92089c01380150276530a45cc527030622e2460ca7114fd017e02f93b6917705f40e248b9841a45ca45bc0e10055030606093e0915f1c2c33a948b222122760bc917b107251ea44cc49128b5042626892630d4e0baa059c0b30211140602292ce802f005c2804895802e2782449c0171ad11afe00b86be9123005c44846dd802e1b72445c0171a41062e00b818a910f005c55843fd802e0ff243dc01722e905f600b817c90eb005c8f24861802e43ca374c0170dd10c1e00b830690bf005cad5485b802e4e72422c017278120ee00b924a903b005c9dd4817802e498206ac01701a91f9600b92ba8c6f005c31b47d9802e45b205dc01701751f4600b91388f7b005c83b47b7802e4352368c0170da11ece00b90568f57005c82c402b802e00aa2c5c0170b151e9e4cc809a80e301c46fa479f8dd618123c0c027002a1e043ccc13b1c491e063a582270eeb3564760474b8b1215dc34946c78a3e1b1a034c59700d11c6e2068cf086d70dac236455f8a1233c229ac1ff0abd09f61a0853484b30e6c12c421584fa0852290c03707ed0db61cd836c8417082c29040a98eaa02a237cc08d2b7d13de2c484f687b716241ed467d8cfa344a37bc20723d9061e29e8b3880df061c03746bb8eb630ba0e8c1d11a9d1a9600b829f01963ed2351c34d298d1a663a488748b5f0e5437c458783fe44ea155c3910555157e3a692448a9b0ce44b2453b86721c6a29ac4e32971142e19886ba81530d4c054450586a6510227bc6a92b3113c619c9564897b0d14a3b447d873a54ea23dc627294d114628884f687b71aa484043b987161a921bfc0e11f110dce8bf946e86d711cc293845286673a5476182551b1d0c5e0658317058a0b244d34317abfe032a16ec999256109f606582bf0586269a0c6c75f241503fe28280fe822f0e2c19987d881ff03fc0138015031a15344958397026a24040988116831b0e6413e41178196088c1128e531c8a0a8471e40ff822e03fc4d780cb0b1215dc111822513561a3c3448fbb1ee60a847c5411781fe063407f89af022e0e74488427d84463b1474c80cb044a0a84758419591c6269410288e0831b1534486414b8abe3b7207fc0ff044e08940a5878101960a7c011836682970b740c6814b06d606544b9874b1172032c112890903f60c5c87b8297013a25bc2ff827c831b15dc2c4868f01960a7c11380270046089400a818d103604d43c0836781924c420c6c2dd0aee1624347818d01960d9c1648227044a0dcc3c0837f0d123eea1bfc22710be26521b9c027002a04d478a8689124e23f40988e2a86cf0d9c46786891e2906360ca88cb019603341138225032a23e450282010ca626440c6878106fe27c449181730a6e14541ce87a685bb052c1b588d312f60b740ca8a0886d7089c111835706520c9c39781df07b50b764808a0d068243dc50084932859052e0a584bd032a0b721b2cc8116f9086e10792268297065487b83650196089445a894512960b2410486290926052c498836b120a083c1b9905d0436308a1b9c50f0a2224f40c18b3686d71b3411283950a2e05dc8bc919b043717fc867414b892622bc0658227043608943c0814b236a24121b4c51f25510d9e113822507260e7445d878111650d965008365044e08941c9839d131a1e0448f436591920d9400e801500fa36521b2c94100ce23d216ec5770afe177c16e4195844a0652188c2551d410c3e2e4865485bb088c5be42bd8e620784862417b9c720bcc77541518192563a065c95502f6032c38e85870622123c37b88ca8197) (ReplayFast.packedGroup 6 0x27f63a987491a3527ee2cc8b4b1eb91b7e1c386db0dbd1a3e487868e921b16e448649f9855e09aa4fbca2d2111270e2db932091f723ec4e149f58bfa222a4f9c6db070d27b639b89ec93e3145c5c249ef86722baa4f6c5fd134d1b86370944e93d7243c93c49e9948e0cdc509430b82620c2a4f3c44b20d527968a0908293c74b7c13749e189d210da4efc25b049e36924eed2df0869276e10681c493a7269c3a249d180b2092240ac0191029273e03e803f08612736a358f029397193407b8a549393511c5ff49c786421d124e2d0a9021117be2f789c38db6162a40ac00f10290dc61b886ab0b15270671a950d1ea126fe51b8a87154252a455349bd882617120f9cc6303e633124ddcaa7154a29bc3298a7c93732a7c2888aa68dbf1b7c2c549b79526123455049b58dba55224d9c46d0a4e4cea4d8c4f9267526be091910e9357449c234416b82d611b22b2c5651549269e35686a90b15236e97388da8bf317e43a240bd817a00aa4d2c5ab12ed268e07a80f71af5268695484e8933f04ac352499d81e201c24cdcac1157211f45204997a9ae07920f9c3411635043e0f181f3021d024604880e4932b0f5c1ec899383c2484a4c8c0f72b09263e21a84cb0871263651f8a81156e14d455f4989931238324c5c0ff0eba2184388498981ea03c46df47e38b821f8a4c3c2290b522424192807f0b15261603f884e930708a42d481f50f66243240ac01b10f5071e2cb8815110106de0f481e1038d06b60db81ad03e9097e12f888080d703dc128806a9303099489a477982c21fdc3bc80008a3338a41818f028933146424c497f8a8e125c95583f6860f0c1c1c142e585ca162a3bbc701121d15962718aa0845b16ac4bc406b809600cc03587770efe1ec4401822d0aca22024becc5309c62bda4bdcf0908ee3c1a4bcc59327b525de2c993dc92eb084c086497386324b7a4b8c3011e2921763ae8690817f164c6998477017e21724b7c11d005507660bc86cb03b125b602894ba92d7287c0988a3692d31b44387496786023b624b2c6dd1015258e2c082e892c3078c0f9810c92bf02e4237895b81320a624abc72f0e7a19824aac18f03e90cee653833b18d9253e37886ef2065251653282bf1515250e3d584d28adb3ef47b285b10ad9239631688e4927f2114330493d858a2eda49dc24f1d3d215648482ea901717e422947718de218122b6cfd31f9a3f0c7b28fcf1faa087422244b5a19646ac25a44458b2a179c1f384ed0cd221542b688130ee2111225cc4b9022a19a440588ce8313062401549399e7a065c6f649379bc63bf40cb8e28926b3b0c17e8e24926704344cc812b01a924be01789d0925b15742ad81df257124aea0a90b91bc1052e0a58e2a9253222c3624927a24e17cc236492386ea432a490c05d00b207d248fc48d1445128e01984a284bf097c2d68d3a82ab13540aa813a923b038c8b143a183fa0d14a3a4181841e06041d081c292331abc0ad90e316ee00ac06a818903e9057e0af8919123705940b08e289233364c0b18d8282bf057c6cd453d97de14445fb405f8a7a017a48bc53d248d1f1e29e87c6922b14f498340db8a7a036a3c6c53d0f1901fe29e807e8f5314f43d449138a7a4eaa044c53d0111244629e92ec921f14f494c490d8a7a4112485c53d2799242629e9218920f14f494441238a7a048a3ecc53d0fb1240e29e9248920314f484546d38a7a1b4a47fc53d222d23f629e907291f714f485748f98a7a41b23a2c53d0e8907d629e81f484c30cc413093b31b1d23de0bb86cd03b123d615f82c1151123ce56f8bfd09be2fe2332c53d034e1992478c03101e6309233cc57b0cf20cbcae591c291df015413391c091db425c1fa48eb89262fc2429c5b110a523a621985b70bbd239e2b985de91cb183433048e38af61a4a470c3a70a61237e1d5836091bb047499948db9446288426e8a2691b300f49ae48d78b6e106a46ac03d0269234e2bc91c2919f12e485344a381e61ca2222c4450016128a465c5e921291eb62f587ac919317542c5453da23614f22a0c131173514f629e85411182354a44ec89d19a5230e13283609107052444144ef869a13ba45ec75d247d22d65848ac7071e2b22459c38f1cb922c60089160913b123c2488cf88f8f00ec923479995e2138c623474b858a0b2c5dc457f9c2e498a1b2c3650afe2cac26e8b248aff137c66f436599b632bc59341098212055426941958b3a4e0a0a8d0ad06c9008e3a5857f003a0054011807d0e9603fc1138027044606541d58151026a530c07b88b5116222cc12881311c410656065829f0f8d05463a580ff044e009c00a8d91075604d2011c195004605443cc889d06b51e664698150832b1e6401181510c6203fc1c48227044635cc45e85dd2242197c13787470e5e1d743b185ff00ca572c0ca8b6b028207bc2448403118626ac77088fc9187230c4d190bd11c1230e07f83891dc21c9448048bd82a2008c44ec76522411e660a8833111a50d969869061211d0c5e36a945082a3230c4ef8317044e088c0a8889d06ca1b3e6b9835a86cb0c5c3a580ff044e009c00a83651b1e3b6476082fb1c4a04d40dd8ddf01e63b321b2c365062e054444e833101fe0e2403286cf134e27ac3aa86548d9f1d444cf80ff0712272432ac4e129ed0d9618b8151113a0cc41b280cb019a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2252449c57111251f9638e87e48f7b1c743de424f849e34f25e7c67f179d27f63a889fc8db307fc876406f8db201ba21fc43f00451c7638e802299b701e403a807b004600aa47fc22911fd334e1008d248e5300cc39440a78a6e029a668c75125352e1e1668b8681f303e49314ccf8b2633423d7c3e70f5d332e35790e2996f3bfc7788ef71bc624dc0ba4caf88b632b64b2855e86cb18741b24c9d9f7a3dfc7e48fc3010e3d9264cc085006e4d62648c8d50236240a645c96b14ae284ca5e8a5896032c0463e4c2f86aa2a3a59dd0890482213a57bc0e503e92b2601582e5830a0b921b2c65f08fe008c1b288bd15ee18b49178427085e255c564803b00fa006402986c516760a5c1d682a706c2319c6bb8c2391823bea59dc47f0046197c2eb88bd0fa218b4917895720f60a34978912d0cee0cbc37c8b3b06be319c0ee8efb0ac62302564c299053a0e9c68a91612b5d24ee75c8ac91e75249e7648ecb1d2a3b340438eaa8bfb11fc01185fc902b0a342364365924e0d7461188790c5a1d9483c865f085e4384493881511de109c4ab847f0d7a43141cf81df1a2a135c03e8019051630bc6368c2d11b60d9449d82c1091e24c2636cefb2b6e27ba617c47f1d9a3b4461688db06ca123c45083491d85308e493881508fe0d7c6338a3b1d852fc64608fa2924f197c40a88ef085a109c21785d712ae11fc01183c124c6249c3b292a310f243843e886672b5a2fc414b82992a560f4401d87c700fa07a4332801b28324ce446081e51e3a0f8c7948ea11c6a3d447a78eb9043a16c42ca94b50d12232a5f8c62d078211fc5f89217053a077437c82e125e12fc61cf83d11a2a025448b4927902a0d844934a3b9d4628ea493c65f078223bc21685d70ba6255c23f8329065a079c0ef87c7122e0a643cd8d15123b160449348158cbe10b4213847f0c6648e448e881500fa00ec14e829904fe0a0c008836b076528ee51d8be097a3517477b4a3b949e0b145da44ff89fe11b2399c67717e111fe8eb861d08fe5632185c1f9061511fe21680c30e664af43b1907908fe4e540698a3b0a3e4ef2555c32b2a4a1eca544caab185d1cce061873294e329c411183268f4f00ac06a87a68e67563430e8c23151254e43998957065e2bdc4ff832a8fbb0a643cd828a8e67030c399447995ba2f4423c8b528e6731b4399861d18462a24a9c810b12ae197c1968af711de22f48c191050fb931f66008be106a62b7a636c61d15120c6489e8c2306c21d9410990e9073e31b414c4ab18cae19642dc8ab098ef109463b4c7b86a20d3c5954aab95560d3c1aa8cc4985f2f94606835315c52e0e65a839d1705309660a8ae916be1d4cae34bd796b2303c571959717ad308e30e865f185e18746114875aa4a21d2611c0c31512197c6128c2298670d346594b0d868e0d1459a4a89a39a30ca450cb43161a2a245a241f3914207ca63cc3a705150b9607f82e5070931d609281f49867030c619958c98c74c6490f908e986730cc3998c6718c5093e2d4824f1a6d31b6a9c87d70cc1318e30e91d7087a30cc217842712ae54e426b8c6318d730b477d4c639182087a62fc0050861095e7b88f6104ae3eda62acbc7181e30343298bd6986730cc1ae4c53a75e3c32627cc0f073a2d62172c28705ca0e0a61bc7ab09a917f63e885fc9867475c617c2692b19025604a828a8953009c254443f818610fa614c7ab098a018a612c2332279308e085953911de0cb4193872f0e7a16d44ab822720aa18323dac2a10f690dc61b887448a6b0e5429a472587321c92610d48f05cd307e7618d9304a23a5a603c75d0e2918361e086590c1a1ba44d38909065d2fc633a812a97df18cc62b4bcf86f20ba249dcef712763b325dcc921048d2ede3ba8e249747175c2c54b2589d214c425392969077512c76840c1933201cc1068b25018220ec2939123185610c210fc21f1df52e164a88f9912ce394a5bacf2f12ae135a5b9c90f24812dbe39c871496d72da433c84b296cf05248f349f58e6e27d248cc3c11231180e2cb8d6f0c052d2e96584250b892d1e114824511ff16a447f4b399ae6385c94b457f8afe35ca37ac74f0dea47dc8584b379ef63ec47b08fad010e3eba594c24305be00aa592c0ff0392072c01e817c963f4a7c5aa4521a3f613a204dc1e701361eca052c037014a148241dc0ff08c220ea58bc3c10f6600ac0fa8125065d0986130929c92ef25dc6f14b098b264d341fa4b038072373a580c34906860d2c58f49bd8d5626f257bc63317192bd61df81f495db2b745fa835317bd13fe22984ff08e52bae04b818b08a52b4e36288c095933a8479480871e6517ae271934489334d1c23b8498810f17ac0438477100e4d1a563cf3b02c238ca558c3c10b16269c48481568cd719ac7a14aab98be2c6a54fcae9069a3052549c8b515a51c463ae87109513194c5814a7f8072389253ac32b14e21cbc39e90548ef303dc3bc4a71934e0caa531c1ef0c120aea52ac1ef2301291628f91c8945b12949de4a0f846610bc1354a0d88da11cc505c51f267528264d3832e940f364407b94c2940b0cdc63d4a03841e4ed24f7c9ef069a30824f7c9ef15f117f62fe858a921b24341354a01a4c623024a5d3d1095237024a0c90b218524c657a8b7318a92416498894b128214d448249ff90f20d82361c7510d85) (ReplayFast.packedGroup 6 0x3b62428c28901ae0d94428842b08d6109487b852925aa234447ec48709062e3450e48d19daa346467f8cd528663f2a428c289084a035c1b285510feb1214241887f03c21cc45c68c108aa32a6476a85c926f5035e144842f1602035a15cc25d1e7d043612e8f2b1be23cd4790847711a1035e6e7828908563694002828909b60d9403283611dee0ae409687f526ae04e4ae1820d021a11ac06b850f0a5e154457f47f5827214ac23547a7823a22fa15cc3651b4a0ae417785bda72a035c60d42b986c20d946d2800505121fd4ae182b9270113ee71782a9264616ac326897685730d941448da506c21fd403b80732a7226644b0846b05aa1e9c9659119057216f4311876911fa205c13f89150dc613ec09547a786c20a24274807700e60d946d28215000a1abc94b9089045e188c5b481290ed242ac66387a68feb001468b83a90786121c311816f0ed21a4416a87f511fa1ce442a88bf05520a3c60b8eaf1d4a378a3fac6210c260ea42748b3b252d1a867858f4305f23b922a8c6bb02da1544625416d82da08148a945518d762e1c3508551109221443ca87f502da2d24a848b1c993347f474e82c7182e32649eb4dcfa6b60a22672c34327010d7e1a1816e85130d7c1448ce5272a035c870836518352ca611192cb16520caa672cdb30511337e13f83b298ef0b8c0154c1187ba2876147892687df39546e88e5707de4cda455c11f11a90a261af836505120014ae18a1d085a22ac608932d27023cea535c42d14d530464558dbf143922ae1af8289000a2874455842d06ca570c79d914b1e523ccc23b8cd494d70d8477d8a6b18f928761b2835f05120014608843100ee287465f88e7190254e4236916b103a16d47ec8c7712ea354c0698cdf06ba24ec147840699bf4a9416f828b127531dea9c83611df60cb46334a1d886254e450e846c98230d9460891350b3611b2608cc5f05130a246088dbf1da130461448ed11157280445542899da211b41b28289084e0d7ca9c8a1da2d64c84460428986be0a247688431143a457c02b80771182084c6728919923228961138d72943b0d8466f4289851210c2052c08502620292144c05504460d7c3c48e170b8601dc8af848725f20d8463b89f70faa00ac3d3828921950d7e1b2835f143a289401f807d12da0154216836517ea4cb46084bf5807e01f402a8dbe944b0d7c1b28bf5143b4384177491f944a247c50e47d7890a120c43f81e103de1f5a5fac35f000a10c4011836500ca239c236859b22d6207489a85b50906188c5fa926309ae0d740f78d39103209f450a821e97eb239c93c8023103a120c4608bf5182305bc79d4bf59e762a649bd82cf15663d421afc36506be10b401f807d00aa25b46e793570a1743841b0862f1aee1a442858a5718222fd42488bd09b9f0d7c01f807d12da0154216836518b331646dfc42d140233921afc46d06be36ce8708da586c235a65808ec29a674b54235435f9d9a0d7c21883651a6534fe761834386860d248c74d338b3654742418ed1153205bc460926306ba0d2c7614d0d9d8a389417b8ec086bf188c3488ecd0c261884768835f081a23021afc42706ca2a640b7850b06ba0d7c07c88c086bf015c03e803d084e43641af4b6d91823b421afcd331a190cfe03e805500a6008c1af833f1a7d274e1e089d296c71cf469e489991b60b3c44c427d82de09f46b44b51985a50e416782c328910b365b68b63059a2d4248ec5790ae224726ceca0b053135e627490891ada4a5a455c03f00aa22ac03e4d7588e64e540698a4499133ea47d086451f4d32161678c889837321460d4b03806e2c0a6b7c6451dad353e6a792ea96db2db45c44d699792302c9478ae49ab31a740a395a89aa703544ba4d4f9aea4cea4d8c46d136211ca6a4ca4508e5239e2bd88e6842b1c7410a4d3f875218dc69ec8b11a2e21ec1d44c89859a2a2a62dc22502524b64142802a98b34cb40b78fc8975f4dec9a98ab5950e4d545504a4d985a3b42475cb5911d62d7240cca4d10312a0624984911911142e2858ab51f4e1ad47d54a6ba2923bea13ec615015e09f452382c9175d28fe51f898d072a2a02534ca6905860b3c5354b5b949a10c42e381e516b62e5616182cf14c12d6e676933515452d3e4608c9c94d32afc1608c5a94cb2e5451f848f174d297e5ad8c13181614d45ec48ada99e22b45fc4a5b9e762854526ca4d05860b3c5344a4d98b20b0455e4a1591320b0c1678a5f14ca296ca468a1492fb0b0c1678a5f091a299244ccaa3058225f240cc819182105be526889902dd23ae5a98b4f291a2b0a44cca4d113223aa69dc85b091134e631b82ba9a671724a1c4d31806e377a663c73d198e54e41964b6d96a20afc5b64b6396a20b0c5b14d298a3e155c37188fe9a4b35cc27444bf894a12fa32ac7550ca931ae692862f18d5349677d88abaa724b2c45580d7272a230215cd2cd00aa4b2c06b82b89a43269c43a4d1f9a1634662e48aa50922335a68bc013223934562c5863b0b89344e70b8d0f8b860dca686cfd71cbe0bec7cb4a0188422802684c5e70c0532467d98fd50606396a481cc910352240a356c47f004621d435486ad0dd24aca672c35d19bf18bc6164cdd9ce213a2441c4df110519561a98654814f07f4053488781fe221a33cc6810cf102ce06980b282eb00dc0ba4895a586)) (q (ReplayFast.packedGroup 6 0xc7497f8932830302940028077077a54e44cc82130a8604a44ba80d322be0d940c08c81085e32fc4778d5308a623041638139023a149c936832e858f22e49c08e35132e079416194e6830302940028077077a54e44cc82130a8604a42748975000a02941b284311402115c22a9447030204e41d582dc83030fb44cb8e3481af0d7c002835d06c20cc41b280651162035c2e3842f085a32fc8709263030221fc40c83e10c4627f40f28b5b11590606002835d06ca0d8421792631a2e4d5c870816f11ce230492089c126f60bb492a897c81af0d7c0028361014a060443f80d7255243dc1cf92eb058d035e1af818106c20d74052800510fe111c2248d171162008c27c83e10c42269c274815b01ad13e6002887f11620294218803f00fa014424485f508ae0f820c0c361014a06049548a0b058f116c14c418186c20d741af836502de12b42158d1711624e1c54c8005014a13a40ad86af09b219f428184f908e6188c348857906324214163818101ea25ac5598e908af34c8c2bc864d286519f659684528af34c8c15480711c763d5c0cb8174895b00142188bf5007e4494a0d435f86be109c217835d24c60d8421790e116d90d7e1b084ad06be154606c897486bf0d7c21284ad10fe0d8405288b10aa24aa4224845b07c1154668b84ad06be10941ae80a5088e13a40ad86af01ad14ce68b83bd007a235403e820f00a2240c2448731228512b61af842508560d741b083bd014a14cc95490f70ece085ca52905326821544a9c807712ea034c22d851f148a202c9de85810b0a1d14256831d126515461b092a921ee4d041ae83650aa22fb4527849117fd15465db8ed50632347c76c8cff0a5250ca299c35f084a0d741b080a506ca14cc0b7807709d204a64ba80d322be54e435784d90252354c1118a248a670294299836106be0d74274897501a6457c03b9539084a1abc26c85510253129c094845311a635ca2a8c7811aa514ce1b2855086bf0d84870835f149911e68708a4c86bf0d84870835d08f20d7c23c836121c210345b6447986c243841ae80a508f210c401f8a0108ae4cb402a807d22be25d48e180d30af20f8223cd0e106ba015c23c807722be084c70b891911824cb223cc3651da22a64a1c85c91da90d7e218887f007e28049968055171a34ac03e42b997fa2ffc2498a4e85130b8c197410d86ca0bba06bc87f16d6136206ac6451da903064d88298815f0ae477b40a58182035c052915f051210bc06a80af255243dc8298529021a4f641af410da4d21f8a057c0c1051210ac21780d508da02bc9ec8774815f0a24215846d0c4602ba060c3650512035c21780d5000a0294ae180e70856030419884070f7e0cc41ef84db021a2a7c236846b1d7a0e7c2ff850f20a64d0452f864d26460b6c5eb848d08f103061b2828901ae10bc06a80a50856136c06083df080e1efc33e846d1d7a0e7c2ff853314bd19f605280d701824fcc39783df12ea034c144842f01aa00148af807700e654e416a8b29259608bc27440c185120d9406b842f01aa19f406092a921ee414c2948bb317fe19347ad47e38a5234a48e140c186ca0a2406b842f01aa001405295c3273e02bc215846b0a1e11b42ff86130c4254e426d835d01820e241cf83ab120a297c4d3832f05b62f5c2468c2515ba11f45a9467d81ae0294109807700e654e44cc8289085610bc06a83bd0fc6139c954855721ee0d7482993410cf91f8e05280d7051210ac236846b0fc61c3491447e3851210ac21780d5015e1a4464c40af851210ac235846d01ae02948af8077085e03540028223259602bc6a9467d9932088c3f18c9b0632354c3a2867d025502be59283ab01810296144842b014a02bc236846b26ae4b54a2e40af814a3bdc0528289085602bc23687758c461a441afcbb31e8502be0528289085610bc685913308da188c1ae86912aa102961b2828901ae10bc06a8005014a0cc41ef82bd06bd029614480d7085e035400280af057a0d941ef816f085610bc26d935703460b3c326891f1fd2382c7f780a51cd9068e1ef8ebd0d2e29940d1891f156e11f455f41a381ea378a057c289085611b4144842b06ca035c21780d5000a136c03285ff015e4aa49ab90f720a61c341c4835d0a56068c5d98c8b01ea37d20d1cc9903460c6476f93231c5e19342d594331611068e64c8319264619344cb8e3a815f0d9414480d7085e035468b842b000a136c3ba848310fe2e342418731090a07841ee839f075a0e24951873d03de21fc2ff835d10320cbc99c8c9914be11ac05786150a1e068c612477588564d5c1ae84db1a662a640b78c9906324c8c40d82a90c9a01c4311846b01ea333c4fe850f123e571c55b40d59d9a035c06a8331051210ac3fa840708d619e68299341092f259c71243ef87be0d941af42bd890a0af424140d59d9a0a24215846d0fea035c07382890856109476180d50a8a4aa496a90fd1d8e34c41fd87fb1042125c76584771d91035614487f50856035c1ae80d508d64d0406040d586ba035c3fa8289085611ac96a897500ee1e0406a842b01ce10947638d3109d24a5c094877507dd03068af9539084a13a494b867912ea01dc07f80c124522c9406a47f5851210ac23680d710a21fd495490f70e1a0a2421292d511fa2ecc7e58bec8feb0a2421280d706ca1fd40b748d18606) (q (ReplayFast.packedGroup 6 0x1dc0528365004622c468b807d0856015402893d907fe043487085cf1a722ffc9e888f3288d034e8af85ce8103002c22b80a48017020406b897501a6457c00581748103035c040842f21c201dc0738c2d1e75039e1b280a501ae030400588b1010200149ab825d00ee32fc0738e3281d31c7c30a813114560b245a640e786d602ae4b582cf132d020606080051162002c06b8077014a0d9412e8f19000a02ac04093d881573cfc6f693e5134a3c9a040cd17270e2e94458805500fa00b41fd87fd10d63cfc7a093e51c66424c2f0820c8017002c052845b0102035c8af88ef085e039c060800500ee3c646f68f271e763a7c01b83f70ff2200c3b68785119e000c79c8191127222ac719408181ae029403b8f1908b6457c0738f3f1bda3cf42c9803707f6200c3c2800325de066c75b84f91e15002e040800b00ee3c62005c36501ae166c89a842f21c20304002807700164d5c7938e331d3e3cec3fb87f90eda429c25b821280170d942cd9135085e345c45880c1000a01dc052887f230e116c27593871bda3c9c7198e9f1e763cf401b89390fee1fe440187ff0eda1e3c3c28841214e02ac28d800b0265020603b8f19014a01dc06b80c108b6001404084750a663cfc6f68f271c66164c01b85ab12720fec3fc88030eda1e1467b84088103345c4589187270e116c27580051e7e352c6f68f271c663cf42c980370b5624e41fd87f910061ffc3b687851082000c055851b0a3a03a4004800b01021d34205916f07d505d62e780a481af2c0406b410d86ca0bbc06040d780ee0d8477b40c19d9a01de03b80d7014a0854060810d160103060608077084210b406b80a506ca22c458083df02ea115c12ec87f0b9d085603b80a5042a09748d184571b3a10ac266425d842a01dc052825d22be25d422b80d30b9d097603b842b00ee030410a842d01ae31ac5008a6a842b030403b803f085a035c052836500fa015416a845720022ffa060c0d701820d0c10a85f90aa22c0210ac3df160104368af840709f215e2060c077007e035c03e842b00aa3b0c7688b0107be36fa03bc077085e043410a80c104ba25d4069915f014a173c4ba80d301ae4fcc39684070aa21efc8af953913320f7c052836500ca17c422d855f073e18848658a712596517c16a864d153e315496889db11d6145c7a9425d81820854086800501ae0f7c1b2817510fe20640d1c34d0696060630a8ae482eb05bc1a4825d123e03d46f840c1821a03042a88d1701ae0854002887f1d7a235445880a50b9e116c0ba40c1818204344ba80d3014a457c2e780a501ae04341ef80c112ea034c9f987310e5a1cbc8af840709f20e243df8999042a001403b84db0bfe116c8c3855f03024b2c5a590a905aa1b8475e88ab120a471427d40c186ca035c08683df02de085403b84db014a030422d90010345085606b810d059a154476183df06ca0852166c0d7021a0d0c166840707de19e423943ef80ee04341a182cd12ea034c06b93f30e5a02943df899907be116c8c3855f09d21a442539387092d0b3606b83ee841b0dac4cb410d80ee136c06b80a506ca01940868961133254e436380050b7a468c2a1887f1a56083457f82cd171a340c16a8c4b0fc61aec3ba8bbb178211f23f1c62305320a741d392ea8eeb1aec5dd8bea8b7b2c04363807701ae02941b285bd200211cc6ce87748f034d0414e477588e6143c26d829d071250f22dec10d0d8e0d942de80a501ae1b1c002810d2a72266403b845b02ea13a49c38021023e33cc2af41759dfe378c778893702e911e61798ec08687035c761421586860ae2060c2d500aa44cc03e802d196d01de10a80050182035c1b280770aa221fc870881916a2401c0f2407788f2085400280c121c2035c05287752a72457c20393f312ea01dc47784f90e5e034c43a84d7118231b23bac365018243840b788b108f2085400280d7014a019454c8cbf0696114c77d877508e603642928f03286e0b3c559477591ce008c2cd916b103a44d43ba8899132a0a3c3de4775a4c6270c5338a1488f3317c10ac0c1042a154423c842710fe22c405285cf06ca239c2a88427004643848b5881d091207bc4e18b6c88f3030410a80d708f20d0c218840d21c22fc210ac0c121c2035c10a953927e61cbc3ba842709ae2db23bac0c1042a035c8af90e10862385c3178a4c842b030487080d706ca34fc0b740d991ce4902060c10d12c254e44cc80c10a8608348d180a5042a0364002887f088e11cc14c829d11c24baa06cc10d01820364a9c91a92346035c3ba4215821a03041b28781000a0854695843111ce20723c0c0a5021a030423a80e701ae2c047d18f9b1a62116c4bf8fa481832c04363800508621e0408680d706ca32fc77d8d750d8e0434a9c88c1000a030426947818d8e00142188365021a035c052859b2a7245ac89a951d13863f6477d8b1908b613323bacb0117e1043608686c781ae35a22fcc0d706ca339476145f5892e3b0a2e7c2990bf60f822c2c00510fe0ea2299c03d1be614ca2bcc457053113e61cf92ea87db5504487435f8b9e3b5216ec5f50bf1094e534839d04a50b1e326937a842723cc5ca8c5082532e7451b84931735035e1b083bd014a0d741af800501ae2664a9c8077042625d42a180d30252060495490f70ece4d04363880b08a64ef43a285810b0a) (ReplayFast.packedGroup 6 0x55c834437b806600e46c343659c2e10ca1b1c06704020c1219cc04d113503060608ae706722b5a060c34d01810cfe841878909a2134c2e08f2e84872cf41218e17048a0564990433585ea3b02188c3111b350c9e78682ff1ea10b6609082ec81a70d241a580d285ab120c242873d24e509f642d848280fb01f464383951999095e1b18b8281df056c94b81f501de12ca129c87f19e10416082823187722dfc6414215953a287c2708aa483ef3ee467f41ed8506269a0dcc33503722aec2488ce2837312342498a9a835f133c01541a3995632cc270918e829719ac77241059e0e3ac474c80871e11040e5c0883302062a4c2708b9082070e6c64640ab9036052a03ec8331715014e31e95c480a306e40d781f480170144029800b013a10b463040538016014c061802280a7014c028836501b101ce09488c703c9014e005803b00a6041403e8073036242fa039c00b00a6041468b805106ca239c217810300e60bbc10782ef21c2230417789c105da49540558e3480e7040c005803b020a345c0f081df00a20d940398427085e019493186c523521cf469e887b21c209f452d897d26f5040e005803b020a345c028836511ce01cc213842f02063b446d988c0820707840ef8943235212cc7668ed10206147c4964103a6f602c667785d880a7002c039803b0206014c47c86650fb1014e005805106ca10bc01d8053016243848378731018634f2058c00b0186002c01d89171a2e014c081805106ca01cc213842f01620bbc06481a314f212240c7873124a5068e028800b06ca0bbc460803b00fa015468b88e7197e109c21789c128fa0bac176837b264e0b6449d40b1a4c61b14397835d218a0bba039c0b11161014e0298051085e36ca029c051085e3b440058103084e00ec46081a30162014c03941a380a2002c213842f007622c40d18942839f247c249914680e701cc05d41a39da2230493190a9176d040e0f481030f8d048e36e8508822f1914730407787de3b12029c1231285014602880c30015014603b842b00a24384005805306ca11942568c2d1391014e03b842b00a24384005803b00fa01541b2845912da3162028c00b007601f402880551162008c03b842b0842045c10a86c506ca0ea42c282b508b20a440d1805305aa319c7fa945317e63fc47f584771fd9068e005803b022e01dc1b283ff067d045e005803b00fa015403b842b06c20d94580862f1f4608c485f8459185a25b428540e98e7a27b203bc00b0186073c005803b00fa045c03b835d1d7a42fc1b283df00a2015402b806501d20f644ca873109120b5413e40e9851a0ad4317881901d2068c71441cf801600ec03b835d022e0d9434b8ebd07be01f4028805500ae0274032843109b6073c1eb83d9132a07dc0ee872d0e62122412b81ed28ca517c4f780cd01f61e1c82d90d3109643d48e78275189e0e141a488a083db3e9c7d083eb02dd073e005803b00fa0d7434b83df00aa3b0c1cf862f28ca517c62a84931d99045e03b835d16023694005803b00fa01540288d1706ca0ea415a827f05220a34173862f1fea2f245f3811717b101de00580c300ee002c01d88b100fa015419383cb039e21d439783d8839f002c03b80050046345c01d807d064e0f2c06490bf0862073c1b290f700aa0f0414b837b07aa07b418e840724aa0b841be874504a61a7c29284fb9a0e13a2129c6910046169c42d825301d205bc71942539a16094c4be8a6483db0c9c005803b03da01f20e7d0f700aa0a443108613134e506420382e1002e17143988739039d101e66e82ec8797002c01d88b11a2e01f402a8077064e0e7c1e58365000a101c21843cb8796413c43a4407801600ec03e832707560154028828d056a0e7c45880230f66345c00283c107a6020453c849706d2101a24bc2ed2a82244a203c00b007601f402a8d24864f0d8402940778016030c1e0800b0076008c4588d1700fa1ecc02a8da500ee0c9c43a872f0e7a0f641cf891287d72a642e48a65073a0cd655f8d1b091e339a0f6c05521ee349203bcda503da002c01d807d1162345c06490bf06ca0fac14b837b07aa0cd418e8297174a015402483c11d8a01dc92a82e106fa1d14203845d11461a441f7440792da561c34983ef91a2389203bcec707820c3448995af07ea0a7c3fc87b11daa01dc74a43359b4a002c01d807d21ee01546b9833486f7002c01d807d1a2e22c41e087c707ba1cbc398941910f60dec176858101290fae02a805706870a4422f892683db3694005803b00fa014401188b10f66345c1e0828d07a20eac1cf87c701020d941e9805500a20ad402b843106860bb40f6857b0b0229e431f434380aa015c6b9892708ba268219ac8c109d23b4217dc7ab09aa109426c4121824231d213ec27d1031095e7d88f9904ae05ba166cfc11ed23e0c0438fc684bb11a424482d880a7002c01d807d00aa014c458832d0d5a2d8a118c0c900150856005803b0e7a198c69e42138ebe1a42106d40f0795066e5718133158505d61d581ca82672b64a388ae8824b0a6466f829c815702ac074410d9c623cdc17d8ee281cf46ac86540d7ab6219dc092812115ea0ba2069c335160d03061a48337179502967288fab05f63e42040c3bd07a20e7c4aa40778b5a08c2005c0a50102256c0058081014a034c06b400b81820204005803f085a)))) (q (q (ReplayFast.packedGroup 6 0x234668987bd0af60dca367c6cf09d11f263e4880c8fcf1f9c97a8a0906b5225e15a81e903de267a0e1c1e903c2070a144c897051108e61378360831318841d9835b208e08e411d80170dbe474c0c4437783ce0ddc19748c7856e1ef415a873d0e721a9408e89589173528c76648b7ab1a008a1afcd3106bd22d69b0813b0f66047419742898f7a0ad40f782890d4912362468493150922c62488ca2915b247c59384911681202e2cc880a914706e43448a98913727f43a687571a39037606e88b69133123451a487b8cda1352428c06f05cd06d60da81ab03e91bc62748d730de24a5a420c7cf087120de20684e890670f8c1f490168feb13a43fa8530902f242c8b5480f9e2a110e3fb8689196633fc552844319ad20363d9832e9017020c25147f7996a340466c8443154d1fd631084c9082626d400b47e186fe00aa3e7d16b0b6e10ca3e0c7c123c5016e02d8aae871744dc65a838b19251f1e58f8bfc8f7f1cbc3c34507a10623020c1c1830a0d1e3e2e48cd0833b2ff40ce8be08f0f1cdc39e83708eeb311c5528cff1a4e33ea378c6f116d11c460e5910926951bc699390ca8dc3184c20985bb1212005a093c127193d1b1e5b493c9219514962928b9e8d77188c34846ad9c2637dc7088df9010e385234fd0a901551a7678682f99ea20be4773467994ca28f42488b928cdb1cdc39e873f06e10c0e7858f43060638ca335d4571871170663d8ca706aa17021c7c38f1551143636e850c8cc720dc9df858a8c5f03c4407460d931203d407b8d7e8a7b37f47d880f31b510f66406860486a32cd41a3918e814b187432f861d014909561a883d8814b0954052876320f212b6506829884ab14f41358b0104aa14f421186410c1a0a34256460d814a1d8c851847f0c8228ec3174315862a19822f5c7d10cc114f61ef80a48a6b2f1c19b8ae288fb3ffc80186ef1ff909c652c8a5308fa28aa00fc209003d029629a80a50a7a09c4580453d8a6a1d9413880a50cc656b406045358bba14d40528b010ba619642cd865708fe008c86281df0c1a030229ac5dd04aa02940608e4909d1127e5298a4b14b222cc524449994a628ac52c85351491029630e80a50cbd0c4e525921114a507565258a530f9e2962052c5dd03aa0e24052849908fe0c4c25984730a1e307c24f8a4a8627177412a842312ae175c0ea80a5093211fc011828d019202e40638c1f0a7a13a43d5831309b21d7445e90790cd50dee34e85ea83ab075414e4315a0f24ef2188c66d062a28ca0eacef709320c4421180c7017203244ab847f004607546da8dbd1b4636dc27484b70f56429c26c876d20be1fe41bd90e683ab190424c8311084618bc2eb85d301ee13a406380b9019212644ab907b014a11fc01187ab09b2075422e8c07137d19ae23f8023145a1f420eac0c920f611fc01184690cd61f442c585fd0cc20a1c0ea90cb117d19ae33a84a50e2214c2317cf9b1b4e3d7c7d48f991f423e7401990e70ff21ff43b6886b268e18147cf86f108ba3e92052c65f0d7a1774052839f0eca175c23f80230cc21f4486281df03c2108c03190750c5e0a96152846c8c5f11fc01180b9018e00ac6e084e8895b3bc42568f008c2b00dc87f45f98bd243fa04dc1ef013517664dc8aa08aa317642a88b1a8bb30d341a28cc48b7b26cc2394551868e2d0a069c20903fe2842060c0d3018114f67798eaf1dee3a5c0438ef48933187426d87e104ab095432f43cb8796284a12ac25507be2c042ec841f04aa1d8c2b185d303be156c4ab90a30cc2135c3168499048e41a400c832b08c61f7224cc7630ab6428c23183df0c82115429e8f6d1fe23fac7f68dff093114f6231847f0666293c2a8853d079616f4270893d17c5176612a9231014a09541ef856303be255c6338365065902962eb82550ec626b44ab88e520f247ec23f80230fa210cc0528d231a920104820894b0036235a052c255135a48c41b2831108fe008c3e8876320de077c4ab83df014a135419985ce814b19d43408a3b0149173e5fc8adf09c230021a8c351069e30ba1a8ca1b06a2289a2e0cc7b162914f652b8a1309c22942261c9f3051a0e0a188c3111f4636ec7b6804b0985133e143858a89873f9c7fd89911fe10f2e56d82c515a909562618efb16024ed40ee86bd07123af43b286970ba6175c23f802312ae41ec91c887920f218b43e882551c2e41a4123843302ae006485f86810fba133c768809d08b2118c2868bfd0796371452780f7091e14f46e54255960256b412a80c08b7b2fa41628bbc84ab277c12a45a784b636622c2c0c7008d130e2e988c1185a161420f84c28b0b30b4460847f004610cc20a858508da11cc1998243067e4b0491c8d6d0fa9161606380b900560ccc4fb92c08af3008440b44ad895a180a2afc8b515262c841c68b1280fb20cc03e45519afa3e820c7c01b031d150e6dc81611cd114ce47f8bb88a4b13845cc4327864e3bea28ec9511d89146e96083328a173a5c77988cf1df109567d18dad04aa3d92267cd9b1df6096c76840e1891203848e044c38666498c5ba43338666363460f44b39afa130c7d044ad8bd23aba23dc90b0b150c461888efa880f31bc638847b18d10fbe2cf913487d7269c19643d99426295c1a98a4a87972b8c5738ac326fa2b821dcc5b91a5d063e00c818f12410ca64d38328872b) (ReplayFast.packedGroup 6 0x252c6a38bb686f7017c311837906ae184c011859b01623b44460888b0baa005c34882951d8a0dec09c92a324461b3a3dbd3110d921b3e76688a31db10dee46080471296008414282e7103502c6011805f0baa188c1bc8357002e184c132824d0b360cc4058839f075604e4023837b0cf60b9c01089bb129623046ff437b82721a446c8899d137502c634885c70d9e4a8c10787310f6e495490a850f086607941bd88c1287210340588e9f1e863c646cc8ded0b322cba1bdcdff0eea29bc1bd8aa08f6f1edc0e1912f05764c423dbc69126c231cc035d311053e1b2435088a31d523c940358da08f1f1a4434e46cf852a008c00b859b0272011c36785ef050a0b949e888c11bfe25ac71a46cf8272011c01180170c26166c36788fd21520b9c01089bb1bfe30dc46046cf8d22008c445867b118237fc468438785ce02aa1bbc5ef06ee0b841c3464f85c21f222d9d2eb0fad132626484e8891b1234545437980be0de421186230ed2166c274836104ca17541ad86cf07821abc4c29296899339c41ad437986c2563402f862304ca132414786130b661da42cd835b06f20e941ad87690046193c865831b10f616ba327cd730b5d0de6011859b134e0ecc1bb864f06f20b8440e89d28c9f008c2ea86de8b67166c15b85b306b603e41b984328993563431186910992017c132835b052a17cc2cd80f90b5f23048d28ed08993017c132835b052a17cc2cd86c9049a03e421988d7009223046ff84c889f703fc97580991591132e37e870112811316262900489933c74262c8a51b350c161ad84fb0d9d0ace1bf8c76818b3b1c2518d8e80ff313488a904280bf031402f90f70526430403f427196fa0c6406d407f818a017c8fa90f7051e0eb41cf807f0bfe0acc9548b7d0a1e09c45aa81fb03ca2ffc5e98c03026216bc3a88c0084e3284c52c896b14ae28ac1388a48856710e421a84e71a2509c60fc87490b5d07fe97989150566308203fc26f21c210d42738d0f1215017eac680c500be0eb41d5807f03fe0a3c21a843906ba08d45be83191c2e45fc09c8691264634649bd4235906e05ba10dc1311c6507fe03f80c500be0eb41d5839f07120cc445c843909b610d441b85ff03fe30342ff81ff13fa2ff410d823503f609c434494bf0b062d0459385c90c4e193a138cd1b168a338c0338304846b27f44c68a9515761724313955484372b3c51e8ba706c62e4a0ffc89b03fe086c10485551092211c3ca8871046a09c42c18b1084e308245cb8b7b175108d64898c15257e2f6a0ffc23503fe3e4c42488470f1e1e5444488710d322d242c18baa83ff226c4c681ff0f1e45dca0a8a10846b066c52f8271299e505442488470f2a222486688710d322d7c5fb8c7f27f603c455640dba9922eda03fc0c500be22dc1d583d107a60a3c14983bd06ae09bc21a8439121601842e1837322fe263c26484c5027201fc0238621046a11ac57580db195910565208ac128e22a0a02fd58d00be03140648439086a188c09c869110a20c0a0ffca591582290c55f878f03fd017e2658439086a017c31180ff018a0ef41988865192e083c89784e9082a011c3db491780ce41c2432c43909b610d434884e9081a2a640dc88a302520e74a968fbb1b8603dc55048518c461a44274840d0372228c0f2812902620e7473c423589d2104c00b84c50c46116c2988d5f046909c61388a1281cf4a5c07384fa86e321941b847f5a6d6370417347af8f7a370438dc6a50569132e02f86230d220c0a12fc20f110d08d634887f510a214c210dc99b144d06ae7448e7b1c8e38fc72c8e830b5a164c15087ae80bf031402f829508d6026421a821b03561c6a10dc4e9087106ae10d813881cb08d4015405f8c4603fc06283bd086a10e409c92a3041e06ac9b0872f0e5a017c34884e9098a132c209840d036a005c072868324aa2cfc639802d06ae0c645be816f1d3e293c7668d9901e2386470a8e1d0b22097a0ffc1ff0aa9244e60a8c0d0a2e2d72485c35713c524161c994fe91a3236c34e472989ba138c5794189a1760aea062c6230d2223443948623116e03141b084350872139c147829304de44fc96f89730b86018419080170e76011c0c488bb842214ac45d473ba73604e4994873b0d0523463108729051e234406241af851e0a4c295845b0766474c35281ae91a345fc21c84e7086a44fc13788d091ab2ccc50f82d1231d1ca61b0826f0d761ca204ac21101291ca648280c9018a2414108872911aa0a52482d047120704e405548d58be6025629581c922120252394d44506c11a3e6e08016855f08c47624239806600e46c1422580121ca2062c0c5044a10e446a85f314e610d2112c0c511aa0abc11c40c591e210d431183610ed2188446a85f305220a3c112826f25c2170c4b992df0d1e005c4e986db018a4c42478c361288a09ba062d361015502d605a80c50055235646a80c904722354311829311e210d44b988fd82721a4405548f1a88a23c21f6c3ed0d25235608586bb11a923c621a917f21b244fc3ea878891ab23541b0826f11c351148d248d58872136c19888d51d9a23842878ab511d7377c472c0f31b1d2386766903f21fa3b4c76383fb10061e146ef8eab1b1e23c471248d5852a10e409c9361035206cc1b0826f045216a4a2288d511a6277246ac8370869234e490831f15ed)) (q (ReplayFast.packedGroup 6 0x1a3a0c5c3770346011c005807900ea119c0c583ab04bd062e029804706be116c311800b06ee0d5c1de81a300f201d4131807b03160a3c1e9839f124e245423386911376530c07a80708317008c87b818a86ef011c03d802300a60d7c00582630c42184c1ad89a70b8a005c3118691034601e403a84c906ee032445d437780f6008c00b86210c26269c03c807506fe1cb42ab837707820a4422f82b7234a249a1e0c3c108d50dde147837707650f0614a84fb013222543d982e32b950dfe03d80230782274c48485ef076602aa0c5c45b0c4213a429889bd002e12940c541a3808e0d7c005807900f6008c1bf8139254647d496793610e5e068a1bfc047001601e413186130c4201ec01182fa86e71da4274878709b10d9e2c98d5c86bf014c218403d807a4e1c967811d0d050bee1ad89a711690be606e848883470bec274418582621a8ca5a4053808e1094023807b030a17b439e80470016098c31080530b7612a413a40538d76014a0c5c18b0a19014e0c2804700ae014c023800b001a3b4446090e1034509d603c8cdb04a70a0438d4185808e01ec0c241f7805603744f34189891a2a320c2c6230d2206120b7c16f11b60b24a1c4185808e002c0fb90e1031201e401180570c46094c0f28185118250e4206827519de228c5508c4305923b6213ac3bd0606530c1e986e0830b0d5c87083bd1c6a270479d81850262242409483d307aa03244434185a1c238d44e0813105d20bac0c2839f060604a412f92a305221742129c04702724d849c383ab25460474466836683ef06240d1c35b008e002c131824d0c46188430980f90b5e44348d282571da23b1c76a8ed91d8a1ad41498e950b5a0d7a0c4c0470016098c15b828f0046224c13f8079112a188c0d190e10b420d5c397862109520624460857b1e1a0ba417c41a3808e002c13182bb056e0a3c13f8079112a1b2401185ff06b62ddc0c485bf116a325c118880e822707dc0d141038c7a03fc062c7390c720a5427d84850fae0b9406e40ad80f21ebc6e0828119b502560f0906e80f701ec005407d94d22efc60982c914b101ae821868900bf1bec296405b8f7a474c38d4047ab1a017c035805b008e01f406491f50c460d8413291af0d221cc415b80c480fb14ac0648613051e025429182810846094a023c047051e0a4c309802300be016c311806b0b36108c09c807d0ece0e7c954845b0a3e02b41ae916b2a3a1b8c4e940ad84ca0d5c49386911376268c7a181e51c6652d40988689174101f614786130b360d6c1b089a704ca17541c68016808f017c02d862300d6011c14a845f018e43dc2cd842306b60d8412b8265166e0a248d24047852201ac87b86130046017c311859b06b61a4409c8361134e011c13285d5002e193c1188f1501de2acc552405b80b64434035405bab1a188c34880230c4601ac02f859b0b8e0cc43e782650baa02b4148829321ee184c23380b9018e117c00b84330ab615741b9837b08061d1c396873103ba078413a838520d63b147668ed10abe044c03e810309c2124402d40ad80d6438402f806b0c461f3c2ea82650046166c056828f0c26005c1bf855b0e5e0e361d9837706b50dfe21987cf0baa09942cd9341008e0dcc062d1a521fa3b3475580c51bbd0dce15b871b06e61cf425440018ef60002062c083018909d698e9043080a32ea056c05f00d61f3c2ea82650046166c14a85f30b1602b4235855b0aba1cb439881dd03c20aec9759571070502b6035805f0c461f3c14a827504ca17fc198850f08b60dfc05691a51d8a3b346ef88e5062102b63a39201090e08c407787f7146e02b453e437f852a17cc3e785d50046166c2c5824d0bfe41bc0f08139008e0dfc8d282571d890dfe21982950046171c140827f05760dec118862500a60dfc077804909890e1e0f0856086ff068c058938b03ee3b14328837e83ef085446a82d103ed0dfe1c68c8e81631494565406b80d6030c03580c900d60a4c148805f06fe45648b585b7016210ca1bfc06b00be188c1bf80c70172184c14980ff0b360d5c2ea8017070e108c274888b1b821eac26c90410d221a7a1c3c0ff06f604e434888c11c6a0794098812906050dfe035862300be0a4c07f82910b361da41ad8361078209942ea86130172031c00b89a70512193c3d9832f05c61f8424b437b9116252a035d58d00d50de620a8ab882df24c4aab872915f103be306853c81631bc41ae406b80be02c4311806b22d608ac2da88e70b3654748ac842306f2171c26d83bd06620d7427492971ae62da425390cb073e42ac1ea80ef02de4ee4388416f804604e402380dd02de070c54c81b911461b0478a888d073a213433c8a65239e22620b7c16f0605070e7668e9f04a23662058c05f0f9e01ae01183790c46017c1ab82650baa1a44058842309d201ac1cf83ab0272005c6e082e7176e1a4450389ba80d713a421184db0046166c2e385ff052a17cc2c5888b1b820dec95187470e6201ac92a857d05b642a420b81e50eea359c203406ba5461cb410784e90d22008c173868303864d8403587b68387011c0e1912f1852221a035c69126c201aa1bdc023052a17cc2c58dc10272011c1bd82850f5600ac26c837f097d0dee09c8691070d02c61bc86230d22017c2ea83570046166c309801701623b44460888b06f60e7c1d58139008e) (q (ReplayFast.packedGroup 6 0x19e42498a65113219e2108c4931139072688181998272095a0bec17d0391026e3d3813a80e706642308465083a026c03992a9010e084412b407388ae118401184e900e6095c1ae80ab01cf039c27441059602041204dc19908561194230809b21ee097c108d3330272046c10881c884bf021c311802321a20414097825e820b12cc4b583111cc9026e0cc841d004613a404d8073a666140408c8dc100e6136204dc19909d2115c2008429083a10ac232809b05121884309802306ae0ef414a826f015604143fa8d6b24aa0df44ae887d06e10a260d5819881370664215808708c24344232862309b6008c12f812f0135081608c84d8833318843118047040a0664144800b035e2c045d98f0283330814023819902724d8406483810a56148c8d78cf10e621224157c425084609ca0ccc205008e0664144d1030271066610282890c461da4023851d117e08dc08e8f0300d6228c1e181990c7a2152144c047004604bc0d1851c84eb27bca2f82c928c909a67cd8dfb1ef2369c7d5880b1f410816023825682c7058c0b28d8881a70814069423f8af61aa40ab40df81be08fc39e887484bf46945c2425784ae097c4b88e2a84bf0bfc17e8e3a84af1464777412f960204bc826423d8e5e19b211bcef71e860bfc78541f7a26a239c3de41b3801609820d7c261226a0cca0d2c8e9087104be0d2925b29a204bc39b873d0be6176c4e941ab885210ac13941a5a4b608cc140826b065a01e43d941a39c86410a0ccca0f29a1062e09082e6830703e493189730afd05c6786950f1c69055624184850e620e1a089c40f0c72120a077c2d12999036e6c880db2646272ca6140b196b22d7426e8b568137095c07789be810f00f41b0406f8906121402c957a807b062c02384010c26188c230846508ae008c2d185ff251a00f41c4828f010e09a421485d5002e01bc8d28ecd059a0d6c221809b05aa4f3c159406f8e361ebc15b806f0e62156c4608182810f4a34200826f085602c464e8ecd059a021c35a8cff154a12442498cd719f6069424140b184de0194126833106b603e41448154807b011c0c5928d08c2119401e90d1022606640b88429016105c6137842b016332447668129125a02c2089c04708ca00f423090d103164a3420086130b46068c1348429207e0d6c18680f9022605c20d1c295251a008c137835b234a269c14082750f66572c1718d148317238401e9047176d060e6ff85d91e9505c66c0896b1c82362c3a08e8082ab017c821931d00d632ec3a484e1205205c47c68f77204a40dc32682010f69021e7e28f671f02021c7df410598b608f4427410381ea227a062cca9089e304a01ec3610c26011c01e80230b46099402282fa807b011c0228b3f008e140401e86130c46011401185a302760464062842b083a09bc11485a906e608a42d48139036606a49b0802309ce0d6c4d382330476234c39d858a818b011c022813b003600f409c85a30a020a3c30984570046443406291a50206098c17d4103886e09bc96f908316d9031624388c704c608dc21b858b018a106a01ec0470a0200f43098623008e119422b84610b460114011813902764d84825811b263607241088103083a0dca081c139008a04ec08d81c9042241249b0810304de108476889431181040e13184370b86162c062913f090e41ac988873905c900f6311804708ca115c23085a30a02040c1378139209246943f2803d0575040e11485a904c60a5402281390276060c82488f90422469413f838b0c1a176478740c58d4e055205fc11f1285014e2ad89930ab9011e0238053015b09a400540738d56005a029c6230d22011c0058047015a062c062800d034601ec39892a31d9a014c954807280a7011c056818b018a003476c86210c46014c03d81f700ea01e4766845b08ce287408190f7114502b6023800b031618ec023807b0046005c333805304c618840568623018a09341ab843124aa1cc4951813909d243dc9548293051e116c4938105137603d43568deb1be237a405f8ddc820b3a7c0d5821d298642a47938f311e7e3c6475b88330f590316023800b008e03140c5810503ee188403d802300a6188c03c835b0fce49e43d993cf2a810316023800b020a062c006804700a607dc1a1804700a6062c08281af0862003476c807900ea07dc310873100f6008c31185ff08d6097c8d780c504ae110a062c73d0c72031442d828f0719097e7668ed91146111c18241f784c62e320d7c04700a610c4005810503160034766807900ea098c26d846708b6143c31085ed0e7201ec3118331143a040c14a863f012242945d7852b0ab20abc1428306820b06bc023800b04c609d4010807900ea18840c5807b004618dc31e863b0bda014c311810508be2bac9de84ab195d04162358291052603248e98231020a3c2a01ec7390e7a00f20d7c0530862097c2ac80470016098c13a8621031601ec011863708ce01e403a8623035e07da12fc0530862011c00582630c42062c03d80230c6e02b427441f780421cf414a82b1162e0d6a0c5c04700f6008c029835f0016098c1bb818b255207dc05c837e83ef011c1af83770316002c1ab81a300f201d4131807b00a6188c1e083d3073e0ef448a89eb2552008c274825f03ee2edc99182c729850f0603d802308d64aa414a809906ff336c274825f937a) (ReplayFast.packedGroup 6 0x22a46cb4103a4c62712073c2330d91021e206827c810706246528493116101be0d4813480d746044e882b6807b188c01e4047867a2c5201ec691008e020c01e8ed91d8617d417a8045167e3b0201ec38b007a011c041928b0c3a115c14783890bfe01bc035810907be0af4108406b9e0601ac1ef82bd1145020e1c5808721fa011c149828f1d9a3b6476185f505ea377c7558ec71d82020c9a784a3032223646c74087810e011c30e838b05260a3c2ff806f01ce04241d5839f07be04a47a8810322fe09d4661816e8207097c54c81b913fa0d344568289123e152c2a381028253228c8bf8275198605bc6f78f1d1d72166475240e780de021c023861d07160a3c1c485ff1e0601ac023838b007a3bec30e828f00460f7c3098621114645fc0b78cc3081a08f41e093cf00f21b12037c0470c3a0e2c1498ef71e8604241d5839f07be01bc5e840878716011c0948ec31db23b3404382930712377c0738b0d196504a6043838b008e187414783890bfe01ac0848f0280d701ac8bf84428213008c09781a281cf136c35986b71daa0b5421788e4810f011c1c583df073e0eac01e82af0c3a0a4c14784e9045e021c8bf813907be17d413a8bd103ca26ec094813101ea374a043c139030501be03782f511b23b92037c06f282e0de2037c34d0d12505c51440478d2201bc30e804708ae168c1c5803d051e008c04383ab073e438409c80e7251a07fc46094390212530c5db82110c9a184c20093cf04fa0dec9914109a19604220ffcc9d1e7608448bf886e81cf01bc30e808721c20e2c1d5803d02720f4c1e88357073e0ef4147826304ca07fc21b890b22fe039a037c6910c3a011c214838b007a10ac13782290b52107422b808707560e7c1ab83d107a601bc0ff820d0272039a106c4612551072e1d58138807b188c005803c82fb0adc07cc3a91d99036e766809b8b4e3bda01ec0db007a166c04d838b051e008c07c83df039608340fb916b22b21f3c0be83a90b6e115c49685cf1939083614786590cae0f542b1949303ba078c1d9890913e5072e2cd81af0c1e072c1ea40f981b600f42cd809b07160a4c2ff861d0c26456447381af229a0bec61680f88397195c32c859b049e0ccc48483b91562269c52a832a830708445e840db871600f4011828f0136036c21784290b360a4c0fb818307be0ea41d18b0104d1060e01e802307160a3c04d80db0b3610bc473915903ee184c21484db035e0a4c14785ff01f20ea458090f904d103e601183ab073e126425980c1041a0faa06dc42f0852166c30785d30cb2195c05283b91562060c8c081ef14e900f6005803c815f02bc766403d8716036c1d283b10756026c13082930bfe2c04259803c81b7188c04d838b04c20a4c06d8b0106f9036e04d83df01b6026c1c582610526072a06dc5ff07160a4c04d8261073e0f7c26d84990966030406d841d045e278206dc38b0526026c2ff839f07be098426d84990c3a10d411a94171d9900f652c8a491426295c52586890d9a00f204dc38b0c3a101c06d914d010e0eac30e809b010d039e10894c281370e2c1fe861d080e036c81c842921c20e7c20f84570b46002c149828f0bfe0d740fb915901f2026c5a740db8716237c30e838b080e1a441fe838b0c3a118404392a90272002c149835d01ce10dc06d8b7d0395036e00590d901b5039e95484570016107407380db81b62eda203c3ad0e12021a202c9a329850ff630e804687ab1d8c30b86e90ba60ff21c5c62307150f0613592df08650b9601082e505150e8e115916a87171a441c5438d8e921bca1c5c61d002d0e0610391a101f50dfe09d92cf04090df62598a4e81230ab4048433b99ae2a942488cfe859b095c9a588be83d70b3419d410583d60412037c71900dd0dde36d84c286e70e8c2e543718e3a224a1afc07b2b190d0e113896e865b008c23f89d680531d5c01443078ae6252a0ecc73d13e9072628a81d8834b088c4c14183844e261a082c1dd0cc901ce07f8890807b0e6437a4017802e002c0398621007a11940d2403d802e188401e810500e643840cc861306ba04e40b888c10156060c3639082820b00f431180170016021c09c8104807b07242008073002e002c310817d221a00f417dc087035e072e6168dff149d07260398017001621020bec4610349026e5a8807d1bfe126451f82c314c100f61de820f0659005e04d813900e6005c870803c802f0bec04d813900e6008c0be8465052a184c20085a304ae05c40558357118242a4084841f0842104c4858017050219ec4a5417d813604e401ec03d04ad026e17d84650392072c03993c50802008c280813b003604740be820f01360d6c84183068137026c0e5430791821a7217dc2fb008e0324063830485f70bec023819885f7011c3108623039211ac2f8807300464f14881904b0ed20c1c46082fb117d0c1e023830684234dec10889b6865b41243d481ca85f744ac427887a83930bec230804703910bee17d8079007a0c4604d8256860f01cc19342fb88ce0a5401e862308c201cc01182fb04d6005c183910d03310c1e18384330ed24b8446088bf081a21f448443079bfe319477d430584ae4d7445f42fb8baa10d42e1826e85ab2a1c2828a1e859b0d4c57d42c788220be2069c0d30aa905b63a9816c85670d542ba4289923e2a04587425f94ca))))) (q (q (q (ReplayFast.packedGroup 6 0x46449418c3d012a30fa1b1c461061f31146238af1069a2bc41b18c4306be29843cc91cf109621dc42488890926150462384f1176a172418787270d8513c66218af1188e15847d0436386be2984623876707be168c61e8363176a0d5c60c90e1236646bc26d8c4909e22d922d1c767188e46cc9cd91af189231041858b648a832bc41af8a61059e2ed462385411886124c2b086971d7a312420c8b648ac30d5c4928c188a830d7c53083df21ee47d41ab839f16ca30641558c2689971a240988e3a84df171c137444f8a822cc221bc403086d0ffe287851f23f23102195d43319fd0906311842d0482042c01182650b3e4a04200829d075a0734385895f0a49090619582410e160a72195c6190995090623780d9047618cc3f1423b81b21d742b741ab8ebe14a412085290c4608ec3af83ff0ab61a4c2b081df03ba46f409c873303c247ac8d9953100461b9420e8401039a10ac0d5844f12be00aa0d5c6930cee0cac826841d0d2619dc09c842b1e0218d477f86450c0a21a43b781af0356191438f8d451ccd0e1e1c38d3a8477188c29491b30ebe1c5c387823b179e168c1a8835b1399168e8de8138847708ec294875f048310a42ad423b8a521d7c1ff91eb004625a429f91310e1e46cc32e855b083a1714120823b075236922d0c0f1114d16463af9567247d160e09c8e2a821f043c3d44413821e104a253c10f094d0c76087831c87d7043c1f543ed821e0fb21bcc10f06f1062e087818a8aff043c40b44cb821e132a0dac10f036915be0878b72835b043c0d64533821e14ca16cc10f05b1063e087818e8243043c0904051821e014216ec10f05b9135e0878920897f043c48a44bb821e1e32044c10f011112ae08789108943043c487445b821e241a1f3c10f0fb10f3608786d28787043c3a241f5821e07d21dfc07b223d0e8e08783a2877b1ac4106416382c6371217ec73711f5094e0fc87da8023004412942f1874a09fc14b42538042094a172cbd125ae18d2152c03d23950a1e22c829884df09340058b7c81c318c443f80e083fb165c3dc8110834303fc2c5828b0db60b920a7c0a507510456025856e814f0bc417e8e2680b709fc02d4085a4061fb443887f30fd21e843f5874f03fa0ed429b91f90d9606848db84f504b242b401a83e7010a423c334811518c6219c4028829261a128406780a70976053c42b876b0c56254a114c2d1240507c61da83bb186107ae1a6943483c709fc1438ce0808f07ac0238b2a821f12fc0878d370b5208a41e183bd03c609bc03d91a483c712fc69b83c3077a306a087cd37077e043c23f85dd0799043e152842d1a6e07c439a81e30e7e0f0c1de841f0852135c6a8810f20de356a1e6c3c3054a078c21484aa877f0a9421683cc85230a4422d42a598c202744b0803d18c202741df83c305490e562dc839481bb0374242457d847a30da19fc33f1a2515d699d846e8adf0944ac2456398762fac1608a908abf192c87f43e587ca214a018ce3300623662187c751061d156603382cb1a09155e39c845d2afa4ef2183c581060d15562cb908e858f00cc6a1401d803a0b1a27dc58909f504160f481048123016404840b380f602ca12ec1e904b900a6104802881030eac04041af849a06ba2a5c01511690c1e2c48306858f003c16345498692160a27dc57b09f514f6294910a852b162c22685fc85230a74148829489bb315426e8bc51812194c5ea452d8bb62322148c07b0521119e233802685230a440854525901a0d6a291c24d0015146669183428743080c1cb8cb90741040608091650a91143614e8c79053108962c982248a0b01ec01e4225844a4c4a27dc6a7136907160f481e1038913ce0f7832b13a113263d58292898f2284262c34d14090ca689a8cbf0651130e5c480ef146512fe23d87430e6a198223ec47d1fc63f7c3758fe086d70d7c01e433981920daa08dcd931de60ce4781406f823601ba094c12916e10e36287838c84f70024024827b053e091a190c7370e5e23fc19044ab877a35441d485631859129e3df84d08947099c0054499851a41921bfc37f13c1125e2cb8824891b1d941b0447b88fe00f2238c5970c8a483a117ce491c2e08ba230c66b068e0d1457c435186a22c34619445fa82a138ca91445b807a0a7222bc20701f5113e1ad885f06c10e8e1d181f4836709340d944439086378220dc5730ade4c02209c75d0b3a1bf430586570eee11ea04ac4130129105e3ae90a2882b080c270869b06a634b204ac4e7081a488c04a848888271034208c7310e7a139ca404027a38e009a207c40f0eae532a207cc0b0ea23032013c00b0215005600a80270275101e0068ec287fb1cc45b7426384c6002a18ec745063a2452095c1e902550c86190824487d71b2431e89c687ab0eac14e43c188ca118c38b43b988ca2eb2068c0d11e550e8e26389ae809f013c6d5438b90c6431a1bec6230fc611c2144c5e905110dee683908886f32434139433d89fa11a217dd40b1eb90b564fd90de855f088c030802a854315bc4714293847a1362144c5951a9909d675b8e9f05423b32127c24f1eb216547ad424f8b22163c7ae42358f36258c3ee420d8c861b9a0ffc795106246fc27991e2825707bc09580dc83732f645d882c9149106a61438296831323bc1b2418390c21972097c74d0aa904a64f88cc08213) (ReplayFast.packedGroup 6 0x10f46c98ec3049a38a477d87791ded02d600d92c1049a10f402e80b51dee17d408380f71b25041e08d8ef081af073c45640bb86be235205ac43d1c52108c2fa8ef71df60d7c19e80f702c2287a02ec01b258210f420f84290b72092c2ee85c710fe0d7c0af8a1f1666463c8c88b22805b088c0ef805d005a099c0f780b5024218240f3832306f202ec17382eb0cfe09fc1c28a3124aa035c2ee810f213e38a40ff85f4817702ec62e40b5805a077c13381ef016a041c304810f8bba00f408540b58c1202d44e68119021d02d630480b5002616e40ef81ef03ce00840d28153218a0f5c398849882a700b40f380b5002616e40ef81ef0042069430481191d8638a434882670bba077c94393a314720b44864896a816b00b42ee805d0c12088c05d80b5208238a4761815303ff25ac9d182d11471054e0ef848b0d21043e4e6909f117d00b62dc805d0492054c30481ef03be002c0ff810f02724db42838f031d86364c01680450322378c77880f119d24f4a0ffc5b900ba092419191c10c12077c4e68ec303fe1cc431990c5032d141e18e81388a0700e4a0044fda9ae160a266c7550e9e3472233c03d08ce1332260c49119b107660ec86c4897721fc2d94433a01a1bac80443db8bba002a030c0610bba436c3b2833f96023bea030c5dd21b61d943b1872f0c6611fc030841f067e10041ed80190af10f6e00580230d8a130219fd0db00c2107c3b1872f0c6611fc01193c700862b4a030c5dd0016436c3b287630e5e11fc05284330f12018419f828104fe0ab425d80c9018e086455583db05b112ee2ee800b014a0cfc86d876308661e243b2847f0976130646d8b01096512ee13f89e4867f177486d800b014a16e4219847f0e5a11ec011833f22ae175c340829516d1063e0c78248820308240804495900e4c52220c5e71046204c43584950882144430044718d222ecc09c8e3a88c3118403b441388f641e21f5c037006635ea19ecd932786360a192c34d194d011e2478046863b4a1c34841dba0561bb481641938662280c2ee8b0082cf019c0fc87ef0fe61e543c581db0326059a106c20d128a294a18ad15d0b3a1d7420985ea85430a7414c83a5037e184213ed0510a6109b6281833c84a32da445740ef81de1302113c2511c4105f601082df051504fe1af87092442003484c40e9889209f2065ca99068e020a006c3a7250e19dc17683ad051a0ba40a9801b28fa089c00685a508b206ac07483ff10b6032c10c84ba801b19dc17683ad051a0084385813f05d21c1437f8469062a00341ff831d064a0adc13683a91ad1003633b82ed051a0eb438584690e0a04fc010831502fa089c174815300361b9439e93bd10b645fc2ce82a1001a3b5476384711dad05f633b82ed00421c2c09f83eb02fa4ef48bf80f882fb19dc17483ff064a05f21f5c67705d21c2c09f82ed00421c1437f83eb1d9a00341ff831d064a09b6920826c87d7496c1f593bd063913ce26d850689e311fc01187d081970a7c065863685430d841509264895f1bf438084130afd128633b8d0c88c34b5c68641d183a24d22221c1d124f503b60e880ec886f074442c441583a21e920edc1d103b510360e887728807074442b43ff8e0a1bfc1e143bd94fe3b1a1a1c34315550ebe480853287472edc18c85f486df135c124423f8c6608fc62b80a486c738643238e1a861f002c05242ef86322d1a152c4f320ca0e5211dc59d0942162a10bc4fd074508363a58be5058230d2085c10b09663b0c77b8f010c962a8a0ffc23b0d2107c656894e1095d07163979492832f0d7c177408586be2984042820115e102160428af081f7108c21480e1085e0292042c085186207fc0f88c4706be298407d8c3f032e310c10b82a5176a019ca018797111a07141b78c48838b2314623419781f630fc0f8808518621d94623835f14c215143a984e9032e123c61e8631107a477c5da9335122e171c20189cf13c1065e07d854509d230fc0a48c4703fe50548f98cbd109201942e38831086e478a07dc19710921e5407d4197988e07c40428c3129ba310c271875306be298406595471ae230f42878631081a120c2238c41274a14445b28c49075e18640c18c0681f707c40428c3129ba310c0f880fb239a2ed207dc085186207c4623835f14c2138c13b854916c902160ff81f10c82311c1af8a61078a081c3aa819718861d8c578820d14762ed41e780670fde1fcc3ca878b280630fc04a84e7187a21cca4980cf0a1e2d9407d8d770a3e3124620839b0109065e0f891cd0f322bc4623875506be298410383c503fe07c451d8bb5216a24ac22193552312019c2ac87f3091e30fc28781d7025a1e2c61e80fb081a02740cb9163038a2d92106d1cd03e107fe578834d188d07c657881f106be2984622830f1862311c1a981ff188646f462491a5221a139c61f94f5082907c61878c31188a0d7c530836303e2310c0ffc799041507c65b2836315e207c46248c45061e30c41af8a610dee1fbc10384610b8e311c0d58d7709b6139c0ff8c3e83e331141878c3106be298437b87ed10e21fac10391a503e2311c3a887c50736310c23083bd158a30f404a939b187e310429c869b082a145410691f8877b0d7c53087c518860e6c10387510a3e0ffc6208537077a0962230cc45061e30c41af8a610dee1fbc4448c470ea2)) (q (ReplayFast.packedGroup 6 0xfc407b812d26aa143c28881b719ea111c28d401f86be2a8c3c88795105e212400f853119e905ce9438d0101d632c41af8aa3166605a667f854119da138453b416782a22ccc0758cb106be15141088d57074a059c647850f068a22ca0b3c35f01920eac1d8803d074a32c4680846f191e10ec223845119e903ae67f8b33069a0d7c551817301ea03cc599816902ce33e4a1c821101d64a1c195869106823eac1ab8c7081d72e740a08a3906ae03ac6384167a552059c28f8cf482e72ccc67f835f154605cc8d9928719f250e41088b9d147204e41a68e2901d631c41ab8bff0016019c6c28d8b058213a43e1808481d72ccc1a6875306be2a8c100854d028e094c3ce80eb0f2105ce67f8d010e920d7c5518b3304020cac0b98545255247d40e2851f173a072467a4173966633fc1af8cf9083205cc5ce415d8a2205720b9c03d0a09059e8d991f502cd05a61af8aa301e6002c0b49287147205f20b4c691065636c20b3cd0106162e720aed0fb19e903ae424882f06be2a8c104801f19ea14c46809287173a4e9428981790e42153c0cf80eb0819007e424835f154608248d88447010a0eec066841502e6359468086d9003e2e74287851b21f6358c9128cec828304e451c8e28827b05045ce813d02a34a1c680413d869e2a8c165813d040e019c67c90b50fe61e2c1968381013a50e49aa850f0a220dac2bb8cf482832a8c09e8381078a0b2c1a78cf9216a1fcc76680eb0f4221341da816902ce0e6c36c851703a605749c8413d82822e7409e81d682832a8c1a782cb040e46f4680874f079e1fbc3ca806719fe4434a0184e719d904f604e834f15460b2c10383c502d21d3c1cd947b0fe61fb43f4887106d604f466a939b19ea123428a86cb02a213b209ec34f28f6019c16583b519a605040a3814918e233b4357813c83af0d3c55182cb040e075c82d87f1072e0f220ebcaa30596019c22b81d7044d0e06033834f059633e43ad838103ae50e48c441699546019c658834f0596093468083b513aa2764050809f0c4605a467c90b51d9a03ac0b38143028a1dac4338605001636ba196caa319aa084489441698c46027429481ab08e504f619684e709aa127409e8cf50a3e12942378473089a05a2073c0cd019e02140738cd489db123427a84ed23f108861108ee48a932ecc29b8e3a8a6b23ac76642f9874e44420bec1391b0904fe164808481071cc405c86230e5e2aac0118083090621fc17c8449023a05f414b813f0be9020e397875d0ebe02e43b092871d9a097c0418aab01960e5c7cc813f26ba17d219bc53513d2123c56e83371785150e10780c9221114c6288801e8a5f064423844c384061f0469a448d8a62480a1b1cdcd01e20d8a077c4c301de404223dc6d10ec242da1eec87f10dd07b692c81ed24b50e164fc925a81f7177407d848d20f10b8623d8297232e0a74250847f004617741b0835d0eca0f7443c81dd2b5e14bc37c428b8b020b8414543218d220c5623f80230c361d742e9898b052e0c54319828304750c562a1861b131611fc011829d062a21843ae85dd06420bbc1e183851475150e30d829d1316175c2e9875d0bba150c45e9281070a0d822a1c47f00460dc4319823a89bb17741b042a7854e0d62250c5dd25c60d8218ad28708fe008c09c84a1062902f626e8c0081670564a9c80b301791506273910c8a73504477b4537a9e20792114c2290a6320e48db452f85c206a42104437911210da292c2650bb6282227dc2650a4910ce219900e817f008405f41959a1a065403b44cd8756129a225c29703760a621f2c44b08d90d061a08d5881bf003c06f402f805e18ba070c5dd01c10bf639682fc843b08741f243078d4e0c1a01acb03006900763ac84cc8037006c00e443f8ae613ea082c041020907ce0b081f2852b10fc14a427184e209821d0c59323e10ca66408328844f0d141d041f3844e3892035c63300d5011e688804703e5146e835873923710b660ef81ef05b114662358b3e88271d94209450581920f52253c0c90521126613b8360892b42fc235851889170c0471c4335a7d2516218fcec3066a3b620fac31f055a07d2235c36b00820114220c4410539119e28d93b288834d04239443d88e635e423644218ba62e8a1f5c5e709290376ae1802301b90f5e1f58d97005e379a090c46b08da0484298439d82724a1c97a40978b4a19dc27840359bce00d471640938126025c0fa43858e6257020e2c389073a43dc5d340ff87463a5203dc1e1265d00fe282829d26d200fc12b85a525020bcc01fc421085610b401f807b01fe2cfc08188c1244205c207fc03f085a10ac210807b01fe071496893610272250c46092870f1d071601f842d0856108403d80ff0156169491e8d55094e2304629407b80f6019423390e106b60e2c32f826324c607147158a39250e1a441c280aa838b04e40e2854a870b2cfc03b88d519fe33b432a8cb08333066472642f39c563bbc1798edc86f319dc09f86948647091491c835885d7093400588b8858f16946aa424b883644d20e7c6772481069634b86908333200c3bf82c682c737140b1854282a704e49d18e28824314bc38687070331046e09c8e2882331104404410780c2470202ece2900364b0421e824d00ba140c7618d931de2041c2118ef31dee013407b888e820f006c960805d1de2) (q (ReplayFast.packedGroup 6 0xa342ba40b18b3e0544216808d06d614042148045083e1344ac680b120f602f428c8682817b01142cf842902a2140420f84d1085a5634058836b09e227fa058c02302a2239c7668361073e0eb41d590e1269602f403e858d03723ceca3880b0817b004440680bd1e7505461b585b512ae177a057cf1902a20bac216815d038602bc28082eb011a167c1b5824d044616e41f783230632211496283d306c105760808150815f3b34057842d013505460a88f190a4622e40e1836b02ba093491c83ee82bb093445c80db038638cc0468f4302ba0d620a8cf19049a38cc0a88f3f085a036c0e1808d20d23d0c0aec319281905462e3826f1172098c057414f8516133c1764005800a385c0a7414589f220520a1c35f234905067fa8c8880f7156c03d855c827b424c766412f8ab61574397955e82570d1c595412182f63c02080d369052103f62fa90a1063d03ae09c854881cb255c23f86bd07be280c3b2800b20f256b434b839f066e066c09c8162819b18a40668493020103862ee808d00ba0294030839481872184603408d80ba030c046831d0b3a4a0409c8c52810f160422480868187023402e859d24821a440e686751aee13cc460835b09aa077c87740b38066157a046c08d075a1a42046c59d06f20d6c1b08265011a02e406180c700462034397873d0add02361b08265015a0d6c2ce8379063a414c09c836b2b1e1674348824106fa16141b88011134e203202ec50700b9020e3fc85e9043901cea32945f0926131a02ec08d01c2167405980230106108c02e80730cee1604a44835b0d2214940ef91ba81c3020c2ce80b30046108c02e80730b024f3c217906708520382046c59d0166008c041842300ba01cc2c093cf085e419c214808d291203862c284c909d102362ce80b30046020c211805d00e619dc9e7887f085e419c2148585025613dc244904d080d01ce074852c80bb490407580c90272031c05c80e1011a419c04185dd0166008c2ce86770ce213ec27b904d00e6225c02e80e480e704e477b807301ad03ae046842906d611cc829829a81c302341b58691075a0a5a06bca9904be035c098834d1c510236348808d01c2020c2ee859d0e060fb2046c0e120ce10a4211836b0166008c2ce80eb08da0234063828309921a4429484e881d70384346933a81c310bc83384290106108c1b580b300461674075847308d216043398677011a0a346a784530a12031c0f381e92a2a2baa047c5031c59020e06c836b0ba610a421780b3004649042c08677010608fc42e823a810703f4211808301c2490433b8429011e11a4239828d0942353a041d2410b0219dc2118429011e10bc07e846908e6020c22384bb0c6209741bb4083851a020c6a740fda0a60b82047c0b3004616742118691095e03f48d9875f0a5211a4239808f025e430ca8e88e7197e16d41ff8120825f02cc01184af085e255c1e684210cc219dc1b0823e81fb02cc01184af01fa16d44ab90c281fb02cc01184af085e03643ae83cd0842428c33a867701fa0d7459c84e8824306343af838708a503f62bd80a5047e255c15240eb8baa26aa059c69123d6108c2ce8693247a13a42c486751b820a4c0ef80b28107029486b828d064101ce10983ec804b247414c400f801e230c01280730c464a1c3ae8591062e1f8c0904025a382230c94380c3217e28ec2fa400fa382003c8348e171186088c2dc80250da203ac1dc80c30eba0ea404140eb8c46470400c850d053217dc45e83ee80e744d4012c07304ca00941d6836080e7176c03985d7004a0eb40cb8ec280e700941d685730ae2088c2968b00804b176c01292870ae60b3420d8902804b0d7c2cd8a17044615c42b9852d1c2e47041d3800f20d20a742dc807306e600941d48361010501ce36b83a700e5039e0c9802c819f03c476640a182622e8200fc0eb01ce02845ff801f06be2a8c67f834b1666033c51c80670daa0dac1d68793031a143c67c943902d903ae0508bff19fe0d2c07380cf0ec2007c5ce8cf502f20d7c55181fb166628e40a0806706d60d741d684fd0722323c36b837324aa408c91e8251010a0eec0668443029233b42e692970b760f0a073c35f196202845ff813d166502860508cb101d633fc0738d0123661a5c67c83571666249463840a1a7d20284073c6e5019f007c195869102722d82050ccff019e1fbc3ca87eb0eaa2ccc1da83c506be2a8c00f8b9d03f627544ec8d0101fa0dac09c8a3906b60e5c07384fd074e323c0bb9233081a027c0508143028a1dac3fc886707ee181473f81ab1d1650e40798c7e81fb007c0a040cf8eaa007caa58b9c803f2ccc1af8aa3003e33e48de8d01019e05a465840cf803e47d467c401f8a8a054466a815d28723af467f835f154608049438d01003e04bc424874d019e2ffc1ab854d18e1033e198835f1546080400f812f1096416c4248795041e033c03382b301fa04b404e83ab02ea45142878905191d0576658801f250e34041cc93f519fd05460a884cd196100f61af803d07a905461e2833502a2007c0ae8cf50a220e64395415d878a151400f835f1546149c8d691b121f6323c52e8c51071d007e1af8aa3250e34040758cb102e633e41088b33066a007c6768d570f8629749aa850f02b9007e1af8aa302e633e40b3821101d632c49438d010292137c00f83352526) (ReplayFast.packedGroup 6 0xd7c527417586be2a9a0b9c35f154905b61af8a8682c70d7c46d415986be2a720abc35f151905561af8a52828b0d7c509412d86be2a82094c35f144504661af8a2082230d7c52c40e586be29b2071c35f157903861af8abe81b70d7c50d40cf86be2a3a011c35f0045030e1a28324815f2a5c765409d81fa147204dc4e91845025e2e08aec807f475c5ff400f807e475a006c097001a003c01fc3ad062a1a5a006c0970bba002c04b800d007e023402e84630bba0d94052400f812e17740068463245e003c26e85dd061d025eaa2800c807f01740468060801b1d7430e90a3239a18743ae847f0046060c38a909b007e00348eb85d30bae01744ab86611aee0e540ab84f1012e087c77d80e518cd025e33a805d118213540ac80c1001630b42338ec2807f02348eb402f8c8a4782000c09b2456118c04b8f0d00023c4478586451e1e00bc2a3849b104221a422c8f090bce424c762402f807e365478580f71d89000620f80011e1e118c785803f1b2a379422a8f0912f600bc76240018bfe0a7404b8f0d1e16151c20f803f1b2a11644bd809d1e2a02347778ec502ca096c07b8000813b116428786850dd60f0467e815519b1025e01f8d95012e3794785846508c611647898f0f083a10a478886450b1e3c24783897b0232196a04bc09701370dac7894097813a48aa013d1d7003d009678883a11e0900160288027000a00948eb861d2396036c0e184a10b72091418c86a0806301840c44027819e00160028031004e00941814031a3ae18748e5842d004e009423f808d012d001630e8f411e3200148eb86410062026c79e845d1a123cc2018cf19004e19047a180310dda32541ec4031804a3c2a013c0250c3a0a7430e8f41004e3c642cb80af037a11743208f310aaa21b440080c300623c62061c61d23960efa057c0051e79009e00284631e79001601291d70c3a472c23f80230a1e009c0028f19015e10a406188730221025e35e84291d9a018407040058a1e00948eb861d0c82001404b808d008a32541ec8f40812f038c0128097004e143c8eb861d2396017483d8873180e044606487c6800b0fcc013850f004a475c30e91cb08fe008c02081110d7a04b402e859d1d9a41ec14b919708d221cc0308c070bf6001497580c91252444c7858ef7255a0f1c094412d81c60446287802523ae18748e58641011a002c0228f411b3200cc1ec40e3804a08da067d1d7011a014406d40978c8218747a080251e161dc4436880123ae014406d8d99011a00cc9e98f42804f187414e8025a3ae18743208025004e37b4028809b1e823cf46cc8f4320c61e7c436878310024f4c06785a11d99009e0718026806322046cc40279d9a0a3401291d70c3a472c23f86411e3202bc00a842d006204b40a28f411b3238cc79e816108b23cc4088879f1e860234013809700c221e407041118c3a3d0475b85e92396475c433886d10221df408882750b7209ec03641459e7604b678c842923ad033e00a8e32804b033c30e91cb08fe38cc00a83f3025a00944d48ecd028a28ea096c0cf1c660054071c61d1e8201441468eb70bd2190424b8d98819f0144096861d0c82033c146803108c6117478c8f41105a43fa067c61d1e8240f48eb809b01c63c6422a8f430b2a40f46f686411b323cc40678c6281c7475c04d80251bda04b430e864107e611b430a85f90bc23adc04c87dd29850116022843280a30f6c8eb40258c3a48e423f91d70bba00941f98429085a02bc918829d00c20e241988c2d1bfe0c4a012c61d082e475c319861d247241ec4ab829908e6061c140829d02da108c0308a63004a038c028827c804b00940b1416d8c3a009414c8281247221fc0b1c339024903860b183ca8137167430e829d02da0de4013cecd011a026c2ee805d00c218744ab80e1072a009c31a416d8c3a0a74216941e82d308b4793416797fa2fb42478a4e814f0bcc0538e2905ee3b6a0aec435001647341b593e5003d05467638435001647341b58eb3003d052e11a8299050a351a09bd415108e21c44248889069a138c1c986890d32191c22f40ed82620e4407641358af616e499841078272113c714407f826e417c10284e8808b253c0ed40159e3201fc00a80451e7604e40dd8263020e10741b58d991bda3c9c79f8f410f463b32022cf190246041c46e85390b4a073420e842b008a1a440d5837e82473c6400a8f3a820f00542148f3a817b16e408385de802b005428084db0272048c27983ab06b5005600a8045017a04ea091c1bf278902f608e853881634f9476640158a02169402284db02724d041ce801526c24f142be88c080ff01fc2838f4280ff3c64057850106d61a14013804511ba08849a081390276064422d8ee502963cfc74f8f391e82093c79e85ad07d21bac2228f31016213ac03f88cb1d6d01fe03f933a816320ac337407f89020e9425d402780fe10a4058842d1ac202f477d80271bfe284c1a68c00817b01fc0588d61268214040138023017a0a3c091813502720e749b09592826b10a4022813510e630b209acecd075214e475e935c824710a402280530022107c4a188f2817b0dac14c40b1885a09ac03fc4291e7602c47668501083e0234216958d0046177402284290b3e01bc2ea9341024602f403f90e1234901fe011816f00fe02fc1e992a3026902f61b588c710fe)))) (q (q (ReplayFast.packedGroup 6 0x21407682c105922ffc30e865f016a021407682c105922ffc35e861d012206a414e9197052e03940ad85d30bae06841378105117e008c6339069001611f46a080a4820b4e0c1c18105014d024605a808501da0b041648bff0c3a0a5c8cb95af010a03b416280b505820b245ff86bd01022f7c04889ad091e0832076c0ed02f1039630e80b501c903b61038085058602d435e801e81cb003414e40db88320882067cc01282a211c43888491112138c1a68bff016a4a1c03e8689026e508c36081b90e46191c1c68542816b03b408480db04ee4a1c1d28085057e0b041318189019e194c07280b506c208ba05ac0ed010a0afc08480db04ee0b04067928704c60e940c486cd0776083c05a81330c5602040c140db81b603b4160808481b7021408480ed057e046409480db001e05f2094c0ed0692042415f811902ea003c0a2411982e603b415f817b06961a243a4812d023204c40fc930902b1046634480ed06960afc05a8749073e061c08c869b028e221441f92912a3204a20a3c6cd07761f7c20182a302fd04b6076812d03ca02d2096c0ed069604b41cf814586c2054a096c17b0dca04241d994dd083204b2099c7490d36138421b81ea821303b407dc08501eb0b0c00f40ed81da03d460d8bff075603ea07ac22301da09dc5aa40ed98020e2408481550446003c1ef839f028e03b434480f50e922b8c62a834d02624c241178c0481eb300434481470ea6106428b814515b204cc07a88f681db30045748111153e2f7415580ed179a05241178c0882ab05541b0415b97d62efc162811082ab064429b8109001e14ba0a3c1f903f60512084c19118360eb40c0813108e103ee5a682c90325039e235905e818b062c15884be817b207c0aa40b581b60b0457740938146136c5ff8c1b18020d845808751016a0b4404980c5250e064c098951b015238a40a3819f092a1f540cd40b596020d840058bff031a0dac05a864b1ded02d66de80f71fed024e10184ef0c8e1c92048c0051835022e045808d039e18d2045c0ad17a102263509375060501ae225813880b3475c023c089085210bc05285dd0ba6011c045824900321874122923917de274402e8059016a00b427384230bae02044ab806b09b20244128867d08d206b44d84091848a27440de836f04da47440c7408b885210bc05284e7084618742eb85d3010242241bd9297109e1a04100862d0cc21d94226829504a211a404881bd042d011e0448429085e029427384230c3a175c2e985dd0102011c8449297109e18b433087651601011e002861d048a48e402340898bba1874030824307b6029420f80890ec6104433040898bba018459e80c107b6177403082431df60ccc6164087850206da040d1d70bba020420983608103187431888790102022443985d70c62022c4608ceb244612ac043827a811702042ee833e8113022420f8455145d02262eb85dd010218c400d800b0bba02f405240818c3a03ec8eb407f8bae174c03f85dd06c21d9417092c50c5a213c278907920f6255c1e8923906ba01742148423011235cc0ad843f1b8214cc04981e901160202044c4e906d207c203fc05d0852108c2ee835d252e13a41b0842f00b201fc00781bf03ca47ec075806703ae084c71d407f8bba0d8491c87650bae09d483d82ef0bba0d8491c80850a8a003c002864123f603ac16a808f02120fec3fd882109360b046c740598bba01fc1b0842f08520294073805912ae022202cc42901ce177421780a50846174c29084e703a601640da847281cf17742178429014a174c0738763217e428c12340e78852039c2ee842f014a108c2e990bf03a710a421e824881cf17742178429014a174c02080e70e5e1cc485f824704924f1c1a140e78bba10bc21480a5214642fc8e0407f8852039c23980e72552108c064804112ae01fa073d36926820a42044c0410b7217740d881a701ce0dbc04484d7068506d607381b4812711b416e8093043e13fc1d74117822e3b32077c2ad0fc9023e11c808e80bf076c077805f0996074a0b3cc1d206103e61af80f8829f0d7c0b340238046053a140c35f0ac9035e1af80d6810f008c043407386be01ca023c35f008d02fe01180be84fb008c23d41ed804607b2065c35f019509ee011842081d3008c07441ff86be07fa0ecc02303b109d6011893e821f0d7c087420d86be08320f8c35f03e109be01182fc84c70d7c2b1425f804614b2077c35f01dd03161af80c484bb008c40641b986be06e212dc35f093d034e1af80d284ab0d7c19d409186be024200bc35f002d068e1af81a280bf0d7c02f416f86be05ba0c0c35f030101f61af807c84a70d7c2c6423d804608f20eac35f03a909460118662849f008c36f421586be0852120c35f04a908fe1af82b88477008c4a1423586be3212108c35f0421089e0118d2084470d7c51d422186be206210fc02312c908761af89ba8433008c4d3421386be25aa107c35f11e908261af8cc8840f0d7c75140a386be028a102c0230d7d080601186dc83cf0d7c63241db86be4c720ebc35f1565074e1af9042839b0d7ca6741c986be51920e2c02307cd06fe1af8946837b0d7c10c41b786be287a015c0230055067e1af8a5083370d7c523419386be28aa0c6c35f149506261af8a7a830f0d7c50c418386be2a120bec35f145105ee1af8a3682f3) (q (ReplayFast.packedGroup 6 0x48742b7807d012d00ee29e8d77237a46cc08c805d003d00e60b9817b02da06dc0548158804f0034650849102d90096761800b049a0dac7808065004e00ec714803900ea009477f40759d8600ec1b58f01006a022a01dc00b1dee019401380fb0b2e0fd43fe886b0ff21db403a824d000e3bec761864b1a1242340968ef51d5e3bfc04c842704ce081428540358c960032012c64700a9001e2918425085e0dac01a80b10076047c00393e501a9001e217842b084a0dac01a80b10076047c5d2813d004a3d4c22e80d1000e3cd2012c60307ea15a42f487fd1d7621ac1468771004904f6217842506d602c408f812d8c0615a41d0411f9dae3d6479693e50b560e82058c42f016100d62178035016310ac2128150806b0dac2158473084a10bc058803502ba3b5201ac781006a08b402a8f2c81630dac058811f085e0dac9f28ed4823f19346b740b186d610ac212842f1e3237b401b80b11d9902de04c822681633c649f281691e7d015e22e92a880ab04b487f403b80aa141c01d8055811600341b580b080773d0c0a7859900763cec05b8f3900aa187c1b58f4100ae109c79f86b5049a0fd41b387fd0ad221ac09e40579e760fcc793843104ce047c74f4055829e00ec05b8f391e763d0c2cc805500ae3a7c793811f91da233a05bc11f115606c40d380b7038900ee01d8153259e3ce20a9c36b1e8619a42128f4102a610bc79f41539e4e053c1f185ab1dd21fe404492e9051a3ada0a7c015011100fe7fa803e829709fc11841498852007c2328147a7ca00320a2c42d003d050e2178000827f11d40e3413b82ea003465a919119b10136026800c826f04fc109412d8ad225e2049ced71d9a3b54322800c800b0014049405f800a017a06bc00501ad04ae002898080e700140394129800a2ffa065c00501950076002801c823300140ff40bb800a02ea085c0050215045e00281e28227001419440d9800a0362087c005035d042600281f681e7001412a40e5800a068a071c00502dd0386002823e81bb001447340db800a0842059c0050411028e00280a2815f00140a140a5800a076a04bc0052b050206002945e80ff00142ef4061800a055a02cc0051609014600280e2809b13040ba404781ba036c43f811301c9007e0028ecd1daa0dac00f8ed6808b0014125401f8c8a007a020c2891d5500c62f480b2801f001419a4003800a065a000c00106d610a4220400186d60004214937908d10006007828d00060dac02e845d0e2e00c40008f5d1b3e3d5478980f70dde05d2000c05d08ba10a4002864b0e2e0b54020886d10020fd46cb800101ee0382020c60500821e7c3b88f1480833c3c3768f568063000c214836b00ba0b5421185c709b63c640228f411b323c9c7a18d4b07ea3c2c0199405009a1fe42b4856b0bca178c34583d90eda102c34d864905fe0742007c36b00d50036002801e8007000c1b58ed71d9a108c214805d001a0a346c78ed91d8e3b24755803321ce17a43fc9405100a1bac769845d015d00360018ecd08460dac214805d1dae363c7638ec9012e00cc873804d20fa1fe43fe85690bce1db443584091d961814248845d0e2e05d2001c36b1dae3b3421483d71b1e3b1c6ef80f321ce200c3c2933f000500168eb8005001e1a4400291cd00164b8c0118109001a1874018835d00fe0b848708139073e332c4608dff0426396a018c005239a4b2431692e300460424006861d07c2348c2fa4005a39a0d840028047008218740068081239a48c40288a0d00460294018805d04d1011e8e68b00800b01648e683f30852107c023887308aa2c040028081001a47340138efb0b9e085403380f31c0a381c23b8b2280b310a403080050102473402c8efb118230b4121842d066504260028081239a47ec08491d704ee01640204109a39a1262000c0011e4a1bb479140c389163d72027d277009d026e25a89c0806347340188438801b0144064809b0c3a475c006807f21c2473497180230eca175c0408005011a04e40a792c509e202e4063835d060e23041d1883a8137475c26e800c812f3b5c76286ed1db101661208a89091e025a020c0470135003602c800d0d22030c0208b3f063d030e00686910bea01668e6802323ae018402c91cd2462008a02cc05909d10246061812b1629004e0098090804f3bc477b8d9301f604242168026821310b4322864b1f4d04162d29281202903ee1b58f00807f09cc130803e805300a42a940f9961604c45bc40218042155a07ac23d095102f611a80bc819b0b2406640ed86a6130a06fc36b04f902fe00280f88027004c05f40db8ae2036a00cc01901bd03a6087827281cf0dac0b540e58042068206dc58101d1031614c80c50295034e0648472802f187400b40cf9e4a0c0471640b58a7214645e8409188d604ea000c0011e0901f69ea81171cbd008e04891d7010a03d405a8c1b21ee0884048836b17fe094c0c08023250e033c03e86890d223072011c0b5183643dc12982210302138c0428bff0592103c011836b0662064c06d811121de077409880e501a6220c424819f0fa6039c715839103720dcc17c868505b60c22073c02306ba11ac073935d167103960428bff0592064c0c0813101220dac09c8e8e81b7060405a8c1b21ee036c1294091812202140728bff059205e2072c0fb0123008c05a82e08047) (ReplayFast.packedGroup 6 0x222416883530036080c3ac80350736004c5f6939b012a2fec5fc85cf06da08a427680ed16ce4a0c04f83ea80271fc443b812905a21d64248862700262b1400e851f17f500d60168c02803b1fb443887eb076a1b2c04c825880372b7c0168035003a2ff4033834500ce080c0948acd0fe6213400d8178803b00d4033802d0252007405e80fb0482075201ac36b00ce00b409480350046007405e80fb16020d841788ff504b6003c28780d2806b04a401a8bfd092605e201acc7d185a0672016cadf007600b40338345250e0d840838adf005a019c1a28097250e04a401a81610262082c0c94035805a4a1c56f8067068a046a016c02d17a60dac943812906e60364283853700f900b61d69287027214dc715839116a900ae8fa80a880531f1c014401b8f8e43aa00bc327000a095a00ac36100560502009c6270f75003e00d80150852107c1f9800f21c20e7c00981231e76230493182e48027107c21480150036003c75e839f21c20dac00982bd09760a1a009c13901ad003e214841f0026005c00781e701ca3b342488493012200e42a84017802600540578ec2802700ac00d801508520dac2cf842d005e413477d8d93002603a41f9828d013a005c07b81b700d6246a009c015085200ac216859f005e413477d801b083e0b1c8298013051a09ac80d802d09a62302009cefb006e12cc0098214805f0e140f6402b802a167c0158109004635a42cf802b0212008c06e807f0036005434b839f045600bc18f402b8b3e10b400a801b00fe0a341b5810b01ba03040898375005d006e1b5829d002a10a420f859f0056069400d402b80860c4200dc36b232e010c163823b0d220dac00d8297008600ec22c80471182032c77d401b87e6041400b4015811a006c00a81010605005600d803d083e005443f802a802b006c01e8015005702bc76640158b3e04ac00d808d06d600ac0ef81ef14c60ad43988117051a005418d80c4802b0fcc00a94c2805700d42cf812b06e2097c008803d083e10b402082bb00c61cf41ad832f05c6100401540418b3e04ac01a837104be010410c832f05c610043524041807a0d6a01ac59f025600f400d80bf00fe16d401a81ef054d00f600d808d08520dac20f803d07e63cec87080152986040c460403d81120a7201ac12b21b9009e10c825c8037167c20f8429011a04ac01a936900860dac216846308b202e400d810303b20a34055401b803612c404d80d1176e03dc10a401b8036230401d90e10072014c0578026803720ec4e0856d02e2006c06d83dd01c100d601e842d083e10a402080350852107c00982151da100d6020836b006a3d3c0098163007643848868125015d00f620f8429011a167c095836b05320a7401e836b05320a7401a82fb12463d747a78f2d1d4e38e425c8f48807b0234214841f1db23b245db8e951da2248c01e4041934614d201ececf0972389201cc07b08aa121424181e1256d00de77d8d931c52058425981b6805f16d416c8134802f00bc11b4005800a001e9b4803d0271001600b8005000e050c139401f836e2bf41688058802f001c00b814311e202ba002c3610286005c0d98004803b0b2c1688128802f050c00f40018002001c01b801d002e268c00f4037802e007400c824d06d60a7c01d85450d22007c01b8038807f075c0b9403989360b5c3e68826803b3b3405d80011d9a001c00e941708523b341b5803b0d22003401bc17303ae059a00ec01906d60004003803b09b611b42398039003a108c43f8d9c803b3c646f68ecd049a0dac14f801d006e0b4c3e5880107f240bc1128dc8806f37b478c803701e20d8c01f401d9d9a0dac239850f1bda3c6401b824d003a03c4168803f9b8e015406a401d803a12f40bd40398a5611ca017c01517a1006600b80070032007c033800706d602cc051835306c200fa00cc03b21ee0f7c8fa92a90d224d041ae82710151005e1b580010852108c43f84ac8003006487b8007007600bc02e8001002e032414b827f046206540068f0b0c963c4a017c01921ee00ec006836b07160a5c064814a803300ec348801909ce1d9c01d91af00ae04e424381e5073e00bcacf80f31c6500be0178ba1009a086a017c00d0d1238ec07c807502620edc366862702662e62013ced91d9a013434480f2803300ec013802f037607043488018805f00ec003802707661a4409c80fd176e0d844789047018e176c02d4027801a139c146917f0192046401c813905a2009c719401981922edc00d803b0766428407e80c70172017c017801905be00aa017d04d023238a200dc03b06620dac08f80c925520ecc1ba80c7017242841b0904706b6093418d82df00561c6c02f8ed71db203fc00d81491d8e3b4c71286eb0081006e01d855b0aba1cc40f0801b028a007c20f806280373b3476c8ed71d8e0ef4769802f0dd6006c09d411f80761a4207dc0b309c6028a06ad027000e3722068c4b51b21019e0b68cb3231e2f84033835506c2025a061c7c301b502c60618f00815300ec34880ea81331ac42014097804a364a045c0b907c901d60988b8e807706ac294836b08e600ec14691bd027246ec0f08d77236601d429f9065015e02142fa8ed7001a04e437283311c4a3b6410993a324fe0a247634075801a04e402e807d0232007a01dc52923661d7c8de8139007638ac31183fd0e2e))) (q (ReplayFast.packedGroup 5 0xe7c046800f06d6007404d801900420a3400a402188e602140738c2b0439002600883ab073e0244007808f06d60034004828d21c216140f2802700520d5c13285db0132026c01c8037006a00b402c80db03d200840c2807e80530eb41d5808d01d60b3c00e40278426021c71a40098122023400883d307a20eb41d5839f06d600240138357018a08742028098804f023400683ad07560074075835d059e420c10982151c6900761d683ab012a389200ac091001e023c046836b06ba004c00a80230072007402280db038500766c882fb0552530c0188eac802b0b5476b8e251db23b1c764801d1d5603fc144868701050026048800f06d6023416a8011073e432c1548d911102200c3c289c105f62edc1e883ab011e0a6403880f1125e4c64004810d00d24c4c0268127049a07cc035835c80230244056801502020054014836b0122003c064846b11be0d6c13285db0a32017c0088047004d00a609c8015802a129c014401580520e940648091001e0dac14c8015084612ec2de401586d600a406482990122003c04682d50096093413280150082010c2de404b91be00a6048836104ca0934046800f06d600a4211804b023238b471c8d831c4238cc07b81148097023c16a8ec71d2a3b241fd85b10ff21ec41ad830d009d00a6048800f06d602341b082d504ca093400a800d023202ec71c864b005100560478e251b1e005474a8ed11006012c0b0930e807f003403d82c9007d026e0118357073e0eb410e82c9001900fe01f8e3a8133389423083ad0d2202560448ed8812711e4712409186d6051c0494075807a01d2033c01300ce0d3c051402b960200ac8264089ab3e1a24050959c810b268ca0b407f9c4638e471881fd1c5901f6061808480030004042401980320212017c02f010901ee14f813680470a7c011407581de0212035c1f50109018e7a3808480bf0a7c15040118022021202dc29f01c9016638d808480af1ebc0424055853e038a029c6c70109013614f84f8808f0dc404240438d920212020c29f015d00f614f80a4807705340424039a2fe021201bc7bd010900d615a8084805b0adc042402b84660212014cac71b31005e26d805d002d00768738ed6802b0ef41fd8ec68027004c266801516a9006e92a8084802b00b400d801d17ba0e44016801b003a2f740bb8015022204a460784930eae064456f87c70262161a00ec02d003600540888129181e124c3ab8949129a064456f81cd002649541cf80290109006e56f8015180210645fe40158056004e0bc8adf00ce30041a9801b0252004c1b5852b01920054239401396aa300456f80670252159c3f987e90fde) (q (ReplayFast.packedGroup 4 0x43c009826b000a24d47624005814e057c33b807480070014000800300b6019c015826a80070024235806f00020244007836b012e3c04778859711021ff443580030baa176c07481bb051a4284757824f0c0d000e001800581220004002805d0b3a414c1bc8ed11d863b4c7668547209a04bc2a8400580120244000800f06d600142358ec31b1e3b1c76c8ed100661ae4726819902ca200c3ff8e950efe20d417a84e51d8212dc08e8da5049a4bf40368ec90092235c04582ae801300341c480910002003c2e3836b00121a1402e859d06f2057c09080a3007a09ac017802b166a007c04b8ef101d214ec2cb8881051a1fe4757881104f10026048800f011e003400085c706d602c419e800909b62f4407b864b03ce06dc03080511de213bc1ec400d812200046d285db001a0de40498ec2801b00042fa400982be02ea000c091015a0004080800103960042000c0110122023400090f7052201dc0558009060600342ea85db09d2037c064803f00f9003601180450086036a004c091011a02ac008836b02e2003400483570bb6021c46082c90206006c03180f505cd002606e80230036014c27982e880030044048800f073e0eac1d68009084600541ab82650bb6087404c808501360a34000858500ae13a200ac0910012108c00883ad0756) (ReplayFast.packedGroup 3 0x400186970d220244003800b0bb601e4251800300023af421790e1004a01942e38305073e00340f2834d002200144f2809d051a002402a800e802302040e480cd0989003600180011d7a001c0058079060a0e7c0488697085e4384012803b00e602d2003c007000206940014007801a001c001400fab3e1c4a006c00d0002024400185f507be3af4007836b067a02c40678bd101ae03dc325813e801b000400186971d7a38a40448f028013427c850926a800b0244000800f06d611b414c85fb016d000e000800306a20092001c00302020dac00182970122000400b82570b3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35351 : (runProg 6 (evenMask 217) (s35351,get4 s35351 0) p35351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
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
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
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
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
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
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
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
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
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
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h42 h76 h82 h86 h88 h90 h100 h102 h104 h106 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35351 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,Z7685,(R u1 Z3 1)⟩,⟨(R u15 Z763 15),Z4718,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R (R Z5296 u42 42) u106 106) u124 124),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2774 u38 38),(R Z6955 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z199 1),Z3854,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u86 Z1052 86),Z4846,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2016,Z5655,Z2016,Z2016⟩,⟨(R u113 Z2958 113),Z7140,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z378,(R Z4118 u76 76),Z378,Z378⟩,⟨(R u26 Z1304 26),(R (R (R Z4984 u42 42) u76 76) u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2331,(R (R Z5851 u42 42) u106 106),Z2331,Z2331⟩,⟨Z3214,(R (R Z7236 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z647 79),Z4482,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1495,Z5140,Z1495,Z1495⟩,⟨(R u113 Z2534 113),Z6726,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3372,(R Z7408 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,Z7763,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4745 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1848 100),(R Z5441 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R Z7037 u18 18) u82 82),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨Z258,Z3880,Z258,Z258⟩,⟨Z1130,(R (R Z4885 u42 42) u106 106),Z1130,Z1130⟩,⟨(R Z2107 u42 42),(R (R Z5725 u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3036 63),(R (R Z7183 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4176,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,(R Z5011 u76 76),Z1376,Z1376⟩,⟨Z2377,(R (R Z5963 u18 18) u82 82),Z2377,Z2377⟩,⟨(R u63 Z3236 63),(R (R Z7254 u18 18) u82 82),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z694,(R (R Z4528 u42 42) u106 106),Z694,Z694⟩,⟨Z1529,(R (R Z5177 u42 42) u106 106),Z1529,Z1529⟩,⟨(R u113 Z2572 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3456,(R (R Z7505 u88 88) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,(R Z4766 u124 124),Z961,Z961⟩,⟨(R Z1892 u38 38),(R (R Z5489 u42 42) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2859,Z7063,Z2859,Z2859⟩⟩,⟨⟨(R u102 Z288 102),Z4018,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1188,(R Z4903 u124 124),Z1188,Z1188⟩,⟨Z2212,Z5746,Z2212,Z2212⟩,⟨Z3095,(R (R (R Z7202 u18 18) u82 82) u88 88),Z3095,Z3095⟩⟩,⟨⟨Z512,Z4238,Z512,Z512⟩,⟨Z1404,(R Z5051 u76 76),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6194 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),(R (R (R Z7276 u18 18) u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z717,(R Z4642 u124 124),Z717,Z717⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5236,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6834,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,(R Z7538 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z990,(R (R Z4806 u42 42) u106 106),Z990,Z990⟩,⟨(R u102 Z1967 102),(R (R Z5601 u42 42) u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7093 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4078 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1274,(R Z4932 u76 76),Z1274,Z1274⟩,⟨Z2252,(R Z5833 u124 124),Z2252,Z2252⟩,⟨(R u127 Z3166 127),(R (R Z7218 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z580,Z4424,Z580,Z580⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z5089,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R Z2504 u104 104),(R (R Z6230 u18 18) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3294 127),(R Z7309 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4667 u42 42) u106 106) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1659,(R (R Z5261 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2700,(R (R Z6904 u18 18) u82 82),Z2700,Z2700⟩,⟨Z3591,Z7641,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R Z7714 u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),Z4726,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),Z5302,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6975 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,Z4853,Z1063,Z1063⟩,⟨(R Z2028 u104 104),Z5683,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u26 Z2978 26),(R Z7155 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z401 u104 104),Z4138,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 (R Z1312 u18 18) 26),(R Z4991 u76 76),(R u26 (R Z1312 u18 18) 26),(R u26 (R Z1312 u18 18) 26)⟩,⟨Z2344,Z5857,Z2344,Z2344⟩,⟨Z3221,(R (R Z7240 u18 18) u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z658 79),Z4492,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,Z5145,Z1500,Z1500⟩,⟨(R u113 Z2538 113),(R Z6741 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,Z7439,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,(R Z7826 u104 104),(R u65 Z32 65)⟩,⟨Z917,(R Z4750 u76 76),Z917,Z917⟩,⟨(R u100 Z1858 100),Z5450,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u63 Z2815 63),(R (R Z7041 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3884,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1154,Z4890,Z1154,Z1154⟩,⟨Z2125,Z5731,Z2125,Z2125⟩,⟨(R u127 Z3057 127),(R (R Z7187 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4184 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,(R Z5033 u76 76),Z1389,Z1389⟩,⟨(R u102 Z2388 102),(R (R Z6034 u18 18) u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3242 63),(R (R Z7260 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z703,Z4544,Z703,Z703⟩,⟨Z1536,(R Z5190 u124 124),Z1536,Z1536⟩,⟨Z2594,(R Z6795 u88 88),Z2594,Z2594⟩,⟨Z3463,(R Z7510 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨Z967,Z4772,Z967,Z967⟩,⟨(R u102 Z1900 102),(R (R Z5493 u42 42) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2874,Z7077,Z2874,Z2874⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4034,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1192,(R Z4910 u76 76),Z1192,Z1192⟩,⟨Z2223,(R Z5750 u124 124),Z2223,Z2223⟩,⟨(R u63 Z3125 63),(R (R (R Z7206 u18 18) u82 82) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4249,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1408 26),(R Z5055 u76 76),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2471,(R (R Z6203 u18 18) u82 82),Z2471,Z2471⟩,⟨(R u63 Z3265 63),(R (R Z7281 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z721,(R (R Z4650 u42 42) u106 106),Z721,Z721⟩,⟨Z1627,Z5244,Z1627,Z1627⟩,⟨Z2665,(R Z6867 u104 104),Z2665,Z2665⟩,⟨Z3547,(R (R Z7547 u88 88) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3811,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1016,(R Z4811 u124 124),Z1016,Z1016⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5625 u42 42) u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u49 Z2920 49),(R Z7111 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z356,(R (R (R Z4094 u42 42) u76 76) u106 106),Z356,Z356⟩,⟨(R Z1283 u90 90),(R Z4936 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z5838 u42 42) u106 106),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3185,(R (R Z7224 u18 18) u82 82),Z3185,Z3185⟩⟩,⟨⟨Z587,(R (R Z4442 u42 42) u106 106),Z587,Z587⟩,⟨Z1465,Z5097,Z1465,Z1465⟩,⟨(R u49 Z2514 49),(R Z6391 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3316 u124 124),(R Z7319 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z748 79),Z4676,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5266 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z6908 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,Z7649,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,Z7724,(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R Z4733 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1798 100),(R Z5310 u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u86 Z2788 86),Z6992,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1112 86),Z4858,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2040,(R (R (R Z5691 u42 42) u106 106) u124 124),Z2040,Z2040⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),Z7171,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4146,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1356,(R (R Z5000 u76 76) u124 124),Z1356,Z1356⟩,⟨Z2351,Z5863,Z2351,Z2351⟩,⟨Z3225,(R (R Z7245 u18 18) u82 82),Z3225,Z3225⟩⟩,⟨⟨Z671,Z4502,Z671,Z671⟩,⟨(R u26 Z1506 26),Z5166,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2543 49),(R (R Z6751 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,(R Z7489 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R Z7831 u104 104),(R u1 Z37 1)⟩,⟨Z943,Z4756,Z943,Z943⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z5457 u42 42) u106 106),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z7045 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z3974 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1171,Z4894,Z1171,Z1171⟩,⟨(R Z2133 u106 106),(R (R Z5735 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3073,(R (R Z7191 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u26 Z471 26),Z4206,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1394,(R (R (R Z5038 u42 42) u76 76) u106 106),Z1394,Z1394⟩,⟨(R Z2397 u106 106),Z6167,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3250 127),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z708,(R (R Z4622 u42 42) u106 106),Z708,Z708⟩,⟨(R u86 Z1546 86),Z5210,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2610 49),(R Z6805 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R (R Z7515 u88 88) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z976,Z4778,Z976,Z976⟩,⟨Z1911,Z5499,Z1911,Z1911⟩,⟨Z2881,(R Z7083 u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u15 Z320 15),(R Z4044 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1202,(R Z4918 u76 76),Z1202,Z1202⟩,⟨Z2236,(R (R Z5818 u42 42) u106 106),Z2236,Z2236⟩,⟨(R u127 Z3151 127),(R (R (R Z7210 u18 18) u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4328,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1412,Z5062,Z1412,Z1412⟩,⟨Z2477,(R (R Z6214 u18 18) u82 82),Z2477,Z2477⟩,⟨(R u63 Z3269 63),(R (R Z7286 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4658 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1644,Z5250,Z1644,Z1644⟩,⟨(R Z2673 u36 36),(R Z6887 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3564,(R Z7558 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3823,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1021 u88 88),Z4832,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1975 102),(R (R Z5635 u42 42) u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2940 113),Z7117,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z365,(R Z4102 u76 76),Z365,Z365⟩,⟨(R u26 Z1289 26),(R (R (R Z4959 u42 42) u76 76) u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2303,(R (R Z5842 u42 42) u106 106),Z2303,Z2303⟩,⟨Z3197,(R (R Z7228 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨Z591,Z4456,Z591,Z591⟩,⟨Z1470,Z5101,Z1470,Z1470⟩,⟨(R u113 Z2526 113),Z6473,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,Z7350,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z752 79),Z4698,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5288,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3617,(R Z7668 u104 104),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R Z7751 u104 104),(R u65 Z24 65)⟩,⟨(R Z810 u76 76),(R Z4739 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1809,(R (R Z5436 u42 42) u106 106),Z1809,Z1809⟩,⟨(R u102 Z2793 102),(R Z7019 u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4881 u124 124),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5702,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3018,(R (R Z7177 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4164 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R Z5006 u76 76),Z1369,Z1369⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5869 u124 124),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3229,(R (R (R Z7250 u18 18) u82 82) u104 104),Z3229,Z3229⟩⟩,⟨⟨Z690,Z4510,Z690,Z690⟩,⟨(R u26 Z1513 26),(R (R Z5172 u42 42) u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2549 49),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,(R Z7501 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,Z7852,(R u1 Z44 1)⟩,⟨Z951,Z4762,Z951,Z951⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5462 u124 124),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z7051 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3998,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1179 u88 88),(R Z4899 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2191,Z5739,Z2191,Z2191⟩,⟨Z3087,(R (R Z7197 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4224,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1398 26),(R Z5042 u76 76),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6179 u18 18) u82 82) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z713,Z4634,Z713,Z713⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5218,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6822 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,(R Z7520 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z980,Z4783,Z980,Z980⟩,⟨(R u102 Z1957 102),(R Z5506 u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2896,(R (R Z7088 u88 88) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z335 79),(R Z4070 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1208 u22 22),(R Z4925 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2241,(R (R Z5822 u42 42) u106 106),Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R (R (R Z7214 u18 18) u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4354,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5069,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2493,(R (R Z6223 u18 18) u82 82),Z2493,Z2493⟩,⟨(R u63 Z3273 63),(R (R Z7290 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4663 u42 42) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1654 u88 88),Z5255,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2686,Z6898,Z2686,Z2686⟩,⟨Z3575,Z7567,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3830,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1045 u22 22),Z4837,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1990,Z5647,Z1990,Z1990⟩,⟨(R u113 Z2952 113),Z7127,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z373,(R Z4110 u76 76),Z373,Z373⟩,⟨(R u26 Z1295 26),(R (R Z4964 u76 76) u124 124),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2326,(R (R Z5847 u42 42) u106 106),Z2326,Z2326⟩,⟨Z3201,(R (R Z7232 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z622 15),(R Z4464 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1480,(R (R Z5131 u42 42) u106 106),Z1480,Z1480⟩,⟨(R u113 Z2530 113),Z6703,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R Z7399 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z759 15),Z4710,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5292 u42 42) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),Z6936,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,Z7679,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z7687,(R u1 Z4 1)⟩,⟨(R u15 Z764 15),Z4720,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1765,(R (R Z5297 u42 42) u106 106),Z1765,Z1765⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6964 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3855,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1053 86),(R Z4847 u124 124),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2024 u104 104),(R (R Z5656 u42 42) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2961,(R Z7145 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z380,(R Z4120 u76 76),Z380,Z380⟩,⟨(R u26 Z1307 26),(R Z4987 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2339,Z5853,Z2339,Z2339⟩,⟨Z3215,(R (R Z7237 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z648 79),Z4484,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1496,(R (R Z5141 u42 42) u106 106),Z1496,Z1496⟩,⟨(R u113 Z2535 113),(R (R Z6731 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,(R Z7410 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,Z7766,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4747 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1852 100),Z5442,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R (R Z7038 u18 18) u82 82),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R Z268 u22 22),Z3881,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1133,(R (R Z4886 u42 42) u106 106),Z1133,Z1133⟩,⟨(R Z2108 u42 42),Z5728,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3037 63),(R (R Z7184 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4178,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R (R (R Z5029 u42 42) u76 76) u106 106),Z1381,Z1381⟩,⟨Z2378,Z6015,Z2378,Z2378⟩,⟨(R u63 Z3237 63),(R (R Z7255 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z695,Z4530,Z695,Z695⟩,⟨Z1530,Z5180,Z1530,Z1530⟩,⟨(R u113 Z2573 113),Z6767,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3458,(R Z7507 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z964,Z4767,Z964,Z964⟩,⟨(R Z1894 u38 38),(R (R Z5490 u42 42) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2860,Z7067,Z2860,Z2860⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z4022 u42 42) u106 106),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1189,(R Z4904 u76 76),Z1189,Z1189⟩,⟨Z2214,Z5747,Z2214,Z2214⟩,⟨Z3096,(R (R (R Z7203 u18 18) u82 82) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z513 15),Z4240,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1405 26),(R (R Z5052 u76 76) u124 124),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6195 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),(R (R (R Z7277 u18 18) u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z718,(R Z4644 u124 124),Z718,Z718⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5239,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6838,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R Z7541 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨Z1004,Z4807,Z1004,Z1004⟩,⟨(R u102 Z1968 102),Z5604,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7106,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4080 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1277,(R Z4933 u76 76),Z1277,Z1277⟩,⟨Z2261,Z5834,Z2261,Z2261⟩,⟨Z3175,(R (R Z7219 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨Z581,Z4426,Z581,Z581⟩,⟨Z1447,Z5091,Z1447,Z1447⟩,⟨(R Z2505 u104 104),(R (R Z6231 u18 18) u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3298 127),(R (R Z7313 u88 88) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4668 u42 42) u106 106) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5262,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2701 49),(R (R Z6905 u18 18) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3593,Z7642,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R Z7715 u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z4728,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1789 u36 36),Z5307,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2781,Z6979,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1075,Z4855,Z1075,Z1075⟩,⟨Z2029,Z5684,Z2029,Z2029⟩,⟨(R Z2986 u42 42),(R Z7156 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4140,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R (R (R Z4995 u42 42) u76 76) u106 106),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2345,(R Z5858 u124 124),Z2345,Z2345⟩,⟨Z3222,(R (R (R Z7241 u18 18) u82 82) u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z659 79),Z4496,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1501 26),(R Z5146 u124 124),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2540 113),Z6743,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,Z7443,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3701,(R Z7828 u104 104),(R u65 Z34 65)⟩,⟨Z922,Z4751,Z922,Z922⟩,⟨(R u100 Z1859 100),(R Z5452 u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z2826 63),(R (R Z7042 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3885,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1155,Z4891,Z1155,Z1155⟩,⟨Z2128,(R (R Z5732 u42 42) u106 106),Z2128,Z2128⟩,⟨(R u127 Z3061 127),(R (R (R Z7188 u18 18) u82 82) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,Z4186,Z455,Z455⟩,⟨Z1390,(R (R Z5034 u76 76) u124 124),Z1390,Z1390⟩,⟨(R u102 Z2389 102),(R (R Z6035 u18 18) u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3247 63),(R (R Z7262 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z704,(R Z4546 u124 124),Z704,Z704⟩,⟨(R u86 Z1540 86),Z5191,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2597 49),(R Z6797 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,(R Z7511 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z969,Z4773,Z969,Z969⟩,⟨(R u102 Z1901 102),Z5495,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2875,Z7079,Z2875,Z2875⟩⟩,⟨⟨Z300,Z4038,Z300,Z300⟩,⟨Z1199,(R (R (R Z4914 u42 42) u76 76) u106 106),Z1199,Z1199⟩,⟨Z2224,Z5751,Z2224,Z2224⟩,⟨(R u63 Z3127 63),(R (R (R Z7207 u18 18) u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4250,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1409 26),(R (R Z5056 u76 76) u124 124),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2472,(R (R (R Z6205 u18 18) u82 82) u104 104),Z2472,Z2472⟩,⟨(R u63 Z3266 63),(R (R Z7283 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z722,(R (R Z4652 u42 42) u106 106),Z722,Z722⟩,⟨Z1629,(R Z5245 u124 124),Z1629,Z1629⟩,⟨(R Z2668 u36 36),Z6874,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3550,(R (R Z7551 u88 88) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3813,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4812,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5629,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2921 49),Z7113,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z357,(R (R (R Z4096 u42 42) u76 76) u106 106),Z357,Z357⟩,⟨(R Z1285 u90 90),(R Z4953 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2295,(R (R Z5839 u42 42) u106 106),Z2295,Z2295⟩,⟨Z3194,(R (R Z7225 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z588,(R (R Z4444 u42 42) u106 106),Z588,Z588⟩,⟨Z1467,Z5098,Z1467,Z1467⟩,⟨(R u49 Z2518 49),(R Z6395 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,(R Z7325 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z749 79),Z4682,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5267,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z6909 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,Z7655,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,Z7726,(R u65 Z21 65)⟩,⟨(R u79 Z792 79),(R Z4734 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1799 100),Z5311,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6993,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1122 86),(R (R Z4876 u42 42) u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2050,(R (R Z5692 u42 42) u106 106),Z2050,Z2050⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R Z7173 u18 18) u82 82),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z406,Z4158,Z406,Z406⟩,⟨Z1362,(R Z5001 u76 76),Z1362,Z1362⟩,⟨Z2352,(R Z5864 u124 124),Z2352,Z2352⟩,⟨Z3226,(R (R Z7246 u18 18) u82 82),Z3226,Z3226⟩⟩,⟨⟨Z676,Z4504,Z676,Z676⟩,⟨(R u26 Z1507 26),Z5168,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2544 49),(R (R Z6752 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3433,(R Z7490 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R Z7832 u104 104),(R u1 Z39 1)⟩,⟨Z948,Z4757,Z948,Z948⟩,⟨(R (R u100 Z1866 100) u104 104),Z5458,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u127 Z2841 127),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3978,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1174,(R Z4896 u124 124),Z1174,Z1174⟩,⟨(R Z2134 u106 106),(R (R (R Z5736 u42 42) u106 106) u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3075,(R (R Z7192 u18 18) u82 82),Z3075,Z3075⟩⟩,⟨⟨(R Z481 u42 42),Z4208,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u26 Z1395 26),(R (R (R Z5039 u42 42) u76 76) u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2401,(R (R Z6170 u18 18) u82 82),Z2401,Z2401⟩,⟨(R u127 Z3251 127),(R (R Z7267 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z709,(R (R Z4624 u42 42) u106 106),Z709,Z709⟩,⟨(R Z1549 u90 90),Z5211,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2621 113),(R Z6811 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,(R Z7517 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z977,Z4780,Z977,Z977⟩,⟨Z1923,Z5503,Z1923,Z1923⟩,⟨Z2883,(R Z7084 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z328 79),Z4046,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1203 u22 22),(R Z4920 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2237,(R (R Z5819 u42 42) u106 106),Z2237,Z2237⟩,⟨(R u127 Z3152 127),(R (R (R Z7211 u18 18) u82 82) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4341 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1413,Z5065,Z1413,Z1413⟩,⟨Z2478,(R (R Z6216 u18 18) u82 82),Z2478,Z2478⟩,⟨(R u63 Z3270 63),(R (R Z7287 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4660 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1645,(R (R Z5251 u42 42) u106 106),Z1645,Z1645⟩,⟨(R u100 Z2679 100),Z6889,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3566,(R Z7559 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3826,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4834,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R (R Z5636 u42 42) u106 106) u124 124),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2943 113),Z7120,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z366,(R Z4104 u76 76),Z366,Z366⟩,⟨(R u26 Z1291 26),(R Z4960 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2304,(R (R Z5843 u42 42) u106 106),Z2304,Z2304⟩,⟨Z3198,(R (R Z7229 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨Z618,Z4458,Z618,Z618⟩,⟨Z1471,(R (R Z5120 u42 42) u106 106),Z1471,Z1471⟩,⟨(R u113 Z2527 113),Z6571,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,Z7352,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z754 79),(R Z4704 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,Z5289,Z1712,Z1712⟩,⟨(R u113 Z2733 113),(R (R Z6915 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3618,(R Z7669 u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R Z7752 u104 104),(R u65 Z25 65)⟩,⟨Z811,(R Z4740 u76 76),Z811,Z811⟩,⟨Z1817,Z5437,Z1817,Z1817⟩,⟨(R u86 Z2794 86),(R Z7020 u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z244,Z3876,Z244,Z244⟩,⟨(R (R u86 Z1126 86) u88 88),Z4882,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5705 u124 124),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z3024 63),(R (R Z7178 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4168,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1370,(R Z5008 u76 76),Z1370,Z1370⟩,⟨(R (R Z2370 u38 38) u42 42),Z5870,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3232 63),(R (R Z7251 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z691,Z4512,Z691,Z691⟩,⟨Z1516,(R (R Z5174 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2568 113),(R (R Z6759 u18 18) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3452,(R Z7502 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z952,Z4763,Z952,Z952⟩,⟨Z1871,Z5463,Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R (R Z7052 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4002,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1180 u88 88),Z4900,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2205,Z5740,Z2205,Z2205⟩,⟨Z3091,(R (R Z7199 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4232,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1400,(R Z5044 u76 76),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6182 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R (R (R Z7273 u18 18) u82 82) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z714,Z4636,Z714,Z714⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5219,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z6824,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3519,(R Z7521 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z987,Z4800,Z987,Z987⟩,⟨(R u102 Z1958 102),Z5507,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2906 u104 104),(R Z7090 u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4072 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,(R Z4926 u76 76),Z1235,Z1235⟩,⟨Z2242,Z5824,Z2242,Z2242⟩,⟨(R u127 Z3163 127),(R (R Z7215 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4356,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5070,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2501 u104 104),(R (R Z6224 u18 18) u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3274 63),(R (R Z7291 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4664 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1655,(R Z5256 u124 124),Z1655,Z1655⟩,⟨(R u100 Z2689 100),(R (R Z6901 u18 18) u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3578,(R Z7590 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3831,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1046 u22 22),Z4838,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2001,(R Z5648 u124 124),Z2001,Z2001⟩,⟨(R u113 Z2953 113),(R Z7130 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z374,(R Z4112 u76 76),Z374,Z374⟩,⟨(R u26 Z1298 26),(R Z4965 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2327,(R (R (R Z5848 u42 42) u106 106) u124 124),Z2327,Z2327⟩,⟨Z3203,(R (R Z7233 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z634 15),Z4466,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,Z5135,Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3353,(R Z7400 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z760 15),Z4712,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5293 u42 42) u106 106),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2745 113),(R Z6947 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3633,Z7680,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,Z7692,(R u1 Z6 1)⟩,⟨(R u15 Z765 15),(R Z4722 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1783,Z5299,Z1783,Z1783⟩,⟨(R (R Z2777 u22 22) u38 38),Z6973,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3858,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1057 86),Z4851,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2025 u104 104),Z5660,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2965,Z7151,Z2965,Z2965⟩⟩,⟨⟨Z390,Z4122,Z390,Z390⟩,⟨(R u26 (R Z1310 u18 18) 26),(R Z4988 u76 76),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2342,Z5854,Z2342,Z2342⟩,⟨Z3216,(R (R Z7238 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4486 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1497,Z5143,Z1497,Z1497⟩,⟨(R u113 Z2536 113),(R Z6734 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,(R Z7416 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3694,Z7790,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4748 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1853 100),Z5443,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2806,(R (R (R Z7039 u18 18) u82 82) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R Z269 u38 38),Z3882,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1135,(R (R (R Z4887 u42 42) u106 106) u124 124),Z1135,Z1135⟩,⟨Z2121,Z5729,Z2121,Z2121⟩,⟨Z3042,(R (R Z7185 u18 18) u82 82),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z449 65),Z4180,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,(R Z5030 u76 76),Z1382,Z1382⟩,⟨(R u102 Z2382 102),Z6019,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3239 63),(R (R Z7256 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z697,Z4538,Z697,Z697⟩,⟨(R u86 Z1534 86),Z5184,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2575 113),Z6774,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,(R Z7508 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z965,Z4769,Z965,Z965⟩,⟨(R Z1896 u38 38),(R (R Z5491 u42 42) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2871,Z7071,Z2871,Z2871⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4024 u42 42) u106 106),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1190,(R Z4906 u76 76),Z1190,Z1190⟩,⟨Z2217,(R Z5748 u124 124),Z2217,Z2217⟩,⟨Z3097,(R (R (R Z7204 u18 18) u82 82) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z517 15),Z4242,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z1406 26),(R Z5053 u76 76),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2454,(R (R Z6198 u18 18) u82 82),Z2454,Z2454⟩,⟨(R u127 Z3263 127),(R (R Z7278 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z719,Z4646,Z719,Z719⟩,⟨Z1606,Z5241,Z1606,Z1606⟩,⟨Z2645,(R Z6864 u104 104),Z2645,Z2645⟩,⟨Z3540,(R Z7543 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨Z1005,Z4809,Z1005,Z1005⟩,⟨(R u102 Z1969 102),Z5605,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7107,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z349,(R Z4090 u76 76),Z349,Z349⟩,⟨Z1280,(R Z4934 u76 76),Z1280,Z1280⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5835 u124 124),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3177,(R (R (R Z7220 u18 18) u82 82) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z585,Z4428,Z585,Z585⟩,⟨Z1452,(R (R Z5095 u42 42) u106 106),Z1452,Z1452⟩,⟨(R u49 Z2509 49),(R Z6268 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),(R Z7315 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4670 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5264,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2705 49),(R (R Z6906 u18 18) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3595,(R Z7645 u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z7716 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R Z4730 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1796 100),(R Z5308 u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u102 Z2782 102),(R Z6985 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1110 86),Z4856,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2038,Z5686,Z2038,Z2038⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7157 u104 104),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4142,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1341,(R Z4998 u76 76),Z1341,Z1341⟩,⟨Z2347,(R Z5860 u124 124),Z2347,Z2347⟩,⟨Z3223,(R (R Z7243 u18 18) u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z660 79),Z4498,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,Z5147,Z1503,Z1503⟩,⟨Z2541,(R (R Z6748 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3399,Z7482,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3703,(R Z7829 u104 104),Z35⟩,⟨Z940,Z4753,Z940,Z940⟩,⟨(R u100 Z1860 100),Z5453,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2834 127),(R (R Z7043 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3886,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1167,(R Z4892 u124 124),Z1167,Z1167⟩,⟨(R Z2130 u106 106),(R (R Z5733 u42 42) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3062 127),(R (R Z7189 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,Z4188,Z459,Z459⟩,⟨Z1392,(R (R (R Z5036 u42 42) u76 76) u106 106),Z1392,Z1392⟩,⟨Z2390,(R (R Z6102 u18 18) u82 82),Z2390,Z2390⟩,⟨(R u127 Z3248 127),(R (R Z7263 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z706,(R Z4548 u124 124),Z706,Z706⟩,⟨(R u86 Z1541 86),(R Z5192 u124 124),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2598 49),(R Z6801 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,(R Z7513 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z970,Z4776,Z970,Z970⟩,⟨(R u102 Z1905 102),Z5496,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2878,Z7081,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z308 15),Z4040,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1200,(R Z4916 u76 76),Z1200,Z1200⟩,⟨Z2229,(R Z5752 u124 124),Z2229,Z2229⟩,⟨(R u63 Z3128 63),(R (R (R (R Z7208 u18 18) u82 82) u88 88) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4251,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u26 Z1410 26),Z5058,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2475,(R (R (R Z6206 u18 18) u82 82) u104 104),Z2475,Z2475⟩,⟨(R u63 Z3267 63),(R (R Z7284 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z723,(R (R Z4654 u42 42) u106 106),Z723,Z723⟩,⟨Z1630,Z5246,Z1630,Z1630⟩,⟨(R Z2670 u36 36),Z6881,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3551,(R Z7552 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3816,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4827,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5630 u124 124),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2929 49),Z7115,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z359,(R Z4098 u76 76),Z359,Z359⟩,⟨(R Z1286 u90 90),(R Z4954 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2300,(R (R Z5840 u42 42) u106 106),Z2300,Z2300⟩,⟨Z3195,(R (R Z7226 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨Z589,Z4452,Z589,Z589⟩,⟨Z1468,Z5099,Z1468,Z1468⟩,⟨(R u49 Z2524 49),(R Z6399 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z7338,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),Z4692,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5285 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3615,Z7662,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,Z7730,(R u65 Z22 65)⟩,⟨(R u79 Z793 79),(R Z4736 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1800 100),(R Z5312 u124 124),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 Z2791 102),(R Z6994 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4879,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5695,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R (R Z7174 u18 18) u82 82) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4160,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,(R Z5004 u76 76),Z1364,Z1364⟩,⟨Z2358,(R Z5866 u124 124),Z2358,Z2358⟩,⟨Z3227,(R (R Z7247 u18 18) u82 82),Z3227,Z3227⟩⟩,⟨⟨Z688,(R Z4506 u124 124),Z688,Z688⟩,⟨Z1510,Z5169,Z1510,Z1510⟩,⟨(R u49 Z2546 49),(R (R Z6753 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,(R (R Z7494 u88 88) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,Z7846,(R u1 Z40 1)⟩,⟨Z949,Z4760,Z949,Z949⟩,⟨(R (R u100 Z1867 100) u104 104),Z5460,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z7048 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3982,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1176 u88 88),Z4897,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2135,(R (R Z5737 u42 42) u106 106),Z2135,Z2135⟩,⟨Z3085,(R (R Z7194 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4210,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1396 26),(R (R (R (R Z5040 u42 42) u76 76) u106 106) u124 124),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6174 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7269 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z710,Z4630,Z710,Z710⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5215 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),Z6819,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,(R Z7518 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z978,Z4781,Z978,Z978⟩,⟨(R u102 Z1955 102),(R Z5504 u124 124),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2884,(R Z7085 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z331 79),(R Z4052 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1204 u22 22),(R Z4922 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2238,(R (R Z5820 u42 42) u106 106),Z2238,Z2238⟩,⟨(R u127 Z3153 127),(R (R (R Z7212 u18 18) u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4342 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1414,(R (R Z5066 u42 42) u106 106),Z1414,Z1414⟩,⟨Z2479,(R (R Z6218 u18 18) u82 82),Z2479,Z2479⟩,⟨(R u63 Z3271 63),(R (R Z7288 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4661 u42 42) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1651,Z5252,Z1651,Z1651⟩,⟨(R u100 Z2683 100),(R Z6894 u104 104),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3572,(R Z7560 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3828,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1023,Z4835,Z1023,Z1023⟩,⟨Z1977,Z5640,Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z7122,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z369,(R Z4106 u76 76),Z369,Z369⟩,⟨(R u26 Z1292 26),(R Z4962 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2318,(R (R Z5844 u42 42) u106 106),Z2318,Z2318⟩,⟨Z3199,(R (R Z7230 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z619 15),Z4460,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1478,Z5124,Z1478,Z1478⟩,⟨(R u113 Z2528 113),Z6579,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,Z7390,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z757 79),Z4706,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5290 u124 124),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2738 113),(R (R Z6916 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,(R Z7670 u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R Z7753 u104 104),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4743 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1846 100),Z5439,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z7021 u104 104),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z4883 u42 42) u106 106),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2083,Z5706,Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R (R Z7180 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4172,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R Z5009 u76 76),Z1371,Z1371⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5872 u124 124),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3233 63),(R (R Z7252 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z692,Z4522,Z692,Z692⟩,⟨(R u26 Z1519 26),(R (R Z5175 u42 42) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2569 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3454,(R Z7503 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z953,Z4764,Z953,Z953⟩,⟨Z1885,(R (R Z5481 u42 42) u106 106),Z1885,Z1885⟩,⟨(R u127 Z2852 127),Z7057,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4006,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1181,(R Z4901 u124 124),Z1181,Z1181⟩,⟨Z2209,(R Z5741 u124 124),Z2209,Z2209⟩,⟨Z3093,(R (R Z7200 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4234,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1401,(R Z5047 u76 76),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6186 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z715,Z4638,Z715,Z715⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5220 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),Z6827,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3521,(R Z7534 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z988,Z4802,Z988,Z988⟩,⟨(R u102 Z1959 102),(R Z5508 u124 124),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2907 u88 88),(R Z7091 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4074 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1236 26),(R Z4929 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2248,Z5825,Z2248,Z2248⟩,⟨(R u127 Z3164 127),(R (R Z7216 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z569,Z4360,Z569,Z569⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5071 u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R Z2502 u104 104),(R (R Z6226 u18 18) u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3292 127),(R (R Z7292 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4665 u42 42) u106 106) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1656 u88 88),Z5257,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u100 Z2692 100),(R (R Z6902 u18 18) u82 82),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3579,(R Z7614 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3832,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1048 u22 22),(R (R Z4842 u42 42) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2002,(R Z5650 u124 124),Z2002,Z2002⟩,⟨(R u113 Z2955 113),Z7134,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z375,(R (R Z4114 u76 76) u124 124),Z375,Z375⟩,⟨(R u26 Z1300 26),(R Z4980 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2328,(R (R Z5849 u42 42) u106 106),Z2328,Z2328⟩,⟨Z3208,(R (R Z7234 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z645 79),Z4468,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,(R Z5136 u124 124),Z1491,Z1491⟩,⟨(R u113 Z2532 113),Z6719,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,(R (R Z7404 u88 88) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z761 15),(R Z4714 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5294 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2750,(R Z6948 u88 88),Z2750,Z2750⟩,⟨Z3635,Z7683,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R Z7713 u104 104),(R u1 Z7 1)⟩,⟨(R u15 Z766 15),(R Z4724 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1787 u36 36),Z5300,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6974,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3859,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1058 86),(R (R Z4852 u42 42) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2027 u104 104),(R Z5661 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u26 Z2972 26),(R Z7153 u104 104),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z400 u88 88),Z4124,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1311 26),(R (R Z4989 u76 76) u124 124),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2343,(R Z5855 u124 124),Z2343,Z2343⟩,⟨Z3220,(R (R Z7239 u18 18) u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4488 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,Z5144,Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z6736,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,Z7429,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R Z7825 u104 104),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4749 u76 76) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1854 100),(R (R Z5447 u42 42) u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2814 63),(R (R Z7040 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3883,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1153,(R (R Z4888 u42 42) u106 106),Z1153,Z1153⟩,⟨Z2122,(R Z5730 u124 124),Z2122,Z2122⟩,⟨(R u127 Z3056 127),(R (R Z7186 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4182 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,(R Z5032 u76 76),Z1388,Z1388⟩,⟨(R u102 Z2383 102),Z6023,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3241 63),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z702,Z4542,Z702,Z702⟩,⟨(R u86 Z1535 86),Z5187,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2593 u82 82),(R Z6794 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3462,(R Z7509 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3759,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z966,Z4771,Z966,Z966⟩,⟨(R u102 Z1899 102),(R (R (R Z5492 u42 42) u106 106) u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2872,(R Z7075 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4032,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1191,(R Z4909 u76 76),Z1191,Z1191⟩,⟨Z2219,Z5749,Z2219,Z2219⟩,⟨Z3124,(R (R (R Z7205 u18 18) u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),(R Z4248 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1407 26),(R (R Z5054 u76 76) u124 124),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2465,(R (R Z6202 u18 18) u82 82),Z2465,Z2465⟩,⟨Z3264,(R (R Z7280 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z720,Z4648,Z720,Z720⟩,⟨Z1617,Z5243,Z1617,Z1617⟩,⟨Z2647,(R Z6866 u104 104),Z2647,Z2647⟩,⟨Z3542,(R Z7545 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z158,Z3810,Z158,Z158⟩,⟨Z1006,Z4810,Z1006,Z1006⟩,⟨(R u102 Z1970 102),(R Z5606 u124 124),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2912,Z7109,Z2912,Z2912⟩⟩,⟨⟨Z353,(R Z4092 u76 76),Z353,Z353⟩,⟨(R Z1282 u90 90),(R (R Z4935 u76 76) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u100 Z2273 100),Z5836,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3182,(R (R Z7222 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨Z586,Z4438,Z586,Z586⟩,⟨Z1464,Z5096,Z1464,Z1464⟩,⟨(R u49 Z2510 49),(R Z6387 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3300 127),(R Z7317 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4672 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5265,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z6907 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,Z7647,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R Z7717 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R Z4732 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1797 100),Z5309,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u86 Z2783 86),Z6987,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1111 86),(R Z4857 u124 124),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2039,(R (R Z5690 u42 42) u106 106),Z2039,Z2039⟩,⟨(R (R Z3013 u90 90) u124 124),Z7170,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4144,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1355,(R Z4999 u76 76),Z1355,Z1355⟩,⟨Z2348,Z5861,Z2348,Z2348⟩,⟨Z3224,(R (R Z7244 u18 18) u82 82),Z3224,Z3224⟩⟩,⟨⟨Z669,Z4500,Z669,Z669⟩,⟨Z1504,(R (R Z5165 u42 42) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2542 49),(R (R (R Z6750 u18 18) u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,Z7483,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R Z7830 u104 104),(R u1 Z36 1)⟩,⟨Z941,Z4755,Z941,Z941⟩,⟨(R u100 Z1864 100),Z5456,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u127 Z2837 127),(R (R Z7044 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z275,Z3907,Z275,Z275⟩,⟨Z1168,Z4893,Z1168,Z1168⟩,⟨(R Z2131 u106 106),(R (R Z5734 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3063 127),(R (R Z7190 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4194,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1393,(R (R (R Z5037 u42 42) u76 76) u106 106),Z1393,Z1393⟩,⟨(R u102 Z2394 102),(R (R Z6103 u18 18) u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3249 127),(R (R Z7264 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z707,Z4550,Z707,Z707⟩,⟨Z1542,Z5209,Z1542,Z1542⟩,⟨(R u49 Z2609 49),(R Z6804 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3467,(R Z7514 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z975,(R (R Z4777 u42 42) u106 106),Z975,Z975⟩,⟨(R u102 Z1906 102),(R Z5497 u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2880,(R Z7082 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z309 15),(R Z4042 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1201,(R Z4917 u76 76),Z1201,Z1201⟩,⟨Z2230,(R (R Z5817 u42 42) u106 106),Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R (R (R Z7209 u18 18) u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4252,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1411,Z5060,Z1411,Z1411⟩,⟨Z2476,(R (R (R Z6207 u18 18) u82 82) u104 104),Z2476,Z2476⟩,⟨(R u63 Z3268 63),(R (R Z7285 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4656 u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1631,Z5247,Z1631,Z1631⟩,⟨(R Z2671 u36 36),(R (R Z6884 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3563,(R Z7557 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3817,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4831 u42 42) u106 106),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5634 u42 42) u106 106),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2932 49),Z7116,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z363,(R Z4100 u76 76),Z363,Z363⟩,⟨Z1287,(R Z4955 u76 76),Z1287,Z1287⟩,⟨Z2301,(R (R (R Z5841 u42 42) u106 106) u124 124),Z2301,Z2301⟩,⟨Z3196,(R (R Z7227 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨Z590,Z4454,Z590,Z590⟩,⟨Z1469,(R Z5100 u124 124),Z1469,Z1469⟩,⟨(R u113 Z2525 113),Z6451,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,Z7348,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z751 79),Z4696,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5287,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),(R (R Z6912 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3616,Z7664,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R Z7748 u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z794 79),(R Z4738 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1808,Z5432,Z1808,Z1808⟩,⟨(R u86 Z2792 86),(R Z7017 u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4880,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5700 u124 124),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R Z7176 u18 18) u82 82),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4162 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,(R (R (R Z5005 u42 42) u76 76) u106 106),Z1366,Z1366⟩,⟨Z2364,Z5867,Z2364,Z2364⟩,⟨Z3228,(R (R Z7249 u18 18) u82 82),Z3228,Z3228⟩⟩,⟨⟨Z689,(R Z4508 u124 124),Z689,Z689⟩,⟨(R u26 Z1512 26),(R Z5170 u124 124),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2547 49),(R (R Z6754 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3437,(R Z7498 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z7847,(R u1 Z42 1)⟩,⟨Z950,(R (R Z4761 u42 42) u106 106),Z950,Z950⟩,⟨(R (R u100 Z1869 100) u104 104),Z5461,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u127 Z2847 127),(R (R Z7050 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3992,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1177 u88 88),Z4898,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,Z5738,Z2189,Z2189⟩,⟨Z3086,(R (R (R Z7195 u18 18) u82 82) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4222,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u26 Z1397 26),(R (R (R Z5041 u42 42) u76 76) u106 106),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6178 u18 18) u82 82) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z7271 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z712,Z4632,Z712,Z712⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5216,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z6820,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,(R Z7519 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3771,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z979,(R Z4782 u124 124),Z979,Z979⟩,⟨(R u102 Z1956 102),Z5505,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2886,(R Z7087 u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z334 79),(R Z4054 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1205 u22 22),(R Z4924 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2240,(R (R (R Z5821 u42 42) u106 106) u124 124),Z2240,Z2240⟩,⟨(R u127 Z3154 127),(R (R (R Z7213 u18 18) u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4344 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1425,Z5067,Z1425,Z1425⟩,⟨Z2492,(R (R Z6222 u18 18) u82 82),Z2492,Z2492⟩,⟨(R u63 Z3272 63),(R (R Z7289 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4662 u42 42) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1653 u88 88),Z5254,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u100 Z2685 100),Z6896,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3574,(R Z7565 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3829,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1038,(R Z4836 u124 124),Z1038,Z1038⟩,⟨Z1978,Z5643,Z1978,Z1978⟩,⟨(R u113 Z2947 113),Z7124,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z372,(R Z4108 u76 76),Z372,Z372⟩,⟨(R u26 Z1294 26),(R Z4963 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2319,(R (R (R Z5845 u42 42) u106 106) u124 124),Z2319,Z2319⟩,⟨Z3200,(R (R (R Z7231 u18 18) u82 82) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z621 15),(R Z4462 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1479,Z5127,Z1479,Z1479⟩,⟨(R u113 Z2529 113),Z6587,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,Z7391,Z3351,Z3351⟩⟩,⟨⟨Z758,Z4708,Z758,Z758⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5291,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2739 113),Z6922,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,(R Z7671 u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,Z7761,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4744 u42 42) u76 76) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1847 100),Z5440,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u86 Z2797 86),Z7031,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z249,Z3879,Z249,Z249⟩,⟨Z1129,(R (R Z4884 u42 42) u106 106),Z1129,Z1129⟩,⟨(R Z2104 u42 42),(R Z5707 u124 124),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3031 63),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4174,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R (R Z5010 u76 76) u124 124),Z1375,Z1375⟩,⟨(R u102 Z2376 102),(R (R Z5962 u18 18) u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3235 63),(R (R Z7253 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z693,(R (R Z4526 u42 42) u106 106),Z693,Z693⟩,⟨(R u86 Z1528 86),(R (R (R Z5176 u42 42) u106 106) u124 124),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2570 113),(R (R Z6762 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3455,(R Z7504 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3745,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z960,Z4765,Z960,Z960⟩,⟨Z1886,(R (R Z5488 u42 42) u106 106),Z1886,Z1886⟩,⟨Z2855,(R Z7061 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u86 Z287 86),Z4008,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1187,Z4902,Z1187,Z1187⟩,⟨Z2211,Z5743,Z2211,Z2211⟩,⟨Z3094,(R (R Z7201 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4236,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1403,(R Z5050 u76 76),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6190 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),(R (R (R Z7275 u18 18) u82 82) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z716,Z4640,Z716,Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5221,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6832 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,(R Z7536 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z989,Z4805,Z989,Z989⟩,⟨(R u102 Z1960 102),Z5600,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7092 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4076 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,(R (R (R Z4930 u42 42) u76 76) u106 106),Z1273,Z1273⟩,⟨Z2249,(R Z5826 u124 124),Z2249,Z2249⟩,⟨(R u127 Z3165 127),(R (R Z7217 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z579,(R Z4364 u124 124),Z579,Z579⟩,⟨(R (R Z1445 u76 76) u124 124),Z5072,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2503,(R (R Z6227 u18 18) u82 82),Z2503,Z2503⟩,⟨(R u127 Z3293 127),(R Z7308 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4666 u42 42) u106 106) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1657 u88 88),Z5260,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2695 u124 124),(R (R (R Z6903 u18 18) u82 82) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3589,Z7639,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z194,Z3848,Z194,Z194⟩,⟨(R u86 Z1051 86),Z4845,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2003,Z5651,Z2003,Z2003⟩,⟨(R u113 Z2956 113),Z7135,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z377,(R (R Z4116 u76 76) u124 124),Z377,Z377⟩,⟨(R u26 Z1301 26),(R Z4983 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2330,(R (R (R Z5850 u42 42) u106 106) u124 124),Z2330,Z2330⟩,⟨Z3210,(R (R Z7235 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z646 79),Z4470,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1494,Z5137,Z1494,Z1494⟩,⟨(R u113 Z2533 113),Z6720,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,(R Z7406 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z762 15),(R Z4716 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5295 u42 42) u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2753,(R Z6954 u88 88),Z2753,Z2753⟩,⟨Z3637,Z7684,Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35351 ok35351)
