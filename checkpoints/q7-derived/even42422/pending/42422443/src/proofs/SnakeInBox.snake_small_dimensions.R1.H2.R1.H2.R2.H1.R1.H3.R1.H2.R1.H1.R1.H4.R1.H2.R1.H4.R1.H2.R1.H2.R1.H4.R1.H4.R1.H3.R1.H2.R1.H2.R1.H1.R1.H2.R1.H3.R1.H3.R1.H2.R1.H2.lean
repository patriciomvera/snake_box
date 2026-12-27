import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s33117 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 882796790993518630) (lf 57349)) (node (lf 4362346521) (lf 131948911951896) (lf 1098997069622706246) (lf 4362346521)) (node (lf 1035941177349128326) (lf 1099000913752653832) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986896947) (lf 9002641686692668473352) (lf 7986896947) (lf 7986896947))) (node (node (lf 79174032212100) (lf 3187075) (lf 7453376411968333201450) (lf 79174032212100)) (node (lf 1433647) (lf 119857237147676) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 860285396503117862) (lf 7583965263) (lf 7583965263)) (node (lf 16980599019) (lf 9002839845076273135624) (lf 16980599019) (lf 16980599019))) (node (node (lf 44533509398537) (lf 963877534855512118) (lf 114356457701424) (lf 44533509398537)) (node (lf 65424633258023) (lf 119858445107246) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061472918) (lf 118760075051058) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8658034801) (lf 846753699786522636) (lf 8658034801) (lf 8658034801))) (node (node (lf 85232590957988797898440714) (lf 837748699420852240) (lf 9002920936257845018680) (lf 85232590957988797898440714)) (node (lf 35738222026805) (lf 136352327729216) (lf 35738222026805) (lf 35738222026805)) (node (lf 1958119) (lf 118760544133190) (lf 1958119) (lf 1958119)) (node (lf 3211559) (lf 828743699055116308) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3277139) (lf 7231970444888118886438) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1135012667535654936) (lf 1098997070293794896) (lf 88859811084653856798556166)) (node (lf 12175328513094792527882) (lf 936825694683004940) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13724918087124272316468) (lf 747672308155727880) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11476787339) (lf 702640711203520528) (lf 828760191729549360) (lf 11476787339)) (node (lf 62126769446959) (lf 1134999473396023336) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698602707) (lf 1098983323579875366) (lf 14698602707) (lf 14698602707)) (node (lf 68726792364093) (lf 972886380290555912) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1204243) (lf 1135026965952036954) (lf 7748461271151486107698) (lf 1204243)) (node (lf 35737953558581) (lf 12482723892) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407855819) (lf 122610043519032) (lf 138003407855819) (lf 138003407855819)) (node (lf 3285391) (lf 7305739392490930634764) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569877) (lf 9297996761853464100880) (lf 7305793462074738245692) (lf 51131384569877)) (node (lf 12953559197) (lf 136354072559706) (lf 12953559197) (lf 12953559197)) (node (lf 16644882600) (lf 1098989367538212938) (lf 16644882600) (lf 16644882600)) (node (lf 3522863) (lf 801722104780570644) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1155205) (lf 3318163) (lf 990883184735125542) (lf 1155205)) (node (lf 31339370061863) (lf 8855193845887406506012) (lf 31339370061863) (lf 31339370061863)) (node (lf 14832722061) (lf 122605479002132) (lf 14832722061) (lf 14832722061)) (node (lf 16712130775) (lf 7674611221371986198536) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155211) (lf 136352529055768) (lf 990893079265738800) (lf 1155211)) (node (lf 92487031301390908245950482) (lf 9298122875837170237480) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832787605) (lf 1098983323848310826) (lf 14832787605) (lf 14832787605)) (node (lf 1153060609606779068) (lf 9002956938666584981512) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 29138736029701) (lf 1116971880478343184) (lf 9002920932959310135346) (lf 29138736029701)) (node (lf 35737953443865) (lf 16643981364) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853149) (lf 122610043551804) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 972885281047347212) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615939724) (lf 9298239956233342550032) (lf 936852083834486844) (lf 8117414157133615939724)) (node (lf 96716463925156082222497824) (lf 747672311309844488) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1639371844329750628) (lf 115455969452114) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3424567) (lf 7748479269057321205780) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 7674674290458467172394) (lf 13355835527)) (node (lf 32438747488267) (lf 8855256896282189807644) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912858300615) (lf 945837291984273428) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130777) (lf 1098953083654111240) (lf 16712130777) (lf 16712130777))) (node (node (lf 9731956871) (lf 963877534318641198) (lf 990899676335603760) (lf 9731956871)) (node (lf 64324987412501) (lf 9150404811357684154414) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269854691476) (lf 14496292912) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2105567) (lf 666609717912698892) (lf 2105567) (lf 2105567))) (node (node (lf 14429905047) (lf 7084306408210998558736) (lf 7453367412465659838520) (lf 14429905047)) (node (lf 67623924949035) (lf 9150666024534118629430) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 1004418178778546244) (lf 942187) (lf 942187)) (node (lf 3473689) (lf 9002956940865608237068) (lf 3473689) (lf 3473689))) (node (node (lf 1826977) (lf 11274616856) (lf 9002920942854914785348) (lf 1826977)) (node (lf 1630403) (lf 1004411577682149384) (lf 1630403) (lf 1630403)) (node (lf 16040714415) (lf 134153237332076) (lf 16040714415) (lf 16040714415)) (node (lf 3522881) (lf 972891878654083092) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 90119) (lf 3342667) (lf 91266713255974) (lf 90119)) (node (lf 12953329809) (lf 981884780365135896) (lf 8117504252211544850506) (lf 12953329809)) (node (lf 4765294601) (lf 860278797688422412) (lf 4765294601) (lf 4765294601)) (node (lf 16443662547) (lf 6567707497755597504520) (lf 16443662547) (lf 16443662547))) (node (node (lf 1138699) (lf 3416479) (lf 7748542331546732412970) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 9298239962830412316700) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271052884099088) (lf 860290894061338662) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846315707) (lf 7674692286165279014920) (lf 16846315707) (lf 16846315707))) (node (node (lf 82209907429036952849072136) (lf 1135014320695902262) (lf 115455969345584) (lf 82209907429036952849072136)) (node (lf 93696104730989123407757334) (lf 9150666020136072118318) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 1099000916571226162) (lf 1794139) (lf 1794139)) (node (lf 17249050865) (lf 945832893065068556) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698127515) (lf 9664102416) (lf 936849884811231288) (lf 14698127515)) (node (lf 68723570860085) (lf 117661569302606) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911047) (lf 108858899685446) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 909808493555744788) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3424599) (lf 972885282792177702) (lf 1089541)) (node (lf 127005338443943) (lf 14362001432) (lf 990907373990936658) (lf 127005338443943)) (node (lf 15772278987) (lf 990868890211549196) (lf 15772278987) (lf 15772278987)) (node (lf 16980549875) (lf 7231871349203642138632) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624500363) (lf 878301992559493136) (lf 945853783786012720) (lf 13624500363)) (node (lf 62125695639569) (lf 9297978760649094119464) (lf 62125695639569) (lf 62125695639569)) (node (lf 14698569875) (lf 860288695306485802) (lf 14698569875) (lf 14698569875)) (node (lf 114852565098911132447113276) (lf 972888579313844232) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5570453523) (lf 1135039060579942512) (lf 7231970451485188653106) (lf 5570453523)) (node (lf 35737953558569) (lf 12885426228) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029609626) (lf 1098983324787834936) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 972878683977482252) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280076) (lf 9150449830861283524624) (lf 972885284268572732) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 138554572243056) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8255283307) (lf 118761215221840) (lf 8255283307) (lf 8255283307)) (node (lf 3162419) (lf 7305739396888977145876) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1613957) (lf 3260771) (lf 846770192460939306) (lf 1613957)) (node (lf 10920724719606218145800) (lf 8855220867485170778140) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14832672909) (lf 1004403881905946644) (lf 14832672909) (lf 14832672909)) (node (lf 16577781975) (lf 765686710691774472) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187981) (lf 963877533110681628) (lf 909830483788398640) (lf 1187981)) (node (lf 133602945163411) (lf 138549740404776) (lf 133602945163411) (lf 133602945163411)) (node (lf 14832836805) (lf 105015708942384) (lf 14832836805) (lf 14832836805)) (node (lf 1056887) (lf 990866692060708872) (lf 1056887) (lf 1056887))) (node (node (lf 10537312403) (lf 702640710196887568) (lf 1098997068280528946) (lf 10537312403)) (node (lf 94300641436780481776877608) (lf 7896071254737473241142) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 16980353181) (lf 1098983325056270396) (lf 16980353181) (lf 16980353181)) (node (lf 3490065) (lf 972886380558991372) (lf 3490065) (lf 3490065))) (node (node (lf 270351) (lf 819740897712504856) (lf 1098997068951617596) (lf 270351)) (node (lf 106115557171361) (lf 105012487651336) (lf 106115557171361) (lf 106115557171361)) (node (lf 1957999) (lf 120960776134748) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 9002857866071852417044) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7305658333200028598407) (lf 3228021) (lf 828755797172748330) (lf 7305658333200028598407)) (node (lf 12550791339) (lf 8855274910680699322396) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 122610043224084) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712114393) (lf 8117369107938839773192) (lf 16712114393) (lf 16712114393))) (node (node (lf 13892706443) (lf 1080971124630487086) (lf 118760543928368) (lf 13892706443)) (node (lf 64325524299797) (lf 8855274920576303972398) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761367) (lf 12818677808) (lf 1761367) (lf 1761367)) (node (lf 2056415) (lf 7674593209172499939340) (lf 2056415) (lf 2056415))) (node (node (lf 31337759285257) (lf 9297915697060171284496) (lf 882806689282687032) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 113262180548666) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 1004423676336767044) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 9003001976861882023948) (lf 3375389) (lf 3375389))) (node (node (lf 1826971) (lf 95661001654296) (lf 972892981386952772) (lf 1826971)) (node (lf 6778560517) (lf 1004417075240370184) (lf 6778560517) (lf 6778560517)) (node (lf 70926084186161) (lf 6124949611188743929864) (lf 70926084186161) (lf 70926084186161)) (node (lf 3227973) (lf 9002956945263654748180) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 7231952430489609371686) (lf 77978150488493595035746308)) (node (lf 417827) (lf 864793387331960856) (lf 118760812675146) (lf 417827)) (node (lf 1477224662940811272) (lf 1004400582834143244) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16846315731) (lf 7305577260705321746440) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033271307) (lf 3359103) (lf 9002920928561263624234) (lf 5033271307)) (node (lf 1071961176664260774) (lf 7084333443002902364200) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174948497) (lf 1004410480183771174) (lf 16174948497) (lf 16174948497)) (node (lf 9298289549712696230074) (lf 846751503984590856) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 114909770817677) (lf 13087801408) (lf 134154915053616) (lf 114909770817677)) (node (lf 100617327796375) (lf 864791188308672564) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694859) (lf 882806688410271800) (lf 67626072694859) (lf 67626072694859)) (node (lf 17248952513) (lf 1098955282677366796) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111115) (lf 7896026197850478526480) (lf 945857084065988664) (lf 14698111115)) (node (lf 68723839311901) (lf 136353267253326) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 936859779543466058) (lf 15503777959) (lf 15503777959)) (node (lf 3195179) (lf 990873288056373268) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 8117459196424061763622) (lf 1409392645)) (node (lf 127005875364007) (lf 16107044888) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772246155) (lf 1098983321835044876) (lf 15772246155) (lf 15772246155)) (node (lf 8121147507) (lf 8117315064743311228936) (lf 8121147507) (lf 8121147507))) (node (node (lf 9887580933094851559428) (lf 107214061027352) (lf 1098976173398310960) (lf 9887580933094851559428)) (node (lf 11216124826914795094032) (lf 7600923341861002149928) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 133605361344659) (lf 882798991828877354) (lf 133605361344659) (lf 133605361344659)) (node (lf 139105067049149) (lf 7748569334452799012872) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12013707411) (lf 783705503086870544) (lf 7674728338052042227762) (lf 12013707411)) (node (lf 66524279136297) (lf 13825065012) (lf 66524279136297) (lf 66524279136297)) (node (lf 191323345494106) (lf 1004410481660166204) (lf 191323345494106) (lf 191323345494106)) (node (lf 3293449) (lf 7231970430594467725324) (lf 3293449) (lf 3293449))) (node (node (lf 103914654638229) (lf 8855401004873196158992) (lf 7674737350748855124028) (lf 103914654638229)) (node (lf 516151) (lf 115461539487826) (lf 516151) (lf 516151)) (node (lf 16040943819) (lf 114356457824336) (lf 16040943819) (lf 16040943819)) (node (lf 3309875) (lf 972878684514353172) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 945849385739485226) (lf 4764803079)) (node (lf 101716168335497) (lf 837755296490618908) (lf 101716168335497) (lf 101716168335497)) (node (lf 120960239353996) (lf 882786897200971796) (lf 120960239353996) (lf 120960239353996)) (node (lf 1693423836756623476) (lf 882780298319101960) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1286285) (lf 1116999920441557020) (lf 990895278289027120) (lf 1286285)) (node (lf 133053122240658) (lf 864786790262145070) (lf 133053122240658) (lf 133053122240658)) (node (lf 14564237461) (lf 107764957872176) (lf 14564237461) (lf 14564237461)) (node (lf 1007711) (lf 6567707499954620760076) (lf 1007711) (lf 1007711))) (node (node (lf 3691192343) (lf 85771570872336) (lf 7305757431078695960632) (lf 3691192343)) (node (lf 136902151184553) (lf 9150449851752004452406) (lf 136902151184553) (lf 136902151184553)) (node (lf 778319) (lf 891820484734795844) (lf 778319) (lf 778319)) (node (lf 3195157) (lf 8117477196528920117260) (lf 3195157) (lf 3195157))) (node (node (lf 778267) (lf 1116978477548142616) (lf 7674737355146901635140) (lf 778267)) (node (lf 1153027620231151776) (lf 860288693024784392) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175194347) (lf 14497079404) (lf 16175194347) (lf 16175194347)) (node (lf 3522875) (lf 9002893894868871446548) (lf 3522875) (lf 3522875)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 7453331375972059414570) (lf 22541666230281)) (node (lf 15772115115) (lf 105563585773596) (lf 15772115115) (lf 15772115115)) (node (lf 131405532717199) (lf 81371108990996) (lf 131405532717199) (lf 131405532717199)) (node (lf 17249018041) (lf 7231952413996934955016) (lf 17249018041) (lf 17249018041))) (node (node (lf 7600842263877932630150) (lf 107215269134388) (lf 936859778536783920) (lf 7600842263877932630150)) (node (lf 11363716799950966136852) (lf 105564793733166) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311441748167) (lf 134155384815664) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023615) (lf 747674511205515276) (lf 2023615) (lf 2023615))) (node (node (lf 10330428900450345598996) (lf 7084333429808762830864) (lf 972886383511781432) (lf 10330428900450345598996)) (node (lf 138001394393259) (lf 136351925076026) (lf 138001394393259) (lf 138001394393259)) (node (lf 133056612319426) (lf 1098986074036666436) (lf 133056612319426) (lf 133056612319426)) (node (lf 3490077) (lf 9002758786880050085908) (lf 3490077) (lf 3490077))) (node (node (lf 1564815) (lf 1080959575597105176) (lf 990899677409542212) (lf 1564815)) (node (lf 5839118407) (lf 118756383383560) (lf 5839118407) (lf 5839118407)) (node (lf 13577380161132323012656) (lf 6936606350433440595976) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3162439) (lf 990873289130475540) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 972878685722312742) (lf 1597573)) (node (lf 56628540203047) (lf 981890277923356696) (lf 8117513262709334491216) (lf 56628540203047)) (node (lf 1663051) (lf 882810539720867852) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 972858892499451912) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 3473791) (lf 990910676686569514) (lf 9597722763)) (node (lf 35737416622121) (lf 819747494782468136) (lf 35737416622121) (lf 35737416622121)) (node (lf 12470512453668972421186) (lf 122610043371558) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926889492573) (lf 972885280778911752) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 936828446616682632) (lf 1135020368882270286) (lf 6936804531906789441586) (lf 936828446616682632)) (node (lf 9076653869361651925142) (lf 1080963973643681844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 1004417078461595704) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195139) (lf 8117369110137863028748) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025421) (lf 9297978747454954586128) (lf 1098997068683182136) (lf 33537051025421)) (node (lf 139101174472891) (lf 131955757547606) (lf 139101174472891) (lf 139101174472891)) (node (lf 16712081577) (lf 990902975072010314) (lf 16712081577) (lf 16712081577)) (node (lf 3359023) (lf 6936777493816350752788) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 3178845) (lf 8117513239619590307878) (lf 10000343173)) (node (lf 1035923583082487942) (lf 6420223628153316507676) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14832771275) (lf 1004393986301149204) (lf 14832771275) (lf 14832771275)) (node (lf 7986896951) (lf 6789167505832317108232) (lf 7986896951) (lf 7986896951))) (node (node (lf 1206980094170578948) (lf 107215269134360) (lf 909828284765110320) (lf 1206980094170578948)) (node (lf 30240126951443) (lf 9150449844055423057960) (lf 30240126951443) (lf 30240126951443)) (node (lf 16443449555) (lf 990885382885965866) (lf 16443449555) (lf 16443449555)) (node (lf 139104664395965) (lf 9002947931467330224136) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161436819) (lf 864770297587499024) (lf 9002893911361545863218) (lf 14161436819)) (node (lf 66524816023605) (lf 1080981565829988404) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810651) (lf 909830485197799484) (lf 1810651) (lf 1810651)) (node (lf 3244301) (lf 8117414146134136815628) (lf 3244301) (lf 3244301))) (node (node (lf 121508719730837) (lf 131951059927056) (lf 7674755365147364638780) (lf 121508719730837)) (node (lf 1564855) (lf 1004379691844468744) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 118761350226002) (lf 15772246187) (lf 15772246187)) (node (lf 3424565) (lf 7231970434992514236436) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 6789203553321033809962) (lf 10134560903)) (node (lf 1515689) (lf 1080949679992504348) (lf 1515689) (lf 1515689)) (node (lf 44535523139655) (lf 909808494965243924) (lf 44535523139655) (lf 44535523139655)) (node (lf 1693423836756623416) (lf 945830694041813000) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 3154255887) (lf 927848736896958504) (lf 909834881834975280) (lf 3154255887)) (node (lf 31339638579221) (lf 6863008546213539004462) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443482261) (lf 122609505796144) (lf 16443482261) (lf 16443482261)) (node (lf 115457138689183988937637950) (lf 7674512144379207122956) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159251) (lf 6420223621556246741008) (lf 8117414170323392626744) (lf 12282159251)) (node (lf 136351858475176) (lf 119858981978166) (lf 136351858475176) (lf 136351858475176)) (node (lf 876645) (lf 936856481008582724) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 8117504218126684389388) (lf 3326229) (lf 3326229))) (node (node (lf 1319067) (lf 819747494782369816) (lf 7674755369545411149892) (lf 1319067)) (node (lf 581699) (lf 1004406080123928584) (lf 581699) (lf 581699)) (node (lf 16040943823) (lf 120953527591004) (lf 16040943823) (lf 16040943823)) (node (lf 3408193) (lf 7674755343157132083220) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 7748515309948968140842) (lf 79790579942186610048679940)) (node (lf 1400973) (lf 113260167282716) (lf 1400973) (lf 1400973)) (node (lf 8781650092566125297806) (lf 1098959680724262932) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389615707) (lf 7748461248061741924360) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143082815497) (lf 138546787147828) (lf 1098989367538040880) (lf 18143082815497)) (node (lf 65424767508531) (lf 113261375242286) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804116066455) (lf 1004406082942500914) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105473) (lf 7748398199865981878284) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 8855220860888101011472) (lf 7674755362948341383224) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 117660629778496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 1004417079401119814) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 7453250299084138692628) (lf 3440927) (lf 3440927))) (node (node (lf 2214830105) (lf 102258474123288) (lf 972891882009526342) (lf 2214830105)) (node (lf 127008023109831) (lf 105012488142856) (lf 127008023109831) (lf 127008023109831)) (node (lf 140753663541456) (lf 7748263089678137262088) (lf 140753663541456) (lf 140753663541456)) (node (lf 3375433) (lf 7453250308979743342630) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 936839987327270950) (lf 90117)) (node (lf 4362346513) (lf 136347495333912) (lf 990900776921169990) (lf 4362346513)) (node (lf 1035945575395639430) (lf 860268902083624972) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7718199347) (lf 6124985639985762959368) (lf 7718199347) (lf 7718199347))) (node (node (lf 92368171745412) (lf 3219847) (lf 7674737340853250474026) (lf 92368171745412)) (node (lf 26941189349415) (lf 131951865233436) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465169) (lf 1004400584578973734) (lf 5436465169) (lf 5436465169)) (node (lf 16980599003) (lf 7231970428395444469768) (lf 16980599003) (lf 16980599003))) (node (node (lf 44533509529617) (lf 13087719478) (lf 1098992666072973360) (lf 44533509529617)) (node (lf 65424633159703) (lf 131953073193006) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 122610043469874) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034753) (lf 882782497342357516) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361555) (lf 864770297587728400) (lf 7748569360841078079544) (lf 10537361555)) (node (lf 35738222026781) (lf 138551351017536) (lf 35738222026781) (lf 35738222026781)) (node (lf 2023655) (lf 122610043633734) (lf 2023655) (lf 2023655)) (node (lf 3227943) (lf 846758097833033748) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3293523) (lf 7305757421183091310630) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 981897974504865816) (lf 990906274479308880) (lf 88859811120682653817520134)) (node (lf 12175328519691862294538) (lf 945832893937762316) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13724936101522781798452) (lf 6567788562548890320904) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13624270987) (lf 878297594512916496) (lf 846774590507466800) (lf 13624270987)) (node (lf 62125695688721) (lf 7084369471799921393704) (lf 62125695688721) (lf 62125695688721)) (node (lf 16309215443) (lf 1099000915765919782) (lf 16309215443) (lf 16309215443)) (node (lf 114852675792889672658419772) (lf 8117459179931387346952) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1812111379) (lf 16107724912) (lf 972878686527619122) (lf 1812111379)) (node (lf 31339772813353) (lf 1135009369000722484) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675210) (lf 105015709368376) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 7453313345080875483148) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569869) (lf 7896071233846752313360) (lf 7453367414664683094076) (lf 51131384569869)) (node (lf 16980123837) (lf 138553095848026) (lf 16980123837) (lf 16980123837)) (node (lf 16644964520) (lf 1099000918181838922) (lf 16644964520) (lf 16644964520)) (node (lf 3211569) (lf 9002812830075578630164) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 9003001991155533185062) (lf 13221601413)) (node (lf 26940786663433) (lf 783712100559470620) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832771269) (lf 860285395295158292) (lf 14832771269) (lf 14832771269)) (node (lf 16712130743) (lf 7748398197666958622728) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940485) (lf 138551552344088) (lf 101162317971504) (lf 9731940485)) (node (lf 92487031319405306755432466) (lf 119858042454056) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443400389) (lf 1099000916034355242) (lf 16443400389) (lf 16443400389)) (node (lf 1139548161054572732) (lf 990910674404868104) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10182728842672787832836) (lf 1134986279256260624) (lf 972891880667349042) (lf 10182728842672787832836)) (node (lf 66524816023593) (lf 16912449588) (lf 66524816023593) (lf 66524816023593)) (node (lf 2072797) (lf 990896933999181884) (lf 2072797) (lf 2072797)) (node (lf 3408145) (lf 882782500026875916) (lf 3408145) (lf 3408145))) (node (node (lf 8117414155484147122316) (lf 9298275985030361579536) (lf 9002947960054632546364) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 1004393985495842824) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1639378441600868458) (lf 122609640243282) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3506487) (lf 972880883537641492) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 7748461266753439596586) (lf 11208417415)) (node (lf 10994736881380318601250) (lf 9297978754052024352796) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405666967755) (lf 1004418175557320724) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712130745) (lf 6789203534629336137736) (lf 16712130745) (lf 16712130745))) (node (node (lf 11745239183) (lf 11677319203) (lf 107759387836464) (lf 11745239183)) (node (lf 33538930286613) (lf 9297978763947629002798) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098997070428668052) (lf 14967046192) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2105535) (lf 9002677717688710758412) (lf 2105535) (lf 2105535))) (node (node (lf 963870385950048390) (lf 92368640737296) (lf 7674728341350577111096) (lf 963870385950048390)) (node (lf 94902964506261946789871642) (lf 105565599039546) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106994141370981130044981282) (lf 118760409915460) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 990910674673303564) (lf 3490073) (lf 3490073))) (node (node (lf 1269911) (lf 1080956277062172696) (lf 972891881875308612) (lf 1269911)) (node (lf 1663171) (lf 909801897895477256) (lf 1663171) (lf 1663171)) (node (lf 8855513644349823500462) (lf 134148204101727) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3547567) (lf 8117504222524730900500) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3359055) (lf 1098969576328527910) (lf 155655)) (node (lf 105563922071696) (lf 12214255640) (lf 9002947967751213940810) (lf 105563922071696)) (node (lf 5436399625) (lf 860280996711710732) (lf 5436399625) (lf 5436399625)) (node (lf 16443662515) (lf 6789068426640514777096) (lf 16443662515) (lf 16443662515))) (node (node (lf 1006739467) (lf 3441021) (lf 972888581595545642) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 783718697629237288) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948559) (lf 1004406082137194534) (lf 16174948559) (lf 16174948559)) (node (lf 16846250203) (lf 7748479262460251439112) (lf 16846250203) (lf 16846250203))) (node (node (lf 82209907429036952849055752) (lf 13087752250) (lf 1098993765584617520) (lf 82209907429036952849055752)) (node (lf 101717107957927) (lf 9298239972726016966702) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 860290895269298232) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050817) (lf 118756651433996) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627475) (lf 1080943082922737680) (lf 9002947957855609290808) (lf 12550627475)) (node (lf 68723570860061) (lf 119860592590926) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 122608834936902) (lf 16040911015) (lf 16040911015)) (node (lf 3424553) (lf 936830091722620948) (lf 3424553) (lf 3424553)))) (node (node (node (lf 872488965) (lf 3473751) (lf 882796793678037030) (lf 872488965)) (node (lf 100616656707719) (lf 1080981565829988376) (lf 120960775454812) (lf 100616656707719)) (node (lf 13893197963) (lf 1004423672578670604) (lf 13893197963) (lf 13893197963)) (node (lf 16980582645) (lf 7305658325498614562824) (lf 16980582645) (lf 16980582645))) (node (node (lf 7453250302387237781643) (lf 963877532305375248) (lf 118759201587248) (lf 7453250302387237781643)) (node (lf 62126769446929) (lf 7084387486198430908456) (lf 62126769446929) (lf 62126769446929)) (node (lf 16309182611) (lf 1004403883382341674) (lf 16309182611) (lf 16309182611)) (node (lf 114852675792886373586534460) (lf 8117477194329896861704) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 82814444134824463330082835) (lf 1135043458626453624) (lf 7305757427780161077298) (lf 82814444134824463330082835)) (node (lf 35737953558553) (lf 1080969471201902644) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 1099000916973879352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 8117396131735627300876) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736230924) (lf 9298023783451228373008) (lf 882808888305942588) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 138555109113976) (lf 1564735) (lf 1564735)) (node (lf 7315742795) (lf 122610043715664) (lf 7315742795) (lf 7315742795)) (node (lf 3195187) (lf 7453313349478921994260) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 3309923) (lf 882798990016774186) (lf 1105927)) (node (lf 12416524455) (lf 9150368772665060474908) (lf 12416524455) (lf 12416524455)) (node (lf 120960239354052) (lf 860290892853379092) (lf 120960239354052) (lf 120960239354052)) (node (lf 16577781943) (lf 801715503818473480) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246853) (lf 10469269532) (lf 936852081955274800) (lf 10537246853)) (node (lf 133603213598867) (lf 9298275998224501112872) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443482329) (lf 122607894986800) (lf 16443482329) (lf 16443482329)) (node (lf 1056879) (lf 9003001974662858768392) (lf 1056879) (lf 1056879))) (node (node (lf 10537312389) (lf 6862891436130552741904) (lf 9003001997752602951730) (lf 10537312389)) (node (lf 106115288719529) (lf 8043645207327418089526) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826911) (lf 1098981670956818492) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 8117459182130410602508) (lf 3522833) (lf 3522833))) (node (node (lf 778273) (lf 837755296490422296) (lf 990895279363031100) (lf 778273)) (node (lf 869299194305118368) (lf 74773166424072) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7584211023) (lf 120960775348316) (lf 7584211023) (lf 7584211023)) (node (lf 3391803) (lf 7674728321559367811092) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3277173) (lf 9002839863767970807850) (lf 1122313)) (node (lf 11745452171) (lf 9297996768450533867548) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967695) (lf 990873288258060308) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712114361) (lf 801715507710803976) (lf 16712114361) (lf 16712114361))) (node (node (lf 11745222791) (lf 1116999921649516590) (lf 990900775847247920) (lf 11745222791)) (node (lf 11363464596172608782356) (lf 9150422825756193669166) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 65426781003799) (lf 7248535600) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056383) (lf 7748380185467472363532) (lf 2056383) (lf 2056383))) (node (node (lf 31338296188937) (lf 783705503489703952) (lf 9002893914660080746552) (lf 31338296188937)) (node (lf 103916399648939) (lf 117660227125306) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 107764958199876) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 1098955282677858316) (lf 3391773) (lf 3391773))) (node (node (lf 1237135) (lf 819750793317302296) (lf 9002956971651933814852) (lf 1237135)) (node (lf 1459221259480481796) (lf 945830694914506760) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129722499121) (lf 6272523563778688778248) (lf 62129722499121) (lf 62129722499121)) (node (lf 3260741) (lf 990910675210174484) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 7453313359374526644262) (lf 1106053)) (node (lf 1384581) (lf 12482723864) (lf 990902975944425546) (lf 1384581)) (node (lf 180324605132808) (lf 860288693293219852) (lf 180324605132808) (lf 180324605132808)) (node (lf 16846315699) (lf 7453151213295266594824) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885804043) (lf 3383707) (lf 972891880130478122) (lf 2885804043)) (node (lf 1071961176664260750) (lf 95668786282536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131955422773392) (lf 909832139229970470) (lf 131955422773392) (lf 131955422773392)) (node (lf 2072701) (lf 9002857859474782650376) (lf 2072701) (lf 2072701))) (node (node (lf 114909770817673) (lf 1116999922857476160) (lf 120953527566384) (lf 114909770817673)) (node (lf 135801968418983) (lf 927841584031383604) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 1004410481391730744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1157563659344281792) (lf 6789203536828359393292) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14698373275) (lf 100065222246416) (lf 9002956965054864048184) (lf 14698373275)) (node (lf 68723570810909) (lf 138552290541646) (lf 68723570810909) (lf 68723570810909)) (node (lf 16712081639) (lf 945866978798223434) (lf 16712081639) (lf 16712081639)) (node (lf 3244331) (lf 81371108605972) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 891803992932794406) (lf 4630618117)) (node (lf 127005338427527) (lf 16643981336) (lf 127005338427527) (lf 127005338427527)) (node (lf 129207314800843) (lf 1098955282677751820) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147495) (lf 747672312182259720) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887580933094851559428) (lf 13086654488) (lf 846777889042399280) (lf 9887580933094851559428)) (node (lf 11216124835161333628944) (lf 7896071247040891846696) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8929206034056095482002) (lf 1004411579963850794) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141304224719069) (lf 972891877848776712) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161191059) (lf 79168327057424) (lf 972885283597484082) (lf 14161191059)) (node (lf 66524279136281) (lf 1080977167783411764) (lf 66524279136281) (lf 66524279136281)) (node (lf 191321265094684) (lf 891816086688284732) (lf 191321265094684) (lf 191321265094684)) (node (lf 3326217) (lf 7674692288364302270476) (lf 3326217) (lf 3326217))) (node (node (lf 121508719763613) (lf 119856431841296) (lf 972886383780216892) (lf 121508719763613)) (node (lf 516143) (lf 14497079391) (lf 516143) (lf 516143)) (node (lf 16040943787) (lf 122609506025552) (lf 16040943787) (lf 16040943787)) (node (lf 3326259) (lf 8117396136133673811988) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617368583) (lf 3260781) (lf 990885382684278826) (lf 2617368583)) (node (lf 12416524455) (lf 864776894657495068) (lf 12416524455) (lf 12416524455)) (node (lf 120959836651660) (lf 1004410478975811604) (lf 120959836651660) (lf 120959836651660)) (node (lf 13872528070710259515448) (lf 891787497708060680) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1171471) (lf 1135014318951071772) (lf 103361341259824) (lf 1171471)) (node (lf 133053390676114) (lf 11677368366) (lf 133053390676114) (lf 133053390676114)) (node (lf 16443449493) (lf 107758515421232) (lf 16443449493) (lf 16443449493)) (node (lf 974959) (lf 6789068428839538032652) (lf 974959) (lf 974959))) (node (node (lf 5838675991) (lf 8855139796094808195088) (lf 7453331383668640809016) (lf 5838675991)) (node (lf 105565532897448) (lf 9298023804341949300790) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827035) (lf 1004411581708681284) (lf 1827035) (lf 1827035)) (node (lf 3227925) (lf 9002920912068589207564) (lf 3227925) (lf 3227925))) (node (node (lf 188431) (lf 1134992876326060056) (lf 972886384317087812) (lf 188431)) (node (lf 1153027620231119008) (lf 1004403881100640264) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194343) (lf 14496399455) (lf 16175194343) (lf 16175194343)) (node (lf 3244349) (lf 972886381095862292) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1677860873) (lf 3375481) (lf 7674692304856976687146) (lf 1677860873)) (node (lf 129205167055019) (lf 8855301932278463594524) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532684431) (lf 122605479493652) (lf 131405532684431) (lf 131405532684431)) (node (lf 16711884985) (lf 7305739390291907379208) (lf 16711884985) (lf 16711884985))) (node (node (lf 1187857) (lf 426019) (lf 118760812396592) (lf 1187857)) (node (lf 1499191) (lf 8855301942174068244526) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 860288695843356722) (lf 135804250415303) (lf 135804250415303)) (node (lf 1958111) (lf 9002758782482003574796) (lf 1958111) (lf 1958111))) (node (node (lf 10330428896601853558792) (lf 7895990169053459496976) (lf 8117459206319666413624) (lf 10330428896601853558792)) (node (lf 138001260109995) (lf 138550948364346) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 1098986069003329604) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 765693303735009300) (lf 3522845) (lf 3522845))) (node (node (lf 1826959) (lf 1116988373152940056) (lf 9003002007648207601732) (lf 1826959)) (node (lf 6912860231) (lf 122610043125768) (lf 6912860231) (lf 6912860231)) (node (lf 13577380161132188794928) (lf 7231754255613330292744) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3211591) (lf 9003001981259928535060) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 8117396146029278461990) (lf 1138823)) (node (lf 56628003266567) (lf 12885426200) (lf 9002956978249003581520) (lf 56628003266567)) (node (lf 50033081278475) (lf 882782499154460684) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727597867061) (lf 8117233999950018412552) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10403029131) (lf 3506559) (lf 118758665191466) (lf 10403029131)) (node (lf 26941189333009) (lf 864783491727261736) (lf 26941189333009) (lf 26941189333009)) (node (lf 12470404365078690807826) (lf 990896932522786854) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727329366109) (lf 8117450172732132589576) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 936836693155233932) (lf 14362894422) (lf 7231952437086679138354) (lf 936836693155233932)) (node (lf 9076653869361651826838) (lf 1116992771199516724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 1004418177973239864) (lf 121510733439131) (lf 121510733439131)) (node (lf 3219847) (lf 9002812825677532119052) (lf 3219847) (lf 3219847))) (node (node (lf 18143888187405) (lf 7084387473004291375120) (lf 990893080339775544) (lf 18143888187405)) (node (lf 12685107357) (lf 136353804124246) (lf 12685107357) (lf 12685107357)) (node (lf 16644964582) (lf 1004423676739420234) (lf 16644964582) (lf 16644964582)) (node (lf 3408175) (lf 7453286327881157722132) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1122437) (lf 3244381) (lf 9002956955159259398182) (lf 1122437)) (node (lf 1035927981128999046) (lf 756690502795198492) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027415693) (lf 860280997248581652) (lf 14027415693) (lf 14027415693)) (node (lf 7986667575) (lf 6936741458422261956616) (lf 7986667575) (lf 7986667575))) (node (node (lf 1206980094371930116) (lf 113262784528408) (lf 936849882931986480) (lf 1206980094371930116)) (node (lf 32439150206995) (lf 9298023796645367906344) (lf 32439150206995) (lf 32439150206995)) (node (lf 14564352149) (lf 1004423674591936554) (lf 14564352149) (lf 14564352149)) (node (lf 1153060609606975708) (lf 972892977360420872) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 7748434236364146507923) (lf 963849490866044944) (lf 972886383109128242) (lf 7748434236364146507923)) (node (lf 31339638497305) (lf 1135024762163740724) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980353243) (lf 945860937725395004) (lf 16980353243) (lf 16980353243)) (node (lf 3260685) (lf 846753703007846412) (lf 3260685) (lf 3260685))) (node (node (lf 6936696433977169445004) (lf 136349106503696) (lf 8117477222917199183932) (lf 6936696433977169445004)) (node (lf 1564847) (lf 666607518017028104) (lf 1564847) (lf 1564847)) (node (lf 1126030764498567338) (lf 118761349439570) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506485) (lf 7305757411287486660628) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208302727) (lf 3375473) (lf 9002812842170206535722) (lf 11208302727)) (node (lf 1384585) (lf 1134992876326256668) (lf 1384585) (lf 1384585)) (node (lf 43435743043599) (lf 1004413777510744084) (lf 43435743043599) (lf 43435743043599)) (node (lf 1693423836756607032) (lf 118756382998536) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 5301739535) (lf 963877533915988008) (lf 936856480001851440) (lf 5301739535)) (node (lf 64325255864371) (lf 7084369475098456277038) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443285653) (lf 115461539381296) (lf 16443285653) (lf 16443285653)) (node (lf 2105595) (lf 7748299120674179547148) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 756683905725431824) (lf 846777892263657528) (lf 14429642899)) (node (lf 136352328261800) (lf 131953610063926) (lf 136352328261800) (lf 136352328261800)) (node (lf 942181) (lf 1004417079266902084) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 936825695555420172) (lf 3375385) (lf 3375385))) (node (node (lf 1319063) (lf 864783491727163416) (lf 7748542345840383574084) (lf 1319063)) (node (lf 614467) (lf 882810539452432392) (lf 614467) (lf 614467)) (node (lf 16040943791) (lf 122610311331932) (lf 16040943791) (lf 16040943791)) (node (lf 3440961) (lf 8117477200926966628372) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92918464454791) (lf 3473785) (lf 972885283060613162) (lf 92918464454791)) (node (lf 12684976269) (lf 8855364982673246896156) (lf 12684976269) (lf 12684976269)) (node (lf 8781650092566125265038) (lf 1099000914557960212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389615675) (lf 972878683709046792) (lf 8389615675) (lf 8389615675))) (node (node (lf 26939175837705) (lf 138551552344116) (lf 945870276460675120) (lf 26939175837705)) (node (lf 31339772698647) (lf 9150512897748741242926) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 882810542271004722) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8658067577) (lf 972870987395973132) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107144219) (lf 9150368766067990708240) (lf 972888582535069752) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 8855401031261475225664) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449927719) (lf 945864779774967878) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 972870987932844052) (lf 3490079) (lf 3490079))) (node (node (lf 2214830097) (lf 105557411659800) (lf 936857581392625734) (lf 2214830097)) (node (lf 118211393151111) (lf 74774039224328) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990771) (lf 972854494452875272) (lf 1990771) (lf 1990771)) (node (lf 3424585) (lf 801731996492890150) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 118758396264486) (lf 155653)) (node (lf 10805813393) (lf 138546787024920) (lf 9003002008747719229510) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 666609717040283660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577896691) (lf 6272559592575707807752) (lf 16577896691) (lf 16577896691))) (node (node (lf 92368641532038) (lf 3375485) (lf 972886382572257322) (lf 92368641532038)) (node (lf 61026184060971) (lf 136349911810076) (lf 61026184060971) (lf 61026184060971)) (node (lf 62127843434513) (lf 860288695038050342) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980598971) (lf 7305757404690416893960) (lf 16980598971) (lf 16980598971))) (node (node (lf 82209907356971112272592904) (lf 1080971125167358006) (lf 118761349333040) (lf 82209907356971112272592904)) (node (lf 93694038668630720082395158) (lf 136351119769646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711885015) (lf 1004423675128807474) (lf 16711885015) (lf 16711885015)) (node (lf 8657969217) (lf 891789696731316236) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 927820693310439440) (lf 972891881070002232) (lf 10537361547)) (node (lf 68723839311931) (lf 9150666030031676768320) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892551) (lf 990900776048754758) (lf 1892551) (lf 1892551)) (node (lf 3260711) (lf 882786895388868628) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3342675) (lf 7674692302657953431590) (lf 1597587)) (node (lf 100617059377319) (lf 13825064984) (lf 9003002014245277368400) (lf 100617059377319)) (node (lf 99740291233317385788735498) (lf 118760074739724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724936103172250566708) (lf 6789149491433807593480) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11476885643) (lf 79168327147536) (lf 882803388063301680) (lf 11476885643)) (node (lf 35737416572945) (lf 100066832859176) (lf 35737416572945) (lf 35737416572945)) (node (lf 14430134419) (lf 105014769352746) (lf 14430134419) (lf 14430134419)) (node (lf 114852675792889672658288700) (lf 891787500258377736) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3422724115) (lf 16644595832) (lf 8117396152626348228658) (lf 3422724115)) (node (lf 31339772813337) (lf 927847081589604404) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191345281055680184474) (lf 101162318291000) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3318163) (lf 7674674273965792755724) (lf 3318163) (lf 3318163))) (node (node (lf 85835946946058649289785356) (lf 105562780467216) (lf 7674728343549600366652) (lf 85835946946058649289785356)) (node (lf 139101174472861) (lf 9298276025712291807322) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925227) (lf 945870277333106768) (lf 1925227) (lf 1925227)) (node (lf 3244337) (lf 6936804515414115024916) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1220741) (lf 3162467) (lf 1098969576329019430) (lf 1220741)) (node (lf 31338833174537) (lf 7084333436405832597532) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027366541) (lf 1004400583371014164) (lf 14027366541) (lf 14027366541)) (node (lf 16577880279) (lf 972870987127537672) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537279629) (lf 878301993364799516) (lf 1098979471933243440) (lf 10537279629)) (node (lf 102816619585683) (lf 131952670539816) (lf 102816619585683) (lf 102816619585683)) (node (lf 14161584277) (lf 105015306240048) (lf 14161584277) (lf 14161584277)) (node (lf 1153060609204125884) (lf 118756383490056) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10182836929063844724740) (lf 6198808649475800924176) (lf 9002947954557074407474) (lf 10182836929063844724740)) (node (lf 66524816023577) (lf 1135039055815114804) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810589) (lf 990895278490615868) (lf 1810589) (lf 1810589)) (node (lf 3440913) (lf 9002893890470824935436) (lf 3440913) (lf 3440913))) (node (node (lf 8117414157133615890572) (lf 756690501989793816) (lf 990910677894529084) (lf 8117414157133615890572)) (node (lf 96718788228421268288176160) (lf 765686709819359240) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1639378441399517284) (lf 1098993765584724050) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522871) (lf 8117414150532183326740) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 972878685990748202) (lf 13355901063)) (node (lf 10994736874783047434250) (lf 7084387479601361141788) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858300559) (lf 118760074805268) (lf 114912858300559) (lf 114912858300559)) (node (lf 17249018101) (lf 6936777487219280986120) (lf 17249018101) (lf 17249018101))) (node (node (lf 13892722831) (lf 11677491246) (lf 1098986069003108400) (lf 13892722831)) (node (lf 64325524332597) (lf 7084387489496965791790) (lf 64325524332597) (lf 64325524332597)) (node (lf 1098999269451923604) (lf 120959097602096) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2056439) (lf 747674507178983436) (lf 2056439) (lf 2056439))) (node (node (lf 13745439023113) (lf 8855193839290336739344) (lf 972885284000137272) (lf 13745439023113)) (node (lf 94905178124558541550665770) (lf 8855301948771138011194) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925351) (lf 122610043617348) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 118756651925516) (lf 3522841) (lf 3522841))) (node (node (lf 1269903) (lf 1116985074618007576) (lf 936856481880997956) (lf 1269903)) (node (lf 1728707) (lf 1004413776705437704) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 134155384815724) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 936830093601931284) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3408207) (lf 9002812839971183280166) (lf 155659)) (node (lf 319523) (lf 1080963973643681816) (lf 8117513259410799607882) (lf 319523)) (node (lf 5436383241) (lf 105012756086796) (lf 5436383241) (lf 5436383241)) (node (lf 16577880275) (lf 6936642379230459625480) (lf 16577880275) (lf 16577880275))) (node (node (lf 1812045835) (lf 3506557) (lf 8117477213021594533930) (lf 1812045835)) (node (lf 96218744414351) (lf 6715398561528040243240) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448465) (lf 882810541465698342) (lf 14027448465) (lf 14027448465)) (node (lf 16846250171) (lf 972880882732335112) (lf 16846250171) (lf 16846250171))) (node (node (lf 114908697059469) (lf 1116999922454822970) (lf 120960775323696) (lf 114908697059469)) (node (lf 135802102669491) (lf 9298276001523035996206) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626206978123) (lf 1004406083345154104) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018097) (lf 990868890009862156) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111123) (lf 1134986279256490000) (lf 972892980581646392) (lf 14698111123)) (node (lf 35738221977629) (lf 9298140911126400680014) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781959) (lf 1098987168514957382) (lf 16577781959) (lf 16577781959)) (node (lf 3457321) (lf 945837291111579668) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 9002893904764476096550) (lf 1409359877)) (node (lf 127005875314855) (lf 1135024762163740696) (lf 134154915053676) (lf 127005875314855)) (node (lf 15772377291) (lf 105012756578316) (lf 15772377291) (lf 15772377291)) (node (lf 138555110105330) (lf 7674593206973476683784) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1155085) (lf 13087408144) (lf 990889780730806320) (lf 1155085)) (node (lf 11215908654132681310224) (lf 102265856147496) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 133605361377491) (lf 860290894329774122) (lf 133605361377491) (lf 133605361377491)) (node (lf 139105067245789) (lf 909801898767892488) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10134659219) (lf 702640708586242064) (lf 972880885550907442) (lf 10134659219)) (node (lf 66524816023607) (lf 1116998268757737524) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 882810542942093372) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 828739304498331660) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186389) (lf 113259361976336) (lf 9002893916859104002108) (lf 103914386186389)) (node (lf 532543) (lf 12818571312) (lf 532543) (lf 532543)) (node (lf 7315742763) (lf 990906273606893648) (lf 7315742763) (lf 7315742763)) (node (lf 3227955) (lf 7674674278363839266836) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1006706695) (lf 3342691) (lf 909820588183650346) (lf 1006706695)) (node (lf 11342766217) (lf 9297942725255005323292) (lf 11342766217) (lf 11342766217)) (node (lf 990906280788394124) (lf 1004406080929234964) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16577650871) (lf 828737101985349640) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246853) (lf 10469531676) (lf 945859281344233520) (lf 10537246853)) (node (lf 102266796662930) (lf 819750793317351470) (lf 102266796662930) (lf 102266796662930)) (node (lf 14832836757) (lf 105015977410608) (lf 14832836757) (lf 14832836757)) (node (lf 1056863) (lf 1098953083654602760) (lf 1056863) (lf 1056863))) (node (node (lf 85771907383428) (lf 7084252365015470014480) (lf 1098976173398786098) (lf 85771907383428)) (node (lf 136902151184567) (lf 105565330604086) (lf 136902151184567) (lf 136902151184567)) (node (lf 778331) (lf 1099000917242314812) (lf 778331) (lf 778331)) (node (lf 3391763) (lf 891789699281633292) (lf 3391763) (lf 3391763))) (node (node (lf 221207) (lf 864776894657298456) (lf 9003002003250161090620) (lf 221207)) (node (lf 1153027620231151800) (lf 860285394489851912) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584210991) (lf 122610312216668) (lf 7584210991) (lf 7584210991)) (node (lf 3440955) (lf 972885281584218132) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13745036271623) (lf 3309941) (lf 7231970447087142141994) (lf 13745036271623)) (node (lf 15772016811) (lf 7600923335263932383260) (lf 15772016811) (lf 15772016811)) (node (lf 131405532717255) (lf 1004423673115541524) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641107641) (lf 9002812823478508863496) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 13892706439) (lf 107214597963828) (lf 108858899480624) (lf 13892706439)) (node (lf 11363716799950966136882) (lf 9297996778346138517550) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12618104422856248672278) (lf 134153237332016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023663) (lf 972868788372684812) (lf 2023663) (lf 2023663))) (node (node (lf 84626873552489231146975240) (lf 6715398548333900709904) (lf 7453376419664914595896) (lf 84626873552489231146975240)) (node (lf 103916399648923) (lf 119859250413626) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 107759388057668) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 747678905225494548) (lf 3440925) (lf 3440925))) (node (node (lf 1564823) (lf 864786790262095896) (lf 118760410021956) (lf 1564823)) (node (lf 1613957) (lf 1004418174752014344) (lf 1613957) (lf 1613957)) (node (lf 13577380161132323242064) (lf 630578717843881992) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3293509) (lf 118757188796436) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 7674674288259443916838) (lf 1138821)) (node (lf 1376388) (lf 1135009369000722456) (lf 9003002010946742485066) (lf 1376388)) (node (lf 180325276237832) (lf 1004403881369075724) (lf 180325276237832) (lf 180325276237832)) (node (lf 16309182643) (lf 7674512142180183867400) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033385995) (lf 3408255) (lf 8117513241818613563434) (lf 5033385995)) (node (lf 1071961176664227982) (lf 8855220874082240544808) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 945847187588923430) (lf 1728595) (lf 1728595)) (node (lf 68727732084845) (lf 7305793433487435923464) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 720655664502898824) (lf 963883583041880142) (lf 1098999263142838320) (lf 720655664502898824)) (node (lf 7010591510958326464662) (lf 963870381587218484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 1004411580903374904) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 7231925394598193938444) (lf 3162371) (lf 3162371))) (node (node (lf 8043618171440365453450) (lf 8855256889685120040976) (lf 990910677626093624) (lf 8043618171440365453450)) (node (lf 11658900736126696718364) (lf 119861129461846) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16175128745) (lf 118760813355082) (lf 16175128745) (lf 16175128745)) (node (lf 3309867) (lf 1098959680723877908) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 8117477210822571278374) (lf 4630683653)) (node (lf 819750800968704134) (lf 16912449560) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8634058124478159274122) (lf 1099000914021089292) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147479) (lf 9002758780282980319240) (lf 8121147479) (lf 8121147479))) (node (node (lf 1206973497100812292) (lf 107214597963800) (lf 882806686598234160) (lf 1206973497100812292)) (node (lf 1466419) (lf 105564391079976) (lf 1466419) (lf 1466419)) (node (lf 14832836819) (lf 945860936517435434) (lf 14832836819) (lf 14832836819)) (node (lf 141304224719037) (lf 8117504215927661133832) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12013723795) (lf 819734300642705424) (lf 8117450195821876772914) (lf 12013723795)) (node (lf 35737953542185) (lf 1135020364117164084) (lf 35737953542185) (lf 35737953542185)) (node (lf 1567320846287716380) (lf 1004411581171810364) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3178765) (lf 7748479264659274694668) (lf 3178765) (lf 3178765))) (node (node (lf 103914386137229) (lf 9150566924451595370512) (lf 891816087560699964) (lf 103914386137229)) (node (lf 1581247) (lf 860264503768612872) (lf 1581247) (lf 1581247)) (node (lf 16846250187) (lf 1098992666073096272) (lf 16846250187) (lf 16846250187)) (node (lf 3375413) (lf 828743702544842772) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 93465736511530) (lf 4765048839)) (node (lf 11342766217) (lf 981870486713958428) (lf 11342766217) (lf 11342766217)) (node (lf 120960239304844) (lf 891794096455729172) (lf 120960239304844) (lf 120960239304844)) (node (lf 13872528070710259515448) (lf 909801896485978120) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1140973579) (lf 107213658423336) (lf 1098981670956531760) (lf 1140973579)) (node (lf 1089973376620322962) (lf 1080959575597154350) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16443482309) (lf 122608700391472) (lf 16443482309) (lf 16443482309)) (node (lf 974943) (lf 6936642381429482881036) (lf 974943) (lf 974943))) (node (node (lf 3691175955) (lf 9150287701274697891856) (lf 7674692312553558081592) (lf 3691175955)) (node (lf 1116998273120780456) (lf 113261912113206) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827031) (lf 909834889686761540) (lf 1827031) (lf 1827031)) (node (lf 3277077) (lf 7748569336651822268428) (lf 3277077) (lf 3277077))) (node (node (lf 778263) (lf 783718697226534936) (lf 891820485607211076) (lf 778263)) (node (lf 1597507) (lf 846751500964691976) (lf 1597507) (lf 1597507)) (node (lf 16175194319) (lf 134154915668084) (lf 16175194319) (lf 16175194319)) (node (lf 3350935) (lf 891794097328144404) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751602697) (lf 3408249) (lf 7453367404769078444074) (lf 2751602697)) (node (lf 1053944579064422538) (lf 9150449837458353291292) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8781650092566125297862) (lf 1098959680724000788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445854497302812229816) (lf 7453313342881852227592) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 26939175854093) (lf 1597492) (lf 990902974870536240) (lf 26939175854093)) (node (lf 31339772796967) (lf 9150449847353957941294) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 1004403883919212594) (lf 119311441649815) (lf 119311441649815)) (node (lf 1958079) (lf 6789167508031340363788) (lf 1958079) (lf 1958079))) (node (node (lf 10330428900450345598984) (lf 8043564121643404345360) (lf 891813888537444408) (lf 10330428900450345598984)) (node (lf 7010609527555859234970) (lf 113262583201856) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693637) (lf 1099000917779185732) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 6789167512429386874900) (lf 3359007) (lf 3359007))) (node (node (lf 8191210140627507527822) (lf 1135002771930857496) (lf 1098986069003436100) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 990866691188293640) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194321) (lf 7453115184498247565320) (lf 16175194321) (lf 16175194321)) (node (lf 3227975) (lf 1098959680724369428) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3195219) (lf 828753598149492774) (lf 1204359)) (node (lf 56628540137479) (lf 1080969471201902616) (lf 990910679236706384) (lf 56628540137479)) (node (lf 12175328519692063694914) (lf 1004411577950584844) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13724936103172250681444) (lf 666607518889443336) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476770955) (lf 3539327) (lf 990885383758381098) (lf 11476770955)) (node (lf 62125695688745) (lf 11274715176) (lf 62125695688745) (lf 62125695688745)) (node (lf 12470512451469747699730) (lf 1004423674323501094) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329366077) (lf 882780301003620360) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 936836693155233928) (lf 1080981571400237142) (lf 7453313365971596410930) (lf 936836693155233928)) (node (lf 9076653868811560468630) (lf 1135007169977434164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 118760075100216) (lf 138003542139083) (lf 138003542139083)) (node (lf 3227907) (lf 6936804511016068513804) (lf 3227907) (lf 3227907))) (node (node (lf 33537050976269) (lf 102264245534736) (lf 9003002001051137835064) (lf 33537050976269)) (node (lf 16980091067) (lf 138552827412566) (lf 16980091067) (lf 16980091067)) (node (lf 136355549855912) (lf 111057922941002) (lf 136355549855912) (lf 136355549855912)) (node (lf 3457327) (lf 7674647256766074994708) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221568645) (lf 3277149) (lf 990910676418134054) (lf 13221568645)) (node (lf 1035927981531652230) (lf 7084306414808068325404) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832722117) (lf 1004396185324437524) (lf 14832722117) (lf 14832722117)) (node (lf 16712130803) (lf 7231889363602151653384) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940491) (lf 117660831105048) (lf 945857082320945200) (lf 9731940491)) (node (lf 63225878454323) (lf 113260972589096) (lf 63225878454323) (lf 63225878454323)) (node (lf 14832787653) (lf 105014769844266) (lf 14832787653) (lf 14832787653)) (node (lf 1153060609606975676) (lf 8117513223126915891208) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1220629) (lf 9663873040) (lf 891810590002561074) (lf 1220629)) (node (lf 66524279119913) (lf 14630469684) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853149) (lf 118760075132988) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 9002857861673805905932) (lf 3293453) (lf 3293453))) (node (node (lf 8117288054694580748428) (lf 138548129792016) (lf 972891881338437692) (lf 8117288054694580748428)) (node (lf 1581121) (lf 1004384089891045384) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314408036) (lf 990907373118521426) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359031) (lf 7453331363877431509012) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3408241) (lf 7231952432688632627242) (lf 13355786375)) (node (lf 12416524425) (lf 7084369465202851627036) (lf 12416524425) (lf 12416524425)) (node (lf 100949364644900102929465358) (lf 936830092729516052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130805) (lf 990866690986606600) (lf 16712130805) (lf 16712130805))) (node (node (lf 5301985295) (lf 107214061076526) (lf 945863679390810160) (lf 5301985295)) (node (lf 33538661834773) (lf 100067235512366) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269854691524) (lf 122609640030256) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2105591) (lf 972858892767887372) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 6715371526736136437776) (lf 9002857885863061717048) (lf 12282159239)) (node (lf 1531963) (lf 136351656640566) (lf 1531963) (lf 1531963)) (node (lf 827427) (lf 945863686705791044) (lf 827427) (lf 827427)) (node (lf 3408153) (lf 9002947933666353479692) (lf 3408153) (lf 3408153))) (node (node (lf 1319055) (lf 927833887449874456) (lf 972888583340376132) (lf 1319055)) (node (lf 680003) (lf 882780300131205128) (lf 680003) (lf 680003)) (node (lf 16040911055) (lf 1098999263142862940) (lf 16040911055) (lf 16040911055)) (node (lf 3473729) (lf 9002920916466635718676) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92918464454789) (lf 3506553) (lf 8117450191423830261802) (lf 92918464454789)) (node (lf 1548429) (lf 117658213859356) (lf 1548429) (lf 1548429)) (node (lf 8781650092016033906830) (lf 860280998456541222) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255135803) (lf 8117396129536604045320) (lf 8255135803) (lf 8255135803))) (node (node (lf 44531361882121) (lf 878304194132918326) (lf 118761215098928) (lf 44531361882121)) (node (lf 65424767508519) (lf 117659421818926) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 1004410480989077554) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8658067569) (lf 9002776796880513089548) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107127827) (lf 9297942718657935556624) (lf 8117477220718175928376) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 119859653066816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986798631) (lf 1004418178912763974) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 9002776801278559600660) (lf 3522847) (lf 3522847))) (node (node (lf 4362346525) (lf 117653515960344) (lf 9002947965552190685254) (lf 4362346525)) (node (lf 1035945575865442498) (lf 122604674187272) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852679251) (lf 8117197971152999383048) (lf 7852679251) (lf 7852679251)) (node (lf 3457353) (lf 828753594659766310) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 990883183661023270) (lf 286725)) (node (lf 12953329821) (lf 864791188308672536) (lf 1098987168515063878) (lf 12953329821)) (node (lf 5436399685) (lf 1004384090159480844) (lf 5436399685) (lf 5436399685)) (node (lf 16846332147) (lf 666607514862911496) (lf 16846332147) (lf 16846332147))) (node (node (lf 92368641532036) (lf 3391869) (lf 8117459198623085019178) (lf 92368641532036)) (node (lf 61026049810471) (lf 138548935098396) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965201) (lf 1004403883113906214) (lf 7583965201) (lf 7583965201)) (node (lf 16846315739) (lf 7453331357280361742344) (lf 16846315739) (lf 16846315739))) (node (node (lf 82209907429028706310520840) (lf 1116999922186387510) (lf 990907372917112880) (lf 82209907429028706310520840)) (node (lf 93696104730989123407855638) (lf 138550143057966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16644776150) (lf 105015306715186) (lf 16644776150) (lf 16644776150)) (node (lf 17249050873) (lf 909804095509233676) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550643867) (lf 981863889644191760) (lf 8117504242315940200504) (lf 12550643867)) (node (lf 33539064504349) (lf 9298239982621621616704) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892519) (lf 1004423676470984774) (lf 1892519) (lf 1892519)) (node (lf 3309863) (lf 891794094777827348) (lf 3309863) (lf 3309863)))) (node (node (node (lf 873778601320824964) (lf 3359063) (lf 7674728331454972461094) (lf 873778601320824964)) (node (lf 96218610196615) (lf 1135020364117164056) (lf 1098992666073202768) (lf 96218610196615)) (node (lf 14698537163) (lf 118756651819020) (lf 14698537163) (lf 14698537163)) (node (lf 16712114419) (lf 6936723444023752441864) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624369291) (lf 107212047810576) (lf 936846584397054000) (lf 13624369291)) (node (lf 62126769446953) (lf 9150404808059149271080) (lf 62126769446953) (lf 62126769446953)) (node (lf 16309248211) (lf 860285396771553322) (lf 16309248211) (lf 16309248211)) (node (lf 114852675792889672121417788) (lf 9002902895471056437256) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570207763) (lf 16913031292) (lf 9002839868166017318962) (lf 5570207763)) (node (lf 66524279136309) (lf 963875879145439284) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 122607895412792) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326211) (lf 7748461250260765179916) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280084) (lf 8855301925681393827856) (lf 7748515319844572790844) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 136355548954736) (lf 16980091037) (lf 16980091037)) (node (lf 7449976939) (lf 118761216008272) (lf 7449976939) (lf 7449976939)) (node (lf 3309873) (lf 7231952420594004721684) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3228003) (lf 828755793683021866) (lf 13221666949)) (node (lf 31339370061833) (lf 95667980976156) (lf 31339370061833) (lf 31339370061833)) (node (lf 14832771213) (lf 860288693830090772) (lf 14832771213) (lf 14832771213)) (node (lf 16577880247) (lf 8117333079141820743688) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537279629) (lf 878304192388087836) (lf 882808885621522480) (lf 10537279629)) (node (lf 133603213631667) (lf 136350717116456) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443400341) (lf 122607492284464) (lf 16443400341) (lf 16443400341)) (node (lf 1056891) (lf 1098997065461956616) (lf 1056891) (lf 1056891))) (node (node (lf 10182836931262867980292) (lf 6420169578360718196752) (lf 118759202062386) (lf 10182836931262867980292)) (node (lf 66524279021593) (lf 7084387493895012302902) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353181) (lf 105015977803836) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 7674737324360576057356) (lf 3457297) (lf 3457297))) (node (node (lf 270359) (lf 85765396856856) (lf 118759873151036) (lf 270359)) (node (lf 96718788228421268019740704) (lf 1004396184519131144) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1639378441600868452) (lf 1099000918718709842) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3277113) (lf 846758101054357524) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 8117396148228301717546) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 102265050841116) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967751) (lf 118757188689940) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303956283609) (lf 972875385174114312) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11745222795) (lf 13087653934) (lf 936857579513495600) (lf 11745222795)) (node (lf 64325255864341) (lf 102266258800686) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269854576788) (lf 120952655151152) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2056431) (lf 6789149493632830849036) (lf 2056431) (lf 2056431))) (node (node (lf 31338296188949) (lf 9150341744470226436112) (lf 8117450199120411656248) (lf 31338296188949)) (node (lf 94905178124558541550665754) (lf 9298023806540972556346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 990899676537126980) (lf 1990887) (lf 1990887)) (node (lf 3244315) (lf 990868891083964428) (lf 3244315) (lf 3244315))) (node (node (lf 1564827) (lf 1134999473395925016) (lf 9002947964452679057476) (lf 1564827)) (node (lf 1613893) (lf 936823495659749384) (lf 1613893) (lf 1613893)) (node (lf 62129856946225) (lf 5460866824533992112136) (lf 62129856946225) (lf 62129856946225)) (node (lf 3195205) (lf 9002947938064399990804) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3440975) (lf 6936804525309719674918) (lf 286739)) (node (lf 352291) (lf 1116992771199516696) (lf 9002956974950468698186) (lf 352291)) (node (lf 180325276237892) (lf 860285394758287372) (lf 180325276237892) (lf 180325276237892)) (node (lf 16577880243) (lf 7231790284410349322248) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885787659) (lf 3539325) (lf 909820590465564714) (lf 2885787659)) (node (lf 855780147877691534) (lf 6862972514117985091624) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132505178595473) (lf 882796792805621798) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846119099) (lf 8117414143935113560072) (lf 16846119099) (lf 16846119099))) (node (node (lf 114908697043081) (lf 1135014320964337722) (lf 14496399408) (lf 114908697043081)) (node (lf 101717107859607) (lf 837769590141796404) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398212635) (lf 882810542673657912) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018049) (lf 76973062094860) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550627467) (lf 7084369458605781860368) (lf 8117513249515194957880) (lf 12550627467)) (node (lf 68723839311925) (lf 131955220676686) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781927) (lf 1099000917913403462) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 118757188304916) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3539287) (lf 972886382303821862) (lf 4630585349)) (node (lf 100617059360903) (lf 14630469656) (lf 1098999263142969436) (lf 100617059360903)) (node (lf 14698504331) (lf 76973062479884) (lf 14698504331) (lf 14698504331)) (node (lf 2023543) (lf 972868788104249352) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559941) (lf 1080971122617221136) (lf 97863783039024) (lf 15944059559941)) (node (lf 11216124835161333678120) (lf 9297996775047603634216) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 133605092909203) (lf 882810541734133802) (lf 133605092909203) (lf 133605092909203)) (node (lf 139105067245757) (lf 9002920909869565952008) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10403094675) (lf 756683904919994384) (lf 9002857882564526833714) (lf 10403094675)) (node (lf 31339772715033) (lf 1135012667535654964) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 882808887433527356) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227913) (lf 9002839847275296391180) (lf 3227913) (lf 3227913))) (node (node (lf 121508719730843) (lf 117657408552976) (lf 7453376421863937851452) (lf 121508719730843)) (node (lf 516155) (lf 107764958093380) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 1004423677142073424) (lf 7181262891) (lf 7181262891)) (node (lf 3277107) (lf 7748461254658811691028) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 936842186350526506) (lf 2617319431)) (node (lf 1384615) (lf 819740897712701468) (lf 1384615) (lf 1384615)) (node (lf 114362766885004) (lf 882810540257738772) (lf 114362766885004) (lf 114362766885004)) (node (lf 2039929) (lf 846751500763267080) (lf 2039929) (lf 2039929))) (node (node (lf 1155205) (lf 13087506460) (lf 118759872757808) (lf 1155205)) (node (lf 133053390700723) (lf 837765192095268910) (lf 133053390700723) (lf 133053390700723)) (node (lf 16443449541) (lf 122608163455024) (lf 16443449541) (lf 16443449541)) (node (lf 1007735) (lf 666609713886167052) (lf 1007735) (lf 1007735))) (node (node (lf 1237015) (lf 7600761199080276983824) (lf 7231970454783723536440) (lf 1237015)) (node (lf 136901614297257) (lf 8855301946572114755638) (lf 136901614297257) (lf 136901614297257)) (node (lf 778327) (lf 891820491177246788) (lf 778327) (lf 778327)) (node (lf 3178773) (lf 9002902897670079692812) (lf 3178773) (lf 3178773))) (node (node (lf 221199) (lf 10469212184) (lf 7453376426261984362564) (lf 221199)) (node (lf 9445602264933595545760) (lf 1004400582565707784) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449731119) (lf 14496399423) (lf 7449731119) (lf 7449731119)) (node (lf 3506491) (lf 882786898073387028) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1677795335) (lf 3342709) (lf 7305757423382114566186) (lf 1677795335)) (node (lf 12550758539) (lf 7896071240443822080028) (lf 12550758539) (lf 12550758539)) (node (lf 113813078204559) (lf 105013293449236) (lf 113813078204559) (lf 113813078204559)) (node (lf 17249018073) (lf 6936804508817045258248) (lf 17249018073) (lf 17249018073))) (node (node (lf 13892968591) (lf 107214866432052) (lf 1098987168514752560) (lf 13892968591)) (node (lf 93091568025198314593337364) (lf 7896071250339426730030) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248573974) (lf 134148203995184) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023647) (lf 8117315066942334484492) (lf 2023647) (lf 2023647))) (node (node (lf 10330320810210796666888) (lf 6862972500923845558288) (lf 7674737348549831868472) (lf 10330320810210796666888)) (node (lf 138001394393267) (lf 131953878499386) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990851) (lf 122608700719172) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 6789149498030877360148) (lf 3473693) (lf 3473693))) (node (node (lf 1826967) (lf 11677319192) (lf 1098997069488488516) (lf 1826967)) (node (lf 1630279) (lf 118760074706952) (lf 1630279) (lf 1630279)) (node (lf 13577312605488510795824) (lf 6789032397843495747592) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3342661) (lf 1098997066267262996) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 7748461264554416341030) (lf 1204357)) (node (lf 1368103) (lf 963875879145439256) (lf 972892982192259152) (lf 1368103)) (node (lf 180325276221448) (lf 860290892316508172) (lf 180325276221448) (lf 180325276221448)) (node (lf 9224480056519836713138) (lf 7748299118475156291592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033517067) (lf 3441023) (lf 9002956957358282653738) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 9297942731852075089960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618214931) (lf 118760074952742) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926889558125) (lf 7674728314962298044424) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 7674566190327676371080) (lf 13826023502) (lf 134148204101680) (lf 7674566190327676371080)) (node (lf 9076653869361651925158) (lf 12214255668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 1004413779926663224) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 7674647252368028483596) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 9150404794865009737744) (lf 118759604715576) (lf 1286173)) (node (lf 12953559227) (lf 9298140915524447191126) (lf 12953559227) (lf 12953559227)) (node (lf 16711999657) (lf 118760812568650) (lf 16711999657) (lf 16711999657)) (node (lf 3326251) (lf 6789203541226405904404) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 972891879862042662) (lf 9463472261)) (node (lf 1035927981531660455) (lf 1117024657037197336) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027415749) (lf 860278798225293332) (lf 14027415749) (lf 14027415749)) (node (lf 8121147447) (lf 765686706665242632) (lf 8121147447) (lf 8121147447))) (node (node (lf 1206980094371930122) (lf 107214866432024) (lf 891813885987192880) (lf 1206980094371930122)) (node (lf 32439284441139) (lf 8855301938875533361192) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564352197) (lf 118760074985514) (lf 14564352197) (lf 14564352197)) (node (lf 141304224522429) (lf 936823496532164616) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013756563) (lf 837748699420622864) (lf 882803390747803698) (lf 12013756563)) (node (lf 35737953542169) (lf 14362001460) (lf 35737953542169) (lf 35737953542169)) (node (lf 191323345494044) (lf 909832140706365500) (lf 191323345494044) (lf 191323345494044)) (node (lf 3195149) (lf 972880883000770572) (lf 3195149) (lf 3195149))) (node (node (lf 121506572181645) (lf 9298140877041540218896) (lf 9002902924058358759484) (lf 121506572181645)) (node (lf 1564859) (lf 630578720997998600) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 1099000918584492112) (lf 16846250155) (lf 16846250155)) (node (lf 3391797) (lf 9002839851673342902292) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597689991) (lf 3342701) (lf 1098971775351783466) (lf 9597689991)) (node (lf 12416524425) (lf 10469408796) (lf 12416524425) (lf 12416524425)) (node (lf 1695823) (lf 1004411578487455764) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583224) (lf 936823494652854280) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1140973575) (lf 878301994170105896) (lf 891820483057057840) (lf 1140973575)) (node (lf 33538930286643) (lf 1135002771930906670) (lf 33538930286643) (lf 33538930286643)) (node (lf 14832672917) (lf 111063492804656) (lf 14832672917) (lf 14832672917)) (node (lf 909407) (lf 7453151215494289850380) (lf 909407) (lf 909407))) (node (node (lf 5838921751) (lf 9297861653864642740240) (lf 972880885953560632) (lf 5838921751)) (node (lf 136352328261814) (lf 117659958689846) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827023) (lf 909834883244310596) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 972891878117212172) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614215221262) (lf 92362466721816) (lf 9002902928456405270596) (lf 86441664369572614215221262)) (node (lf 565315) (lf 860290892048072712) (lf 565315) (lf 565315)) (node (lf 16175194287) (lf 134154915053663) (lf 16175194287) (lf 16175194287)) (node (lf 3375425) (lf 9002902902068126203924) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2751668233) (lf 3424633) (lf 7674728333653995716650) (lf 2751668233)) (node (lf 1548459) (lf 9298023790048298139676) (lf 1548459) (lf 1548459)) (node (lf 8191291231262545068174) (lf 1098983322371915796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056315) (lf 7674674271766769500168) (lf 2056315) (lf 2056315))) (node (node (lf 26939175854089) (lf 131954482479156) (lf 111057922768944) (lf 26939175854089)) (node (lf 31339772796951) (lf 9298023799943902789678) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164807) (lf 860290894866645042) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445859000902036996286) (lf 7453250294686092181516) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330428900450345582600) (lf 95667175669776) (lf 9002902921859335503928) (lf 10330428900450345582600)) (node (lf 9224227824150620029098) (lf 9150512907644345892928) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 936857580520210502) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 7231889370199221420052) (lf 3408159) (lf 3408159))) (node (node (lf 1318945) (lf 100059182432280) (lf 972888583474593862) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 1004423672310235144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17248952529) (lf 7674476113383164837896) (lf 17248952529) (lf 17248952529)) (node (lf 3260743) (lf 6789167522324991524902) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 9002839861568947552294) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1116998268757737496) (lf 118761215328336) (lf 88858040197222780681601030)) (node (lf 12175256455500754599946) (lf 909804096918732812) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 112434676557187077582389300) (lf 9002677715489687502856) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13624254603) (lf 107214597963811) (lf 9003001993354556440618) (lf 13624254603)) (node (lf 35737416622097) (lf 1080956277062271016) (lf 35737416622097) (lf 35737416622097)) (node (lf 12470512453668770955282) (lf 105014501408806) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727329235005) (lf 9002893888271801679880) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 936836693155217544) (lf 14631329882) (lf 7674674294856513683506) (lf 936836693155217544)) (node (lf 1515577) (lf 864793387331960884) (lf 1515577) (lf 1515577)) (node (lf 138003542139035) (lf 118759604609080) (lf 138003542139035) (lf 138003542139035)) (node (lf 3260675) (lf 7231952416195958210572) (lf 3260675) (lf 3260675))) (node (node (lf 51129237020685) (lf 8855274904083629555728) (lf 1098979471933669432) (lf 51129237020685)) (node (lf 139100906021021) (lf 131956025983066) (lf 139100906021021) (lf 139100906021021)) (node (lf 16108011688) (lf 122609103372362) (lf 16108011688) (lf 16108011688)) (node (lf 3506479) (lf 972875385979420692) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000375941) (lf 3293533) (lf 118758396756006) (lf 10000375941)) (node (lf 1384489) (lf 92369446043676) (lf 1384489) (lf 1384489)) (node (lf 13624713357) (lf 105013292957716) (lf 13624713357) (lf 13624713357)) (node (lf 16712130791) (lf 7453250292487068925960) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537246859) (lf 1597464) (lf 118759604289584) (lf 10537246859)) (node (lf 92484965266054652776169490) (lf 117659019165736) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16443482323) (lf 93465736896554) (lf 16443482323) (lf 16443482323)) (node (lf 9445872513900345000124) (lf 945830695786921992) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29139004497941) (lf 1080943082922508304) (lf 9002902918560800620594) (lf 29139004497941)) (node (lf 66524279119897) (lf 16107044916) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353243) (lf 118759873044540) (lf 16980353243) (lf 16980353243)) (node (lf 3326221) (lf 7674728317161321299980) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939732) (lf 9150666003643397701648) (lf 8117504244514963456060) (lf 8117414157133615939732)) (node (lf 35738222010417) (lf 860278797419986952) (lf 35738222010417) (lf 35738222010417)) (node (lf 13429788193594314408036) (lf 1004423677276291154) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408183) (lf 7674692292762348781588) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 3441009) (lf 7453313361573549899818) (lf 11208351879)) (node (lf 1400875) (lf 100066027552796) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 1004417076045676564) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905775554777) (lf 74774038839304) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9731956875) (lf 878301994572759086) (lf 118760409694256) (lf 9731956875)) (node (lf 64325524299827) (lf 8855256906177794457646) (lf 64325524299827) (lf 64325524299827)) (node (lf 990910679371776148) (lf 14497079344) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2105583) (lf 8117234002149041668108) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 6862945479326081286160) (lf 7305793459875714990136) (lf 14429642887)) (node (lf 33539064487979) (lf 138550679928886) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 945863680263340100) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 8117513225325939146764) (lf 3424537) (lf 3424537))) (node (node (lf 1564833) (lf 963862685005709336) (lf 909834884116725828) (lf 1564833)) (node (lf 1614019) (lf 1004410478170505224) (lf 1614019) (lf 1614019)) (node (lf 16040911023) (lf 1099000919389798492) (lf 16040911023) (lf 16040911023)) (node (lf 3506497) (lf 7748569341049868779540) (lf 3506497) (lf 3506497)))) (node (node (node (lf 756683911430455428) (lf 3539321) (lf 882798992701292586) (lf 756683911430455428)) (node (lf 12617859212) (lf 8855401011470265925660) (lf 12617859212) (lf 12617859212)) (node (lf 1712209) (lf 105014500917286) (lf 1712209) (lf 1712209)) (node (lf 16980599027) (lf 828737105475076104) (lf 16980599027) (lf 16980599027))) (node (node (lf 44533509398541) (lf 927848737836482614) (lf 990906273405468720) (lf 44533509398541)) (node (lf 65424767508503) (lf 8855401021365870575662) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 1004411580500721714) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8658067521) (lf 828739301008605196) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 819734300642934800) (lf 909828287046959160) (lf 6107389979)) (node (lf 1548349) (lf 131954281152576) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 118760544919622) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 801722100888240148) (lf 3162407) (lf 3162407))) (node (node (lf 2214797329) (lf 426008) (lf 118760544239686) (lf 2214797329)) (node (lf 963883583311200390) (lf 1098953083654496264) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852679219) (lf 630578721870413832) (lf 7852679219) (lf 7852679219)) (node (lf 3539273) (lf 846767993437683750) (lf 3539273) (lf 3539273)))))))
set_option maxRecDepth 524288 in
private def p33117 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9e3ba81d683031d9c0c0412b8e9a04aa008c72700211c8e39180108e3f1c7c008471d8e3a004238cc71900211c5638a80108a2710d4230845486c70ebc1b14367875e0d9a1b4c3af06d113be2a6851289db153c276449f8a9e13ba22fc55108bd107e1ed841e88470f6c211441d87b61072126c3dd093d021e2a9808680b7093402d5307876e4c1a977c5af25dd4b1630a92c4a4f30f5c93c52b38aa64aca92fc3bb24bd0a461dd8290852f0eec14b447d8aae11f2291c5530a4510d61f1843488ef155c23b44758aae11d223dc55708f50c5e1dc831686370ee418d431d87720c721bec3b706f90dde1db837686eb0edc1ba44b387ca12ca201c3e10805140e2aa85028a03155428044ff8aaa13fa18ac3b906290c661dc8318880b0f84202440187c210021fec3e107f90ffe1f083fe89f7155427d44fd8aaa13f21e6c3b507990f3e1da83ce87970ed41e5452b8aa614aa293c5530a4d14962a985248a53154c294532587c24c9296cc20725b149d62aa9274a4ff0ee493f533b9112221c3525339824a0b049688146a66f219c310475f90f21d7a3bbc77703ad4cd62ce93338ace18b23c5c8790f154cc63e1882d908620b23e0c8790f814cbe0388e4ca65b06746ff532b80260852994c7ed10d94c9e3ab886ca64b019c2c88404a64703ac0738026a64315a400f8238a63f3e44868819d1e194c761dd80e324bd4c6e0bc81a68ee71f8c3b953198b0e168298bc5d30ba215c243bc87910ed4c4e98993170342068c6f353179c3606746fe53158b0e1672989ce0d1be2067c74753118dba1b9435d530f8e121af21bcc3e30b7215c203fc3b706f1016e01d805b00fd21362d6808f0ac6099442687978faa1e5a986c05b0475163e2c7858b0ded4c2e134837685830844160530985462bd2983c68506f11cc64208730a60b00e4041485b87c2161420047998b0e08da394c85b0f31180606c828a860315f430083010ac6088c394884c86f70edc1bd5303830e0702980c6fb0c361a9214ac3bb05294bfe1da820707954bf659692f8a5f70a442efc5df0bb615c297cc20f011e099a97bcf2902d23b72231c43508c61152596d2530e692c6e58d8e4d01fa3bfa58dc0ff020237ba501cb5114062cb4588834516352cb619583331659280e5a88a0313ee0cb44fd52f5808a0532979c3b70c0e182c1be524d87b616bc92692eea5e300cc97552ef841e025c13352ed8c12137a975c57507d54ba62ba85ad07ae083c047803304ce1e3c1f547ed90821fb2973c04904291d5e4208756a5cb0d1c31052e387ae067c93c92a325c31fbc3acc7d50eb14b7e2b285670d2148f62c8923ca5bb1c2c36052db90c621842f842898b9a0ecc15180d905114b661d292d78e160f4296ac6ff07854b4e10483d0a52f023c94b48218ae62082968c11f0e9d4b3e95f87070ded4b3633186710ded1ea604b8264823f22043d44119823e077408c52cb808a0852964c29d054e25c2963c0e5022d4b1609c84b2860f0ec418347e78e5a1f9a961c02f00563cfa164c02724820b2418c52c191261e623b5c8890ed54afe340867f0ae14af62d885e287a70ed4387834d07a54aee1da83d2a57319ac2ce52b78412047a95ac17b0a2911e62ab80ef08f14ace34384a70a4d4ac61d386c2a55f0e8c35e52ad807e495c01352ab876e1a342e886f6a5530854024804509cd4a9e30a813905a14a9607181c5841204520e1c1c303b20712949c56325261712951c2e1024a051a396c8830e594a862eb85f8a53f16ac8bd529d8d0a1bda94dc7090d75209e41388930eb54a6634d85c4a52f00ac07e80b4a52b17042b19293909e220442252918d36188a947c5ab0b814a3613b9064a51716b42e052898d3a170a943c03b01014a162e292838fd221464388850a4fb1a74311478fa4fa1e3a940c84f0b811c86390886b0c4549fe326816106312006400927d91021f9293dce7b01f642fa93cc577006a0faa93bc127028d49d6326816109fd49ce1ee85fd024e127a3aac8590ea949c640088810e6949be32e86650ded49b60cf80baa4d705d4934c65924cf1d8c421887ca4cb122c931c5d50bf149860ee81db052a1bb418d525f8bae0a52043c6830a4d02160438013010949762cd85c78cc219bc37b430f8b0e094c18780630475170e2e385590b85496e92b814ca4b316ac2e25257825e04b40fa44798bc211e2149c3bb05251b162ab85e108f91b0e36186db0d891e262ab84788e531ca43c45247a48e1e3a92ac6d90be2224442dc89310b51fc644088008e2f1c5c3f8525391021e3a927c5ad249d001e00380030b5a0992410c69d0b891fce39088208f5f1c843d7471b8e361fca928c80310e2207a927c84f0b894936210924b8e4a1e52924c801248f220442748078dfa17c23c0c8830f010a3e1dd828e8e4b1c9440352458f02220c3c8477f91021dfa3c9c8710f251d1e4318746a487056c0af8026a48305740ac802687a30ed41e8523f81b20a7c084523d80ce08ea91dc7c9112622121e2c3ad078948e609882d0a46f01ec03e802696a348dc5a8833f064e281a5a8d23716a20c9450f523786720c8419b8a0ea46b3cac07d8e7ca46704c430582d091d3076c0f181c0915f07740f281c09147228c474829f115d25be15082ab12dd48c619b83391181228e15082ab114525ee15082ab12f5) (ReplayFast.packedGroup 6 0x8140e0542783261a3c29354258e0e18ac33a542381be0384013533fa67e0f1aa10c179283f19ec1b3541d8c960c72a0dc3a107a15066104941786a2504aa0ac7c10f99504e38792ba911f0e2c44754118972140a956c09d25590c2619981510c6e0c22a07c1a103463b72a06c1610a05502e31a8654a813128427d540784020e3c37f8337078550160c3837aa8071c44932539180e64e420c1c545019a060c0135401974e26ec2428b90a7ff1784077847aa68b03a49a253d782ae4f5a3ecc3690f961f62307c1310c1e0b4a9fec5490d814fee0c39306a7f310d422953f782ae18ec0eb87c3060d1db6075822f05290af615e82bb0e3e1fcc126474583f604fc039874502ed03de25084fe81eb05e41d781fb01ee069407a80fb0e9a1d7c0b640f78eda1da43af872701ee05b29f6d3ed031a0b329fac04f04454f662f093d8a7e701cc0ba53eda54e4fb416753f1839a05b29f7c13f03f2069a9a6c7630f8506ae9a681aaa7874f0c0d353ed8c26149a9f5c03901014fa60ac8314a60703441cd93028307060c0a481bca7cf0adc1b353e182ae4f829f2c13105994f8e0b08500a7c3153c1d7863b056e0c1c3e2884aa7bf12cc27250ed9cbe102487653dda6460a529ead3d509421b9429353db87ca0f8c29253d981de0a529ebc63b060d4f56250852509fe10bc92153d3807202049e8c01d02994f2621393c8a6bf4d7c40753cf8eca20529e6c2c90ae14f2e13b92c8a5c74b8c08453c98db61b7c9e3c529278b07943c4476f82121dbc0d353b986964aec36e86df27711b2e29c86caa7871dc43e753c18f961e6a447c1790cf6223c0d453bf8f720bc29dec26b05254eee1d787c90e4e0d9c0a782b506314ede1128291051e1bb49db53b9844a0a549dbc1eb06354ed62c8806708054db61cb936ca59303bc96453b3816a4ec639f87eea75f1c8c3ca53ad90061c729d5c27705254ea6206914ea74f1bac36052c7818e4b1a9d2c68d04e20dea9d1c1e5023916362c68402858b09bc16253a181924e7e08c939d84b600ea9cdc7710fbd4e6638492a0a6df0964965536da6de09a41e881d903ba4db29cbc6e7269d4e560ee83d0858b0b1401353938e224b4a9b5c17926d506160c18185004d4dae1c5936aa72305440ba52d784124b5a9c7c07525451d163a28108a71b1b7437286c0a71717149c4c73f10ad4e1e12792caa70b191437b53838b9e11729c0c60f0ded4dfe2ca92bea6fb1c441e8537b8dbe0a529bcc24b25954dde2db8274a6eb1a341bd537384be09fa9b8c7fb08294dbe13486db0dbe0dec0f2934ea6db4d3c373837aa6d719ec1b453698d4e4d9e43587d88fab1f542775365844a0c6c9b1c1eb24bd4d863849264a6bf20a424f535d80e60422066c0cd029606f29adc31b14051d163af8744a5834b043a0535987864bec0ba5357a4820c6a061c0dd08bd02f606180bd004d4d5631d8157093d4d4e344818b05960df29a8c0e3269f09a4149534d8eda1d7c0b8488f8d4e1dce3b9888ea69708e418e53498b0e08e29a3c58508e94d1621580aa8d97109c2f9c1930d1e14a208dc0c9023517be2f986cb0bdd4d0e0fe93418e0a0f1299fc7490fbd4cf60718292a66f172c1f8845ea6171f84432403b8076085297dc7630fbd4bae91f8108a5c7202c3a052d58bae0a4a964c5e105254ad62c285a0a547042491f85f08edf1d1c3b752998076020a948c7f30fd549b640d933680b31fb43ba405780ae01640fa52618e461dd2926c1d7108d48fe3a58864913b175c148489b84be0da244cc1390c2a0b4a426c20f1099118e1f1846285930ee41644301841a0c0244bc3bb25f52256018926c912715cc94848918ae64a62444c097249918061d98600910f0eec985488385524b22440c3ad25a921e61eb92ea90e300d497147a98b5e1ea2431c7110bf1210e2a692b49083077c9304835806a4a8a15fc211057d0f1e1d683c684c7083c1314267841e099a132c20f04c910961ed84248fc7080c91f430987620c22111c20d044508861068220843f083410f428b87660a2a210c3db08410c161d8830486cb0ebc1b242c384220b0a1e1c3ad07850f061d683c087d70f5c1f5449d87ba12721fbc3d907ed12661ee849889370f7424d45158a9a145222ec55108b91d9e3f187668fc31f8c3f047d18fc61f423e2c7e30f891e863f187a08ecb1f8c3b2474b8fc61d2a0ebc84303ad1dc642187709027210c40947d5908620d23a4c8430e911d8e421876280231f54008473f8faa1cfa399c7d50e651ece3ea87b28e472104391483f908220fa39ec8410e79208e420882290c3218c430481190c620423fec8630ff91e76431879c8f1b218c3c647b990f21ee2414c87910511fee43c87fa82572224095486b9112221a419c88910651f2e44487ca8f6f22243db477d91261df2393c8930e4d20c644988309017224c40547c991261f223dec8930f79216642c886a907b216441e47c790b21f1a0c0c871030120ee438883a903321c440c480390e2200a3e9c8710fa51e9643887a48e7321c439c48179106205a3d1c8830f451de644087788e2b220438a481b9102206a36cc8990db1212e44e86d89093225436c484791361b62422c8970db11df644886d88ac721242b1477b908e158a3bcc8450ac51dd6425856283af1dec0eb47678efa075a3a6c77903ad)) (q (ReplayFast.packedGroup 6 0x882a54c1330965529e09892f4a58b0f9496254a58d1e064c1bd54a387220e2c50854a18b5651be2ba946ea53b1c2494e549f80aa0882a4ec59f0b421754966549b8ce61682a4cc5872905525e42494958f960d9aa49c561049952460a387558eaa1ceaa47c8230f615236174819d24ed522e3418522a91303eca43c091016952160c4852a884302442d58420a4fb0ba493e819d10da1d5c93b5483861608ea38cc7810e31520618582d0a8ff2094a3ec759028951ee326940ca8f309bc0c7837494ab06841718a54a8ef088415887a50f0551d694883eaa8e72dcc15b8b5e9bc30edc1da81b91bc151c617a8c12a8db0a0c66f54518e060f0ca1eccb50ca94b4617a8d229a5304a46944de18d720ea261dc585187534a6301824c994332844234cc1801a0b0a65ec5ad0b8932d63f0887e995b21644294c3b88c20ff261bc1470eaa1fac1f54093991a21b2029c20d0126014c0084c31876e0ee41da8b0f16220e0c5274c2d8a160932605c125006a051496882c08abf157c1604c038e2a1d3a47cd46d10aa171204ec263076e0ee41dd946728d60b34167943b004215ac13a809d18ee30c4660827d1a9233b4141861f04b234a230fc3bb076a0b8ca38409d876e0ee416682cf0ad60eec01082750bf6048404e946b28ce51441318cbd1806187c13e8c191816303414188f88c3f519ca35809d07720edc167856b07760b340108275197a300c2fd812128a2321437586e30d7a187c6578cb5185a32b230fc2e704c616b430f869d1a5a23e41418ccc91f300d417383b907760ed45668c3715a1187e131820d07720eec1da8ad7165e2c7447c8219065a1de4433861e9807098c37586e30776300c61d827d0d7a312c61f82e51a7532f6a1d9467197a09646234cbd876e0ee416682cf0ad60eec0108275024250ec04e946b28a2321413186eb0dc632f460c8caf04fa1af4696943d19a134ee34e828315ad32f613186eb0dc60eec6f0827d0d7a32f466d8d3b196a50f614182e90d3a2b5a6f0c259182532f637586e30d7a30b412c8d0a985b00d41db83b505d21a7493e8b23165e21b41c1943c813b51ac6f0946718de30b4a3a8d2305ce098c1db83b907760ed4167856b013a09f465e8d4728e633a2a3ac259287551ce1419471877e2b42a28d4510aee15cc6b55451876e0ee4a28857518fa3782a37c3eb25061702a36c7ed24f151ae1db83b918f951a6027816900f149f62fe927ca8a30ad4a285467876e0ee49f242af85060aba04ec3b707760272a32c5ad1121518e048850b08452ed65da802f005630625dacbdb00662ed2a30c8550e7a513aa2fc2a3055627b2131c26307720eec1278798a8bb19a42cd545b811e0244657944d1aa951660a9940b28af499c0b8545590b21882a29c56b0c5951461db83b91ae231f467d409d813a09d2a27c08f016951361db83bb288716e40548274905b20b4423543d8eae051a972c5af084132862a880dd03ad327e49a832d1271325e04b85af0845324e04880b8991b1fb41f54c89802a09d2642c3b70772320609c861505a931fe42885c4986f0cb41958b66977f17fc0928bbf05821ec408f875710ce4b940a24bbf865e0cc45b3c145264e1882131c263287a096c5df802f005a323461b84d1192d098e63f8263186e2d9c6448c93287a096412d8c85177e0ed41df8c0982d227ea5b3c26304fa2d9c6048c7f287a320407d825b177d326e595829f15a93206a1e825b1902321461b81f103be2efc08a81691265320612c943c96cf30dca1e8b67076e0ee416c82e71901324e1db83b905d20b74640cca1190231f630582ce84c7327c64d826319420ee41db93e519021bac37183b518fa322435e82df0d3a2cbc52d8383164531f61318ca10ae6326c1dc83b727ca3204a1e83b507521a4c649827d18fa31fc60485ad011e1714427885524a61cf413280b5053e03ec5df944304ae0b6c6425443876a2ca264dcc9f07720edc9f28c8104c6324c63e8197194216b4a21827d0372302464d808f11224e2405c544399421bac1db86e319121af416f869d06be2c8a649cca1287a1bac37183b504ee31fc64f86bd19120b7c34e8b2f077e2d9e12c8c8494c7023c05c4263993e513426d8c8d0aea21e43f287e924a62144131827d04ee302463e808f0b5a510a131cc8907720edc9f28c81076a298c604827918fe31f41af85ad25de098c649944f09b2326c3508b670542170aa27c6eb0dc611043604a6399120ee41db93e51902298c26c8c9aa5f316b497c4a63815a1bac1db86e303be079c1dc852d03461a840e086c114c629ac15b8a5aa89b327c39f87ef09b621e4646544b83760674528ca5314a20e1452d4b1f865a2c7aa24c5850805511e30181290939510e1db83b50b8a02e4a1fc693032e0ea2a1ed44307720eec1da943f16222a64a1e8acca8870ee41da8353288551162ff8620a88750fc1da8c8528860ca419789faa887275c1958a9aa8830ee41da8352a87f50ec64083b9076a4b2c61b82d906a63212a1ec29918fd50ee1db83b9059a50e600b821491030e3c4405437875e19ec3be44af8ace10042578502a703184c9c046a78cf61a9a9dec02726464ef2a1ac293052a09b41148570a867173424382a30be150c60ee8788a85f1c54a16c74f028950ae0f1852aa70703749c140a3814602642275429818e) (ReplayFast.packedGroup 6 0x7ac08e449189220462a1ec345280e186ca1e55d58f9e0d9aae9c38701e9574625184feab9f07641e855cd8dce1b7c9fe55cb827e0adc9a6c171269a54aaae4c4a7084e148aae3c03f029957162a281c2ab1b56340b855c38b0216729e1d421071605e49e155c1aa3251eaadfc5810b3553f61a595609fa71774a7e482783fe209a7e6cfcd1fa6102470c55bd866e538e10094e2ab731414adc55bb866e2d02a71c13f071a538aadcc4a32b6f13fc27d815f080156d61f283e109f54ee61f286150ae121061a593b9044a2102364c32d0175196e92185008caf196c3648656ab67150ca7b55b181e207d2ad7d0370506424aad6c52b03c6140a99bc0dd02ae4cdaad5c67902f61a943b981a690eb1bec43a865aab53106429541778c3605da99bc3f10c764cda183c7c1060d52b6a568506ab4b12dc28154ad894251ea413c073104d515ea5680b890eb21d4355535fa8ae19521b2cadd056e2b9a182c7bd0f920c1414183648d47058418e417782ee1a8a993c679264d4cde9af845e905f0ad4983482782a6569441381749057125409e84e4893f05441f8863b093e20ac41788110eca4cdc0e48174ab4b054cad255a782a254aaad2c3f12b4718d424f487590d621d2ad0c6ff26b15386100813f071a53840b9559f8d421a748ce559d8942141aacdc4e90a0d5666141949f248a1ea21fbc57f07ed499e0ba92670ca9565e0b0831aab2b117c40587f8ab27494ca99559188123d328fdceb723ca10248fd549f8afe527a841d1631cee10248b74e41a0ee420c2048e408ca73b148f6840923fd071e33985a282ef1b3c329417382ee071c0b9558faa36114aac6c1cd034d562e30d813f1f91552e38e80672a9556262a28452ab0f141c25a8502ab0b5614ac38933064e24d2ac3c333067e25faac2c99716820c944a05583ab062d0458c83331401560eac1833f064e2832ac1cb61064a28da605c2f50bfe302a9acc20126b1560644c831caaff1294013557d8a7e1aeaabdc19306f91c760338238830318dc934939082471edc3df4095878632d432c406d8c361bec06d855103fe195443e88730ec6204c0eb94370efa05c40ba845d0246025433c813f028201b40c0871caaf3019427a8402a7c319ec9f055778df6186c32a55758df655ce31b8151249955c6222811caadf204c43e5283a50621e2ab6d24504412136141884caad7082c0fa5371a6e2203aab4cb2d289d559e3d287e8aacb05c40e681a4aac707ac08a556184124aeaaafce7f01f63cb2aaec3390c36467a0d5c1f9035502ee31b8658816f02ec00180b6aab7017442d5559806652baaabc205018e0452aaac0e3051d554e0ec81e50229554610281baaa9f0174200554d8bfe0494161554b8bc25462aa4c48d0bc5551e2339518aa8b00cca505543828e003405c5541840a0452a9fc12529e94b6e24392da977f0b9c5df54358bbe50d29fbc54f27ed118e2d88462859315bc164461d8ae61872a6fc57529bd54f601a83eaa8d30914a34527d8ae649f29c8c1ff27214a761db929ca91b00c4a46553b80660faaa9cc57524b103362a280cca66f120499b552f84aa54baa9bc711257554560ae9514a81b1934a0652c7891a4b1aa10c38b28414bc61eb92f08f53083c3d4553580324c5aa99c08f0b5a0992a98c42b01d211da9f1c64d27c554be3349318aa5b16042c186f6a837081ca0d552b8c6e0c1aa94c1890a4d549e4d984831715549637686e70c2e4c5aa91c5690b355486a90840d0816474aa90cea1080e3a62a8fc1e303b606f2257c01d02b612baa8ed51d0906121c5c7551d935a12044dc551b8b6210d2a8cc5890801545e03081f4aa2b08ac18d551389062dd2a87d50f2a23544407e81011e1554466fd80ff1cb5543e87e950d9d6603ec7ab550b840a03840fa5509a7020b4aa83c55701ca07d2a82c20102e15036a0681610972140245ec8bd0ae1540e0fe8203040224b2a80c83b103d53fe15b82eea5b7172c96d52d787464b5aa7ec5d90ae153ee3738788a9f3036c24285cb08bd53de36f86e70d75046e24680e50412046a963c205258d53d62ff82c0985b049c61654f38c1212caa78c2a9021153be305862ca9db28fc09f8a9ca9d7092c10a54938a16524ca314c7f85d231fa336c66d29a931fe0d0869f18fd53a6396875084a3094498654e7841e0a0c3d454e5866e538e0b894e1a5f60f0a6cfcd9f0a16370a5d2c50b1749187634d861ca9bf0f5c2d6820f0ef21f9497854dd87ae519494192f0a9b708fc97354d985de1ee43e654d782620532992cb6505462b923bac3eb276202e23b7c1fb0edd0fd624b83f50e29003e28583db28c6201439287f30eea003c1264c998aaa155c64c93251b054c1602e9304a9ab155428354d38c16534609882d2a99f095c01d54cd94c64ec443c532790ee211293bc6a10b5a15d42e24c7f8bfa4c9c93b48698b5a31fc43454cb87a20d6aa64c80110f1531e2d5881f0fe6200c3f58423000621e2a62c20d009e1c52a61c5ab0a161072390c7210fd551f6a3e87eea983154c2ab94bf815216e421a54bd8c160b4a970c031024e0f7497092f0a977216430e54b98aaa154c9625327a64e188aa5bca3513fe186c51954b5939e28bc2978a34a9670c6c16752e1a5c2050aa58c7390e5d52be43c93b1290d52b639c871ca5b74b6c3ee54ab8506))) (q (q (ReplayFast.packedGroup 6 0x54409f86e70dbe57640b886190eb61afc3de852d2b4e0b7c0d5567f80e605cab3ec20103f22532585d5e9053e2c2ab2dc13f2cb52d4e597832716a52dee5bd89aaace718649004adf87122d924dfc9bf05562b7ab33c3a30a864b72081c6df04b2040c13e83ccac4f2b4c1518b3eac370a8c570558f8262571a8fec2a1128d327e1a2829f067227a257dce81081245aa081c2590dda040ca8a90992b7e17d42ea958f193e00dc2838afb2ce647f4594833f2ccd47f61a29666993f160412c86ed02065454adf85d50802563c2fa9099006e327c4d4d1fd2c3626a419f8938ac370cdc19c8940a3fb2d044c183451265327e283966e95df479c8fe84091d7126feb138b4e820709f44df81032b7e17d4501825904b6586cb3949bfa132280c06889bf1349040eadf85d50bea280c12c967d170a040c8c28c9f04b609f413c90151cee4554830828300e627a44fa838f13d9040ea898103053e0344577567d940642644dd80d1255d58ce539960f85462912af4cb8705462bda584c637065a02521fbc05507ed2bee57d8b08806f00dc040558f8b0217442ea95e8993f1754ac7960f2c6525b64c7896d1329265e4cb8c9f068a0ccc4c74997935225041958996ac4f0a8c56d4aef948e2bbc31b8adc95df2bbcb138094937f26ec4c48993137e2542b2ad655071e0e444a4565592ae0e344c649918e06593c65a8990abbf577c1519654abbf291caef8ad2acf71c0c38089a695bf0a7c56f496d854225b2af1d5e312d559961fd80689937326c15582a315a1578e4c582a1130555960fc813f2ac9577e56e95fb160d5446582945f85462e9a957c9bd127a26244c995fb12a1480637386df255d2dee4be82a113812dde204920095f72bec14f8b7b16ed2bee57d8b7b80e6120c7594aff8c36578a577c1fd2cc926fe0fe86372cc9268e57789a312e526c64df89b095df2bbc151829f16f526fe4df82ab2cf92bbe57782ab15fd26c6aef89b89347268c15089b0a613286c14f89ee970b2c1414f8b809613287c14f89f2937f2dfc14f8b0292f726fc4bd8b85053e2c224bdc97b261126fea8889be946f28dc4f982a3128124c6b3d945f12720a84498567d85462bc24c8c659017618d44c8567b943a24fc14f89f0acf327bc51882a3127959de29c84b309c559d6a8989a4ace359c414f962315a559c64c4838d12a159961c68094abbf25dc15089a4aa2325ec4d44efb9dda03ec72282831c5d3bb677682831df551de1ab86ed2c76490416395dea3f359c4adf85f50baa58dc2f28507213208fc36f86ed04fa0964127827723f25444a3b96652b0a59b695d963983b60c6aad7ceb32c724612a3bd66d1cf547e675991f9206e56bc039806f0afe51dab38d6712b7d59ce73d8101230959c62fa85d52c6e141c36f8259079a5994b37ce7b230a59b62059170aa1b5444a86566b93662e7cb34c2a31601599e5198a1b067227fab32d665067e0d1459456659682598e19b8b80acc3070426681baab5b1b9c37695acacbf1cf405a565d939a0cb44e4565b856e4f0ab00ca5f162e2d7cb008b58acb31bec5c1565780aa51daaf1c13f0cf6578a182c67b060a21cab2aca83167e2ea4afd8b5a9943295c5698b4316622c5c6508b20ac0307e4b00565384de02aab28c0a52c7542669ce9098994307e41d981790cf618dc2a88ca0ac9f1c0c1e1564d94e22d8c1c58b8291730c7c45c564b85422c1ab24c0e508ed02563818094ac8f03840345645805e5282b21d4a70736534276ec02b005a3b72b07c0632c1d5906028804f205d58fe25284feac7b40fc141909aa1331244adf503da1320a0c81e563b8b6609d2a90d5211d66478c20491f8abcb5794538563982d23f82b1bc58907f9558e0ed9562ac6b0b748935119a2ba3e941709118ab1f019ca8c53cd8dce1b7c31486bc91e328c44788a1a9227141c37692432b0e140c25b84a12b1d23c615089ee8593545416448b9940622e4a8a93cc8cb756d432d48b9917248c45a08345116522e64788913067e22e2535c381071a0e3c5355633abda141a08ec1db023957b637685032bda0f9498b47a78e621e9ab18ca1b03f229c2aefd5df06ad581e3059606ac5f0534272562d8a0e1bb4af69316ac57032408c449181921242af2ca830542291a589c3f116254e6e0fe838d2bca4e6c0d256299486589e1c88ad6ac4b58841509623871a0e3c5265621871a0e3c544560f8dea1b9c37986df2c1d587e1be83a8ac3b2cfc1508ad2ac371b9c36f9619a61e132c360409b813602640fa561780260054078436d826e0db4166561580c21002b09c0170599584615b93d6896312c4293560f8b1e08f29d1c1d92745583626f84e72c171824316560989ba04cc0a65607a772138ab02c33f1535580e26584b52a49580609f95dcabff14e429155fda4761a9a9c8c75b272157ee09f81f90df6186caec55f987de140aafbc8990631577633c852f02f65772afac7b505d957be0c995eeabe714e4a1355f186662b32af7c539256557b62518502abd714b427255e98dda545493f81612a324ee428155e78b02167aaf2c1fd071a0f0aaf1c15129fe0adc18287b4abc3159c2b585e2ab1b04fc1c681f92b1a0f0aaefc24b063956363ed87df0ebe1dc4ac655dd834e1dce3b99300abb7546428155d982a218dc9af55d786320c5c0ae8238823b) (ReplayFast.packedGroup 6 0x1b9c2e482b5254e4f5c9fb87c302f6204c51795a908b901b618380950baa2114b45892d05d601b43da833f05de120c53c47b589062cc2177c09500da2114183892d0baa5a2c1758483105d01b604a8307108a1754b45892d05d61b7c2e486ed05de29e452388cd1196295c1d987b514be0d2ca8a83cd25760e5c0ed8319113201b4aed8a7c80db0cfc31a815300d91ed652b833f0baa29e446588cd0b9218dc0a8806c85df025418388450baa5a2c49682eb03fe1b7c2e486ed05de0c7c19f8333079a4aec5988ad3162e0dfc1cb81db0aa20ecc4c042ef812a0c1c422892d0baa5a2c17586fb03fe1b7c2e486ed105e252c09f861b072651643df834b079a4aec1cb81db06320ad444c82ef0f761ed440987c908be50841f7947b16d51efe04a8307108a24b42ea968b05d61bec0ff882f129604fc30d9459072657ecb008b5709421efc407880d0ebe1dacab280fb02e5252e2a886fb0dbe17243768ad30766252c1a583cd25760dfc1cb81db13032c8418c81790cf60ad444c83670f9e204c0eb845f02a60fbca3d8b3692972b4c1d985510dce1b7c2e48b1702a232841cb83d103b201fc15a92a72b4e1f0c40981d708ba05ec20c852b167920be37d81ff0dbe1b9c598813f0c360e4ca2c95dd17122e2cafd8b5506960f3495d927f072e076415a8899105e2da2175c1ff0baa2a145c8894b09060baa4a5cb41027e1b9c36f86ed063e0c941e692bb16ba0e5c0ec81db16e20c6415a8899278614b4297852717410bae2ea8b910aa21b7c5a08393027e07fc37682eb06960f3495d839703b62dc418c81790cf6574c15a889906ce054c9e187cf173614bc40987bf17410bae2ea8b910aa22d0409f86e70dbe2d740a895d316e20e5c1e881d903b601fc15a92a712961ed4175494b8b921bb43de880b27ae117cafc8b9a925b17545d58a8716862e4c19f8551125a2d0c09f833f03fe1b9c36f8b5f02a2574c5b9839707a2076403f82b5269924b65c98551150e1b7c5a1813f0dda0d2ca8a83cd25760e5c0ed8b730632574c44c81532b822e72422c307213226ec4de898912a21bec19f813f0c360e4c0fc95dd28b226cc4d792af03f204fc36f86e706960f3495d927f072e076415a8899133a20be9e1852d0a4d1f0644c947a860f42641839309213202542ea830705e25a345c296590f82544c84c80950baa0c1c5c296592d1a0bc43e0861b03fe0cfc538813f28b22de45ba8af12d2257ecb44833f0b920d9403983ef02e64f3c06147c1867e07fcb45829f2ce220bca038a4715f21f6c3ef813f0ebe204caee8b0109421efc07f810127e24e6a3dfc5c908be11741f784192b591ede02a822286cb4f8c0b0962c860f26a44d289bb127a26f44c489512a065954b27861b027e4efc3ed42f197060a7c5834199871e2b7a091c3a72b99025684c86df012a506c4d84095a1321b9c36f86ed012a048c1a583cd25760dfc1cb83a303ee07640ed8319056a22640cc967905e2291c1518a8285e354441788b3f027e2dbc5d493c32bba14b4293966a85e30a8cb13833f027e2c1c573861b29b250820ccd67912a226ec4c4813f033214b429389bd2bba26ca0ccc9bd27862672091d099136102eeb40894d0716266a04ad09903320dfc04a8397074602ec178967902462d6c1518adc824717241d883330c6e048c59f8307151229a437d82b70cf6569c3df87c10f9621140e88366860f2dbc182c13f02a20ccc18241238546291c15183072c4e04fc30d833315ce0d94a7f81232b4d0c1e0a8833315ae2bb409f8305856e05e4ae995a70da252543df42f1946e0bc4b0d8b6085e32d04a2f8151064a2bac5258b0d056e04fca1095d30f9a1b5418340bb8b9256144dd80bb127e24d44968933126e250c38083b10c6e0adc33d94210f9a1f2c3e0884903aa54aa05dc9931376561405d898b12a625e44cf8aff138102ee0a889bb0c6e561405d89471292255c4a59577056e0c1205dc70105e257ec4b58981137e21cc05d42f183f205444c695cb134102560cc837f213225ec498896d0f6e326c178839d03fe054419980952c6604fc0b8875b0f7a569c15b932485e31edc64d9099126225ec4b6819906fe07fc17880952bd126fe3de87c906120a0c9b547b7a13224c44b6897b03320dfcaf187b7073a59f40a88333012a2534ae5899a8f6f25b4b3d95e316f618dc199943d2bf625323a6d5fd26d50bc637d8637066650f4afd963283570cccafd40958c6e0ccc04a41998dbe066418f83cd14050666b4a89bf213226c4b3c967315062c0c5ad83b301b218dc0a89627027e1b7c1e881d903fe577c0d5817124021d743af86190f6e4d7c17886cd03321d32b39d6270546291c09f8add0e0207fcaef96732bb15a56a8889bfa1321b7cac29695136259e44a883d103f207644df569784b20f32b4ad099137526fe4c981511312254409f92af02e21d6c3de95a7056a0adc983899c92db26fc4b65437acb22e0ca1b83892be95a4e1c3838914ed20be14f8b07105e2bf2b48c8ad11ce5a3e14f8910ad1b2ca414f8ad2acb31c0cb2c568b81b6036457c5689969a0a7c56e5687970a26eab42c3932bb95a0e1c98b72ad030e141c8894a905f186c37d82030672220465a940a83575a045418b5b027e05440d581710d9a1d6cae987bd16de20bcad356818e020a8c5238add0357)) (q (ReplayFast.packedGroup 6 0x552aac0cddd1b8a55be0cf954b2a0214caab2c19f0a65552e2a6854f024e126aa89c41f2a231fc441c5305aa22544c5ff84071b1a096c9825513881a54466b984d11bad0b0630182c0a563152495855038e160f32a7fc5ab084553ce1dc86430ded538e1528705152916460338590a9c3164c2b854d992b601cc4eb45918b221002a63c07700ea24caa5bc6490a0152762b285a0a92f4e04167460d8c22183437b549590b61614b0a806724bd523e2c3823aa4771bec33d936b24761a9240cc8190fd151de30386050ded51a61299318a8bf1a1cae454378bfe04a4a7a948f0939348638692a09a3b348468e81f4a7f718fc31e8570a7ef0f1c0e987db0ebe4bea99fc203267d4a8e10180db0e0a172c24292a2a7e707ac23d5271a90e49c4210533fa67e04229f8c1532b454f863879560a5f707fc9f94631a5f618c29c9c7070d751b4e36985f0874b0e949c953cf8b864e2405b4ab78c82140254ac5cd01b22d824b2d3cf152a259414f8ab6a2ef54b42cd4b77a3de2ddc7634afb95f645da9ebc40921c94f5686090c30d36431264dcc9b2bc54f3e9e782ab054225629e7ca91054625829dfd3b5052a1784b1b4985967e121c2408984a7370f8c1ef8452a71f139ca7984de878b080c1e252db84061c1496d83c4a7171c042f8534d8ace166a992c5850b354c2e2b39614a613100c0308788a5a70e8496952e58a861b0a95ec16127c649d438e9580a55f03440e1527d8dce498636d85f8a403164c95f51f98b0a167a876d53703ba497a520ca3914820a8451e50e78b02517286bc19f03463e0a5abc3e116ad426651e8abb07162aaa729c45d2c9920be5cf8ba90a5e2a0a413c82f104d32d60169468994300c493e4c9f83fe59f25cec6452ba12e6e19995a68187173c06144af8c8a12ba5c2c64d2b2d1c762c8871c96e30e7c9fd42bd87ba0af21fac3d907e92dae2ab949c96c74f6c9ea4b61890e4e3a2c5c58b2a952d7e281850696af16242b8451b8a3606523c5c2490f161f6a585c5810bc505d60ba83c1a5f60f0257fc1e30a4d2bae1f58adf8a622a2641d87e894d3558c18d4a4b81c6045251bc58b046d20be4178299054e2c0a413c8271569278e4f189db05422752514c5ab0b5a417a4dfd297165a54ca4d5c58908ce178a4c0c09725c9252eb2f8794925b01549304913848640748089645202523362c582389197531c69448b990b222162fe8622901f203c86d88851ca1203e4078885080e394a407c80f1cad2216205840d21ad21ae87490df0812396a40ac81521f9211614e89ec905f2dfc14e8af0904f2b141508a92902b396c20690de902711b495e48118b5a023c9c580b4901f1024873480da16a42dc2048e4c8f8743b4871445f88be58c23dfd5a50a0d1eee19995d88c671bb42c495b72c6d18c638283c689df4c2c9a0411783b607ac08b445f840207f44e7445d88ba0e141c88a6688bb2dcc1c18a868823129428343658cf205ec29784ee860f04cc30b42f18afe595a0e6ce8101f63cba0bbc0bb1355048e2048f40820b0254b1283932c65028637a86f30b6609d4b2880a103e9040ea9581cd06cd025658582ab2bd101b6036812300da1b7ca0d87bb26121eec04a806d0dbe506c2ea85c903fe1efc22e968d2d160bc4b2c8af116ea544c19f83b30aa201cc0818b63071219ec18383ef08be203c406881510221d7c3fd88770f9621ac3a586d902ea10440bb81050c6218cc0e694df06d10c1e22e86df00da506c0818b630f7e1eecb46833f012a17545ba882716f24264b488365012a175436f806d28362dd42a8968d05e2186c2e496890c6e0adca1b41038f76025436f806d283601cc3df81032d1a0bc430d833f21325a442ea85d30dce061c1cd940504de01fc18394ef23323a04109954f122511763df87bb03fe01b436f941b068a5a3417888810c3611723dfc06d0dbe506c3e147bba13224f484c86df00da506c4d290990dbe01b4a0d89a92d0e26f44c4861b08ba501a036c6df00da1eec1d196968f771efc98487bf0f861eec64f833f16511eee3df87bb14e20a7c52347bb812a1efc3e188132d1a20bc1bf85d50b9204fc3dd8b632d162dd4a898551104e59fc07a8b790eb6053c405845f07de57b2417c103012a01b42e985d10dce4c3c13f963b004618a42b84813820601b404a85d30ba21bb41ce827f042609bc45c87bf102620bc14f8a70905f291c409c7bf0f865a343dd8911012a01b41ce85d30ba24f342b847c3a1325a1a3dfd099127a42644a8909913522624b4389a50f77025403686e70dbe1c0ca7194e12b1a053c035852d23f21aec31495ed07c24c5a22eccb50cad0c1e04a85d30ba2040c13f821304de51dc2b842ef9e4a03ec73b42eb93560e4c4c1406d812a175408190990dce1b7c183806d146627fc49e89cf144a28d4a5b89ef2d1607ec1c9855107660bbc1cb83cd07a2076403f845d063e0baa22ec0ff29de3cf2177c9ff146a273c1c986e70dbe17243768a1302f219ec1778a0b06964aec9dd81d903b6221418c9301113214b429394b485df19ec37d8637056e21243e5942085d70ecc2a889ff07261bec37386df0b920f341e8834b03b2076c505863705d628a417792a700fe284c0bc867b056e525a177c5c90dda140c1f786552ade030a175ca0b13fe1b9c2e482eb00fe4f8450942eb9416) (q (ReplayFast.packedGroup 6 0xcfc9af9267027e01ac0398a81258e26caad6d2610a9a247c7e992610a9a11fcad68788a78f109c9e355cdab9a153c2a68b9524c300f423f842724c2130c22555cd8a9e153429c8b948327064c347807eab5b03944d9848724ca2e7aabfc40d0816354227bc6e509ee0172ab5c33324cd53ee3c484770bb22d5a2eec5dd07f211ea5ccc6690079029e2b383f91b0101860c68026807b00f405385510a9e01845c48917173214e4250942b8c924da634384ad0ae210b42914b99814e15440308b990a9e2e24a04803c895b12b4a154b998aa201842a78b89014e16145cc936928571914adb53698aa2018448b854f171200f43438571173236ee21695fe9b033f4c23a847b086607aca5b85709033358c2038d8080c3018440c8b99894200f2030c03d084e2e6423f858500c12e662a7847f1731018620180611b75206601e84271031347e6b1840d17e1206640c803d08fe347c29581e51b7756b43c44d1f88fe00f42a7881912361b9c9a3868699c3078c0f594fb0a55206601e80a708fe045c40c86ed0dce11b4a1584fe903311fc01e8ce103d62062670c47f014e045c01e84ff0dca017440cc4270f1101760f2846f0a5500f605385510a9a153c23f803d172a2e2c02e811719c2206468f84ff01ca1b744d984870bf22e7a68fc54d08fe029c01e854f172a15445c5811707f2017448f8789103213fc32295ca9033153448f854f172a15445c583f9257e152c0f684f9259e1bdc384859a822f13f427d81eb0dda11ea02ec05d0a9a2e8c08b956a84bb15342a88b8b0baa56fa0c0c3330301045e2a6854f172a00f4053847f0c8213fc5178d1f027a1384271843d089209740358073022e26ca12ec54d0a9e2e542a88b8b007a029c32084fb07f213fc0f5847f0f1211e436f85d5160219d45cf88190b3e2df412e82a11795347e2a6803d014e153c5ca8641145e13fc0af864f24ea2d642a88b8b123e01746dd8c670bfa568c40f881b1006219c9b48d630aee10343108bf1064a00e4041825d1a3d4da62a8854d07da490c044842b083e365a03ed369078500f605385510a9a153c23f8b95171601f41fd95cd01ca03a423789b3007a55fc067844eaaff15342a78b9507ca55fa01ec54d0a9e2e541f2957f0a9a00f45f88073145d57362a8854d171611fc67087890a9e2e5403e83f907ca10a42b8854d0a9e128c5ca4ce18a9a15445c580a70baa17845cf8b012b7e20645be82a119c101f62a685511716153c5ca83e5014e11fcae6847b0dda17545cf848713663604a9895e70816196c03e8bf0ab9b15342a88b8b0a9e2e54053847f03d652dc28086ed0c8a11d4ae5c4290ae157063869264a78b11d423b86ed24d707ac2814b9988ea59242ea89af090e2e62930c5230a4a1b9c9e240a7814e15442a7926b24c257045c48b93094214eca4555c1ab82141423f80a724c25734930959d014e1b9caff526b80ba1534ae0926b0a0a55aeab58ba0a4d7570402e85512b9614149358b90ab9711fc05395c12b96573623a83e12b4d572e05395c10dce1284aff55c18a9e11fc0538551171256b43c4847501da5122ad6c54f0aa22e242a68b9512361b9c7e984a72bfd569e23a878909e20fe40f286870a55565ead684748d0f1a1c3458570a6c317543c440a78aa2153c93084271712029c93084270aa214145c840a787c649842168551084e572432780a700ba152c9b08b930d06128404381e303ce140c2c2859b2b661c2437b5361884e1544935c61b166149862a8854d1716498402e847f24d615345d09361174655ae30d8b3ca6c315342a89361171549ae5cf95bf0b36121c2c289b301ca11ea930c505175d20662a68551171611fc5cf848713660394a0c859f2bce20625d7c54d0a9e2e52053c54d0a9e029c5ca84f58aa2153c2138b88814f10f40538d6d0a72153427a80a7087a110429c95a707c601742a8854d08fe2e2cae485d524c22ebc2c285932b812ebe5d78570a4c315442a68b8b1ada306c0ea86cd08fe1664a018ba116fa334c93280ff0e1226cc5d181190d3a28bc035834526b12ebe5d7854d0a962b0c2d0866f0ce628bc9c08d1124fe0cbc5ac4bb1ab7e166c40cc58508f513d6acb8b9e814f10342a68539145e569c27a80a7086a0f8c23f8505174220645d89403068a2df26bdc33f16792ec636a81cb03aa1b3493544f5896a133402e8577088213d4ad187f30fd649e41f58033180913d6ad3853900ba15dc630803517620f8c23f85450a0a206427a85d524c12ec62a8854d171520662cd95bf2b921614ae044f59af62ec42a5847f103203cc27a4d7b89e6101c6bd44f58baa570427a86f6903317942a883eb1032122227ac71109ea11bcab555c98b0619142b855c1a7e6561aad3c42d2b4d56a638485f8ab4f15442a684291715563e41e85329047208c43644258aa2153404b85af0849544620e95112b0106d60da958ea53315442a69298ab4b308c60284bb184d568e2a6854f0bfa1262a80c54d0a9e17f4ac09501093156062a69580ab2f17ac6694531907e14c2982c54d0a9e17f49828878ab031a6c2985305a522126204cc099013e1e2220ec5510a9a16ac20e52998122107a02ed3051ae610342038bff1b1a017412d9298a60b4c1463c8dd70a9a565c25b84c92b0230caacbcde30aa2153421f84b71b4237142d5841d24a2) (ReplayFast.packedGroup 6 0x77c0f382db00a7085412c8d1c800f014c0038d691b71014e2d685751766098c1d58c6505864bc40298d4f1a010b0e63285ad0aea0f9c5d9826307560274680927900a70b8409285ff006a0f5c10687e50fde1fac08f87790eb2014c42c94f5058615ec41a81450c42188c0bc836103f255d2003cd5d000e30926aed4dd09823722003c57504c63574427885519be494c3f68283000e0faa6b4cd4f1a0217fc2ba8263025235a41f592f1184a337c141800724a6213c6ae4d698b5a15d41eb8263041a1f943f492530ef221446ae8c25011e54cc10d80330e2935762d688211aab09f469e4d4f8b5a15d41f383d704c60834a338c85013a31946dc8033011e4bc409385fd0fca1c549298779043654ca696c3a307a1347e2aa938496cf159c2d046d3894257ca301d38105a90d8e0bc83628867081c21944a98bfa049c5b341c9831a12a4292405987ae54f430180588217411c850835f2165041e08381c90215196636986589a1f080c15580db25c653e2682c35b06351f661c1934302f21f6267dc7110799338634292dc99a30e8ca814caf8e225582640c70f2835313e1c4810298331b9c37986df2a5a4ae25fbc5650ad60b4caeb42c182520b025edc5970ae116762b2859c9797190c18c47198e3208825dac2d7161d2b66106804f02d250ba392c263076e0ee41dd8cd1189e32bc5fb87251832027467d939d17b6090c13e8d2d06be2b6454782f504b2343a392ccd104c632046278caf1ad633445fb95330f221e04131949f1a9e1c946aa86f5176a2f2c65dc4612ab52ed66278caf1ad633445fb95330f2a1cf4a2d80ad17b62ed464ec0fb01691c966278caf1ad633445fb95330f2a1c9439e80ad0842115caad8bdb176a5222640c2431901313e13c8c1919a2313c07d8c81a73a2f6a636c031033a02e2627c3bb076e510c6aa8d6b04f230642d582771a5a313c67d939d176a31b4a438d710e7e215c4104c4f876e0ee4640946b28ce35746b88ca1189d31b61dd83b72886355413c8c1928b60f6c131820d17b62ed402794870e6a1c5409481251aba131c6274c2b804200540a64bf784c60a0c6574bcb8b0a096c2cf85a10e1a17e25e2c6690b412e6610082031279173e2e79336935b435c76781a11e0122069c48a629033220437986e10aae206423f8451019217e4a8e4819910211fc4d68d691432361c6e684d118da0f6421f94c1185632ec6ed8031011e16b440c4881910236ba504c20f011e1c52440c8811ad24e745044b95864a25b2440c445086e30ac6cd8ddb07b602442d5881900562e6240cc8191bbe133c6e648199432361c2b98881172a32742bf892d103231b42688dcc97334e745fb4b95849e4b9a5a5c755028924b6106892c943315542ab806094132fdc2aa8557081201846c349ad8aae36bc203840d1b0e556c5fb4819824e049440c48818bfe17f440ccd05297236fa352c935126e0adc49946078bfa0932302d56d04c9040e19382b70cf6186cafa87bd0f92040a2eec71d01de16422a5c1db257513de32084fa814f189c2b840618b0a0ff202ec19100c100f627b854f0aa201745c4803d08fe152c05384f10996141451285510a9a2e2ca138591122e556c2c286870b36149c29193a3292a26b457c944300e62f145e082831795152e02e8551122e153c5c4854d171600f426784d509420fb49b48b630c92078c07b44f78aa2017448b854f171215345c5803d09ee029c26184d52856502227bc05d0aa2153c5c4803d0c321b540e581d50d9a28945cc8b91099e5034abf956b16a910ce1d0937c814f017468f955b1031017623f80a700ba14e49e4432d9506121c4a8405d8a9a01741968d7b145d0fe610483ca865b017421980a70a9a072c1fc832d173d0fe6384871117460fe45be4433807a186436a86cd0ca90fe643f87e111022cf2196c54d0a9e2e5402e864f08fe179424389b301ca17742cd405d814e2ebc02e86df0a9a11fc48f8ba10e1a2e7c24389b301ca1774ae5878884bb09741a2832d1411097650c83331695033635293672c9d017602e803d0c1215bc05386df0dba15342a7847f172a097427f927503c6076c0f58b59145e1e2421592430c52189c0668b3d17462e840d58a8084bb01742a680a7007a1b543668667269a199c5d087090e222e8c5be8a2f287a2cf202ec03d0c12029c36f86db08fe109c23a805d0f11045e935847a814f00f423f95cd014e181c3048605022e4f1412e8ce100ba13fc3c485d521cd097601e86d50a9a152c366862704ba504208bc03d014e182493095cd0daa15342a586cd08fe109c265941108da045a053d5cd08fe0fe421980a71fa6109cad340a788fe57341fc84330a96029a219c3e507c60f84acb40a79fa6029c6c086870ae210cc3c481f109ee1bda1fcd2612b9a00f42a6854b08fe247c25f84cb022e0fe47e9857124ce1b94378864124c645da933c4ff03d607b43c485b50ded498601e95cd24ce0fe4963854d24c21b342a586d508da504448f95caa82318a43139477167a2e8c5d08a2f076a50f45be52678a9a4984ae6803d0c321b540e581d50d9a11fca068b592822189c3048b3d1742045c5178327099e55fc9335411ab9a49842a692c7123e00f423f8fd308f607ac21485710c925044a5b52c7a4c2153401e86190daa072c0ea86cd2b5a189c59e8ba1145e))))) (q (q (q (ReplayFast.packedGroup 6 0x5e433d81a70ed21dc4393888d029e054c9808901120e190428148b38032353c48443b182064db44568d9b004a15bc17982d5032e0ec448c88fb121d0ec648581fb0a5a596c47a4103915a366c08180db1175040e4568103116a055e4208dde8207366c0ab936d020605e445b41578aa222ea081d36d076207ec46188b70716040c0eb87cf28420adc45941038ade15b42b483e107ca053c0ab88bd0a06190446081031165435e2a181a89bc30f841f2815102a63726481947b123522ae454947b115506a60d488ac9a9f210410a41a99222353c0d44db9924a1c044914d4f8866366c1ef83e301a2353a6d3c5051b7124a61039412924324a44878919124224ac46189090b961c041d7817f0aa2036c33e81ff2ae506a6488939b119e06a401283df0ad200641f28da7178a58ba6d3c02507be00641f28da691df23f445b890d11de57ec48741a9908207ec9b680ad1216240c6f089271b9206a43b487c928420adc47a4de1804a0f8c1f28dd50746571c47a891f117e04fc1c38d7e91932314a3d88c89bbf006410a4ddb8db60f426eac3e307ca522a6e8c1dd25a923ee2a888fb056e234c0128019118605340a8813f064a574c7bf4dcd8e160e64ae793069b934db442088cf0a5e247c485890311ea4f6c62781d9282e24926dfcf691d9603ec88a4db98c8256d26d7d5911e85369e0a684de9b3717841f083e301de11f26cac0d108a5361e2ea84749b0306249ed46c581de1b126bfcfbd1f8a142c7e04d7ba97a226409b80869ae30d341e64d6b869a190c18c81db07a535a6388835a9abb17741494d55a52209326a7c493089934f62a184e48e9b0e2c3a6451f8a3e0652660ccc1158934ee9b880c29a03063cb2943718b6e0dc413a45218a42139266fca9b153e0a845454b638a722d8a660c96305462a4a04dc09b2b6132de54d895b053e2a2a416c82d07a12cbe65b8b2b165e262a65bccb713060aa454d4cb7854e0aac4ad4c6592a60a7c5244c3183ba1b7c1494c25a516491c3d44bef894a137a5b7c53f010d28365068b6f06560c94595484782b6211a5d9c6412c7d2e561d092fe942328841c48a1096df28041908a1c969f2e9c5ad8ba9189e2dba570c32515c12cbe1528a9e96470ea413f4a0d9632283419b8b4e94d7539c83b4a6585060992528d2f100664eca4bccb951261232e2a184e6910755a416148478c8213fa3eac0ff289d15f62b5857c8f83220c3ea87c0905b077414a47d585360a644d347c192f20a945794791a0320a0c8324777acee139a38cc5d700d91a8e1af8cc104cd123e071829481cb03942ea848f0f111a5632686a28b7f09c4346837c8afb09b444b42b18f221e8c158457b88c21642288c23b0f32017c14943f582561dda10ec2830e3107062308400835305e41c581a880b317541fd847a80a71f0493f4011a5da18b2003c0111a7a09f46128dd104ee32dc1318cdf050654cc3ca873d000e298c015939d17dd001e3758053076a0edc0088d3d032e0ea437186bb1b92001c392827d184a067c26d8c6480a70ed40088d3d076e065c1d4869304c61ae46e88dd50ae6014c61281c1043a16fc427925304ee016465b42c3850654ca10ec3b7077616b42d58cb7288636520e0cdd10382369c2f58cde8383001c221872480a73554008c01106fe1bac37186c1000e1c9426a805280230044632837f000e1c941db81df03ce0ed410e8449184a06ec0ce81c0843b0044632837f076e077c0f383b51b9206fc0d081c194a229acb498a6480a737541bf86eb0dc61af40088c6505d2098c1dd805304f2374465b8d3b19bd014e0088c6506fe0edc0ef81e7076a512c6124011800e1c9426b83b707724f9468080111baa0b7c1bf86eb0dc6077c0f383b51b921afc34f8b23165e0d7c1c18cb714b609e40e04011800e136c39240079ba20edc1dc80071baa004463e8d00802307b40f881df03ce004465b821d008209f469e82c305ae014a161c27d1a7a0d7c13183b7077651b4567421d984a00cc0088cb70aea08740cb827f04c60edc1da83a90d2632f466f884f0506564a10ec26314c61cd49298059a8da54ca008c575076e0eeca218d9500b200440cb8279184a02443ba421b8e7e1fbc1f54059806609e46124011802234f413181ed03e2077c0f380592596096468e817d85ea0b5c6184059802234f41dd83b728863654632812505ba09e46128091033a524405c401187760edca2180071baa0f9c13d801102fa1ae42294011800e37541dd83b728863654131820d04f6004463285ab0aea086c02c8db903be079c25f81bc84370eec1db944300223194092827b184a001c6ea83e704c6114c35c817d032e0fd410e821b05850fd61dd83b728863654048803307ae098c106945685870ee41dd8adc82fb0edc1da83a8802336540038dd51bc237242638db90a16232a003c57507ae0edc1dd8007196e510c6ca85ab04f2309401992f101221f943f787eb0fe21d6442c84230842115c0088c6502fa0ba413b8d3c82fb206c2d58263041a2ecc1d5817d1a0232146dc85fd024e1274442851107ea1de431081450c6a4fc434b857b105905f608f820d0bfe04943bc8715043a53d2008c263041a2ecc1d5804528ce34042ff87790afe15f42bd8d7f2ab62fbc0278011025205f416186210c461bec34a869b0faa211a161c1ed03e2) (ReplayFast.packedGroup 6 0xb4c45381a59ad60cdc48840af85a622da011c31f02e20c244888023064a23d2011c01f0ad208f4012856f05aa008c2b682750032020447e80dd1152237c29d83ad0e861dac462817903fe227c012801907c20f8c1f288ed029a0e1c09f8e0527de380c7098e171c2238240d282610a16015405782bc8a7724a406643ad91da03640ff802507be00641f088c5029a04fc7028e031c1e3844141840702110e962cc890482e305c41cfc33711e90c26195833711d905c618f80cd12221c3c0b883cc82ff190c18d4171872e24420abc70f072e0f32072c70103010336066892481bb01cc45440cd8d9e03341f083e50c6e246ca3d8903117e0ccc46480dd1b72248c45e80e5119e49a445f81f907c20f94a3d890302a219540b840e5920614ec48f854d075a18dc2b7802511ea0b445b8890b0cfa0adc42587c51735037606e81f90402233c1d2891081bb0f8c07289170666054429d891f0a9a0eb41cf87bd0612085c98e88e701ba1c9c0bd817f119e242c2a38156873f18dc3ad8171073e242c32a88cf074a23d448883810a790e7e1cf88cf0cab04fc47a439f8a8e0e7c32a48c9917e0f841f2947b12060ccc0a8853b123e22b40ff9391115a22ec2a683ad0f7a1c9c464952b02fe0ad45b8890a91a301b423a48c9919e0eb4456817b11761c9a29dc53b1ba923063859560916308140628a4a8d9f566c1f446558e121a14360453d84021c0c19f83df07ca0f0ca7287db027a21dc32a861909ca151c46740cd924e22fc46088cf11ea1b3c46080cd1222232437d88b1076614f447085cd11a2072c31b891f264e55da470c20707424df449148d191ea2304464861b0df622c42b7862d0a8a0f7c1f284e5027a18dc6f0935e919323441ef83e301a25622066c8f5116215bc31680cd1249230647a88b10ade18b446089110dfe2382460c56f0c5a00640128197029a23d44588ddf027e23041a589252bf6240a460cfb70c362492458c925067e22fa367c8f50d9e48c408188b1067e23aa367c92511ea15bc31688c1117e03361c7861b0df60f7c1f1943d11c2080436788c9019a14b46ca48e1804a0f7c00c83e5032e56340a695ea91b70cec1a38b4091b30aa45b0453d8a7a360231bc3e107ca18d431b8dc89177036c06c88ba91a70e2c98d48ab87c20f9445548c987c20f9431a863711910f3e1ba837703b21b6c1e748c78e1634b2461c8e70542248a1d6c3ad0766230608188e681870fc406145f18e0a0a842f848bd8b96173445dc9171b36239a45cc2ab0546040c470486f83d21bda3d9c5770bfe0b043d9886f0c4122de3218316914715dc2b991ec8f8f22e4429475d830e0dd21f4c019042a096c1a443d58e6a1fc4a31434987be0f8c1a491dd07d20f842b491ed0b56166c2f28ddf07ca47a48e983d5049e40a4106857f0eba47bc2fe857325291d761a483df07c2377c11f83e90ad247b42cd85e5049e40a43ae91d30ade00943e386930b86213c3bf825105e60bd416891328f8f0fa42b7862c8ebb377c1ef834904b245921f4cddf07be0d2474c83e323ba1d7412c824f22ca40a41f491a904fa09dc7a091ed20f600ac07d87c7290d0d261ef83e107c60d24204802f23ee22dc1a4840907c21d741ef95230ad2167c12c917107d246cc127902f0ca60f84017827d04ee3d2484280fb11051f1e59682c287d30dfc1df891107a71c3c1e6434991760f843ae83e31d423aa445183e9006637ec6ef823f04b2093c73d8e2f04a21e143c187c70f26214445e952307a609f41a48e6705ae3a3245ec3e107be1794947865291470f8c75483e107be15a4451823f0b3e22de2f294a10ca5228e1f08ea107ca228c12788b7264251ec6cd88db07e22362451c3e31d520f8475088bb07be38bc128878310a2228c2f286530aea4a3a451c3e11d4238bc12887830f261e143e3878700aa08341f18ea907ca3aec3ae83d50ad2167ca9182591cf60d241e98e6702520b5c3918e8d012e09dc72243d387c63aa43ae856f004a0b44169864306ba0c6c97781db03d639141e9827904d2244408a88a2869315bc01288ed0692190c18b88dd05a609a49db434991aa193c2cc8349054223da45dc56f05e600941688019042a22dc12c83e11176102489d917105ea40ba45dce671cf60bd471748b7803e15a445ac24f047522ce27186b909bd1ede26c84528ebb0f7c1f0886a84f71b9436d867484a315fc3db41a788123d1a0abc39f030e50a2081c2510206069c4888025003205340ab88f5119e08241e8856f0e1e18b49b6827b124e2494ac588be84f70e4c1c3890e82af0064104801f0ad2055ca0b83d30476555413d80832549055e00c8025029a15bc9b683df07ca18b43ae8b4111a224ac48688c103f2055c48395eb2cb51d7645f856f0c5a0064012814d07be0f94272852d06fe23d49b6801f067e0324952806b01062104459813f11de05cc0bc875d0ed64fba459c8c711a6313c462425182064b5c48841a78206244400c8d4f0ad2038c9699557172a1b7c12882948207244408181a71166233c47a82f3115a366c1f183e526da4b64a0d86db0e1e52144908925189e242a459c433119d0ec60ff807129e1069e0d389108353081ca0b41a782ae240a081c911035222b42968d9b07c20f940fd90d726da040c1d888b302ae23fc47688fd0aa2036c1c4813f075e)) (q (ReplayFast.packedGroup 6 0x33fc3f287eb024a17fc08f885917ce54fc199862097c309cc50c84bb1afa17f46598be10e42362a5f0ca19006600bc60e8be104b603240424cb397b634541728d3504fa09dc60e8cb329ba362a6c0c2f5058130862aa855707fd22d62c388b484e72f6c0f781e118421b8495d86ef04e60c6c6c085990a5a15542a992cb25ce085400b938e9843155c9ce8c211b2307cc0f080c9022936060f981ef03c207a45018d1c9833155c2498c18969b0c945a64273849e161c5ed86e10dde4c6433a80a704e608525d9c1f303de07840f48bb29acb2fcc2048d6484e72f6c29686f303e607bc2aa86ef0aa6004c00b83ed047608e49c78319052609cca694d7798021a6c5fe4d5b8b0e167a4dfc283137d35665ec84091a692fa66ac8d5b08122fa26b8d4b906393566203840b17bd181ea7f800d0c0d353e2aa8d0e9a5b35d434d8d6e9a1f19cc2834cd98c4615844104bdb84b22f6a62ed51d1b553086a8e84931b553066a8e8cd898071d6442b4be7a4f200d4a3e4bdba6de14b42aa85530aae4b9c10a8015002e01049c78673293a4fe25dfc0c903892ece68e8bf302d231a25b8c66b0b452d866018142967b155c2cc8492964b19cc1ad4a6f9726120c4de4a6da6625842290c5430c564c4228ec51d0a41272e46e85f8935b528c4e583851399259614f82a515251a8e2ff85730d3a16b4311886724a6047c351492d85ce05a4254492b85b649b4a234927824e1272390c5770d361c8443c46458c8a056c27e49258cd653ba491ca570a5e2cf2490c73514c5127e320867482f705ec24f491f997a492464b491d83de07cc034491b80ca545a48cc0ed004d191627d93e30c8a0b42000c00100160512158c2b12a65245e2c3858500d2009a48acad1164a2c442e78b269227291452e8a6d0b9e29ba488c0530b222e12487c1ff00e64bac9c5490d874e070a485c5871179242630594bd059e005c1128214803300649ee457d803215f2483c01917b5029e00c80a6920b00649b4468780321a1a481c0192b91017600c805c830b00640c2490180324dfa47fc019240123f600c93fa91f700649ab48f780325382162c019058923d600c8fd291df0064b0148ed80325492475c0192779239e00c942291c30064a1a41838032060a46fc0192559177e00c85de817b006405e48dd80324c5a44bc019112d235e00c92ce91ab006495f48cf80324902464c0192485231600c9236804f00640134571803215c2461c545260522fe2f594a08a33184428c84b2917b006493785b7014d22ee34d85c29173225434d873b0e7e216442b86230ac22242456d465195a1872455c39b029905d610081748a97152c227486f83ce21ba1e2c2ab25b501ee37f83c4804b01ec01245f18b9a17c2454c6f5183112b62b384ac8d071a0cabe48a78406538a2b7c63d0add227e2828bb28f8b1c3c6b8405981da01623e0c5772a751ef638892a08f6714e4a2f476b807a31723adc03d1ab11d0e01e8be68e4f00f46d646cf807a3082364c03d1b611b1e01e8d908d5700f46d246a9807a36d233ec03d1aed199e01e8da88cbf00649914655848e244a182c387060918de2b396068c6314bcad542c98c8e0b222b7c5672b7115b619b958c8ad31c0c364454b88aa150421a453d83b60c7224fc52f27dd12061a883d287d31b7c9ca43e5851e1b7c0ee92ba87c7036c99f43c5870a0f121f0c13f00e205ca1efc317062a1b742a543a586ea07646ed8376873f1aac36386a886930d4404242558b0e0954986430989e24ed215ec0350aee2efa0d2c65f0cce1bda089c0190d121a34a7040dd935a4c7a066c1fd03f62692057c7c112c9020e0b0864d2b0e4f8a040c1691cb5009611396468047006431394348033006447a401f840218c4a824019917e044c1f480250032121c0d288ac803303346d3891b004a008c00f801907c20f8c06e80af01060204b24891707e2127c15e916e81bb008c06683df0ce60374204916282270fa445f8de102260e7c6ef830903ba038c1a4439f9bc211fc01285e5004622b424988bb00e607fc97d8d9b0ec2239c3a382a302110d2601285e5004603341ef83e1282e244446186731019044e06688bf1bc20094011801f003201ac04180810226505c08789110e0a56f49ac88cf06fe0e04b30818712150c2601280cd28322444aab87052b7a233a15ec34f120509861518e4c82e30d446684025924600946ef40af8692008c06683df07c219cc73880af1ce5040e2048bd281bb008c1ef83e122be10348b740af880e39da012c5990199008e45f802302e20c7c066856f004a15a416980af0c860e7c08189112832575a057c023019a02bca0c80dc834b0f841f1847f0902592448b40dd86122442057c0af11aa0c9446b40af86760cbc47640239bbe05c418f80cd0ade009401181030656069405780dc834b0f841f281a511560984a3d890284c3040c6cd80cd120224543219365123a22e495141a58206366c06681a511fe22a424183f11a1e0e920d2c0cd0ade0094057c225015d008e15e8023003e006404081a50692033433482f302e2193c2b7802507be0f9416982611c9639647288e610a770b6c3d943ad8afe049c496426182e203342b7802505a609846b5968e85ab1f8c9608600834b008c0b880cd0ade009416981a511b90af6011807304c305c4066856f004a) (ReplayFast.packedGroup 6 0x8341bd94c104f2345c69386bd182a04542b985ab0d3a03ec9498999043225f20dcc27704e64e745e9821119ea06e4624802d0aa615549628d1b024e09f460a83dd0de607cc6558d2719960a4c1078c870f03093c336c5870f020852107c08f041e013c4ba461d84e607a40f981ef03c22cea108c21105ba09cc16f87ab0cda187462447ab923a31ea336c66b06fe2cf2108c27304220b843d58d0d1a9a19b46a04b3d84b21b840f094ca8f570844170827303e607bc0f081e90f5634ac59dcc1d1a392cd61278a2da65622d23d5c21105c20ad437981f3273a096413b92e7042a0a4c0098c211626125e081881903de1bbc35c866b0c5a0d642b3934a842309cc24b821118921bcc0f981e1273a096413b8bbd04fa1eac1498c3d180e310408a8283048603ec4ac4211842209cc081881909824dbc68d83dd02524e749c38bd304fa09dc6938c87182a32ac665804f0056023c4bad3af058525ce00993d0923b4dbc695449784e634349b78c4c84e7040c40c849704e6247466384d918820b8c66786b929de19a4671491d84e6125c081881905b2136462042738dc2078418f92bb092e4e740f981ef0dde24744b98975022a28b418c8b510cd231a40f7831f0dde0c649ce82d904e62f3c07d8169126b24d41908938945b125c37981f3145a161c12782150026005c11c934f297928b624b860b03c24e740f9891d12e625d408a81ef063e1b8495d86ef0aae0c6c5a882d10cd2005c10a8599167a31724bac497063e1ba40f781e90dde010413e8279042a31341bd824f05b20c6c63e8cf892e7247424b939d063e1ba40f781e90dde0dfc17182d7077e31143058973008209e410a837b049e52ca4b9cbbd03c20c7c37092bb03e6301c08a80fb135224e43348bb2923b125c30ec10309b2206224bd39d063e07cc0f786e103c21bbc30e8217063628b496592bb092e0b6c172891d04fa04540dc8c11198e25cc5e741b9820606e440c4973863e1b84377855701f6265c33a8599167a2864268951d17d235e248ec31f008a1bbc0f7831b273a1ba40f4891d19f1125e18f8a2d0206206426080450dde07bc30e821706364e7437481e91b8e125c6a682d71a12247609893e506f609bc0138a191239125e1ee8c01009e33c410b81f30de60a54106855503c2154c13e8277022a30d46618de5005603ec04782c305061e544ba8973092e1c8a516c1e103de4e7418f86ef0c3a085c18d810310321b8495d8b510cea28642648a2d162730046ba84091b1d28b69ce82e7144f314c5de88238812315a30ec1031032187417382db05ca1eac9c38c83191606e609881b925e91eae37981f318723134127858704ee08541498781802608e230ec6f303e6328c9c3824f0b0e31ec10a82e3002635349d5823888b307cc0f781e103d23472139ccf904fa3042081d39d04e6040c2688bdb08b218744118bfc8c3b1eac5ed82730206133c268939d08b228b42fe8a270aaa141c32787810c3a21b439e8b351626316ca60843f086e30f4603929718bd2cd63d585fd04e615549ce85070c9e2f94a6088ad178d2c4e5ed81691a2e530421f84371956305494b8d18945b34ac6b78c7a944f11649ce8273020613442678bdb1aee208c34d8d2b02d231ea411cc7302d2349a22cc2730206133c37086e90a5a1aec3d581e109a212dc0f485530aae52d40de80c7088a10fc51a84590d36367ca938db28f5709cc08184d117b64e7425b84cf143214b437486e10aaa155c6be8c631a362fb40b487ab0d76289c1f88a2c8f5709cc08184b7099e371c34d8dc28f0309cc08184cf0dc21ba429686bb09a228645ed85550aa6155c2858b8d172e0fc468a8d8f18ae0b9c2fe8c2d1046224a22cc103087e111413984cf1432154c2ab8d8f1b6e368c2858459171509563f8881b2925040e139810309a609546ba8bdb1a2614b40f781e10dde1e0416d8cfd270e529c18d87aa8f030954139810309a635d425d8d6117b6344c5f081ef0dde155c3c093870636324459a94a719fa0bd45899436966b2f6c689852d03c24c0c9588b1d27ca0bd467e478184aa09cc08184d31a5909569ce82730206134c5f082550f011eae98193e484ab040c9c38be104aa10245e1425584aa09cc08184d317c214b437486e10aaa155c3d5837f0d3e1afc59d83f116691eae5f0857f14323564081827309762f8413e827708122fb45fe8bb9178e17f4a6f42558f5609cc08184bb17c232cc172825517da2f649c385fd04fa09dc5e18bfd17722f1c2bf94de996709cc08184d30f022f823d5cbdb04aa4e745e9425588122f82081d39d0205088e93c87e5023e049412a4103844614b465984e517c233fc08184091779040e5ed810329721eac17382d91a111eaea5c87ab024a10245e747ab9a6a1eac3a787e5028a49e46b7c169180134d65e78d0902d22f9a3d5c11f0f0209562ff82552a7d1e062048c0084ab15dc93c8be70fd60ccca2a422383de2f6c377852d19661394a5c83191a26314c6ba8cfd05ce04942ff8d3504462f7c0b481450eae21b44498d6e844704945ed8d1305ce2f8412a8c910afe015417a94f50f561e04111824119a934d69ce8cff99fe00d40178bbc99ff314c0168bde996709cc60ec66929a92f861398be10cd253541394be19432354c5ed8d150a5a363c2bb8be109ca315ca5c927905ce))) (q (q (ReplayFast.packedGroup 6 0x7c408a4dab944e18b26d4c1030805369e12382411c5d369610281bc8d6f1ac435b4da39ae215526cfc6e506de0c626cdc05f0475365627896369b23175c1dd870d11fa15522c7c58f047519169538644969b2ca45a68a1a9a3f1a242b846499a3e19242b84d8f93fe0ccc58b4d8b963a0ccc5024d83803a4a1a6c0c98312660cac4bf4d7d8c1a13926bcc68d0ae134266848ec49aef4bdc6fd45178a2e52fa29fd4bf0a7e115235bc6b70aa935d62a184529ae3192c32385709adf133422a4d658d0e14a602e85289ac316d42aa492b8bfe24aa6aec3251681356609d865e9aa7184c3484d4fac2a0a5267accf51a9e3a142038e829a9f102c20691a09a9b0b9c79e4d4192021b0269ad169081a4622681cd031d1934c6737914f08124542696cdef1e3e10247904d2b85ea50da693d155275239ba27cc06509f1347671c9061081a417268dcb850a0d3466264845096bf10445af4d1787960f340ee937a9a2b554caa84d139eee05a482e4d0d9e6603fc07d8e889a1305a47f64d0382d23f0a67fc7070d79061611d8185119e07d267ec1e503ba06fa67cc2cb0ae133d68d88e8908124692678c70b1059338e00b8c1099bb122c1fe4cd599f60f34387859a999f04c40134ccb8d361a8486a4cc7a5fa513a661d4bd059e056462f4cb38e0e32be46a86ba88b311640534cad8d0e301a655cb412be227a2651c05d0a4d32760f381df037932669f08caf0b45324613885ba99171a1c2914c878dba1bb42fc4c8383421a8452d4c7b8b36218c5014c7380621d5c39e954298d30bcc12841ef87b607ba631c19503e9317e0bf831b0b06166a62ec6a10d3e489a62dc29b054a2b4262bc97705322692629d18f033e3c9a0f7c0910b5615cc0f74c4da97e16e41bc9427014e4acca21859b03ca497a624c25b25cd311626884b71f5d20fe41f8854825704ac4244b278a1615642ad946324a2126258ac7f1103653fc006849a93fb2c9c4fe832b162931062f588ba987b1904adb4bf3a16e3ff4861820d0afe2fca61cc0a709512fce8628bf3218130d6886869b222130862e885f8983b4acc21a4c19a89e282439a4c158062524405b4c1190460b42603c5b5086930068c391550d4246223c5c5210ded0f1e3c583c697fb1a1c29447c78ae61a6c3e388ba8c4b15cc34d88bb195a1892089c3b7022615525f9d0b90ac642f21d6c3d907592fb6093819f006209543a781468ef717f461646078b56518a2f9c8990be64b122b1c5730b560f6c28585fd0ef6158c40187f30c0d2d2e0188b4b290d0eb62fe8573012200c42d583ac97d30ed438888de97cb155435d83b707512f86217852497bf062c0134bdb92c6120c55e4bd99a424c622c6c02b193913e627c858c97a73a3420491b2979f1734151938a94d353f41a583f90dba09f45344bc781d2037c24944ad87fa12b4a5f4bc3894236ea5dec5550206551a5dcc2db1b012ece031805f03e92e5e2fe892696a350740ac84b2967b0b84a9f491b8b16357438e48d981b6172c46c41038206246a485c103121522f608188bc834b040c0d24b3b8206525a04dc1030135171e08185c68c07040c3014b2582065422589c10322ed1836081860c944f040ca3b4a19820653ca4bac1032a15237e081952c91af040c94e482382064e0240cc10311bd015e08180568b1f040c2c747ab82064b3237bc10311ad1bce081926e8ddf040c95546e982064972370c10324b5155e08192568aab040c37b41f5820607d2254c8fd0ce9125e081891b0801116608185b3117908460068005016907be2fe83ac83d34ec493c41e196ce18b2081d39d020506e62b3859e820708440dc8bd30206206422c84c91a2628642048d148373125c081881903de1b8426484b5099a33fc3778a190372091c67881e9048e193c66a82470aee24b466e41b98dc2125c3778a190c9e1ba40818819099a132467f84b503c206e42aa855713be277458983f118ae35f46a9857709511bbea6a86e08dd3040c40c86e1099a13240f7816918a6286441146e183c2084437092cb17651b860f781e10372338c0f9c24713ad07be2aa8bf30a0e125c6008103103212d45f685fd09922f7c2bb84cd19fe06e432780930c41078610886e103c24aec37981f303de166412782950dd107be10881ef0dde280c127831a8dd306e46c88c9b1831125e08188190996135424b4553a9d2051210ec3db041a025c10e421184b2084224bca190dd1084610a801318424b9c9b7810310321bcc0f98211052a154c3d589750d7253bc24b49758f56353c0f786ef09c635c41ac491d87420d6a3d5c6730dd335946c1455384224b9c9b781ef0dc215540f086ef0aa60f44374835b06a619ac3d5831c8dd31b840f083d1164908469738217042219cca3442119aca32620dcc1b9042209ce12c92e6842306e49b786e904e608442aa85531a061eae96284e28dd3353c0dc427384e6040c40c86b90372132c10889251a051876129949884e709cc0dc86e103c24e7412c92e7042a004c1e88c21162606e4335835a84e706e412c8215002630849ce92e704e60ba46ac8d3084e706e412c8215002630849ce936f25ce289a0f4c82318a506e610882730de61ba40f981ef0dc215540f081e90dde154c67a92c51a360f7430e8d2b0bfa06e468682e918924e749c38bd30636321c14a8ccb27ca) (ReplayFast.packedGroup 6 0x287a510d30900c1274e1db85010dca37844118376935b26b44e98a21070628520cac01d03294c362db8690a60f04dc16847b789b61eda981c58508f94c062c28da8a5fb155446f85e2a5ef42fc976ce5b048a4012040d0bf01023e3a975c50b192d4b8e23d80ed26910bbe58d82ef21752ece46f857089f30c5c27c83148a23161c288451b8036007428d8102832b006c0ca8bb2a5b735c418b52d9abae1e62553c02f006a382a4f2c5b30b6e1bca19ac539278d0c9e19a89e5064e276219ac33f154d0ca619a92d913f60ca44fb52d986820cbc58852d3a69200745fb52cf8a5e26ca966c49112b54b1e73e869b1cfd463e09b82d2908f0b4495388468647236c19e83229b6f23d423a4a0796420e145a14391a84e281a03ec39100f914fe29f844e8367078c8c741af836606bc0fa4cdf8d0e149a4ebc6ed1b6d0cc65a0833116822a6419989d6953f23ec50ec6dd079927c616995e11649278e7c190d505c2428a422c9e3108a27c414c8a1c826f04d409b4845854e21121a3ca9f19bd0cc61a38330a5830e840e14a0f88721392191c323141d2a9e46d8325154d4afe7c090c505c24282631c3b507920e5c631529397c2411a503d52907510cd619d83350646281a68bc2771a2d2a7e54f82a7053a2b4275dc587091d3586af08a26965716c46b04173827e05ca56ad293006a00cc7674ab98b5a331a54fcb2b05322b521a1c3431d762a7c1a295ba953f581455c458f9432163a545c477153e256c1518a8a88ef11dc14d82a915a911de4c5829d12d5028623b847527fe07740f580a0a5231c3c321924886630cc44fb41ed83da19226d1c3b91b4529167b1819d1fd529069488a45054e290295ec6a103464f3a7fdcffb20023db415e900aa57315942cf52ad9fc23d5c0ce91bca5234a4453952ab8dda1b9c30b88f4a54b16e42294517889e145c22a44a7894e322a8bacaa5159245d44f052a38a321eaa854d4450c4217f4854529f83be06ea94ec8f508f54a562ef8294a5273c0c0188f84a523290414c8a48948b290414e8a44a4a335c447d4c978f52492c64b5249869a59b28c7c1db037512b62b384ac82271c34089422385c2088a351c2df0d452f3e2438bce97c300cca6646378ad618da5e1d2512491227e309918e8d171a2c5e1419183222f820adc15b113d2b660168ad885ab0a7c16a4c258aea3092943c64d257948ee1c5923a952b0aa454a451f8316147a93fd4a5258949be227843524db14e422a4d05863619cc682438d871a36b66d6838f0722295a935d26914362ca419d8ab4a4d349a419b833513c149a64ff8341153921be2fa85f710dd499e46783189b5b2ca41c98a70871b2a1c5c1838d16852e0622f8a1b170629c45be8dad170122ce1ce889911650bc6178905ca4c3459c8b984091cf947ce8b28e7b081245c28afd1f3240a102476542f1a2be0bc480842b18f220ac48325243a4864a7c8cb525d84ee587a722c9ff1466284c7228a34969b2d3492e89ff0642282a92ec32b066e2c5a28fc51f06f5496e2c185850a0e232428184a5122d495e80c90bf048639ea09bc13703e94946131824504822f22924c2631992090c5e8500fa16639bc121900e89234e742484c898b6e3222923d48727124a3a921d1651e52465c8bd8575006617049c49486938b271451d83371479338e671821494bf297c54241fd954a2b2454e8ac7189e2ab203ec1fd00f9297e5438a5f189e299a920c283056148de16684af059d01f637f807ca1332c1c56e8b0515a6313c5734cf99202489a28fc27119f201fa27fc8c909fd125e42d84f1092e13cc00e84e50a3e21ba6f0c8dd1bc1146628c84e688bb117484c5231919213c403452278e125862900c5910b0a2e141fe42f185060bc28fbceb502d23f8a324c6490aa947be47f87aaa3d31c2436051dd8882149a8d9c5d7146d463e1b782ce983b30742b8517786de2c928bac1512b4145be37386c0a2a35184945513d995a28626e3c6e51b8d435e746840b2365421630588dc8d2b1a5438e947a9f3b1554306851d1f3940be741914f02d23ee202ec05d0a49408e0f180ab119d37561bd818b18220dda4bac9751ba9287e4f08ab506562a921a1c8db06860cd419e8a1e86872d041a3834313f53ff60a98174925b00b44964fd3881647527cec5b50d213dde28283fc9e93014402790229e430ee42b88d711046575a75dc9d713b60ce44f24acb9542279c19f8aca8a3314642714ea98036216a4e9c9ad13a53a865c99383160d39166278a0a9c5f07fc4a84e119c220b6c1738f9c9c233f9c16c91449c1f35c418c4e0583d60c3c14a4dfba5be56742814db59b6a2cfa6f2cd7106392d761928b5c9afb0ccc19f8b169957289c6be4ae1840e54da4f5ccab13d60cfc57049eb93d627ca6f0c5bb0ae135e646f92b8967339ac89e8409226d2cce56a8b191666173c59c4b138d5e2c4a1bec37d0d1235e26efca270c1a138a091cdfb02463d226edc6091879375606f81829b931bb436f86749a6b1a2434689069a3f34d473f46ef8b0a52da280c3b70aaa1bbc68f41ed8de207b42804dc78b76240a6e1d165230a103473d4db78dca36da6ddd1691cfe10248ba4db99f5a460c8c5916324f24a445cb49eb864e27aa6dbc5bb1ae136d6518813f150536ce347957a9b632574192892e9b5b04fcb4241f183be)) (q (ReplayFast.packedGroup 6 0x17e493e92630ba24c3c693931d042a0bbc00a854b05d52a862cc81230cc233ec1948bf70b261c3424890c321663934862869d266217d408986f71676428416f94c715412fde2cc866902452f0e5e183bb076a33245e88bf712c50af68008247057927de8008ffb048a27da390d0c3216a393486290a1005e17fc39090c108724d0a67ccf1d1cde403c07d896299574354869869b21a1125e7ff82451c9d057e0af8496984b203c8008247048238b42038e2a857b09047018e23057a38d24fbce611c960af47034927880e3a9a477c73d016d0c8e2828cab27bd016619192f700b10c8e67d80590e220e5c191827704fa084ca9b81dd03b60e8ca0d88ef170a0f7c28394d729de226427148efa4be1c441da89eb13ee23bc23f85f5184a1c441da8dab0a0e1244ac29403124e39140398cf92b0e140c22984bb1f3933e61f78d3b1afa2e42493c5e512061694722807312ce21bc9918926984b1244ac285e51c8a01cc72f8e371ca24c846f64c1d9cba43ac20490e091df141c3889263246e23ba514c073296927de24895852a1e17d46d58b3b1df6396c8029111215601cc16d89bf85ea27da191c323263d23be2fc88ef08a9259e6f482831bd5249e71482831c7921be71982831c911b4e74c80fb1e810c8e2838b8506450bc676780fd1f150ac6141896a855f37bc1218ee680b3016415785e5137e122c4b382b10a0e09dc6fd86d3047e1654612845305e2557c5148ef485e317946fd889d09220bc480e9069050625da178c4e90bca3bd49ab84b909a621bc17892f126461f942b085ad10363dd4493906290df17d42fb85e509e6216c00d8cad10de155460e87250b4a4c8a612c5f50bee10e42a185451b8e14041d446d38bca259c02c82b104ee37ec2838b8506fe0abc24885a10b0a34b46dd89d30da628a607d8e71264238e24e9ca1f26420dc2369c96117321b4a4dfc0590bca370c28384e912ce115426584cd096a36e413b93311a3e347477a85ad264639c44df901092cf09f402c46d392c2259c584895c86e338e41218ff680b301641b889d30a0e17d42fb827f091628a4054944d0b7210d484289032b3a1b4c2c2827526c6140a514c05906e2274c15784910bca114c6ba9343099a15145148c2505d6456c8a7954522a53096aaf80fb248528a678f8aa71e45274e2f28a2880b30dc46e18507190e49f413f8455089e49b425a80a9297e17549ec8059022e510c2c2851f0b42084c0134371855e489c612931d0b2a33e413c8370892f03b4b3243718a0e17d42fb84910bca0344245843b0182082c4e983711b56125c1c68d30892f216c4b98496a68742d472690c32c8a42e2612c5e522ca465c85f827920ca1e446129337887645ea913c2af24fa370c91380d1071a349a175d65505d62532178ca1f05e1490e7388def2a8a39d2514ce7b232e42fc794915701f6490c95e8439232914465538a2886e31c94691934317a10abe67d935905620ed499b85f50e220e8c6d583bd0bca144411f827706e210e46fd935722d24074796919f20d215dca9d9567055d4d5e77a93571ce240449a5905ca6af4bc499187e90b5a214483388bb20d53bd66f78f1f1dea00bc98b4dfba16a430c77f9321208d0dc667d87112576077492f93370bea4d6415892650a2209dc11f850703b60ed42f2845326ae371c26684b506e2561a288c507072e0e8c95d81db076a52742d08649120616146fd42b18bca39ec8cb8511217e3ca407d827705614d6613e8cfaa6af42d472690c3268700bc514437190b613cc025801b0aaa0dc49a18e7122d2404482e8f1f269703ec920534387ae2a9c7918a291f6a4644834955f024e3062514ca2928dd3c8e79694a11e454cde38892bb03b633ec2fc8c8724c6370c2e8827d08aa49bc7549586a66342d4726840d2175446e170911aa64700cca37532180664c5e2d6946ea04707ac81152f7a62e4c8497b8a1aa6430cfcb314f9785be0ba47cb531796822ca41a289fea5ef0ce45195257824e2b62198ca9b15560e2455d432783f624f2191c32706460cc28d4c52f174142162dc80a9195a19226edc6290ae102fe06580bf11f5337645b832897ef01cc9904511a5ee495a091d1a90b26144497391a90e1a048c33a863d0c824b2c10a80170eed048e8d481230bea17546ed96372a41048e8d4865d000e164c38688bd0226227461c8123116e05fc09a8bf6824746a438684910b2630e42d28cdd25ee179410a931d002600a4932885b0ca621ac0918a9d28de36c407d8e98a003400412082471c5140067288245200133768d4859319ba144684285f50a224c5a842c5930e1a348464385f90f32575c8428674a62f1c3413d8675143223f498b82368a2317d410b82630e1a19744858a270226144447b92d325aa07ac4848bca99bb46a473d92e7217e465c2c9870d22ca4cc42fa93230cea337447e5323800e1c342f28a27264623da998d165264f10348c24ddb8b261c342fc92631bb6237266ec5d10e1a17942049171264619d43208cdca647001c32e88bd165641943c88c2522f546a68d483430e224c6498fd31f0b0616828d4d2e70b4216148f94bd397a646a2990c9db053e275298fc3432cda4bdc193c32706614bde6d392f6a63b010410a531b829223aa98bc26d0a214c2673f901d0486430a50fd0b51ce2090c80843298652) (q (ReplayFast.packedGroup 6 0x3b341748e1ca61f4c3c7e7531b8dc64e9a987c2e923e923e62b988f8a61b5124a90530b8c564b92984d44910d51f9e01783eb0fce01e2983c48d07f94bde1538a52a5e71484a1246bd8dba1b949c684d90d794a8e33592a2a58302f4ab148b98ae622e2936d57102292e665cc926d03fe2692941c1eb027603a2561c52f15850c9e0fc83269307434488a9113215a1a8c829496b930625aa93dd34f0751146e28d8404a4db2e6450d4e379c6e393c73086a31c95492683f808f1e85129601084a509fd19169f186449f3b08949ec4485934a12145bf4c119f3a3042921cf91215a0b8488a5231a1f24454285910aa44f06b40a651cfa5aa366c148461187ae0f648e741ed920618440f64b898a9e15445c451c9a5e60ea28dbc66b266944ce75c8f5d01f6440a5dac2f51769147e010851f04e92f7e1ba947917bd1b4e36990de996f316c8864a8d853e2a3262dcec301f63d8a4c1cc5b196d25ae4ad8983053225aa1c1c38316813ffe07d8ed89bd337a48998ffea36b408c0bf465581a21952715c6db1c55330e3058cc2a35b004c9184dc78dda371a671d43b19c545de2c28f7696271ad4589420f8056083a487c487121d38ae3739176950b38ac5424c31879a30c41e551a9879a0f2c36f9430a2eb3c740d181a11da52cb60478a63165a09928a9c923168544ee0a58149004d3c767d29159033e3c72899c10101fe37f2896c9eb2b060a8cac246478ace191caeb51198eda08bc37688fa93370a8c4cd49a193422d02842d15723320b7c8914177a10a05da54cca99223143be38085eca1c342cc86282df214108b6116831aa10b42147ca82e321a9421617282e71f0541c64bd833f1261268657a834513d10e0e5298345138d05de85990c505d23e0205dc177017626841c18956a0c7185409c9000a01f0aacb074235a47a1b1411a500181d253ea7ffce5d01fa3c3253fc22711d529ee00b8a61a902159ca414057836206b402b4a499492298453f85cf14f5184630884fa9ff703a423d4ff7967e121c4c44f9d876e0b32251c4a309c53d06135865e9e4743bc9eb8e609e0319cc3944ef5a94e1392733cd271ca528067339133081244ea499ca0112660a8c4f44ea792ba257c627896896f746b48db84091d25025604a8b7a81d74efc07580ef07fd38d644b93530cbd38ce4e0838f134d0fa614783e905211ca612c85a28cab151496042898e520a22288c6550a210286a2180a0942b38b450a4e219c4247247f782dd229138b644b84ab0cbf197c1474a6794ce0e1cb414e2ba3522eaa6e1cdc31f21388e2e68ad29c43388417482e1225938867cf82df1f85380e4dd8dfb937a264c627899c9bd343fc7ac80fb1d693756154829b1605370e70d80fb1dbd36e627384dd1b6304cc97a4105993604141754b518ace4b145a84da996520aac59f4d5982964c6a693c03f2b8e535c09783749a3f592c5d44d1da592164444b930b051d34360229379060d28dea5392f5025a0c7250ac28f03ca07ac6ac4a1183ca07740dd43078522225c14786ed0dce197c0988306870328441c0838f142908d638e8235146e017c23e4919a4664a9c26f4485890a2dd2074c0e9123127ee93f88988c274f9491c86132809233e467831c8c931b7432449f993f228141c289fa8c931b9437686489913322467cc2cf2bc22cea644c37b1baa0794af0930694cf2a1c1c48a66984b2d0c52b838b16412bd65688af5067e27b25fbc5ad0b5641c25e1c0fb24e12a968598e6f01f63c7254cca9905ce0b6c7cc4a9995323f22550c01d28912a6616c912e943f10246f649f7881246d24e9c035005e383249ac8d50d79195668680ff020237c2288cf01219603f47274497892e091c1208e2688bb4a0c2e1437182622c92198c9351b010b1e93d8f28826f240494d40f1803a03c409b42bdab3e467c34f919a82470dcc986405980b21c342cc859302460ee445b817f0c8649245c28bf703c6076c0ac8da9055e17442ea85f511ba0b1c15e833104fa085400a926e866323742fa8599279a347467a8c25077e0cc215ec05902460ee445b864302fe056415785f50b26076c0f18b851b52203a157c70d02262c92091c0590b32124409183b506522f0a091c65500b2166415e832908ba12442f281230baa17d41b8412380b2166409186610caa0af4194845d06fe164c24885e50dee0abc4b189e100e645d455a42bd80b21664288845d17ee195415e89e10e432a741928aa4857b4b2c10a83972c260af232ac0590b32048c288845d17ee124432a85f50b8e227c39089e113a601cc7308e211c960bd416d8a9893a736c44ad4721a59627da32ac5990e1a17e4931880f26565462288c0590e1a11745fb85930b3212442f281230caa1c842fa85c7055e27844b180731ce239fc93292cb042a09dc00a8cad0a210abe984827d04ee274c157472180b21c342cc84910bca498c1b8c37117b639dc4f0807312c50dc650f930904fa4b2c13b857505de0abc553915106e119562cc81230bca4cc42fa85c7113e1c8496592be88bb01642cc8cfb06522fdc2c9870d0922048c3308aa11a3a17d408986f70aaa1954644925f03ca077498e8cf92cc21172644d31d042a322413f46558b261c342cc81230cc2155434381130bca4c2498e821504fe00542db827527b252fc32a92429a3b33ec2cc870d0922) (ReplayFast.packedGroup 6 0x1a8a35ed36f22b10e2e13e931d0006034404d84810d8609e41d2838b21322d3c53386bd21a6428c665947287171b0c4348a5716422d0c3ae8ccb0716434a434c9830ebb589c4c446bd8546380a314d0d1215a0d7c8294003a6de09f4314875d01a2134c86784db09b230ac13e82791a4e529c01f8e530c561af49338a0310d2411c08590b52182423c2ba884f10aa494c3f6826700060faa434cb0f215d1d7613e86290eba4514851827d21aa17fc85982db21a615cc13c9049219e133426890d1218e332c434905a8ebb451413c827d163e1d746934b1f84fa4b948a64b0fa186415416b835f16822c7c587452b8d0e47742954629813626c4068827904fa452c9728629270e225a8a5d15d04f200fc9c3830709a6452a8aed31d04f24edc01f8a03270e165c183857d014d452e13c827d229545360688e52a1c343848a4c2d705ca1ce2733c70d0ce9026e068827d26de33ec8a282790d7e4bd44b9812d025e45249c3889d27d2280c733820b0135399e13e8cfb04f2175424595a91cce4e7402c84d122ad452e7339156a2934bd4097812d12e609f49b78cfb04f21afc38692650416026c9c3889ca28b04c48a0c0d125e944e69a6862c94e729cc807894ca25f25e48ab46bf8d7e133400346bf815a450404e9139225e0eec1da827904fa03244d886e30dd61afc1db8ced198a33946528ccd0d3e0d7c5b94aed86be2bb2567c35f159d45062688006a27344e401f8214a2731bd437185f9088a4dfa897c4d3000d0af615e915d22b21a6c8ad5127967e12444c4477580661dd2858c1a1186f00d461b508f84fa09e4859904724ee430a845c0d10a95422607593fea10304bc913505f84b20d6a82dc5770c45408eb0488ca915704c445593e4a01b4624792915523163eb465091829ff3226418b46f78b6e55e437b86870246383a7d1d2e71ef34e7457b430d8dba0c346084887a72e221a78dc5fd0c413bde2058e5a8c93192427d4e3fa046275c18d47558eaa4e7471f47558eaa39b2309c613294d39b6064827e8eab01ac079827d1dee3c6c12c811920be423c73690750886422c84684d1099e3de48488755117139b68458491081242042c2859b0cd2424478d825904fa39b41f3905f047e3fe402780f31f463de426684529f4715dc0b487e69e37124497390750b3e161420490809cdb12446a0c24f1ab5094e1298d5a98131614a2e4755833e05a401682e72122130c826908901f6049c3aa889495ef168c98c805895eb0b9c5f34af3a782180239cc73904fa09dc8a68f1b2162416c9ce8e6d005603eca27873524a60b0ca99900d05021e0239cd12f1a82449c39c8f1b008209e48a690b120b60efc9ce931d049e40341418fa315ea2bcc89c844922961b0c3508af695e744bc39c8f1b008209e49ce931d049e350489390b120b640341418fa315ea0efc8a683e726fe302457985eb22893e8e1e98c3107be27aa604c7391e364c741f3937f216209e4127939d225e010457a80d10192111c361810495eb39b46a0912721620efc1838fa305c6302239cc739273a39b239cd14d005642c439c9139225e03ec206914515ea44fe39f87ef25e12bd605b94870346450421c914a8e7342c407d802b225e350489392e7049e403489f872f0e7202dca4381a315e944fe07d8cb51f4613448a44f97a96201e26a0d39d1cda09649739139081244fc4f99148997b096410a4af5a28210f48a549f384b21614a4d49a1811e1e4c39c885125f202e41c58cbc921b2264a3d9236915f3e5cb1a8fb680a72e1438e80528a93268457a8339066e27ca05fc0bf11d20c6a2a3c643017e23a40bf43a78e0e165c49a414ba56235041d3814b0e0e165c46a93fc829715242cd8d41074e03442a3890d115e23a40a4814b09b6096c48b827f015235d29b8c68104e94a7e0f3929e9a830e9c06892cb26e12ece35986ad144e2eca2a4c709074e03442a493711a824b2a9d9ce9d048640aa9d8d2cb26ff09649bf4085810a01629d7c6bb0d0219fc4834a8995120faa949d0c31dfe4a4c85a53aba40251ea9d3ca63271232f2689cd131c794e8e37186eb0d7d35562fe800d000635541f5539ba54e509c9f653958556121c38150a1a1823e0477f90b5214221c486253918fca0faa9c7c15325f5243e06c85cd0546243a381c1ff00e61c0c1a2938da7ee4cfa9c5c3170c1615c297ecb2b25f9099e2d6826699bb33741a153859b92570a0bac33702e913be15084ef0be14e0e2488a0c80ab15fc02a516f8dbe45ba678c3a319e12b0e51f8ac9157e1284561538189220dfc18f83bf19f625820e0c585038125e64bc8c9aa6ff093c12d80588b8b1a842e2537d85c255329bcd3d909254dc62a481c2a50707949414f37807e031c79b4975aac6554c10289752a81471626684d108a53cde08681110dc1291679b940f14893cde7e18f37033e47129b4c4490d85204e68c844e8b131624409536789c2110c2714d1f9a3e2e0a9b2d03d22194d8e34f8ccb222d4d7e889869d2229048e41181230aa9181617088b880ab0a0c02a8604923f142c48f53599aea301e3418c070d754d5e42d886a8a770bd429d512b8b5a23e2894d1291cca10248955207a3ea3b342049206a69f15fc2b15343a8fe49ca351d12520ce4674351919aa66319a42d153219206140a3aac755028538de71b8e5ea63f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1367b2819b033e06746e78dd323da228c170804c8c4727cc8ea41658b3e168c2c286730ca501361eb85ff005a049493c8be70fca1fac0b2811f10b24df4a2286230df60132353c0510afe090ca55404d82f21a9c447874d111a282402681d698db16ac0488821271231b263ad13301fa0404788426786be025c1334c7398e606840ce8f6698e73cec0cf91ca98c731cc42a4bb5824e4d0a5b9c5ff26712c7e0188b1e969f1154229848b297d2c7e01680351be52c3e79f819d2349299634e857319b123e6532856111f129962b9862326524bc2510c2590b4126de2b985ab290e1cfc92388570bd622447df84431f890a2e2e6828a936b161c44b49ab8ae6491a4c3d39d1c0d12c637384410962546a4a5c6450be5087e922821e926b006c8d648198aee355240bc6bf1e6d129600b84a4894f159c25347798d7e2062186c6ed06190e661cc8ce08dd31bac715461187b61842191c32309cd18e696987988bf70e8463143e186760f822f4c5851441179e31593928abb48049f1450f9be637fca508df48a1b09641a94489a2ea3c74795819d1f65116e48188fd0a0d0fd6a13944300b90936071929482d7038c47041559fde04ac0aa8fe6825712240958d411ee104ae0958fd1273a387c10b816b0912261c2048fd70b0a55e42cf859b18be198413b8481049a1b9c2d98b5708ce36544d5861707fa09a491b424d8912166c33789351f924e7470f859f1f2a31dc0b582791dc603ec3308fb70dd21a1c69a81231ca61ce468a82d71b0105ae7be816b1ee204ac7e8939d1c3e00bc7fa8f95050609342048fd71a3a0fd4771808f2a6603ec4a543f5a73a387c0958fd1091210247eb85850b3619bc70f812b1fa23e542048fd70b0a122413e8fc9126a120406880c9020909360958fd10912167c2c28b1e82d712246a0415582562c3c7e8412b80922d3c1268ff5086e3f742d583db088a3b8c048939d1c3e00ac2218ff318f231d40aa8fd700a209cc973812b1f6e093c2ae8f711f2a03ec938948708b61cd439b877f0fe21c54396825129fe518c03c82f505f6143c0b583f482ab4e7470f824d088a3b8c01584371fba3fd424485850b363e5407d927108ae45dc7f7412b849a3fd421b8fdd0b560f6c2228ee301224e7470f802b08863fcc63c8c7500a209cc7db92e7049e3dc47ca820d0afe03ec92394870bd2179c39a877f0fe21c543bc825129fe518c0aa863905ea1434287812a849b3fbc7f3939d1c3e122463b89b71f6e26d440b8b731fae16148bb859f049a10fc2368ee30b8e3fd407e824f1a6a3dc47ca93d90bd6510c665424d9a323f9c4da8fdd176a3dc45b98fd722ee115c2c284491fea3fcc25b85050b563fa4510850b298623d440488050bf61e5c3f9824d001a09e47ca8a651ef92ed65b98fd709121614127859e96e74e742058e1e902f4e7470f8489047e091440b49b59fce4e7470f8489136926de9ce8e1f091219cc4dac59b0b0a102c7eb48179ab63dc2244c5e51fea3e544db8ee3273a387c01580fb09123f443d18f7d26fe205c13b8fc927023edc4c3c4091fde27cc7eb481789124dfc7ca939d1c3e090c1238f711f6e4c643398fee8f4715d48a84489a73a387c7ca89b71dc603ec0158ff516e616146558c8709123fcc21e84bd09923f7493884572b6e0182244ccab1fce4e7470f8f95136e3b8c07d8ff50bca4af47e48489252e2ed2244d39d1c3e3e540248ff516e626dc77180fb0bca4af45a78fc9195649f4296929b08a23f9c24887370f460acc1de84891fde12dc4f98fb7042a0e444c38599067226d2244cff50bca3e5439b8817273a387c4db8ee301f6142424484570b2252fc7b88ccba4823df2655cb7300924e7470f8f95136e3b8c07d8ff50bca110c2458ff30b224af47b88fc9169e49045dac2771ef92dce9ce8e1f1f2a26dc77180fb00563fd47eb840b1fce3fbc21b8443096e3f747f98fe9290e49c4285873507e22c525aed4b1290d2d3e11f8214936f2d7422489b7096e3fba4dbcb5d088a49f494d8ff31f2a4e7470f8fe702022d3c7ee8ff509223fa4291850b136e1a8413e8fc896bb3fd45a78fdd1f2a4e7470f85e51fa215d49478279109e3df492987f1081226047eb94e708ae16447b84b4f887e3f44587843b1fcd2c7e2048fd6961f10349ce8e1e95db10e43624a1d9ebe13c47b149f993ea0a7c4a14381870227e23dac7b51311248e7548cac90d307ac18c8d9a8ebb232499046bd8dce54a4a8d46a3a6920162314d1f11d921024901452ba10e391c204907c874b4aac23e438bab7e4c0c2cd423d99564d8c9af41b782ba0c52085ce451afa2d7204dd0a321aa0b6c859400384fa09e498e8003036e136c35e84490d86134401f86130902026c06892f51a4e529c21f81c926de4e1c08541b7836e08f40999140836f00fc13c81b70882133497a84470716371c252438ba5ea360c4b9930c847b034413e800304f200fc98e86130716120404d92f5025e4dbc4b99233074a134c6189503266614ac11e810b8d46433c08590c1215a401c3148bb482172a140858a671245042ea5a8b7302160cfc6c546a3a25a46548ab919720ca448c3c886a115d9184e1a592ff1856529c351438b84fa09e400186bd0c260e2a35ecd0d18611a8e1a58a1d24cd0e2e13e800304f24c74240809b0716260c89686bd26de) (ReplayFast.packedGroup 6 0x21641808c37287e2212180c2e7057233220b3c287015a07c461f8725076a33a40cd8167190a336c9708c9f0a8a32720b3ccc5187e098c1dc82b919920b640b389be85730964a20428784fa303207cc6bf0572519c66281f106fe1c9413183b9076a4dbc965939d19924dfc5e482f5081a03e4588839912fd03e613186bf0572303467492cb047e519c662936f19920bd413b8ca5273a2f24027821f0e4a15d41eb85ad0602023c206937f00662eb41bf82db075633b407c84d906c20a1c672421f843e54ca1d5ccc70576306215cc6bf03e2519c39283d704c60ee41dd83b526de4b2c9ce827726fe25b464d861d07560ae417a8321194e2f3414180fb12e10ae61318cf319520ae45e8461d84c651c460741f1a73a07c22d7c5e5193516761618559991a1e5215cc2b9041d0eae13192d11a0d02162488084873f0edc1da93a31ca6350a1ccc20307290d861dc83b514190a1e1318287041a0edc1d583b9076a13bc5a383610576495438a8699249d0e561dc83bb076a2b3458884ef16310d562c392d8861b23742eb86472365099616d944483c319144fd40b181623b220b2cf0f01fa4402058d11301f63d9a041c5af25de492ca31404d833e3b22008c0c9000500369ce8259197a4b9c98e8013002e00a4026800d1d3a3d0c008827721c641fc92480fb01621cd43bf8083226e298481586a70c4647b2041c25925ce003404191f5263a3d0c9ce8e9d0022438c07d8cbd0052013413b924901621cd408f8629167a0bcc8f6867306b1020e12c92e7263a003400887250cd6020c0b291b70d6611520b2c66b10e9004612c92e7263a00347a18725273a3a74314804d197a005c9b791ab0022070c0f0866b02ca438c07d830d226e0b7451d89492766124498a41e1a3e246ac8fa86c3261e1a7c52d416584b24c7413f4011801a096497391ab263a1c949ce8629009a32f400b936f00220e7c89b82dd0cd63d0c74e90e302ca4c648154011801a096497391ab263a3d0c9ce8e9d0c52013465e801326de47d498790e301f6059481588b50c3a0bcc89b8b3d11de1ec2006d39d04b24c740068dff009a32f401480131cbe004413b8e49011e298c3ba87350ab2494c1328281269221ba041c6b903c100469ce800d1cbe096498e8dff009a4dbc74880111d9a4c7c041835514760e541cc894901fe0a6c15282a91d6e290c5298a590bea17dc41643998922038c52c829d14850e561ca89490922071497b8a58872b0a6c1548a4324be29621aacd1514220d545978a8b26f6506a1aac43324be25aa041c629009a32f40148013273a22d430e82f316e639aa008c259263a09fc006939d1d22397c6ff8bf90c52013465e8029002e4dbc3358083061a39ac09282dd028e1d4c3e9801106aa10cc1ad435586aa28ea008c66b04b24c7413f8cbd002a4b9c9b793150b3a00421aacbf90922252407f82a51d6e0e5434986b2861b0e7ca5e892503860c32041ce910996070c0418e6b297a2494186c26906e60e648f48a4081070b7452b400d997a005c12c86e90ce6020ca1d830d001a0e7ca5e89250d5a45bc46b85a2801b1ba4006827706a9003637489f313ee096498e8cbd0026005c0418a610dd219cc4f98629009a4b9c9ce800c82cb03ec1218a3b1a2a256a006d2070aee49e417487e5186e1dfc00687751de23d347878359048631a2041c6e90ce6096498c80830dd227cc0268259263a4b9c9ce867302ca10243e18bc509223d3481980fb2666090c0a589448107096498e86e913e6564437489f304b218a4973939d08122ce4903808310e2480a374c25925ce4dbc9ce86e9111622344478835207e443c71080fb04864b340b248358dd2222c446888f07ae18a40268cbd005209dc9169147024a20d481f909b0e9e013c504488f84b219ac43b866b04b20d6c335825926de51049738cbd002a4c7413f80110b3a35a41e8835903b637942a19452802300448b7835b25ba33c46e69370911b32f400b830d04b24e74a20801325ce103490f865302ca1614aa382af0b41222e12c931d1ec91ba612c931d0dd23d9243bc1e110eb0e8c1ad46e984b2013431486e901f6443a374c0b70e7e1fbc93c93190cd648b2314d39d26de387412c92e70c523f3a2cec2590cd61672314c6291fd901369b7804d1fda09649b7939d1c3a4b9c7e7862993e610247ea404d84b24b9c9ce804d13e61ba490384cb263a4b9c9ce86291b5e37fa314c19f0c511ba60268259263a1ba413b8c73010719cc4f982590a0e020c1ac46e98dd20d54026474d81f604047ad435584b24c7413f867313e62d9ca4e835506b60e5c1d18359295a1a421aaccbd04b219cc2d18b672a6a527451089f325ce4e745f483551b4617dc8fd840d1fa51ba6026867313e632f400b8259263a4b9c9ce8bf91d3a1d3475288751cd61ba42d18a2111be17dc2038eb690eb4e7472f827704b219cc17085a3263222744378ad28b3b4cd4454859d17651d369968e9083c319ac12c81e08d6717dc2fa8daa8d5b52f41ce8924873f0c3430589250d661ab42aa88dd1af1013612c939d288232f400b8013263a4b9c7b2819d238e01348a386e90ca6216c2c28b6a809b096498e8f65033a471c9ce8ec5221e03ec0cf922b25ce0c7c026922d0d7219ac8db84910e9a04fc4a18491073e222c43b865712811d364c688751681)) (q (ReplayFast.packedGroup 6 0x35cc204939d17fd208e6c686a90a9a153c9ce8bff081235cc6eb8443086e134425b8ddd1b4205546e2819f162a20e429947d386522f2c1a147ad811e02443aa47ab8e3217e23cac31f17291e2e30d813f02a91ca6081885a8e4b4e74435471584ee0a3a37bc4910e511bd680b8ee71ede404c5f6901a8de715cc44246f19856233a375c0fb1129013670e804d1bfd020e7ba8fb31f5e3b4c0418faa8d6704fc0be4007800e1aca02bc00700ad1ba60038bb28c93001c32446e3800e4bf2370c00712e9048e00381228a37001c28d46bf800e4a8a35bc00719f10abe00382ae86e3001c1b84323800e0c8a356c007231d1a9e0039300832b001c0ca46a3800e22f234cc00713c906be00381ae8c8f001c5954645800e35822c7c0070b1d18a600391ee8c47001c35b461f800e2c4a30ec0071bbd1836003878a8c07001c5de4185800e0612081c007020517fe003890a834b001c0d245df800e2cea2e3c0070b8d177600386028b5f001c592458b800e18322abc007144d155600395068a3f001c41144f7800e1eaa22cc0070de50efe00386e08777001c2ab43b9800e15520fac00703e903de07b84a115fd0ed6248870d24c659d49ce83b51a4216641dc8a9100ea16647598673076d0ee61da870d0bf22374931859907722ac44ed80731a760fc42b78ab287730a6c03a8e56876b1244690859907690ede10a92e700261a8a1dac961273a24e403b8e571d6619cc73b833b12d50eae9ce9520874f0b6439c40f1800e27c401080f0873f07fc9ae4399800e19bc97e43958bbe4cf216fd1f92a410b7616e82df02a90dee00a80211e81006653f801886ef0d2c6684375941224821b0c7090b2a11146108dda86bf001c46f4301ac522b4216bc1991ca50b16213847c858315cc2ff884c857f0ba434e88f885730ba45324287858a08ac0ef42418baa4ffc971417d84823ee4024817d1f8e3e0c6248cbd1c1a3e9412382871f7e17ac08082b91daa112415f42b984823ee46248e0d1f060a1c7df81011f8e17ac0248cbd1f4a091c0be82b9087a0afe7e282bf099e3f0a15fc15525ca1a6c4e089690b3233ec4d442b984823ee46248e0d005602b47c182871f7e04047e38fbd08a226dc26a8154850f09047dc8c491c1a3e0c7e3844508863b5421b8fc501f600ac7de85ab136e521c0aa873509861fc4a318fc084e3130c0aa42678ae209d4344851e848309041f3817d00d610242068fbb1f863efc2c2957913e63e94131805918be166c7c183d326f225e2131c00713e616141278d410b164ed42ee9319247a1c742fb84f325aa1bdc2e3417d850e193c9ce8e0d04e205547e382671f7215d4248840904c635047dd8fc31f7e1614339866f0b3e55e47d2817f04261234200961507fa007449a84e91f8224ac7cc82cd02fa3042138c271050f4e7470682671f721244204859b0b0a3eea138c6691f85099e97380071f064e74706849101e63f1c12c824f1cda0324b158fa507f23b54ab184370056317c7de89b7140605542cb845884c73ee42068241a73a3832113c04729ad07c61348e3483cf17542f48d8683bf09c41379250837f141427b419984d20dd40f28886831f111c13f418b8316394c1bf80f904fd062e729837f263a033c0bec0070dce03e41bd818f031607641bb86df0dda009c0b38c8904b254520b3c2270cbd03e61348271161502e633595be8137438404d409d886e11f2042c9991612270a003c08518920ae404e80850dd60edc0ef81e7076a001c26884cf096e149c07c93a3037e394c1cf80b9296903e604e86eb0dea1b8c37883b504fa32745f240b997ae342c0b48c4a813b02142648006812b067c9d34085810a03e405c809d04f207c404a81670572519c685824119ed059e04a8c1703e2312c1dd83b7288634dc39283b50572342c6a382410b5633dca358d4926460b9c2d7409587760edca21809502ce05f204ac3bb076e510c0f883b707760ed49d8817d0296326c04a8389071e06644cd8ae482fb0edc1da8d751ca5027613f80ad013a032418040b981f2021465283bb076e510c66b8ccd0e4a098c13386bf181a00cc048817d032e02e439a873f023e215ca3382b9198a332467482f505ae16ac41082c119da131c66d417d84ce4dbc666826704c63324a33817d1989099e0b3939d0572332461f8bc902d233341db83b5135a150c98d416781a24a7a07cc0f919d2099c0b380f904c60a0c15c8c6f0c3e348a133c0f9010a351a0b3c0850d7e4dca07cc25f010a03e435f827e81f30ae412f808504c60ee41dd8167050603e4056809d04ce312c6858cf705ea0b64566426784c60a0c1db83bb04ce311c67982dd159d099e13183b907760ed41df861f15b60bd46214167810a0edc1dc83b5187e3334664939d05c6059c5e48cc502d20ca45018c7d074e0e020b3c25f199a1c942ba826306be0bd409282bf216209fc3d68ce50f2611041338cd681f309fc042c72504c6085c07c8167057209f40f88277050e4dfc04243018572329c1208ca8850f0ae41dc83bb076a326c49889791826311c6548d23027e2f82120c26307720eec1da824105ea25b49bf8aa3151a25720b3c0f9187e0dfc131821707720a1c05681f102ce0c0466282b919924e7416c82f5179201641ca80fd12fd0c0639283b7076a3214a358cdb19da049c2bb92790fd6) (ReplayFast.packedGroup 6 0x1944439887b0f9221841b490ef179e16b459641898a9a098c07b848d1366122c5cf801f037a081c5178b7d272a14145d040f781ee15342a88b8b03122e2400f826303820f9c00586190daa072c21c81c3037a0dfc512820716ea128426f850517220d14a2840f78a9a15445c581c107ce1504229401f803e1edc005401f883e04f4131800b0c3215340e586cd098e134c27a9275003e11840df84fb09fa1b940f1852716b22e843dd8a2e803f107c00584c709a613d42a8854d17161a2c324890301ee098c00584c709a6109409e84f50aa22e3c2a68b8b24ea2d542bd86330926007c5ba820907a201148408b62803f1544512832b003e0a842478af8803f075400f4425884a13d627a8bae884b002c26984c7083e098c2a8854d09162e2c34589050b0a192220fc43904c7002c131876b09b207041f3845484c7043c0e080330a9a1b241318727104621e2131c00b04c612fc3554263821e0704aa587f30fd64bc436441c1821e002c0e084db04c61dac005854d09aa130c393956f0d55098e21b800b09b6098c2678c6684c7002c22184cf1b2e20d46e541c18382043c20f87f304c6358a20fc7f7100a4a646ab841f196210942c3800b1ac6093c5e2442580161d6c64783f71aa2161423083790c12313220fc08f0e76334c9ce858d17b9098e00584d309723144aa58d5e81ef1b6c07b41c19ada043c0e0939d17b90706426875a821f309c005810f09a63012087cc2f021e306c01a800b10f21f9440d954b184612e4613410f8016130c611954b103e200c0878c1f083a30ba087c4370d9d016e2a680350aea2baa005c05b083e002c08781c1088630a20e0c05b021e30bc005841f04c6544421b8c1e821f002c222841e80171b1c087800b005e20e420f8263038210243f8881b2b4610ec3cb8d9d084a09e465f41c1821e002c01782630aee4e42087c6c7083e016c087826280171b1c20f805b04c6002c087cc1b1ada359ca88843b1aad002e087800b0d8e0704395800318d51cae3638dd9083e00d4371872a8383098c3978035038221c2397c00b0e5e043a400d39d17751cbe9ce80031775043e13186c700b630bc6149501107200d4ad2400b8016032402d939d176d002e00586c7083e016c035810f18363144088810d007e555c1df410f821e00bc20f826310721b8c0e0872b887636620e0c5771001043e6388dd3021e12ec6e0410f84c600bc2bb8886801703cc36382630a9a043c016886f05ce05a40e0857708122ed43cb8ceb048e2bd400587e68383043c43780f304c635b42b986c71ace107c34d8d63063e12446a08c8f196a1cac397871710a20fdc92c8d510382355a437c10f0d8e21bc6888d630ce61bda437c02d04c615dc2a683eb0fca206c20492730f2e374c6c48dc11a4a13c4687479784c615dc1f587eb107a107c37195811b7a36646c2888d1b95043e363841f0f2e00d441c810f17f61b8c21d8be29073098c2bb805b185e30a4400ca892b011e5e20f805b1836043c5ee46e3a9921072363c41f00b6098c2238439185e306c60f841d100a1fc43f987e524f23014ad184c11845107e20f805b0d9e1b1c224875a8d8f016c367841f04c61b24371876b24f21f943f8841d08821b1a371c05b00221b3a20fc2630d9215cc393841f0eb6560441e87eb07d600bc9ce8742883f016c36787270d92098c21f95110d8d016e131805b0d92107c35586e30e4e1a6c400875b096e199a371c05b04c61b2420f86ab096a199a20fc41f0eb61b8c3639501087a1c9a371c551084220143f995a2883f00cc982405b84c6107c2b9805b00664c141f586e30fd620f4ac087971b2610e46de479784c6107c02d80330ae60fac3f5883d2b021e5c41c84391b9520e64468809887222123cbc0330ae60fac3f5883d2b021b8c6cc84b51b2d016e3cb805b101210dc25b8d969013016c3cb841f04c620246c995a3103e20ecac084431b31202621b805b8f2e098c20f8d5710121e5c6ab841f015a098c4378d672b0220e441e871710a65194658805b084e144e2508b8880b702a42dc854d297e144c2468d5113660fdc6478a2f00b601cc5ee486f8f2e222a404cd5f2a0221ba3cbc263083e15442108805107a56043cb8d67083202b42a68d750a722e8c5c5869d091612346978b9f136609dc66992c92cd11e5e22185510842201441e95810fe6568c2b98dbd098a31ac0188c6d1a8a154421087f1109e20243cb85ab04ee49c42e08ce719720a8c3d4488b8872355a1fbc5510a9e0fda442cd8508124e745fa4835812215442a695131069107e4428d6d086e367404888851ada098c2a8854d083e20143f9883d2b4637042628c71106a110c6ec48859ba6098c2bb88851b12222c6e0888d0dc63672446c4f108c22e22445c2632b461fcc3f587c0910f51d4ad14885881221c69ce8bfa90df10e46b3484d887200ac6ab85511786334a41ac54d2ac9208e3f5819f2b1d20062a68adf0f811b8e94c88012a751aa64b28ab505362bc2131cde30d5215449ce8bff04c635cc2228437186636840158bc319dd098e411939d17fe1aa42a883e70aea00bc6eb89f304c6016467781c11b4216ac20e87f1109e2f0c61984471bba171413e8d4a838316142cd86610cde55e462f84610382191c1fe8923002615c427886e30c2e07c491b48239b1a1aa44118c33088a))) (q (q (ReplayFast.packedGroup 6 0xda61bf92af05d5015e2158056866b14b4248843f19160bb60fb80d112a107de96789bc810b441c07d8f5e80af12dc2ca859904b61344267805724c61c2438886f90baa49f464383e7047e12442f28259049e13240248813066a23ec13f842906fe15c430b82b503ee048409a82cb0752065c5cc8a0316be0bbc1a283ef134a02141e187db0ff61ee420982ed0d363cb480e8fb520d24644018804f07ba3062176c1551e5e0bb460a41f7990e23ec1b6837f24c61c2438885d5059a009c0748ffb0736057c03281f503ee0da450182ee86d312442f28997068a2a144c889a4868b406c795919b20ce49048604057a4c61c243888c8709a2096c2cc849104b2093c264804911f609dc9578057071a280c58d8f1d057a255a02bca03201900e601c93eb00ae053219cc9f9068a270c14f8b0c862710b4645428d945232da131d1692a763cb20e8d00f23f903c635c86af0bce098c07881d1073a534c45942638922187a0ebc5e70a0d074613e84cf0d72114c33486b503a2182c283864d281a03dc3238b5683a30e7463e41c1885236da078c60b073a0b3c0e880f701e209dc0e089d681e3182c1ce82cf03a203dc18986b50d5e368c0eb814b0afa03c41d1820a83a3075c305839d05a6008435c8d7b03a108464e889cd0672271a0ebc60b073a1ad435788dd01ee0b3c32581d5939610dc13b8de083a309f447a951b092611420e5c98528020ce424241c1885235c20dfc46707f90016002924c81eb001407a418d800a4eea0c4c00503ad061e0028766830b001436c4181800a212a095c00510910436002877c81ef1ad435783b8812b333c933405b8e0e4eba01fc28d0309007e47f8a188017007c005803f273a27cc9bf8af6807f16142fa85f70bca13442228c49256a08fc932885b00c21644a4a80130096006c00e84e909e213cc26783b90a0232bc9bb803f012a03dc02d80910b56043439a873f24a61fc442b842302565194a999231050640ea095c891212d0436086858d20a104360158a630b1a067c7c640f78922179407b8f611dd63c2477c869b050625f403989f481ef142c58a884f11763c447798efd018b0a0c64b4095812a37b46f5896725d637e204ac05b1d82385c72185730d3600c404a405b8b56142c5938b15250100fe27984f109d227cc47d85dd018a00fc7658e7d1cd238c470d805b1d7903162748edf143a3da47778f2b1e32016e1738d2a807f00fc8839095269640e201fc02b00b603ec01f9247024e021e2b9815480b742b488a9243200e34ac860403f80560f6c07d9247183215cc84f403d8aae15c2005c5850bee4994aa78591007a1114005403d8bea17dc932806109e60ee4278885b0036012ca4a85910b0a553c00f83ef0bca11fc22984d1099e4ad428088d5047e4ddc01e840f0ff2202c750403d807a1a6c095920f1ea6424401883dd024e067c1ba403d9d563d4487a90352696423200fc585086e32ec2bd800b94420162002c00b000a161400f80c5099e19a43ad859b021a03dc01f401f803e00f4333805b010d04462c28c3d00c1016e01e8dd3007a199c2ba801f0876365c20e85ab0fe2213c2e2827d1a7d00fe2fb80050b0a007c2a8854d087649946458b8a807b0f9c002800b0b0a19a42cd937f17890016002801f0cfa11146a88d8904fa00f46998c5500b600fa086c4b90015016e350805a818b007c33384451ac500fe2238d84807b007c01f80030222043406283be800b00140c08d63000a102401e4005801612e40c38181000a007c0058d5f08122faca978dc1192a0fdc3fa8803083a10ec6c9418783021d6c9ce84090e850606002800b003e111426186aa800b007c0028181088a199a0c0c005099e002a002c0050016358c0c084d318a106060028d632a96207438d83f7191e002c334810f849e4c6207bc447003d021e2238dca800b00143f287171036552c07b40058a9a153c043849b093200142ad83ea81ef4e741fb840917824e1c5dd4087903a1c6c1fb840907ce002c01e939d178219a42c3931926fe166a01ed39d17e1007e2a6808701ee2a042a88b8b003e098c0e0810f007a11840c3819f18aa1024400403d807a06020c3c2630a9a15440438b8b08c220240e0403d8a9a03dc0438a81021e06740cf81c107ce002c30c86d10d9a35d401e8ba32676217201ec54d010e15445c58263021e0704019803d0dae1b34246848b13662e7c2f694330dc62c049e58d38810f14e40434181803e043c0e0803318b21b8c6384087810e179407b801f04c6070408785510a9a153c2458a790302061c97893230fca158440d849918c2067c6de4187810e098c2458512810f061c07980f704c6043c0e0803307ce15442468a79171e06042298575085e06245c9881125ae2dd4289855101ee29e43689427010e2da40c687d9054e554c4628abc8313154407b8a791712007c08781c100660f9c00586190a9a153c28992f1284e137c3f287ef16d2141440d873f17220844a27923b0936067c630418783820f9c1318493084e114a0c0c01f021e31c40cf8dd881ef151413180f7091a007c0e083e70a9a1b34a8f845308c2109c27a89b3030e2adc9f18ba116b2060451741878a9a098c07b848d084e26cc2458b9f09ea007c0e1837f032e043c0e080330016186401e86d70daa1b440e886cd0312061c5b685051742) (ReplayFast.packedGroup 6 0x3da48ce9043242a2d7465a4001805a00047a8920d206a45f407d812705ce05a420e40018ae600b494788550eae1cc404b82e702d200040a28079024e021204bcf2b246a491a03ece1b1bfa3aac7658ebd1c620eb475140578992013400784d104b616642ca8057099e10fc09b84b71916096404b8eb500fa397204bc24f04b2165421f8c8b026e16642f2809700fa3f8c90c9225230e482401681270ae60b9c0b485ab0b82300c0a240979f2243d48039107222a43041ed812705ce2b6404b827920a501f621f84910f5629bca93871101a209f41c687b51afe0af417391cc80af096c00784c908a249f464385990b2a096425b824f0092133c02b8379297e02a430b82c92735015e6438de9047e17941a280570a0e1244a3d8503132e076ca9b405789224804ac2404d801e134412d804d00fa03fc05884b700ad02c626480b081ff13247f8407d801e133c264922e80af0134007825b0b32093c28384c909d23d9c7649229208200ac1ee85fd024e013c24e8c19104a42743ac948d04ee472a026c00f09a2096c2cc8491099e1114224843f026e49f491184b7222648bc7648ff12426148c91481010f5600b41ed840b0bfa049c38892030a0e29bca93967510b61644274867901a2012c820849d041a20943f9871f0e66106c65a807d129d003e00784b70a5a10fc222927d0a46051c30c813701fe013451480d1001f12dc0a3804d01fe08740b2800f04b6179402b87c705ce096417741658e9a059202bc0ff001e051c026821d0a5a114402b927d190e186409b825b0b32165412c82ef02d214b42838a3327560974a948527284e10b40ec85712a6e185cb2e89ad06da067c79a425d856652d210ec147001e03fc2968619026e01342cc8595086e122c25b8c8b043a096412e81690a0e52d49d582b395c2280a12ecf2701f642f210ec5992b36003c09381470bfa013407f85950a5a12dc21b8c8b0c3204dc24e88250eb228a4016819700e6050a007c4b70a5a051c30c813701fe013426885950bca003c222843f191609740808fdf1fca08747ec425d9f1a3e4c7c4869b0ae616ac28585bd0a622152007c52d028e186409b80ff009a13441f385990b2a07dc21b848b191609747c68f931d9e3e242fe800b0d3615cc2d5850b001e3e1c1f98b8c84bb16542968c8b0c3204dc26880fb1dc23b6c76b821d8d36142c5d141f785e204047ff414789a2051c2678154828f03fc016804d0a5a0f9c12d8599047e133c25b814703ee111412c824f04ba03ec0e68f6b1ec23d4c77981690016049c0278f4f0afe087477e82b3034209dc79e42b38a16049c01681430ea620ec299425d805a3c4488590f9218a402c0cf83dd024e02440b4820d009e2d820fbc25b009a03fc26781470b2a14b425b8c8b03ee440c9188259049e43140b4825d0906288a12ec5992806079c5c2825d146507de296814708a2165464581012436482c28582592316034413e8a552385051e21f843718e903fe2cc825b09a2133c07f8445087e12dc0a3852d24fa148c09b825906721a6c0fb8e071c2e382c70a8e1305662e9219cc24f04b214b493e852304b616642488e611d823a0475c8eaf0f56142c388952703ce2e1450141f784b6134426780ff088a10fc25b81470d36096429681370bca07dc7588e7905ce189472c82b3849e09642cc84910f561c4453781e708f22e1419c8b5283ef22ec427881b0bfa1f1c61682e71ce9051e296927d0a46124470e8ecd1d6e3ab475f85fd0a1630b4a93881f08ae200c4c082791c9103fe267804d09a2096c0a38e5f1c3a3b346ff80ff1d6e10dc7568259096e39fc75f82e717d9051e267804d09a2096c2f281f7028e096425b8ec11c2e39e445d819f05ce318a0a3c4d1056609640a342b39c0e055407f88bb1c2a213c21b87f10c0e384a0a3c19f0062049c0a3839105660fde12a873519250e46018819f0d3615cc65082e7274e39bc19ac2771c71051e0938031033e2fb40a3875710da0acc34d86f28567398475780ff086e3ae20fbc4d11bce380412c84b71bde37e417387c6809b133c12d84d1096e0acc296859509220fdc0fb92cf009a10fc64541f7892216542cc84b70a5a04dc12d84d105660fdc4dd81f71d7e38747668335024e186c60a8dfe83ef104c93e83f704b612dc159852d026e16642ca869b0d42398474983350f5607dc3888390883f3ae434d8eb6809b14b4026869b1c02067c0aa41f7882614b464384910b3204dc26889bb03ee2544ae2951f0736262412c824f063637ea209c4910b2a166425b852d026e134415989bb07ce11fc22284370916322c0fb89512b8a0dfc20b849103ee25442cc87ff0ffa1f8443d8413134a15a44c9841f2756141a20fc31f1732593a209c25915c10fde248852d07ed0dd60fb89508567104c29684cf026e093c12c84b709a216642ca82b30d36055420f8c8706ea1c44a018cfb10c6272cb368507072e23b425782cc883f124429684cf026e12dc26883e70b32165422284370016322c0fb89510386547c13b87bf1b8e141a1bac49124fa26a4016852d09220af48c9901f066a09dc1c883dd024e013c797906b03ee0dd2159c49113121244159955d13750ace11f84910bca0acc30d89ba8567055488b919f208a0acc3d38cb4883b154c65a4413892214b426783f7826e26f21e1c05708a1)) (q (ReplayFast.packedGroup 6 0x2084808823f229e013c16184cd04ee344c03c408983aa03cc01994af006607540798089227e02d2044c48d017219cc2c0939d011206dc73a84091eee45b20dbc48d0dbe02e43399561273a554c041804b0dce1bb42488439180e191c1cc84351162149c0c58d95036e22c413483a91a61075624686df017219ccab0808300961b9c376939d0922430c8b4919f1e5a15dc0ea80890122023c8bf90690872301c1cc826911620ea4729915a83ab39fc796858d0e7e1fbc13141b79a82555205cc4910106372412c95e68107020c2d880b9102e1eda05cd39d0172031e06386e08173124405c86ed2b7e439c9ce804b0dbe020ca1285d90b6616c4ab080f303160324ab18453097e18cc5e983a906ba350462f86531f9a2c7c5a68d2d15724192041c4912b7e1604053404b8b021244adf8083014e176c2d985a50922020c05c90e7273a579cadf848d0b021114aa9843708862ff426d8da5047e506437681b703ce3504a1283a906ba07547b191951d863fac3d681690095075624880f3296a35dc0ea81ed833e57920eace191ef63b7466341b78922020c05c90e7273a56fc2c084452aa610dc2218bfd09b636943768081284a52d48864083a73a111437684912bce096421b9563010604de6a0831a8107123437686df092256fc9ce95e704b219d422194f7088a1344aa98da5283206dc09b81e707520d742c08bfd047e11fc8bb85e32bc203e42d285bf1a8212dc16885050242020c0ea8ad281074e740f68b4d010507b624881ed296a04fcaf241ed83da0b9c8b98e7d23363cac833901b07b2083a0f6d2052086485484f8f69012201520f3c4450b02124413f85b32a9104de37686df092256fc9ce95e704b219d422194f70b021114aa98bfd026e07742688da52ac6506407985e122ee00946a08049051e0dec0c58277004e05f409081e703da4734173915883db52d409f8b4d057a2a1a0f3d1531d1e3ce48dd915902d22d2a0dbc48d0dda1b7c24895bf2bce096433a8443283245dc6a084b7028d04de22286ed0dbe1244adf939d2bce096433a95530886558c2c086e70b9249b452586030aaa10dc06985e329ee16cc2229419273a554c22184d11b4a0964ab183e708fe124413f8d41096e141462f83a906ba051c0db813703ce2be41508b7483cf12445c741d5922a0a8459941b789222bf40db808303aa079c09f8b3683cf124451582a1142d075648982a1149106de9c189fd0542286c1928b48828f2d345f9413787e2565420740ff80024c72042c2370c723c82033c70d00b2021403386e50b1d03c6aad8058812f0004973408580021c3402c8675000f17fc48d400181e202140008007049e16542cc85e5047e4dfc624804904b2131426b84db026e025c13b814301fe280c1bd81178afa494204bc4910bca025c16390bf1e5240648cb924120c9025e50189a9012e38fa07fc0491892179413f80ff11d2045c0a18a03017e077c3074143858e3ca48cb9195257a455a08bc3151406465c8c69195233242143e340ffa94e30ac0a6812f27d2099c2df8a031ca6455a078c7110b3203fc3d58001010a001c12785950922179411f937f189209645708443098a136c21b83cd257643b4a538caf191609dc0ed831501e20dd4ac2834481ff00043888007049e1654802910f26fe096457084d709b642fc95d94a7221a444465781db21560c5434d82db05ea2c72042c0070922000a003d37f01fe1124042843f049e096462483ed0b32001c3d58709190e49f438c85950002030413c88fb1bc231ec25391951cf64614080811681ff09649bf8c49010a0fb42cc80070f561c4464387190b2a0004248950d028610f425e80ff2b6e0ff44d4966e82870004042937f1892001ca86824f04b216643d587110e1212442f2823f13520da47949019232e455c920928c822f124417640ff8f12079c25280e8800f4dfc2ca8599010a1c642fb84430002001c270858b086e0fb424580ff04b248049f185f3049e06dc9f48d65096503fe22185f7000e10dc624844504b202140008599092203fc62d9585232903fe00084e1254e16542488caf0b3203fc1638a0315c24aec0ec8bfd296a2a141468d09067e362c34d8ec681ff5614794919922463ec4302919681e30b1c50189eb079a09dc77d40b1a46a36fc1738dc2800f17dc2cc80850e32155c2218595000e24040ea86c0813309dc1e640858002166411f8f8f26fe312412c824f1cb6020485f9005009e021426a84c3221a441404c844504fa0d846438cfb29de0c5c5014099824e396c0168f0b033e050c3a7875104aa1cb48798079012f10dca87408580023e3c9bf8c491cb6093c8028259217e0204887911105ce021488681370d362812042c449087a12f478590f3220a0f6c048925680fb111c886404b81f600ac2c687370e5a01e402584012c81015e07894ee809b0f5c1ec91d2808715ac0f6400180024dfa007d1e723ae102c74f400b822e141a000c4c900024994384848b24fa321ca0185d5001e16642ca800b008610fc04c936101d2096412788fb01a209e413e8a031bc24d4c72991588017000424583c28003003c1f3825b0b32179402684c900ae111421b800b096e134411f8259049e133c03e80011f2243d47869007220e4454875802d03dd00060008edf1b863f6c0aa802b1355000601680011b7e) (q (ReplayFast.packedGroup 6 0x9dc8ab90bf1e5200ac2f59185025a07d67948443086e46548bd81a30b56324c39a873f0fe2215ca318821231a130c8cc41bb80d642fc79485ad011e019c11f824f00aa4062096c40922c9019e9738e7b22ca1034204812d230a45c42fa806715ed04b620491f922e1018e187824f1f46161c031824f04760c446b5830f025a076c0f5939d02c24d240f192e7263a167ca24830d01ce4b540c5827703760b5c698412d8b0e018c1279349061e35040c1957903d6076c96a87790bae04b40fa823b02c209ac13691c5062a090493743158b0e17dc245913d0a0d07d69a484d1008e060c47584db270906c60d681b103e90bc62b28262801f003c57742ed9d76098a16fc98915a62d0c59f89ff01b2201c91f839e85934b7c1af42c586be098a160c7070d050acea6394d88527171c131428d87720dbc2d7427182b24b02133c031005a37c2131c5a10002166a050d3ff014109768e0869b237d095623a87890bd2056c0744239ab7e4d1c2cd42379a6a171a117c77f023e157c9fa421d8ce6039a0c1c0011f46039e2eb870d0002164c0738c39043a190c50c81131cce16dc96a889d121221a2073c5930002175c27b80e7069a473c2db936f046d039e2eb84f70cc6044c31480ff00021c340738b230b6e23dc97392cb0c39039e2eb84f701fe08bc3b68d59046e16dc96a81e503ba039c0c142378bae19ac690870d11ee162c9b3422f80020d4a0cac195047508762c980010bae473c351827b04da36420f7c9dd13aa277c2e789d883ab220494541bf8062067c1fb40fd81fa312474040fd8886467404384451e5e03f437590c481fb110c222843723024674797919f0b561cd43f89463232612dc8cc40cb824e524a043c0fd010e3eb406584431f4d032e7da80fd010e3eb406584471da5032e9ce8e0b00660f9c07e80871f5a10247d484391f564bc43f287ef0fe21cfc2108457019603cca4340fd9f0203f47698fb3010e3eb40df8fb5086e3eac04885ab1892382c2c687350e7e1fc442b9463112209c47d741bf81fa114c9ce8e0b1f4e021c7d684091f523ec42c2857b08c2016403085050b3503f67d880fd1f4e3ecc7da80871f5a10ec7d581d50b563e9c2ba92590b8a1a6c7d281bf02a9075642a87ed273a2a9c43c40fd810e11147d6408783de3e9c0438ed301fa10fc7d540fd83de3e9c07e8c451f6103f60f78fa701fa05542678fb081fb03f47d9850b092a106430c85fd1f6a16ac2b9869b03aa322c10e85e5000216f42d088530c9e52ea10ec59f0b36016c5d141d5810e3b4c0f78fa70af2161c0ea820d1edd03f60f78fa7010e11247694087810e382c0f78c491f4d021e0438f8101fa07bc7d38fb50bd610f47d992bd043a3e042f580fd010e07bc7d3843d1f664af47d2802b0ae61a6c40882771ee908767d28155037e3ec2043cf81015a07bc7d3847f1f5602442c6873f10ae3ed422885eb0b56135404385c083df4e742068e0a83cf16140b141d5889210fc7d985631f5506fe3348fa302c6000430f933282c751740008bc48087010c38792650e1e010c0df81632576077411f8cd1079a0e5c2cf858506be0b1496f416380861c3c93281631a824f620b1c70f047e058c23b81bf09ee19ac339834d273a06e495c92e726de338c2cf858514023f3416e82e116f64aa446583970a721a420dfc0430baa08fcaf341b3a5ce0b7a0b1c11b0085026695d83cd03ba1c52021c1b3047e4e7402183b7008606cc38792bb03ba026496a4043847e0d3451681b30e1e010c2eb81d480871c3c33586630ce60d340d984910b26179411f939d25ce32f498e800d0026005400b80292c2e216c1d585f509ee044c6718687195a4ddc308827f0bf6058c02188f70b4a51bc50081bf0a1e38a474a8e9f1c7a15fc16041bf80ee01d435241b3836608fc973870f273a071c331866b197a4dbc98e95e70772004c00b885b037e558c55b851883ab0a4413b882c837f08fc9ce849305bd06ce11f939d0e1e558495d83cd01e254740ed839725ce09dc95c81b91a824b2c2cf88fd112e0c6c2c284770d6e0b7c84186691c2103c6ab08492801f003c20689268197124c2c880f080bf488c34e9224807f000418f8ae1068607bc38681bf00024e7418f809700b2161c0a581d50c86087450c868700be08bc0f3826b007e048c0658bcb04ee06ca0f3c6430b0e0004149886928720aba02fc6430b0e000411c835500be079a10ec31f00024e7404b80590bae17542e888cd0bea006c84541ef80024e7418f809700b2052c0ed81dd03aa2f2c0f385d7265623320f3c6430e1a161c0008a190d0e048c149866c83ab0c7c5708001065106fe00092ca836f05fc194418b91fe171a09bc6a918ae258a07cc1fb139d02e65768492811310247c3408381921244adf804b0dbe02e43399561169a02e4339939d2ac61bb42488136809702e4339804b0b024e740418505037e2032041c1d5017219cc041804b01e602248b58f2f006603e4a5791808113123405c8673009616049ce80891eee34b207cc48d01721b9c3768491073206dc6a0837a811307542b9848d0dbe02e433995610106012c37386ed273a124407980891ce200ac0f38439073253dc8b388b103161a6c8a78811075203e482e41e7a73a39c4015849101e6114c8b094870b561cd439b873f24a61cb442b8d412bce) (ReplayFast.packedGroup 6 0x16141318e711c9a350471281d50096119c24941d580661a8c71c88790f1e0b0a003c58504c6167c2fa800700b100260dd80bb0996002473f41bb899e0402004c00908a502ee7388e7f00c709f40088e4d1cde2a9c43c87e910a2018c73e86a12a72117473a85eb087639da031c441088e39d445f8e76801337bc21b8e710aea10e403185b9015254ec3f2881b0012161c1bc86090c1639e47318d290a12118c01e4009886e39c42ba8def087239f4a9d87ef0e7e018c0ea8775001202dc71284371ce215d472680bb2a761fa442887e50efe018c11081bb23e5088633481630b4615e411f82210546170c349913883ab37bc0d1853c80c7393421d8def017600cc2ba83e71c72018c2ce8e2480c7161c03181d50ae2182c01e86ed06322cd20eac5870b6a16c422c8293264a47ca05dc0330aea0f9c2f285f7017601642fa8557032e161c0ea83791c7106ee23081ba83cf101c08081e71ce514f613b8e6e837f049c0df4535940647ca299c6430f3100fe01f80628a630d0c18845238a461c242fc85d10ba6376c29187092b6617e2293c0630631148e00f8523003e000443a836c8a4700047d1401f8bea1c2400088ff003e062c0738629273a116435d879908860162289d3110ce9143e44c8e208a071114ab144fda3b229ac813422984524f62072c0e516810cbe4ff832f162d13ee1c986b2864f0c9c717441f883e3ad201ec03d0cca098a27ac70f095111ce435897923e5101689790ce837716140dd4205a54e22645c2927e8207040c2398404837b0c7c9ad40e188f610ec23e40df840a079406f80e1227606f2279c63d0c2d074653981d118c912fe4b78ae9053e267a257cb3305422b321e8d3ff11a10db665e80150026000498e84af25ce4e741e8867304fe0db413a84d30bea1754a8c952087a300041ad84af07a200045b388dd10c50f46510858305e232f400a8001263a1e042fb827f058a09d41b9835b07a214f41ac44af8002175c10e84bf0bee51a425744d38cc6044a25fc7bd043a00041ad44af905a0d6a256c93d090e28c2253c1790cf6001201ccd830071045e9db826b022d126e2488845148204fc1a344999a06455a242c1b112e5120e36e86e5058911e6192893e88ef53ac0098a7a88eb363c5a0441388262a6207bc66902c64ccc2c1858101ed06de0db8342852f08349a7425d84ba470a069c0d3039e226c14b444d85d23dfa16ec2dd13c510be2308452884b187c89c4423805e0faa10dc387043510863468c9082f70e4c0bd441d8026446220dc02b1785059e0098166882704b4457440182363262160c62b05810d2608d834887fb150c81143f9808a184a1fbc31f19b90fce1ba8487105d0f0e23f951d019f109c0e487b320020fb4067844c875b076c0f586ac846b08d49ec4399823655821c8d63d221d0e264e8833714e90dc6249951d01250db62d985b709ed0da66ad889686c313dc2ea9518868b1234a5f43398a0a127a0cec70f0f8a35ac50c836f06e1027604e8492817702ec07f8dee8177179405d8e391ce200cc98b8e7e817739c402c80010bca09dc7378e7f017617d457b85ff1d024a2442a87ed25e102ee72682771cde33ec0008491015a0bbc0ce894d128a0a644a38269273202ea0cec00104ee39bc0ce92cb010d0c5632188fa8623141c080430fa23645aa186c11b27c10c26315854300b50b5e9998262858f19ec15b838906cd07161fc811b8192046c12c939d038a0384ab184910dee071c163885b156d0b1e9738491197a579c96580170d7d08be33d877311a5086e0bc93e683eb124c215847c813b03a404e4093a1fa08bc10d8f8b058e00041278259200642ec04981f4843712ec10d42c7843612dc10d939d101e0c244f9824180b247e2117c4b704374e741179103099e19a41208af7045e440c2698f8b048242ec267824f0002024c10d4241845e440c12c8240845f1864163822f1f1613340088454858f43ec2fe939d1cae134402484c91f1643fc0168127197a42ec1738169028a1d5c43688932201090698e8240812742ec9ce880f058e436c2c2939d02c6098c9538e572206193c33790fb045e00bc2bb85fd1f16011409893e5247230441ae81f10ad616242f190f108ae024c31082e51112432c13b904e8127024c86d42c7902a203c62f82558b0a55e2120c4cb04e61152117d0db21f64e7472b91030aee08bc407823b8b0a098a117c64f0ce624b485d421b83ea093c80141f5a14e0b64092823f05ea096c72b802d02d208bca16412d85ca0b8c0aa410182024e7473d410182024594993812d04f24cdc8cb906503ea350485f8791020245942ba802f0ab21ea20fac06b0002019a080d0bf025a11148c2810100d6019c0008449232e46542f581f523321a6c13e80c926d227020fad0bf025a465c2229185087e45ec2f58449232a09f400884c322ae021c8c686a10342142c2e1883f0a69050e12a8238825b465c794806b217e0b1c09691650286419413b9157005607d4a4380b722f6068c8ca8439264d07d62ba802b043506ee2568378828700ac3d1944f0bca1cd49298d4105864062096c12d22e2161403582c7217e3ca40158067049e40640a18277110641920a1c26325e6000485f915719aa07d48c2939f0bd638cc7fb412d80d606ec83282770476050c09684430816461211dc1bb20ca))))) (q (q (q (ReplayFast.packedGroup 6 0xb94624962b0022543c4c6405598ba017a01cc04b0072136c26884d7098a02b491092170bfa09dc02a40ad8c9e043a028c687194500e6025805100710156910921d243e22b48494039812609f4268939f1eae00e426284d1242e0f7481b80471d6609dc027921f21260a0c107821f02520bcc455914280a3536c025c051009601549ec8d411a4208ea02ac04b00a201542c294950b3d0156127804b00a216149ec837b0afa084c0f88d1d04c609e413b853f234a152c08e8e5280a3012c028916313e6478a028c04b273a0c7c028871d04810146028812523c50146127902700024e7474b93a10126326c028827d04ee3cfc83b80fb0561014618f8481079a0f2c1bc912c8097024c9d08055009601449ce9521038e458c0928a8a80a30eac056804b0ce60d648e880ad273a3a5c02891e50096015404982f306da1e0498e8277204e3cfc83b82430506087a056d39d00b2012c02a934900260854025c25b00aa000412c91632a4204949d08093126602b40254125a742002c8f382e71f9602b60018d6e80ab02b412c82ad23a2014405683d92742024c10a931d26de042c00980291e7e3f2c8f380fb00aa256c4528243204e11dc45a9131064204943d887230e7a023c83b8277161e02da02ac10b23ce4dbc7e5931d1e7e479417082e92262469423b827700aa41da056d3a10126458c056931d1e7e079474b824701f6458c965804b125d079601d80ada2c64ffc14091d1012608fc109824f04b6409c1bd81171d2e013ca4f87870f061cc43c987a5015a09e432f828f112e0a4427e81e5096102b69d080931e7e4b0c07d80ad00f10c86179830b167a44c2156d39d1d2d02b6156832b066e25fa02ad0270b5a023c12f80ad01264e7c07d824300aa0a0c8e88d1d12b1041672981f1020903760bb80dc862f149c18b42dfa57e0b9c16d8f7e856735f45a0429394e204fc59440dd847a037452d422994060d5c08041e1892223c20eac685073a33fa0e8c4bf15ca266c25f8b6483971c1c28941a1868e12444b54135967e388c16f411d80ae0f4a03ec0291979015e1a68673023a01f402b8135254e138a09ac673023a01f4710811b273a0d4408e807d00ae0acc09a8043153904d67038e5f1cc2393c71b8e51057e09e46f6411da6de0f4a05dc3c307e501f608583d280af12049734037821600dc005810100fa015c1ef827d2a060f3c05d405780ae540ca7740af87ca0a4203ec10b00f900de005810b034204d407f803702020ca49ce83f7036e2e14305811d02ba225c0579308834304d407f800b0216040400881a1140656fc89c82f10c3e4b6c374820509bd068607f800b021604042cb865d021609f41148b4c82c7024cad78930826b4c7407f8037026a09f4736413598921124005810b020209f4001813501a210fc0b181e104760f440e581d482c7165c053857d052625e209ac101010244348678f8f03420b8c06889c6806f03fc01b40bd8e1e1c2c89c40378216028c01b807d84fa0f4a01bc0d1014602f4064800b0216040401b840702c609f409a8d1d12f210147c781a100f9058e005810b0202096c19441358016042c0808329088a11cc2be8382817b042c45b817f170a182c09a81eb02ba512405e849311ea038201bc0a30016042c080832102c6111413c8d41116e05fc5c2860b026a0574a248897017a074401b886a82c7002c08581010642028c32e866507121a646a088b72716058c66143899a82002c08581010642028c1c4939d084a27121c4c10b116e182c32e8665120e191c10991b486430c8452989c70656293a190c389139a0c844e44389866e0c9452e438388ba028e203800b0216040417895bf2272052c30f8cd10dd2028c108ca4503c30e0c108833f0711028eadf82f122721ba40858cd10c3e098c2c39325080e002c080844509be09e40f080a2880f116423182630b0e002c0858101227233442038a0288c71974332801108c6191c3db4463a59611762cb80a688b3136c9d84407880e53bc0a594a6880f0f7c9f4840702964bd2212cda725d906c60c4879f051501960d880652275101ea77945301450fd600582f1098619221bcc6dd2c710dce085800b02010b0e2cb86650216002c34c8c3885271a640858c5f116e078c9ba8cc28453317c45b938b03c6330c34c93748443299c61241d5a37a3f8495681a1089248720b1c37306bd042e085836d04b22dc2085c66b084a19ac000887681ef391409f8a5e8177042c23a40a3a5b6280a005c66905e212e407b8001181202ec00581d502c612e407b80010cd2161c05d84cb2b7e0bc42678229052a124c0f280a3089610d45b7913883ab26c4283932103b6231c89c400b81ee002c056825b01ee000405d84cb099e114c22a84931812119433495bf03ea058c109925a801707540b18583097203dc0008c090cd202ecadf847f001654720eac1d5097203dc0008c090cd202ec26595bf05e2133c225849308fa079e0f593210a0d075607b80011812133c049843b1e063c1412d8a1e81ef4e7433484cf0b462bdc07b836c8377123421a40bb8176124499840bb81921244604939d0cd258ac0b195bf099603dc89c82ed091a558c2c3827f099e12e46ba82132c8e0fd4a5f404b9d2e05a47e5400997c238e2003c1bb000e39dc0f38e70800f06ec00480bb1bde39fc8f980070002) (ReplayFast.packedGroup 6 0x2ae413b907481bf00ac06f8115001647d208ac0df273a00ac74e800d22d205a417389fe81bf0324015939d163e0054051804d01e616ac25a84cb01be47ac63691a7075209dc1ae8cc720f1037e015939d163e03cca43873501220f6c248812701be3a7c6a094c52059037e093802b273a2c7c07994870e76216439a881b0b56028c026857318da17f424e84e90a0e193c78d82e701be09dc339914e81bf09fc1d4835d198e19cc82e40b5812a005406480a3009a00ac0798ad5022a049405a90d91e06438c2d584b5099643748728ca1218e0ea413b835d198e412a05ac0c9273a03cc06f80c9012a0454204812500562b54005815d016a3c120aec00b024a00ac56a849101e602d478892790fde1ccc6a089f31dca32d477f40b581e602d404887ad21ee43e415f8277219102d652880b503d2445a092c02b01e63e147678f932ab23e2208ac02b019203cc8798f0b221e556486f40df9bda397caac8e54812b005426c80450982053426684a512e630aca5380c9273a558c06f848d012a02ce65e8100812b04541ff802b273a28045bb804d08fe0c7c3e982db012a09ec30b816b122a02cc4ff4115809a417c18880951405037e022814d002a1334252897300564e749844015819200ac22980c9273a037c00a40cb920e4b2a00ac0c9022a159c00a83450196042c092939b02ba510c1268233116905769ce9553014601340c94125a73a0324ab185870635032e00a8345015204542b380cb273a0324aa99563014601340ae816b024a09d49cd819282bb013408a801501520d140ae905f0ce64aa20aec56701964e740649553014601340ae939b0b0e093413a81938d1e49740c9415d81964e740649563014601342488e0f0636529c118827506d603740d08a4109361224096817c802b04542b3939d0192558c051804d04fe0e541d48015284e36cc9cd81a5024a0854009815d02724e740649563009a520468292a8834b04542b380c904fe013405183a9002a36cc9cd8395273a558c3168129042a004c08580c9273a558c0aed349063504a61a7822c824b09641164015822a159c1ca80c9019606ec00a8215024a4e7412c8c2b00420134051827f07520dfc2b3845f2ac600ac23f849102521394259850509e21c4c1af8d9f1406021c57d92611a5a36ec34d882f033e29342778a76825300ac6dc4125819606ec00a8215014604542b385970c59046e00584de822b032c064939d2aa6028c0268571022a182466f8345239209fa08ac0cb019215c49ce95530146013401592b3068a09fc1d4837d27723bd2065c0c90146013424880cb022a191c3388712822b00ac22940cb819200ac065845281ef3974078cf9102d24302065c0c90ad603c4346939d2aa616fc9d296430146124402686470e2616c4015848d085a032c0d284df1232157496240cb89ce032c27240f181924e74051804d01e209fc1d480df81be555a078c0c900564a9205ec2931435028e05e862b017a124405140bda73a03dc18f80f1017a052c015854325ca045498884e5073a57da078c0f7029601340788a0281ef0134015939d0922052c07b848d019203c42a192e51aea0c44a7b839d122248dc08a80871a7a232c85084a109e252fc6969261267a07b208ad39d0192558c2a19311005603c42468973008a05341fe885b16bd03de026905f029603c6160870700561234064854326b253dc0108c2b064502f60ae8270809b0c3424885a3092207141cc808304c60bb405e85850b0e09f41cc86dd273a558c104811514d2071408d8277172a084c473812116be04044f58391005601349ce80f31b7210e44358eed0f5a294474c907b041e40a2065c5052589002673f8e71001237ba02fcbc7015500ae02f84d10055031e178823b264102ce1958337092212ba015c27300be12dc0158443088a10dc24880f3018e35040788c5f01962d3404390bd1dfe42e48608031016503c69ce8502818f031c9ce84452ac609cc2488d4118be2d34065c445273a554c139805f096e123410493e1177e1ca417881e6818f10dc222805f04e6020c043939d018e558c97380cb01e2108411b845b04761efa078c491010635042478c5f01e2579409f81e081e323049f080f681971114221802b00be09cc25b8437273a021c26780fd018e01242488a5711e6122462982770106350499e8e3f0dea2b4c58b828304321d542b1906680bf0fb465e805e816716ac1ea948680bf04049ce805f015a01242229563088610dc2468491018e02cc11d810f04c6591c2c181bd01e2071446086db0a5209dc4f59365296a2a1419f82b281674f8402f8b4c815b12440418d41091d017e222939d09223504ab18c5e805700ac9ce84452ac6017c0569419063e12446a08c5f169900ae9ce84452ac6536c02f843701e6043c131823b0b061efc8ff8ec524223d94b20903f0056024405a87350e6e1dfc396825100f20ccc6ae40ad8106017c18f84910802356c05980ad170a0ca2059c491091e209a056d4db09222b1423f85ef10be1fec24683e7157a2afc1f8840e80bf4b9c2218445086e4e7407982591cfe45fc796802b02021344048919b010e067c05987350fe2206c25b80cb232100960758024807300e402584d1237a02b426b805f0d3e4872056c4d700be136c02a91c280bf135c8de84db2442136c36182730202)) (q (ReplayFast.packedGroup 6 0x2c3308e93023204949ec8c9b05b6399409892f512f2151405f4125802a124a08cc11d000200540be82e702490236045821525ce4b2c00980171d0605f404685f50916216c1b68bd31a623e8c00586611d260abc1118e64811b4b2c0be808b002a168c08e808d001619cc7498e6f05ce2cbc727408da5ce167c2c28bd2811702340458e651d120464737815b049e000471382f502ba047445b8a0c82bb0bc411d92db19ea435c58c84cf09a2104a0adc15b0146321c5ec835482b72b146a08496823309641b6804c818b14cc1aa408b811602367448e4f0bd63a42045c08b011a4dbc737914500020464288898b08f226541fc89a7066e24fa046d2cb0117056c0b08e8313a603140ae844102c23a0c4e98e9302fa3a44744927902ba10643f7873f018a14b45ea8df11c9e14442f587d514a202dca378e3b011a022c0cd85a50b52060c0c388371086206474586150a2e4ee40b588f50b0a4fca0c1ce911d2605f474481611d0649e43f48851018a274c3f2815d1c9e17ac2e1869728de16a42d385a51be21444528808d0832206c2968bd5029e05ac7458b9724e613ac28a8833025505ae30a8139277212d4377877682bb3a447448e8302ba3a1a0b0c0c51d2205f47448e4f0bd611246f882670a2210f474392470ae6135474940c59d223a2474781611d060124727816b0bd63a2c0c1843f1d0e142c98e824f1c4e09e40628e3a82d705847418e911d1205f472785eb02d5060e98981c3023214444a98001042905ae0248cbd1cde3a3c74884c31d261b0c34d82e725ce00045a241619d223a241f389d308aa393c2f5931704f238ea0aec8bf1c9d056e0058e8c828729c45948b7501b61d1204fc5070286112c22a87bd013e056c278800b0d2a06d4272415b8e22141c3268647295a498c21a41438e22141c326848b0bea0bc45b385230772141c0b0864d072e050c348831d0b2252b20a1d4a7121a226442d84e5003a52f209dc341265d049624993d91935045e0488127275a518a08acf97252d02ae0208cbc80ab015412e4029a73a02ac08a939d0bca003404b8cbd002600a493e836d04ee045c1b0823a822f012c98b8e40822b00041db40aba73a000469080ab25ce2bda07ac10b0016060c01dc00100760eda015c02b299e37dc07a84091eae27cc7a3402ba73a04547ae8125049e00ac76c8df71e4a0b9c08b81f30125049609281151eb9049607a81251eae4e746fb84091e8e161412a817f04c504967748125273a37da092c0f5022e3c940158ed902763c5c09292a71ea904ee1738c0a824b3c940158ed901ea15dc496864f027500ae9c380f51e4a3d5c0058f5d0aee4e746fb804507ce016409287eb10b210247a38255047605fc327866f04ca3c5c0988c11059a07c40154125a73a03d47ab800b1eba15dc2118df6822f3d5c08b936f0249045e08b864f01ea0f9c7bc81170c9e03d412d8df7027708ec0d341259db203d49ce8df702d23c944f981a6822f4e7408b81151eba37dc7ab825926de19cc82f8ed916822b1c95b82e9027e01c4799891d12a9045e7ab8df71e4a05a476c80f507ce35ba08ac00b1ead03d67ab80391e7e3b642678f3f1eba31246fb804901ea32f479284c9096e0b9c0b48f591eaa17f409381450eae21b44498f5a81eb00b46248df681c74f641b8400581b2060400287a105f6180206fc993090e2d6a064c01d02b6100a061c47f07da050ca8e40bdaa6e0ea205ac2d1108e2a82056c0ab19f654dc13b8dd0815708745b3836d144209dc4da40a3a5ce016204ac213044a045a041c1790311017e09f838701e901360e381b280334e7400c402b8b12113a00cc0c90232005600a80190c82160c98380150032198c330802b273a47cc00a80190c8601345a640198906005600c8545002900962b385872965006600a8439004a013405180950032020c05a849100be587401280a3016a124402680950032020c02f8d1f0dfe57940f080150a5a15b2012c0150056025400c8539004a1234026845f014611fc2488b7d071a2dfc5ba8b2914e22e0c0bd8b810dfa1da4318880b106218641b2849509c614145bc80c3015a2bc2041c3a91ca605f2012c04d1435006605a804d0032009405e405f81064d42012c025054e53b44f04025892236d200cc491004a00646da4025809a02f200cc04d0146006405a82a10156037c0648095091a038c1d480a3009a1244041842100be0094483913880bf020c210939d04b2554cab1804d00561244271827700be084c3c09251254e0df42cb86ef0a920c42071c095273a0324ab1802b04fe2f4c3c082590b0a216c13182c300c20c6c24c801d0ade0b4420989e88157588c18040258c8a189c389401981be0254064939d2aa6558c01580e3042623845ce8637004a006409d802704d602aa00cc0e311c2084c25580830031037e056804d0192005424684cb01be02d49ce9563093603cc9ce825901460134015958701061e04337823706360ea472985df16f634c4111912881e71614030850504c5037e06f80b5002a0324026802b09963d14079811505ce0b841748f1f1e2a3cc4286830b04ee555208ac02b273a37cc4ff81691e3e096403b8a9c81e700ac9ce8df3009a126c12c8f1f02d2078206fc0c900564e7458f80150146013407980df23be002c8f084b523b632848d183a906ba) (q (ReplayFast.packedGroup 6 0xa20b5c10b198505860358c7482b715ac0e041378aca0c4a086cbc703e9040e1a7809481eb0ecc17e82ff0361039e73e8e9b1d7a3b2c734853b1c61029e10f8d1f0c36082204fc4870115022670380891f090266708918b223e0b84043408d89ba089c270405d884e0172042cd1f11e2087c033c4fb2bc9017e23f8bb103d9015e1218301066e0c940ad403983da049401c83e72a41014e320865a80874b9c9ce836d15ed00a6014801f0b4500a6014836d007500fe5838a4700060e4c5694029807e00a454e403f805209342f2803f0536449a01fcad3005300fc0148433026d00a601f85230052010c14d8a470052010c14d801f160a010c014829b160e00a430d833d00a621f432b405385361d8c1f089ee8087069c01f80430a46020a021c01f034a00a408c833d0c361bec0218053027e07e4a2c81a080a7186c014833d0532023437d8397036605ac31a805310e6502a029c67b07661f24086828526d5010e0c18043072e04da021c119007e007c34983a903f204fc1bf82a703764a1c117852d25ce027a01fc0291baa069c14e819a805300a40218827158a0e8401f40438052010c02b814b0736014a02bca39147a0a7c0de4053803e2b1c021806706860d6c02b8c4f0622014c5518a8d0559010e0148433147d00a600f8ac704ca010c09b8523072e00a402f861b0df627840fe833f027e51640298abe80bf007c56389e702c22b2c557830500be2aa40a980531581010e00f804306b5019e55d8a97053e058202bcaab151e0a7c0da404384ca148c5648397155a010c09f89e08087007c56386fb0c36099401483970a460d6418f819706fe08bc29689e128b22afc56192870d2a027c26794a702a900a60fc81fb0325007e00f8029104e010c132403f94720a8c0de402980ce042c00f803f04ee00a201fd31d25ce007c02b803f046609fc13480850a1e138a02bd36f00cd00fe04292e700ce3204085866300ae0f2401f85810bc202642718045185642041df84ff0206039a04cc03f0bc2160403380570792042c9b68c81010a4b9c6d880a70132128428d84e6814f3204033834d26da00fc2f085db0b02015c1e492e7032a0dec21a80a7263a113a053c03f0bc2029a04cc03f0bc2039a01fc06700ae0f24085834d26da320497384f71c0a026407a93d901de1b142c3803f0a3a065207ac067069a0264073c08525ce4e74a9080a7803e049204cd23d0b0a4f646a740858ce6019a03ec4370d8a0492033c06700fa1c3c04c407d80ce15f40428581014e01f2042c01f00ce0a4414a81eb036e0c2a03ed2cb003e08cc0dc8215002e00a4134827705a6104a033c01f1a8100fe0ce8485291d00a60dc8368803f1c34014801f00ce039c33085930bea171c343821d273a025c02c807d024603d401f80ad04ee4b2c2098a9b061a070a03ec5f50a024b5443494390b5d019e01485f5273a164c3868085005217d407a803f00ce13dc973936f197a005c28c8029007e019c07f85f50cc632f400b82af00264dbc03e800d25ce03d49ce870d0bca128c47b85a524ca51bc42d8a011f9a2ddc36982e10385019e2fa80f5273a11fc386827b093e286493281ef0e42019a042c6730cc2025c280808500b10236046829b13d900fe38680290bea097415280e7003e164c330939d012e01642808043042a004c00b88b5055e2f2c18b81db007e091c05e8e5300050a9601d825d805217d40218673043a042c27b84d325ce4dbc65e801706a64a1c28c40298e1a4a840148043076a0a6415281a680531c34931825d00510c364b280e7153a0c342918ac8861b278419b94070fb61d7c9c78505157d0c2e41382690616085400b81b905a50c2e11992cb04ee0dcc20940c391e2579468f821f0f16082200cc0190185038e00c80e28603006419840bb803202ea09ac0190269074600c81d0820b006408241638032058a17dc019064d0bd600c84ac85db00641f942eb80320dc206fc01901bd027600c809c83eb00640fa40b9803202e2168c01906e904de00c8136859f0064b3a42b3803225e2158c01922590ab600c8ea6854f00646fd42a180320cb2149c0191fed09ce00c907084e3006449942678032380a132c0191981097600c8bda84a30064175424d80322a2a121c0191b01090600c93d2819b0064066423380322cba118c01912d908b600c8c9e843f006464d42198032268a105c0191361082600c897a83e70064ac241ed803254720f4c0190415079600c88a083c300644c641c5803226220e1c01912b506f600c8944837700644ce41b58032257a0d9c019126d069e00c8976834b00644dd41a1803226ba0cdc0191371064e00c892e830f00644c94183803224f20b5c0191275058600c896882bb00644cc415b8032263a08cc01912a1023600c8938811700644d24083803226f200ac3af0105000e0458015011a093c12c80011c4e393c73781191d1a002c749823b269a3a14001817d02ba056c17a8e6505a20b3c00b81f12259056e73782e71c9e389c11f808b002a09440ad87851cca1ebca9f415d84b2093c68d415bab060b3c4bf821303e20a8c56640038232022c746823b1d0a0234000934d00163a4c12c8e6f049e389c11f801509a2000c7418df102b609443c387ed0f81056e17982f52472399208cce8d011a393c08e82591cde0004127808b002a) (ReplayFast.packedGroup 6 0xbd2056c00105d501560008c49263a09e4020827d0022015426780ad259207b409280bd0c4e093c44b40bd80c253bc0cc8a1504960894ad78a0307024552056c055099e4c74020827d015a1204a779453197a00041e581db1c1e0ac408040ad80020044069405580021124056931d008209f400880bd088a030406880c7043e0a4c240805504e22d040f08b45121e2b5a063c4b700ce141c46480c680cf00042408d1f00ce23c2069c21f1a3e23c427d80d12bc903160009627038902f6000844900221384020827d017a11fc0f6843f20c6388414940bd889209f400880d1088a487c8de8fe1243a48841748c82815b4c7411f8279008209f400892c900c2059c65e824f088a025444b81f10afa0a441478567087e1b7ca8c80ad099230e411440ad800233f472981ed20e646e48d89599204900be7b985ad1f0a028c0178986814715d49428878812f278c16e844d0e71023e00590ce80f31614435406187d2092c618405987ae10247a5820f2061010e00884d11add00ee006939d1cbd00ce02e81c90a4a064464580ed03c6245a006c033001a438c268910e801b0004035803307ce00bc3e1910f0016095425d9117221215dc2fe83eb0fca1fac08f8859001a3504022823b218605fc804864f1772188485782e51156434a019c00d0027443c0008f93273a397c8618169005a004c25b84cf0992442488b9113024e0b9c6a08145176a40243a8850b009e091439690f700f210fc21b8164802700047c990c3273a002c88b82e70f8609548718e5f02d235045f3822318be049c85792a722110006000803300264c62019c00100664e740514033800200ec01980ad005100ce009800106b200ec291939d0e2200cc1cb92e7144208ec16494ad10d500ee000801306b20d6c5c285308067004c0008042802700cc01d870d24ca00043398349003e4b9c10a801326ad00ee0198001015a00ea019c001003e4e7402c85f5006619cc973881480b3025c047939d0ce6018404b805880c3025c07f85930b8e1a1c00086610ce6062c08980bd1aa621a406292d5169e002c0698061273a007c32784cd0a8a07a456a819505e61f0c79180890ae60b7c854886710da047c3f68b3d10f2429205ec5c70cc2044c339818b0e1a03fc32385b7089e114c2a281e9017a063a069c0ff0e1a162c47b809701a6198432384b508a5034e04b808f80c24e74000801f10d50186ae0870d10b601842c880130c820444278808f098632f433a408fa73a32f402c403d8b0a0bc401e406381ae0422019c5d7007500c69ce80099cfe00cc73b80091ce2034c04780631cea040c0438031006639dc0048e710ae631b400184431cfa4b1c0cf93a70669034e2228dee80c700cc73b8009086e39c2019c03304ee018a019c0091ce239fc71c847f0066021c0088def25ce3934177823f0bd649049c38e24806700cc73e80091ce2050c73a80d310aa1cf40a9843f1bdd054e0cf803114c5034e069808e8287018c019847f083209f422840d39cfe00cc73e8c411c99018e0198e7d001239c473f80030d42034c73a80071d0215cc0318e39123e39e425b810080c7001c0a1808704f2018a0a1c47f0066034c008845081a7034c0438103801239c4268810081a700247388007087e018e0018e8105d239fc0198e7d08fe37bc17788b88067001c0048e7109ae00cc04380091ce239fc740857308fe37bc018843d1cea393417785eb248d00ce00484491ce1002673f808f00c637bc01980d31cfa21e43f5883d07ce002496382770006068c29b40d381a6133408040d387ce023c081800301a609dc0044103810e39c415f8def01a7021c73880071d0249e43f587e910b2214415c827d00050026004808f800e3a02004c0d31c7239c46f794dd011e16b4019857525e24c8c974800914a21f943f4817924a62684a9982a301b2121c3b740d39bde38e404785ad1ce249e49918a510fca494c1309532811b1c0402d886510fe196202dc74b0eca0e7c0e992fa809b016c026814b0c561c1c16085430a42148c35d94f70cfe1a04483835301a60fb412991f90c1a4f8c5a8808d0de21382069c62b02960ff402288ca80b719cc026c14b08be4bcc026930b06fe18ac2828a1b0612150c00f81d729ee0e74291867705ea28c44f0926b14264d0438284ef00ea0f1c3eb933f13de085c3e480d2809b016c291862b009a4bcc2a194f726160e74290862b09ee19fc340890706a64dbc2a188cb09c2356c8fc83ed11320434467404da5e618ac9ce95b309ee19fc34089070099016e0818073029608b4985837f02a6016c0a18337078205ca081c01f0b32082c0ba801f00e6052c0ce819303da049409f8103169a06840228241197a39da0d0c08704ae38520ced3cb2615040e081801e82eb052c538852305562a0a0a1ca1b00e6054c0a5805b0e0e05d40ce8309156a49ac1f0874502861d8406c878d15e24f6410b8248833b0c2400f4175859e121c9328b7e82a7052c02d930b06fe29c408c89cf00e6054c00f82ab00022a0a0a9c9cf02ea054c2828a7c80b7016c00f930b06fe0e8c0e28b29153a01d428289ff24d63ff459b405b8c56016c0ce930b0d62171a0cec62b2b65066e1f780eb0462074410c8a6d26a9064e6d481c4822303cc08841298c7e04a2003c10b000d006e00d841c82cf00740b3406d80da)))) (q (q (ReplayFast.packedGroup 6 0x42c0718b2903260d3409a8b43046a10e403640e3812e023454e81c5055201ac3828203114e0f1c0718ad2811b00c40468097038a031408b884106a22c5c07289fe811b01ac0188097024a07140468b290e0a0f8c99f8b3101b22b4c12593d8811b00c404b8125038a0d444ff808d168103c607889fe806300c4004806b838a01cc4ff403180d600c2078c1c500e603c45a6803081e32ca40cc8117033603c4569419b838a025c0928b29022e1c0c5a0804d00e607fc2e687e305aa1d1c10b87dd02fe4d040ed838d1186281a0ccc1c5153a49a40388030832b07ec253419387464c2a0c8c259009503d601b827e800b173406c82a3076603d400240af9a2e02ba055cadd0546061a051c09701560c94051418f83160a8c168903c83172b74569832513dd05a60938100814f0e741cb80a682cb0a040934141884e00d2071c21701c503c67ce80ac810b052c0418bab19022e0c07883371685020e0418487010903c60a58083029602140a580f10e0a32045c140f180e6052c6408b8304024e3205dc14128ad00ee01d81730076024c05d825902c102ee77b90e8807702ec40a80930316135c26d803b017a396c61a840b00e643a42c2823b1966020a05dc18f0016010c049819100e605a40b0823b0b0a09540ae816501fe32cc0c981a9017603c20c9cb4d27aa020a0c8c00b1cc2010c703800905ce0494049416988163e1c0b490b6831f02f4049418b810202f20b2c093015a059440a8043012602b40c58165899210f4024801909aa059465e8dc88317002c02981248073121c0d24001800200e2053c001014d05d6000819a82e7000478040c38002030a03ec00100f90066000801881c7000407140bb800202ea09ac001026905ae00081d0820b000408241638002058a0b3c00105d9037e00080de813b000404e410d8002043205cc00101710596000823882c300048fc415d800235020a9c001071505160008b0a82870004159413980024d32093c001056104960008292823f0004150411b800209ca08bc0010325045600081b88227000495c41098002187a081c00102d503fe0008c5e81db000450640e1800208c206bc0010415034e0008208818f0004adf40c1800207b205ac0010e2502ae0008b5a81470004518409780022cfa048c00116fd023e0008b02811300045d3408580022ea203cc001007601e47868f07010a133c788877b103e200ca61845705d50216785807980f200b401d8089037e023c2678084811f067c87c85730d3631fc9d390c904ee4132044c079009243d4048910d099e4454000812707ba32f46a090c1200e0b9c56c4085837e43ca03cd39d1cba37b40df8e5480db398434d8e5c80c34b9c029405f98564bd40f4843508ca0eea02ac001038d014e006939d00a6013c16f4053a73a0034027817700a6015404482e710190156000827704fa350411d8d1d04aa317c44f85c70b12113c00084670249014e000939d009e05dc13b881510d6161411d859f04f6372431b8907016a16ec2309200809f000412c8f0100f2167a006c00d273a013c00091f91e45013e000939d1cc20034872815504b2093c86282d90e72103488880931e4608ec092825508ce19bc330831b046e177a006c15518923984016804925ce32f411f824f006e05dc862900b1e2209dc0b482d9009e415c39c800d086e024c0b08114801b3124730800d20ae16b4805804f041a3c440168e3f21f24a9c1ed910b024e045c60c8dbf08860582025c0010b4501060059308806f09f400e827925ca00dc020824f042900d60008124803b000402f80ab006a0344060801d00aa4c7413c804104fa004412d824f020a018424083cb153e01b40ee82b1010e002401680530096462480a906110f216b43f280a324a63004a73844122f1014e000801100a60384092405f8156034400e8055263a09e413e801104b6000c02f91ab00a627da02fc27d002205f498e827900aa007406880350156096c001802d049e08fc02f804b20e645548128575262e05a402784090fce0aac8d885851a3a08ec66a80671651017e008817d04b6000c016824f047e10ec2238bf700a63d2402f808520da40848d19599234102165fb857510f251bc3f387e508120a8c92991af0f5241ba02fc17d000600b424c902f02d2002c15e80a280a700042c28d1d19aa021201ac041197a4e740688055263a09f4008803500a600041c683cb03ba017a01ac00102fa000c9d4816905e900be57182a302b90076020827d0022034400e84470882000401784cb012632f40bb8292805f433c0008093197a07b48d4838c803b00ec02a827904fa004400e817d2092431c2d680350146023c11e401d81a2030401d8055263a09e4020827d0022007421d809300a6583400584e5047a00bc04b8139254e009c11582050696035a029c4810719007622580c7023612e4304960b0902394ca5280530be612cc00e8bde80a700045f78053004e0fec17540c780761394273823d005e025c2f98505018d025e01d8983012e320a063c00109ce1394092841101d20e2a02ac001263a09e413e80550076031c2678445096e1324068843f012608f406980d7090208e40f640d7800209442438b872c422d12069d0492192435486690d10ae6247a063c00100aa111404980c70a5a034405d40c780aa112488640bd8002) (ReplayFast.packedGroup 6 0xbe002811b024e0e5c7fc402b800a165c015803102aa0b6c7cf402ba54e4ee48da84310629009e0098049016500861708f128033004c0248cbd0202004400984e1089205740248cbd087a38fc9b38c490032543c0f940198022004c270843d26ce31240248cbd02ba09ec6e485bb00320a4427a8162802705cc00580110026098c09c80050042009c01280c1006a0262012c583075a0092010c00b00d612dc264942702ba01240f881730026001401b800b0022009c010803508a252fc07a839701ad009e00982f1027208ec25b81e700be10dc94e402182ee00ec1cb836f016a0b12009c4b7009213240b98037001605740088c49005610dc01a93d90026075400292e7046e01b423392ab11ea11ac1658d01004e01a40ed941701ae051a009c0050022002c02484b7005610dc01a802f00ca1324624803302ba4f640b9803725ce0c2403682cd024200840218047002600345f982e71f0e3db47c48f91052e3e32023c0d7125201c403b8009010e00b40378073027e011c0f28f2b1832419a03bc0a3064a02aa038c183296a02c2036c17f236a547c13b806701b9019694183a4805f00ac01a8457086e19bc25b84c902e600dc00580111892161423380c90b5e001401d802f02aa00c407e402f805e021c170911d224a3c4c0df9120805f00c416d8e091da23e8420d8f9a80571414330866f009213240b98037001605740088c4908a2191c10a8309120e001401580f304aa11b4067831b046e147c017803b85be0032017c02f00ea3842017c0eb010e0bbc01d8175030624a409f811e805731240ae8173009208543378661099200dc2288647120e0c2425b800b002200ac34482372bde07c42798145059654c4238802700d2076ca8f941701ae01c2015c0650cde1984264803708a2191c25b804902e6002c0ae801118920c242cb8907000a00ac2e3851f05221a1c01780c11c2202b401dc2ef008e461a017d28308f500ae624815d02e60014184806501ea19bc33084c9006e114432384b70092002c008806d27b254c40678315007624a4038802b010e0bbc0c182d1027e047c8c3402b800a01d401580a3005e107c07d8183008e47da03ac0bd064a037a038c09302ce03dc05e403b81ae00ea036c14506f602bc35e83a880cb19bc33084c9006e1144323804902e6002c0ae801104ee02a40508023062a4e6c21a405f84760bc40f38152808f0b4432a80d6802305749b7801109ae1344624804704c604e4178858300be48e4a688a37073602fa02fc005098a192496d805f09b60c4488882db2155017e00093d902d1011e268801109b6372400284d7039609ec2628047189200049ec805f0262052409793e909e601b421b847d03ba4b2ca0b925d00c901b60ad80ca8023131411d811127b2136c00892ab0b0a03240b0804709a200140a68c8126de09ec27c84f3120e10a42dd827700cb01b404d4011a6de161411d80c9008e131408880e9294e01c40088277035a4d14032407189b6134411d8c8109ae072c262811127b2193c2a3806d047a021451a406d8286040202fc09d1ff50166b0a846f08d2113a021c27526ee58ec2e382f080734e1c00884d1099a010c22a803908a601c49b784bb00164e740228035028210ac9ec842900521d7492894a725ea017c283812102e20474327827700b20024036926080b30014051802f00b2457c0c582a305a1016616d8b390d36039c89a80590a5500be0178325146901c69c3801109a21334021845526de2e5401a93d901ad010e266939d02ba01142688011008600e40568453085210ac038814102e6002c28380751252529c0028cd1101a3c8c60e82db00da392a03ad39d02ba01142688011008600e40568453085210ac0b9925108ca01d40cb913b00d223a413b8b4d252501d62688011008602b422984290282017a038c15f0eba04cc013406d94520b42035c39d25c9017603a80770305016e01c845480ab4e74025808b009a2e0c02a81971b5a2ad406680910dfa23645ba8a9515e21784077807524f6000a02ac091009629c40a58b830dfa022c50d81ff156a017446c8a9516ea2bc4935939d00e2007c004805b0ffe219420a84170bde0fbc1f393ff01720154761869b02162dda02ec09f012100e6217803480630b9c1d340238826001200dc0390111005e3429666800b00c418f80f100da01ac5988031012e07144ff8017000a2d0423a8841121e2b4a002c09700620c7c6688b430dfa036c52b806d038a505c240870f03ba0e5c590867b02f2006c58b800502a22b4c964825f26d61f343af882900460ce40398b3701d6422431d84ed017201f4415816e8037025c0e288411ad64a4456980c5056a085c2e68af32841005e4ff8031063e2a7446d815713fe00c454e88db03262d0c19786430e1e071404b80db14ae01b40358b31063e049459082210cf605e404680d915a61784964801b1ad616bc44c8123002e14e402e408d811a0ec206dc795006101b60e281ff13fd01ae0e280db012e172c22b8031063e01b459080e3172a295c6688b4304421bf40728b17108201aa072c67b02f20ebc07282ff05f20624aea40e58cf60ebc0c081950fa20bdca1040e3838a025c22b8a9d055202b2046c18d0e8101b622b936d00d703140564031a73a00c4035808d012e2a740e282a9024a397c04980ad0096)) (q (ReplayFast.packedGroup 6 0x4b45e9400984b20022006c173000a00dc9ce80070006093c11d800d08aa003c0088cf505ca0ba40434011800e08ec0018053273a003c1318583018e04e413b8623005601ac012801b01310036003826304760bc409c80030426002407a8023004a0a1c95381e7006a283c0a94009800e00140018053049e04e413b802b00120e5c1ce839b00d100261278007027209dc015826304760014001805305e200dc9ce802525b600241d1816504ce004404340098006001c0198a030076018c0438dbb15f6313c15b830f22564162003c009000e007c00181150226002c2b885850e4900260048045000e0852004c005000e007c030400784b2001c00680070202001c9ce8009010e00b40018037049e00140058053002600646dd8afb1a5a0ba407d8d31030609dc09f80b70e6a1cfc92987ef10f2005a00cc03f01e5004e0058007273a00240168003006e093c00280131b762bec69682e901f634c40c18277027e02dc39f87ef10f2417414190108027004c1e9806e8027093c12a80ff000a00dc0018597000e4e7402c800b00b606bc064806f072e0b340088183027e0462008c00900420732006c13d0021001e00c800d02ba001a006c0190902064c0d48005273a09dc10980030b2e093c9488027001a197400992f512e6136426384a500a2010403680a280270064002824f004e093c9488481273a0e5c1bf819303520014051801d0102004a006c07500060e5c387849f0952372413d85df0b7600a44b9800d261900a601880031f9a30ec7084027a522000c01c800b00a6028c00ec2a303060c940c34019800600bc9858019003a093c01f80f5004e00a401a926e803300bc00280f504be4c2c021805500ae03b403a82890031010e109824f261600749ce80f50006190c47d80ff170a22dc0ef9515014a076c353810300e219d401c966100ce014a017c00300ba09dc13e824f04260194027802f00ae01341d4805f008600d42a5405da73a09dc13e824f04262d3432180ff170a0c5445b91b52a2a078c0ed81590d4e01c4323828d08560172038c0030dbe19bc086930c804303ec010406f8502035a036c281031d01ae14080a6800f02bc00340678502019a034c2810185019604a800680c70a040b5405f86f6001a02ec281028901561408142809f38d400340498502046a023c307000d010e2be8006807f4f64003403b85020382019c28101a500be96480068057225c003402984da001a013c26b000d006e00d861b010500662e685f1100e2e0a00bd05d2a6645a200ac10905ad004e00981830546173406c83b3146a273c50986fd0cf605e400b828b042e00643e787cb002a04ac0a7862f0606282c1a5831a80330b1ca0f8a0b056a0d2c1ef401782f219ec3cf879b0f3a00543e58185029e0b1ca0f862f14160ad41a58318802703e40c1400780322bc40098017118600645788013072e001c5498017118e2c1c013834b15ba00142408b0513de06ac523401780322bc4009801700322bc41038a47000e2a4c009839709022c144f7802706962b7400281ab160d009e00c8af1002627bc1cb800501ea09bc5ca950307960f345238b0703b21b6c27d807f008a25cc6674019803227bc0478b05272a069a00cc08f034e121c00c808f034e0aac01388e511c627bc0148ae707360344ae2800500720e3c867402980e6065c04782ab040619ec1c2807b0fb61f7c3eb875f0e921f241cf810700c6073c0e980d506ce001419b82bb017605b200cc02915ce0ef400c80052c46069c04783c515f2291c155820326821f7c3b880270d962c040bd89ee8053291c04781a70556080c1de8019000a588c9a087d70f92009c3828007152619ec10d817915ba190c1a7818d03a656f44f74027877a2c1c00cc04d034d004e4f78013160e004c00c8ae7000e2a4c582837707462b740a5800501ea0adc523825f17360e1ca0a83628033001c5498171160d004e34980071526004c1038b95282e009a009c2fb148e00640094027800e2a4c1a5909880272c143498007152642641a5801280332b9c0038a9306a2505c00281d903b604fc008818b179604a415a8899278614b42978cdf1601004e002813f067e0042003c23f000e017454940078032004c1d18397074200145498029160e291c0138b05067a186c9ce80071cc1009e573800500262a4c014939d13de0cec09f8009130e0d349f28add056e392a00cc013009632049ce8193007d004e0d38a9300524e74001805513de013c09d4011820200e4043400d9b921c3c27a849f0ad616ec21694a908721372001c01302ba00446248049197a000c26a84c3006e003497986650cba189c00292e7120e0b0c2be8647026e09fc71f8019172a0e5c08181010146063c0408183296a370c16c90ac8033004c0248003098600dc00692e70586199432e8627120e191c0ae8cbd09aa38fc2be801106e600dc0a1910500f23e3a006c037000613540088013009232f4131823b07ea4ccc0a5810919a208441884003806e004400682772b8a4b940248cbd0046004c624815d000a05dc00c811d020a000c0be8499030603ec6a68aa480334b9c0098049197a05741318139004a07c41438168801b00440098c49009232f40ae8019097a009c01b8e2d01ea0014954802b0476098c2c1802f0102003401d818305ce252c703843703ed) (q (ReplayFast.packedGroup 3 0x341318587018e00f40058009021633440018039273a0014000886b23e6012401f400d80124dbc00592e500163344003810f05e204e4001800900720e74a68939d04764b6c29a400b801200e4003800b273a0014001823b03220b5c00691f322922f4a006c00704c6064409c800b01ea00240228025050e48e2005c15d0016002401c8045000e4e740028277001a011c0078003027206448f98b7700d60b6ca688a00801f4e7400580090072000c435400b800e08ea004c0030012042c007800b000a4e74003823b23e63f341718bd2801f0024006c0070029002e005800984b20014004800d00064e74003823b23e6) (ReplayFast.packedGroup 0 0x3804b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33117 : (runProg 6 (evenMask 217) (s33117,get4 s33117 0) p33117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h48 h76 h82 h86 h88 h90 h100 h102 h106 h112 h116 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33117 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R Z7310 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),(R (R Z4976 u76 76) u90 90),(R Z7790 u44 44),(R u15 Z764 15)⟩,⟨(R Z1814 u100 100),Z6028,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2927 49),Z6730,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3866,Z7453,(R (R Z189 u76 76) u100 100)⟩,⟨Z1129,(R (R Z5183 u48 48) u112 112),Z1129,Z1129⟩,⟨(R u36 Z2036 36),Z6242,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3152 127),Z6828,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z372,Z4448,(R (R Z7550 u88 88) u118 118),Z372⟩,⟨Z1356,(R (R Z5499 u48 48) u112 112),Z1356,Z1356⟩,⟨Z2240,(R Z6430 u44 44),Z2240,Z2240⟩,⟨(R u63 Z3269 63),(R Z6948 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z643,(R Z4814 u90 90),Z7666,Z643⟩,⟨Z1501,(R (R Z5748 u48 48) u112 112),Z1501,Z1501⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6583 u44 44),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3500,(R Z7083 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3703,Z7343,(R u65 Z28 65)⟩,⟨Z940,(R Z5011 u76 76),(R Z7826 u44 44),Z940⟩,⟨(R Z1894 u38 38),Z6075,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2989 u42 42),(R Z6765 u88 88),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z232 65),Z3979,(R Z7489 u88 88),(R u65 Z232 65)⟩,⟨Z1191,(R Z5234 u90 90),Z1191,Z1191⟩,⟨(R u106 Z2110 106),Z6290,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3197,(R Z6851 u44 44),Z3197,Z3197⟩⟩,⟨⟨Z406,Z4708,Z7572,Z406⟩,⟨Z1395,(R (R (R Z5528 u48 48) u90 90) u112 112),Z1395,Z1395⟩,⟨Z2338,(R Z6476 u44 44),Z2338,Z2338⟩,⟨Z3324,Z6973,Z3324,Z3324⟩⟩,⟨⟨Z690,Z4848,Z7688,Z690⟩,⟨(R u86 Z1540 86),(R (R Z5864 u48 48) u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u116 (R (R Z2697 u100 100) u114 114) 116),Z6627,(R u116 (R (R Z2697 u100 100) u114 114) 116),(R u116 (R (R Z2697 u100 100) u114 114) 116)⟩,⟨Z3543,(R Z7105 u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3756,(R Z7393 u118 118),(R u82 (R u65 Z67 65) 82)⟩,⟨Z975,Z5070,Z975,Z975⟩,⟨(R u102 Z1959 102),(R Z6116 u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z3050 127),Z6786,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4116 u76 76),(R Z7508 u88 88),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1259,Z5302,Z1259,Z1259⟩,⟨(R u106 Z2169 106),Z6346,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3227 u118 118),Z6873,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z473,(R Z4749 u76 76),Z7611,Z473⟩,⟨Z1411,(R (R (R Z5582 u48 48) u90 90) u112 112),Z1411,Z1411⟩,⟨(R u102 Z2383 102),(R Z6516 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3392,(R Z6996 u44 44),Z3392,Z3392⟩⟩,⟨⟨Z721,Z4902,(R Z7716 u118 118),Z721⟩,⟨Z1627,Z5967,Z1627,Z1627⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6667 u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3575,Z7122,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,Z7427,(R u65 Z127 65)⟩,⟨Z1037,Z5124,Z1037,Z1037⟩,⟨Z2004,Z6147,Z2004,Z2004⟩,⟨(R u116 Z3105 116),(R Z6805 u88 88),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u79 Z331 79),Z4348,(R Z7527 u88 88),(R u79 Z331 79)⟩,⟨Z1298,Z5441,Z1298,Z1298⟩,⟨(R u106 Z2185 106),(R (R Z6383 u44 44) u88 88),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u127 Z3251 127),(R Z6899 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4773,Z7644,(R u79 Z557 79)⟩,⟨Z1465,Z5650,Z1465,Z1465⟩,⟨(R u49 Z2518 49),Z6548,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3436,Z7026,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4933 u48 48) u76 76) u112 112),Z7747,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5996,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2852 127),(R Z6710 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3619,(R Z7153 u44 44),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3670,(R (R Z7318 u88 88) u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z792 79),(R Z4986 u76 76),Z7799,(R u79 Z792 79)⟩,⟨(R u36 Z1822 36),Z6038,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2946 113),Z6735,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z194,Z3875,Z7462,Z194⟩,⟨Z1153,Z5191,Z1153,Z1153⟩,⟨(R (R Z2054 u38 38) u48 48),Z6250,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u127 Z3163 127),Z6832,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z378,Z4468,(R (R Z7555 u88 88) u118 118),Z378⟩,⟨Z1366,Z5506,Z1366,Z1366⟩,⟨Z2295,Z6448,Z2295,Z2295⟩,⟨(R u127 Z3292 127),(R Z6953 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4822 u48 48) u90 90) u112 112),(R Z7671 u118 118),(R u79 Z648 79)⟩,⟨Z1507,(R (R Z5824 u48 48) u112 112),Z1507,Z1507⟩,⟨(R u113 Z2632 113),(R Z6595 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,(R Z7087 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R Z7357 u44 44),Z35⟩,⟨Z950,(R (R (R Z5043 u48 48) u76 76) u112 112),(R Z7838 u118 118),Z950⟩,⟨(R u102 Z1900 102),Z6087,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u106 Z2997 106),Z6769,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4000,(R Z7495 u88 88),(R u65 Z239 65)⟩,⟨Z1201,Z5246,Z1201,Z1201⟩,⟨(R u106 Z2116 106),Z6302,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3202,(R Z6858 u44 44),Z3202,Z3202⟩⟩,⟨⟨(R u1 Z426 1),Z4728,Z7578,(R u1 Z426 1)⟩,⟨Z1399,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1399,Z1399⟩,⟨Z2345,Z6490,Z2345,Z2345⟩,⟨Z3328,(R Z6977 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z695,Z4857,(R Z7692 u44 44),Z695⟩,⟨(R Z1549 u90 90),(R (R Z5870 u48 48) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2705 49),(R Z6635 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3553,Z7109,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3771,(R Z7400 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z995 u52 52),Z5099,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u102 Z1968 102),Z6124,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z3061 127),(R Z6791 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4168,(R Z7514 u88 88),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1277,(R (R Z5309 u48 48) u112 112),Z1277,Z1277⟩,⟨(R u106 Z2173 106),(R Z6354 u88 88),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u63 Z3233 63),(R Z6879 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4754 u90 90),(R Z7626 u44 44),(R u106 Z492 106)⟩,⟨Z1416,Z5602,Z1416,Z1416⟩,⟨(R u102 Z2394 102),Z6530,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3397,(R Z7004 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z728 15),(R Z4908 u76 76),(R Z7726 u44 44),(R u15 Z728 15)⟩,⟨Z1644,(R Z5974 u88 88),Z1644,Z1644⟩,⟨Z2806,(R Z6674 u44 44),Z2806,Z2806⟩,⟨Z3589,Z7127,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z139,Z3845,(R Z7432 u118 118),Z139⟩,⟨(R u86 Z1051 86),Z5135,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2010,(R Z6152 u44 44),Z2010,Z2010⟩,⟨(R u116 Z3111 116),Z6814,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u79 Z341 79),Z4360,(R (R Z7534 u44 44) u88 88),(R u79 Z341 79)⟩,⟨Z1307,Z5451,Z1307,Z1307⟩,⟨Z2189,(R (R Z6394 u88 88) u118 118),Z2189,Z2189⟩,⟨(R u127 Z3255 127),Z6925,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z579,Z4783,(R Z7650 u118 118),Z579⟩,⟨Z1471,(R (R Z5683 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2532 113),Z6556,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3451,Z7033,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4952 u76 76) u90 90),(R Z7754 u44 44),(R u79 Z750 79)⟩,⟨(R u36 Z1728 36),Z6004,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2874,Z6715,Z2874,Z2874⟩,⟨Z3635,Z7162,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,Z7333,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4991 u76 76),(R (R Z7810 u44 44) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u36 Z1840 36) u44 44),Z6052,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u113 Z2955 113),Z6739,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3880,Z7467,(R u1 Z201 1)⟩,⟨(R Z1177 u88 88),Z5211,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 Z2072 102),Z6256,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3175,(R Z6837 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z394,(R (R Z4540 u48 48) u112 112),(R (R Z7560 u44 44) u88 88),Z394⟩,⟨Z1381,(R Z5510 u90 90),Z1381,Z1381⟩,⟨Z2312,Z6455,Z2312,Z2312⟩,⟨(R u127 Z3299 127),(R Z6958 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4832,(R Z7676 u118 118),(R u79 Z659 79)⟩,⟨Z1516,(R (R Z5833 u48 48) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2636 113),Z6603,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3519,(R Z7091 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7366,(R u1 Z40 1)⟩,⟨Z961,(R (R (R Z5051 u48 48) u76 76) u112 112),Z961,Z961⟩,⟨(R u102 Z1907 102),Z6098,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z3019 63),Z6775,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4064 u76 76),(R Z7500 u88 88),(R Z268 u22 22)⟩,⟨(R Z1205 u22 22),Z5260,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2128,Z6311,Z2128,Z2128⟩,⟨Z3213,Z6863,Z3213,Z3213⟩⟩,⟨⟨(R u65 Z440 65),(R Z4736 u76 76),Z7590,(R u65 Z440 65)⟩,⟨Z1403,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1403,Z1403⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),Z6496,(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨Z3357,Z6982,Z3357,Z3357⟩⟩,⟨⟨Z709,Z4891,Z7698,Z709⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5931,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2738 113),(R Z6647 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3560,(R Z7113 u44 44),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R Z7405 u88 88),(R u1 Z92 1)⟩,⟨Z1004,(R Z5103 u90 90),Z1004,Z1004⟩,⟨(R (R u102 Z1974 102) u118 118),Z6131,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z6796 u88 88),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4184,(R Z7518 u88 88),(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5420 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u106 Z2177 106),(R Z6362 u88 88),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u63 Z3239 63),Z6888,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4764 u48 48) u112 112),Z7634,(R u15 Z518 15)⟩,⟨Z1438,Z5606,Z1438,Z1438⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6535,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3413,Z7012,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z734 15),(R Z4919 u76 76),Z7734,(R u15 Z734 15)⟩,⟨(R Z1656 u88 88),Z5982,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2834 127),(R (R Z6682 u44 44) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3596,Z7136,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z158,Z3854,Z7436,Z158⟩,⟨(R u86 Z1058 86),(R (R Z5144 u48 48) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2019,(R Z6163 u118 118),Z2019,Z2019⟩,⟨(R u116 Z3115 116),Z6819,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z349,(R Z4380 u90 90),(R Z7539 u88 88),Z349⟩,⟨(R Z1314 u18 18),(R (R Z5460 u48 48) u112 112),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2217,(R Z6400 u88 88),Z2217,Z2217⟩,⟨(R u127 Z3259 127),(R Z6930 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4802,(R Z7655 u44 44),(R Z588 u44 44)⟩,⟨Z1482,(R (R Z5703 u48 48) u112 112),Z1482,Z1482⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6566,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3456,Z7067,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z754 79),(R Z4963 u76 76),(R Z7764 u118 118),(R u79 Z754 79)⟩,⟨(R u36 Z1770 36),(R Z6011 u44 44),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2884 u52 52),Z6720,(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3642,(R Z7168 u118 118),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R Z7338 u44 44),(R u65 Z23 65)⟩,⟨Z935,(R Z5007 u76 76),Z7819,Z935⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨Z2965,(R Z6743 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R Z7479 u44 44),(R u65 Z221 65)⟩,⟨Z1187,(R Z5222 u90 90),Z1187,Z1187⟩,⟨(R Z2104 u42 42),(R Z6276 u44 44),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3191,(R Z6843 u44 44),Z3191,Z3191⟩⟩,⟨⟨(R Z402 u88 88),Z4648,Z7567,(R Z402 u88 88)⟩,⟨Z1390,(R Z5518 u90 90),Z1390,Z1390⟩,⟨Z2327,Z6468,Z2327,Z2327⟩,⟨Z3319,Z6967,Z3319,Z3319⟩⟩,⟨⟨Z679,Z4837,(R Z7681 u44 44),Z679⟩,⟨Z1530,(R (R Z5857 u48 48) u112 112),Z1530,Z1530⟩,⟨(R u116 Z2691 116),Z6615,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3536,Z7096,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,Z7384,(R u65 Z63 65)⟩,⟨(R Z966 u81 81),Z5058,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1952 102),Z6108,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z3031 63),Z6781,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4080 u76 76),(R Z7504 u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨Z1238,Z5266,Z1238,Z1238⟩,⟨(R u106 Z2165 106),Z6335,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3222,Z6868,Z3222,Z3222⟩⟩,⟨⟨(R u65 Z452 65),(R Z4740 u76 76),Z7596,(R u65 Z452 65)⟩,⟨Z1407,(R Z5574 u90 90),Z1407,Z1407⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6503,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3375,Z6988,Z3375,Z3375⟩⟩,⟨⟨Z716,(R (R Z4898 u48 48) u112 112),Z7705,Z716⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5956,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),(R Z6654 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3566,Z7118,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,Z7411,(R u65 Z116 65)⟩,⟨(R u116 (R u82 Z1011 82) 116),(R Z5112 u90 90),(R u116 (R u82 Z1011 82) 116),(R u116 (R u82 Z1011 82) 116)⟩,⟨Z1978,Z6139,Z1978,Z1978⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6800 u88 88),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z308 15),Z4224,(R Z7523 u88 88),(R u15 Z308 15)⟩,⟨Z1291,Z5431,Z1291,Z1291⟩,⟨(R u106 Z2181 106),(R Z6376 u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3247 63),Z6894,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4769,Z7639,(R u79 Z550 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5643 u48 48) u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2510 49),Z6543,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,Z7018,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z742 79),(R Z4924 u76 76),Z7741,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5988,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2846 127),(R Z6695 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3615,Z7145,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z162,Z3861,Z7447,Z162⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z5168 u48 48) u112 112),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2027,Z6167,Z2027,Z2027⟩,⟨(R u63 Z3127 63),Z6823,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z364,(R Z4419 u90 90),(R Z7545 u88 88),Z364⟩,⟨Z1345,(R (R Z5484 u48 48) u112 112),Z1345,Z1345⟩,⟨Z2235,Z6408,Z2235,Z2235⟩,⟨Z3264,Z6940,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),Z4810,Z7660,(R u15 Z621 15)⟩,⟨Z1496,(R (R Z5739 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2594,Z6576,Z2594,Z2594⟩,⟨Z3463,Z7074,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4967 u76 76) u90 90),(R Z7777 u44 44),(R u15 Z759 15)⟩,⟨Z1808,(R Z6022 u118 118),Z1808,Z1808⟩,⟨(R (R Z2909 u88 88) u118 118),Z6725,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3652,Z7299,Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R Z7313 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),(R (R Z4977 u76 76) u90 90),(R Z7792 u118 118),(R u15 Z766 15)⟩,⟨(R Z1815 u100 100),Z6030,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2932 49),Z6732,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3868,Z7454,(R (R Z191 u76 76) u100 100)⟩,⟨Z1130,(R (R Z5187 u48 48) u112 112),Z1130,Z1130⟩,⟨(R u36 Z2037 36),Z6244,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3153 127),Z6829,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z373,(R (R Z4456 u48 48) u112 112),(R Z7551 u88 88),Z373⟩,⟨Z1361,(R (R Z5503 u48 48) u112 112),Z1361,Z1361⟩,⟨Z2241,(R Z6432 u44 44),Z2241,Z2241⟩,⟨(R u63 Z3271 63),(R Z6949 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4815 u90 90),Z7667,(R u79 Z645 79)⟩,⟨Z1503,(R (R Z5749 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6584 u44 44),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3501,(R Z7084 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3704,Z7344,(R u65 Z30 65)⟩,⟨Z941,(R Z5031 u76 76),(R Z7828 u118 118),Z941⟩,⟨(R Z1896 u38 38),Z6079,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2990 u42 42),Z6766,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z233 65),Z3992,(R Z7490 u88 88),(R u65 Z233 65)⟩,⟨Z1192,Z5236,Z1192,Z1192⟩,⟨(R u106 Z2112 106),Z6292,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3199,Z6852,Z3199,Z3199⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4712 u48 48) u112 112),(R Z7573 u44 44),(R u1 Z411 1)⟩,⟨Z1396,(R Z5531 u90 90),Z1396,Z1396⟩,⟨Z2342,(R Z6486 u118 118),Z2342,Z2342⟩,⟨Z3325,Z6974,Z3325,Z3325⟩⟩,⟨⟨Z691,Z4853,Z7689,Z691⟩,⟨(R u86 Z1541 86),(R (R Z5865 u48 48) u112 112),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u116 (R (R Z2699 u100 100) u114 114) 116),Z6628,(R u116 (R (R Z2699 u100 100) u114 114) 116),(R u116 (R (R Z2699 u100 100) u114 114) 116)⟩,⟨Z3546,Z7106,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,Z7394,(R u65 Z68 65)⟩,⟨Z976,(R Z5088 u90 90),Z976,Z976⟩,⟨(R u102 Z1961 102),Z6118,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z3051 127),Z6787,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4120 u76 76),(R (R Z7510 u88 88) u118 118),(R u86 Z285 86)⟩,⟨Z1260,(R (R Z5303 u48 48) u112 112),Z1260,Z1260⟩,⟨(R u106 Z2170 106),Z6348,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3228 u118 118),(R Z6874 u44 44),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4750 u76 76),(R Z7613 u44 44),(R Z481 u42 42)⟩,⟨Z1412,(R (R (R Z5583 u48 48) u90 90) u112 112),Z1412,Z1412⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6518,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3393,(R Z6999 u118 118),Z3393,Z3393⟩⟩,⟨⟨Z722,Z4903,Z7717,Z722⟩,⟨Z1629,Z5968,Z1629,Z1629⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6668 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3578,(R Z7123 u44 44),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,Z7428,(R u65 Z128 65)⟩,⟨(R Z1045 u22 22),Z5126,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2006,Z6148,Z2006,Z2006⟩,⟨(R u116 Z3106 116),Z6806,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4353 u48 48) u112 112),(R (R Z7529 u88 88) u118 118),(R u79 Z334 79)⟩,⟨Z1300,Z5442,Z1300,Z1300⟩,⟨(R u106 Z2186 106),(R (R Z6384 u44 44) u88 88),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3252 127),Z6900,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4780 u48 48) u112 112),Z7645,(R Z562 u76 76)⟩,⟨Z1468,(R (R Z5659 u48 48) u112 112),Z1468,Z1468⟩,⟨(R u49 Z2524 49),(R Z6551 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,(R Z7027 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z747 79),(R Z4934 u76 76),(R Z7749 u44 44),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5999,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2855,(R Z6711 u118 118),Z2855,Z2855⟩,⟨Z3620,Z7154,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R Z7319 u88 88),(R u1 Z9 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R (R Z4987 u48 48) u76 76) u112 112),Z7802,(R (R Z810 u76 76) u112 112)⟩,⟨(R u36 Z1825 36),Z6042,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2947 113),Z6736,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R Z7463 u44 44),(R u1 Z195 1)⟩,⟨Z1154,(R Z5208 u90 90),Z1154,Z1154⟩,⟨(R u102 Z2059 102),Z6252,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3164 127),Z6833,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z379,(R (R Z4500 u48 48) u112 112),(R Z7556 u88 88),Z379⟩,⟨Z1369,Z5507,Z1369,Z1369⟩,⟨Z2300,Z6450,Z2300,Z2300⟩,⟨(R u127 Z3294 127),(R (R Z6954 u44 44) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4823 u90 90),Z7672,(R u79 Z656 79)⟩,⟨Z1510,(R (R Z5828 u48 48) u112 112),Z1510,Z1510⟩,⟨(R u113 Z2633 113),(R Z6596 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3510,(R Z7088 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R Z7360 u118 118),(R u1 Z36 1)⟩,⟨Z951,(R Z5044 u76 76),(R (R Z7844 u44 44) u118 118),Z951⟩,⟨(R u102 Z1901 102),Z6088,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u106 Z3003 106),Z6770,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z244,Z4028,(R (R Z7496 u44 44) u88 88),Z244⟩,⟨Z1202,Z5247,Z1202,Z1202⟩,⟨(R u106 Z2119 106),Z6304,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3203,Z6859,Z3203,Z3203⟩⟩,⟨⟨Z429,Z4732,Z7579,Z429⟩,⟨Z1400,(R Z5539 u90 90),Z1400,Z1400⟩,⟨Z2347,Z6492,Z2347,Z2347⟩,⟨Z3351,Z6978,Z3351,Z3351⟩⟩,⟨⟨Z697,Z4858,(R Z7695 u118 118),Z697⟩,⟨Z1553,(R (R Z5871 u48 48) u112 112),Z1553,Z1553⟩,⟨(R u49 Z2706 49),(R Z6636 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3555,Z7110,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R Z7401 u88 88),Z88⟩,⟨(R u82 Z998 82),Z5100,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R u102 Z1971 102) u118 118),Z6126,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u127 Z3062 127),(R Z6793 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4173 u48 48) u112 112),(R Z7515 u88 88),(R u86 Z290 86)⟩,⟨Z1280,Z5312,Z1280,Z1280⟩,⟨(R u106 Z2174 106),(R Z6356 u88 88),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u63 Z3234 63),Z6880,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4756,Z7629,(R u106 Z503 106)⟩,⟨Z1425,Z5603,Z1425,Z1425⟩,⟨Z2401,Z6531,Z2401,Z2401⟩,⟨Z3399,Z7005,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z730 15),(R Z4909 u76 76),(R Z7728 u118 118),(R u15 Z730 15)⟩,⟨(R Z1653 u88 88),(R Z5975 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 Z2814 63),(R Z6675 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3591,Z7130,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3847,Z7433,Z141⟩,⟨(R u86 Z1052 86),Z5137,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2013,Z6155,Z2013,Z2013⟩,⟨(R u116 Z3112 116),(R Z6816 u118 118),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z343 79),Z4364,(R Z7535 u88 88),(R u79 Z343 79)⟩,⟨(R Z1309 u18 18),Z5452,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2205,(R (R Z6395 u88 88) u118 118),Z2205,Z2205⟩,⟨(R u127 Z3256 127),Z6926,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z582,(R Z4799 u90 90),Z7651,Z582⟩,⟨Z1478,(R (R Z5694 u48 48) u112 112),Z1478,Z1478⟩,⟨(R u113 Z2534 113),(R Z6562 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R Z7036 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z751 79),(R Z4953 u76 76),Z7758,(R u79 Z751 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6007,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2875,Z6716,Z2875,Z2875⟩,⟨Z3637,(R Z7163 u44 44),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,Z7335,(R u65 Z19 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R (R (R Z4998 u48 48) u76 76) u112 112),(R Z7813 u118 118),(R u86 (R u82 Z902 82) 86)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z6054,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u113 Z2956 113),Z6740,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3881,(R Z7469 u44 44),(R u1 Z206 1)⟩,⟨(R Z1179 u88 88),(R (R Z5218 u48 48) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6262,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3177,Z6838,Z3177,Z3177⟩⟩,⟨⟨Z397,Z4548,(R (R Z7562 u88 88) u118 118),Z397⟩,⟨Z1382,(R Z5513 u90 90),Z1382,Z1382⟩,⟨Z2318,Z6456,Z2318,Z2318⟩,⟨(R Z3316 u112 112),Z6959,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4834 u48 48) u112 112),Z7677,(R u79 Z660 79)⟩,⟨Z1519,(R (R Z5834 u48 48) u112 112),Z1519,Z1519⟩,⟨(R u116 Z2678 116),Z6607,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3521,(R (R Z7093 u88 88) u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R Z7368 u118 118),(R u1 Z42 1)⟩,⟨Z962,(R (R (R Z5052 u48 48) u76 76) u112 112),Z962,Z962⟩,⟨Z1911,Z6099,Z1911,Z1911⟩,⟨(R u63 Z3023 63),(R Z6777 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4068 u76 76) u90 90),(R Z7501 u88 88),(R Z269 u38 38)⟩,⟨(R Z1208 u22 22),Z5262,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2135,Z6316,Z2135,Z2135⟩,⟨Z3215,(R Z6864 u44 44),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4737 u76 76) u90 90),(R Z7592 u44 44),(R u65 Z441 65)⟩,⟨Z1404,(R Z5563 u90 90),Z1404,Z1404⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),Z6499,(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,⟨Z3359,Z6985,Z3359,Z3359⟩⟩,⟨⟨Z713,(R (R Z4894 u48 48) u112 112),(R Z7700 u44 44),Z713⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5935 u44 44),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2739 113),(R Z6648 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3561,Z7114,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3814,(R Z7407 u88 88),(R u1 Z100 1)⟩,⟨(R u116 Z1005 116),(R Z5104 u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6132,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R Z3093 u52 52),(R Z6797 u88 88),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z300,Z4188,(R (R Z7520 u88 88) u118 118),Z300⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z5427 u48 48) u90 90) u112 112),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u106 Z2178 106),(R Z6363 u88 88),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 Z3241 63),Z6889,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4765,Z7635,(R u15 Z519 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5607,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6536,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3415,Z7015,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z735 15),(R Z4920 u76 76),(R Z7736 u44 44),(R u15 Z735 15)⟩,⟨(R Z1657 u88 88),Z5984,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2837 127),(R (R Z6683 u44 44) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3601,(R Z7140 u44 44),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3858,Z7437,(R u36 Z159 36)⟩,⟨Z1064,Z5145,Z1064,Z1064⟩,⟨Z2022,(R Z6164 u118 118),Z2022,Z2022⟩,⟨(R u116 Z3117 116),Z6820,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z353,(R (R (R Z4405 u48 48) u90 90) u112 112),(R (R Z7541 u44 44) u88 88),Z353⟩,⟨Z1341,Z5461,Z1341,Z1341⟩,⟨Z2223,Z6402,Z2223,Z2223⟩,⟨(R u127 Z3260 127),Z6931,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4807,Z7656,(R Z589 u44 44)⟩,⟨Z1491,(R (R Z5704 u48 48) u112 112),Z1491,Z1491⟩,⟨(R u49 Z2546 49),Z6567,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R Z7068 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z755 79),(R Z4964 u76 76),Z7765,(R u79 Z755 79)⟩,⟨(R u36 Z1771 36),(R Z6012 u44 44),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2885 u52 52),Z6721,(R Z2885 u52 52),(R Z2885 u52 52)⟩,⟨Z3644,Z7169,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,Z7339,(R u65 Z24 65)⟩,⟨Z936,(R (R (R Z5008 u48 48) u76 76) u112 112),Z7822,Z936⟩,⟨Z1886,Z6063,Z1886,Z1886⟩,⟨Z2978,Z6744,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z225 65),Z3885,(R (R Z7481 u44 44) u118 118),(R u65 Z225 65)⟩,⟨Z1188,(R Z5224 u90 90),Z1188,Z1188⟩,⟨(R Z2105 u42 42),Z6278,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3194,Z6844,Z3194,Z3194⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4680 u48 48) u112 112),Z7568,(R Z403 u88 88)⟩,⟨Z1392,(R Z5519 u90 90),Z1392,Z1392⟩,⟨Z2328,Z6472,Z2328,Z2328⟩,⟨Z3320,Z6970,Z3320,Z3320⟩⟩,⟨⟨Z682,Z4838,(R Z7683 u118 118),Z682⟩,⟨(R u86 Z1534 86),(R (R Z5858 u48 48) u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u116 (R (R Z2694 u100 100) u114 114) 116),Z6616,(R u116 (R (R Z2694 u100 100) u114 114) 116),(R u116 (R (R Z2694 u100 100) u114 114) 116)⟩,⟨Z3538,Z7099,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3745,Z7387,(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z967 u81 81),(R Z5059 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1954 102),Z6110,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z3037 63),Z6782,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4092 u76 76),(R Z7505 u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨Z1241,Z5267,Z1241,Z1241⟩,⟨(R u106 Z2166 106),Z6336,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3224 u118 118),(R Z6869 u44 44),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z455,(R Z4745 u76 76),(R Z7600 u44 44),Z455⟩,⟨Z1408,(R Z5576 u90 90),Z1408,Z1408⟩,⟨(R u106 Z2380 106),Z6510,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3376,(R Z6990 u118 118),Z3376,Z3376⟩⟩,⟨⟨Z718,(R (R Z4899 u48 48) u112 112),Z7708,Z718⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5959,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2750 u118 118),(R Z6655 u44 44),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3569,Z7119,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,Z7422,(R u65 Z117 65)⟩,⟨(R u116 (R u82 Z1012 82) 116),(R Z5114 u90 90),(R u116 (R u82 Z1012 82) 116),(R u116 (R u82 Z1012 82) 116)⟩,⟨Z1990,Z6140,Z1990,Z1990⟩,⟨(R (R Z3097 u44 44) u52 52),(R (R Z6801 u44 44) u88 88),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z309 15),Z4232,(R Z7524 u88 88),(R u15 Z309 15)⟩,⟨Z1292,Z5432,Z1292,Z1292⟩,⟨(R u106 Z2182 106),(R Z6378 u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3248 127),Z6895,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4770 u90 90),(R Z7641 u118 118),(R u79 Z551 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5647 u48 48) u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2511 49),Z6544,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3432,(R Z7020 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z743 79),(R Z4926 u76 76),Z7742,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5990,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2847 127),(R Z6696 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3616,Z7148,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z173,Z3862,(R Z7448 u44 44),Z173⟩,⟨(R u86 Z1110 86),Z5169,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2028,Z6168,Z2028,Z2028⟩,⟨(R u63 Z3128 63),(R Z6824 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z365,(R Z4420 u90 90),(R Z7546 u88 88),Z365⟩,⟨Z1349,Z5486,Z1349,Z1349⟩,⟨Z2236,Z6410,Z2236,Z2236⟩,⟨(R u63 Z3265 63),(R Z6941 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4811,(R Z7662 u44 44),(R u15 Z622 15)⟩,⟨Z1497,Z5740,Z1497,Z1497⟩,⟨(R u49 Z2607 49),Z6579,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3465,(R Z7077 u44 44),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4968 u76 76) u90 90),(R Z7780 u118 118),(R u15 Z760 15)⟩,⟨Z1809,(R Z6023 u118 118),Z1809,Z1809⟩,⟨Z2912,(R Z6726 u44 44),Z2912,Z2912⟩,⟨Z3654,(R Z7307 u88 88),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R (R Z7315 u44 44) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R (R Z4978 u76 76) u90 90),Z7793,(R u79 Z786 79)⟩,⟨Z1817,Z6031,Z1817,Z1817⟩,⟨(R u113 Z2940 113),Z6733,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3873,(R Z7456 u44 44),(R (R Z192 u76 76) u100 100)⟩,⟨Z1133,(R (R Z5188 u48 48) u112 112),Z1133,Z1133⟩,⟨Z2040,Z6246,Z2040,Z2040⟩,⟨(R u127 Z3154 127),Z6830,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z375,Z4460,(R (R Z7552 u44 44) u88 88),Z375⟩,⟨Z1362,(R (R Z5504 u48 48) u112 112),Z1362,Z1362⟩,⟨(R u106 Z2271 106),Z6436,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u63 Z3273 63),(R Z6950 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4818 u90 90),(R Z7668 u44 44),(R u79 Z646 79)⟩,⟨Z1504,Z5750,Z1504,Z1504⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6587,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3503,(R Z7085 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,Z7346,(R u65 Z32 65)⟩,⟨Z948,(R (R (R Z5032 u48 48) u76 76) u112 112),Z7829,Z948⟩,⟨Z1897,(R Z6082 u44 44),Z1897,Z1897⟩,⟨(R Z2991 u42 42),Z6767,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3993 u90 90),(R Z7491 u88 88),(R u65 Z237 65)⟩,⟨Z1199,(R (R Z5243 u48 48) u112 112),Z1199,Z1199⟩,⟨(R u106 Z2113 106),(R Z6294 u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3200,(R Z6854 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4716 u48 48) u112 112),Z7574,(R u1 Z414 1)⟩,⟨Z1397,(R Z5534 u90 90),Z1397,Z1397⟩,⟨Z2343,(R Z6487 u118 118),Z2343,Z2343⟩,⟨Z3326,Z6975,Z3326,Z3326⟩⟩,⟨⟨Z692,(R (R Z4855 u48 48) u112 112),Z7690,Z692⟩,⟨Z1542,Z5868,Z1542,Z1542⟩,⟨Z2700,Z6631,Z2700,Z2700⟩,⟨Z3547,Z7107,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3765,(R Z7397 u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨Z978,Z5091,Z978,Z978⟩,⟨(R u102 Z1963 102),Z6120,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z3056 127),(R Z6788 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4140,(R Z7511 u88 88),(R u86 Z287 86)⟩,⟨Z1273,(R (R Z5307 u48 48) u112 112),Z1273,Z1273⟩,⟨(R u106 Z2171 106),(R Z6350 u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3229 u118 118),(R (R Z6876 u44 44) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R Z483 u42 42),Z4751,Z7617,(R Z483 u42 42)⟩,⟨Z1413,(R Z5585 u90 90),Z1413,Z1413⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6519,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3394,Z7000,Z3394,Z3394⟩⟩,⟨⟨Z723,(R Z4904 u76 76),(R Z7723 u44 44),Z723⟩,⟨Z1630,Z5971,Z1630,Z1630⟩,⟨(R (R Z2778 u22 22) u38 38),Z6671,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3579,Z7124,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R Z7429 u44 44),(R u65 Z129 65)⟩,⟨(R Z1046 u22 22),Z5127,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2007,(R Z6150 u44 44),Z2007,Z2007⟩,⟨(R u116 Z3108 116),Z6807,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4355 u48 48) u112 112),(R Z7530 u88 88),(R u79 Z335 79)⟩,⟨Z1301,Z5443,Z1301,Z1301⟩,⟨(R u106 Z2187 106),(R Z6386 u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3253 127),(R Z6918 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z567,Z4781,(R Z7647 u44 44),Z567⟩,⟨Z1469,Z5660,Z1469,Z1469⟩,⟨(R u113 Z2530 113),(R Z6552 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3439,(R (R Z7029 u44 44) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z748 79),(R Z4935 u76 76),(R Z7752 u118 118),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6000,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2859,(R Z6712 u118 118),Z2859,Z2859⟩,⟨Z3632,(R Z7156 u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3682,Z7331,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4988 u76 76),Z7804,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1831 36),(R Z6046 u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2952 113),Z6737,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3878,Z7464,(R u1 Z199 1)⟩,⟨Z1167,Z5209,Z1167,Z1167⟩,⟨(R u102 Z2060 102),Z6254,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3165 127),(R Z6834 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z383,Z4508,(R (R Z7557 u44 44) u88 88),Z383⟩,⟨Z1371,Z5508,Z1371,Z1371⟩,⟨Z2303,Z6452,Z2303,Z2303⟩,⟨(R u127 Z3295 127),(R Z6955 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4825 u90 90),(R Z7673 u44 44),(R u79 Z657 79)⟩,⟨Z1512,Z5831,Z1512,Z1512⟩,⟨(R u113 Z2634 113),Z6599,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3512,(R Z7089 u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,Z7361,(R u1 Z37 1)⟩,⟨Z952,(R Z5046 u76 76),(R (R Z7848 u44 44) u118 118),Z952⟩,⟨(R u102 Z1905 102),(R Z6094 u118 118),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z3013 u90 90) u114 114),Z6772,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨Z247,(R (R Z4036 u48 48) u112 112),(R Z7497 u88 88),Z247⟩,⟨(R Z1203 u22 22),(R (R Z5254 u48 48) u112 112),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2121,Z6306,Z2121,Z2121⟩,⟨Z3209,(R Z6861 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z434 65),(R Z4733 u76 76),(R Z7583 u44 44),(R u65 Z434 65)⟩,⟨Z1401,(R Z5540 u90 90),Z1401,Z1401⟩,⟨Z2348,Z6494,Z2348,Z2348⟩,⟨Z3352,(R Z6980 u118 118),Z3352,Z3352⟩⟩,⟨⟨Z703,(R (R Z4879 u48 48) u112 112),Z7696,Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5899 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2707 49),Z6639,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3557,Z7111,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R Z7403 u88 88),(R u1 Z89 1)⟩,⟨(R u82 Z999 82),Z5101,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u102 Z1972 102),Z6128,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u127 Z3063 127),(R Z6794 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4175 u48 48) u112 112),(R Z7516 u88 88),(R u102 Z291 102)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5418 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u106 Z2175 106),(R Z6358 u88 88),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u63 Z3235 63),(R Z6883 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4757,(R Z7632 u118 118),(R (R Z506 u76 76) u90 90)⟩,⟨Z1427,(R (R Z5604 u48 48) u112 112),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6532,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3403,(R Z7007 u118 118),Z3403,Z3403⟩⟩,⟨⟨(R u15 Z731 15),(R Z4910 u76 76),Z7729,(R u15 Z731 15)⟩,⟨(R Z1654 u88 88),Z5978,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 Z2815 63),(R Z6676 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3593,(R Z7132 u44 44),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z146,Z3848,Z7434,Z146⟩,⟨(R u86 Z1053 86),Z5140,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2015,Z6156,Z2015,Z2015⟩,⟨Z3113,Z6817,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z344 79),(R Z4372 u90 90),(R (R Z7537 u88 88) u118 118),(R u79 Z344 79)⟩,⟨(R Z1310 u18 18),Z5453,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2212 u44 44),(R Z6398 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3257 127),(R Z6927 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z586,Z4800,Z7652,Z586⟩,⟨Z1479,(R (R Z5698 u48 48) u112 112),Z1479,Z1479⟩,⟨(R u113 Z2535 113),(R Z6563 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3454,(R Z7054 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z752 79),(R Z4955 u76 76),(R (R Z7761 u44 44) u118 118),(R u79 Z752 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6008,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2880 u52 52),(R Z6717 u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3639,(R (R Z7165 u44 44) u118 118),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,Z7336,(R u65 Z20 65)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R Z5001 u76 76),Z7814,(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6056,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u113 Z2958 113),Z6741,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3882,Z7475,(R u1 Z212 1)⟩,⟨(R Z1180 u88 88),Z5219,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2083,Z6271,Z2083,Z2083⟩,⟨Z3182,Z6839,Z3182,Z3182⟩⟩,⟨⟨(R Z400 u88 88),Z4628,(R Z7563 u88 88),(R Z400 u88 88)⟩,⟨Z1388,(R Z5515 u90 90),Z1388,Z1388⟩,⟨Z2319,Z6460,Z2319,Z2319⟩,⟨Z3317,Z6961,Z3317,Z3317⟩⟩,⟨⟨Z669,Z4835,(R Z7678 u44 44),Z669⟩,⟨(R Z1526 u22 22),(R (R Z5853 u48 48) u112 112),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u116 Z2680 116),(R Z6610 u44 44),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3524,(R Z7094 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,Z7373,(R u1 Z44 1)⟩,⟨(R Z964 u81 81),(R (R (R Z5053 u48 48) u76 76) u112 112),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1923,Z6100,Z1923,Z1923⟩,⟨(R u63 Z3024 63),Z6778,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4072 u76 76),(R Z7502 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨Z1235,(R (R Z5264 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u106 Z2163 106),Z6326,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3216,Z6865,Z3216,Z3216⟩⟩,⟨⟨(R u65 Z446 65),(R Z4738 u76 76),Z7593,(R u65 Z446 65)⟩,⟨Z1405,(R Z5565 u90 90),Z1405,Z1405⟩,⟨(R (R Z2373 u38 38) u42 42),Z6500,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3372,Z6986,Z3372,Z3372⟩⟩,⟨⟨Z714,Z4896,(R Z7703 u118 118),Z714⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5954,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2743 113),Z6651,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3563,(R Z7116 u118 118),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R (R Z7409 u88 88) u118 118),(R u1 Z104 1)⟩,⟨(R u116 Z1006 116),(R Z5110 u90 90),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6135,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R Z3094 u44 44),(R Z6798 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4200 u90 90),(R Z7521 u88 88),(R u15 Z302 15)⟩,⟨(R Z1287 u81 81),(R Z5428 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u106 Z2179 106),(R Z6364 u88 88),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3242 63),Z6890,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4766,Z7636,(R u15 Z524 15)⟩,⟨(R Z1442 u90 90),(R (R Z5628 u48 48) u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6538,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3417,Z7016,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z737 15),(R Z4922 u76 76),(R Z7739 u118 118),(R u15 Z737 15)⟩,⟨Z1659,Z5985,Z1659,Z1659⟩,⟨(R u127 Z2840 127),(R Z6686 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3613,(R Z7143 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3859,Z7445,(R u36 Z160 36)⟩,⟨(R Z1075 u81 81),Z5146,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2024,Z6165,Z2024,Z2024⟩,⟨Z3120,Z6821,Z3120,Z3120⟩⟩,⟨⟨Z356,(R (R (R Z4408 u48 48) u90 90) u112 112),(R Z7542 u88 88),Z356⟩,⟨Z1343,Z5462,Z1343,Z1343⟩,⟨Z2224,Z6404,Z2224,Z2224⟩,⟨(R u127 Z3261 127),Z6934,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4808,(R Z7658 u118 118),(R Z590 u44 44)⟩,⟨Z1494,(R (R Z5728 u48 48) u112 112),Z1494,Z1494⟩,⟨(R u49 Z2547 49),Z6568,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,Z7070,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z757 79),(R Z4965 u76 76),(R Z7768 u118 118),(R u79 Z757 79)⟩,⟨Z1783,Z6015,Z1783,Z1783⟩,⟨(R u116 Z2891 116),Z6723,(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3645,(R Z7172 u118 118),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3699,(R Z7341 u118 118),(R u65 Z25 65)⟩,⟨Z937,(R Z5009 u76 76),(R Z7823 u44 44),Z937⟩,⟨(R Z1892 u38 38),Z6068,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2986 u42 42),(R Z6746 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z226 65),Z3886,(R Z7484 u118 118),(R u65 Z226 65)⟩,⟨Z1189,(R (R (R Z5231 u48 48) u90 90) u112 112),Z1189,Z1189⟩,⟨(R Z2107 u42 42),Z6280,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3195,(R Z6846 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R Z404 u88 88),Z4684,Z7570,(R Z404 u88 88)⟩,⟨Z1393,(R Z5520 u90 90),Z1393,Z1393⟩,⟨Z2329,(R Z6474 u44 44),Z2329,Z2329⟩,⟨Z3321,Z6971,Z3321,Z3321⟩⟩,⟨⟨Z688,(R (R Z4845 u48 48) u112 112),Z7684,Z688⟩,⟨(R u86 Z1535 86),(R (R Z5859 u48 48) u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u116 (R Z2695 u114 114) 116),(R Z6623 u118 118),(R u116 (R Z2695 u114 114) 116),(R u116 (R Z2695 u114 114) 116)⟩,⟨Z3540,Z7100,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R Z7388 u44 44),(R u65 Z65 65)⟩,⟨(R Z969 u81 81),Z5062,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1955 102),Z6112,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z3045 127),Z6783,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4100 u76 76),(R Z7506 u88 88),(R u86 Z276 86)⟩,⟨Z1242,(R (R Z5288 u48 48) u112 112),Z1242,Z1242⟩,⟨(R u106 Z2167 106),(R Z6342 u118 118),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3225 u118 118),Z6870,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z459,(R (R (R Z4747 u48 48) u76 76) u112 112),(R Z7603 u118 118),Z459⟩,⟨Z1409,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1409,Z1409⟩,⟨(R u106 Z2381 106),(R Z6514 u44 44),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3378,Z6991,Z3378,Z3378⟩⟩,⟨⟨Z719,(R (R Z4900 u48 48) u112 112),(R Z7713 u44 44),Z719⟩,⟨Z1606,Z5960,Z1606,Z1606⟩,⟨(R Z2774 u38 38),Z6659,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3572,Z7120,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,Z7424,(R u65 Z118 65)⟩,⟨(R u116 Z1016 116),Z5116,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2001,Z6143,Z2001,Z2001⟩,⟨(R u116 Z3099 116),(R Z6802 u88 88),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4316 u90 90),(R Z7525 u88 88),(R u15 Z320 15)⟩,⟨Z1294,(R (R Z5439 u48 48) u112 112),Z1294,Z1294⟩,⟨(R u106 Z2183 106),(R Z6380 u88 88),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u127 Z3249 127),(R Z6896 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4771,Z7642,(R u79 Z555 79)⟩,⟨Z1447,(R (R Z5648 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2513 49),Z6546,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3433,Z7021,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z744 79),(R Z4929 u76 76),(R Z7743 u44 44),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5991,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2849 127),Z6699,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3617,Z7151,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z179,Z3863,Z7449,Z179⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z5179 u48 48) u112 112),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2029,Z6234,Z2029,Z2029⟩,⟨(R u63 Z3140 63),Z6825,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z366,Z4424,(R (R Z7547 u44 44) u88 88),Z366⟩,⟨Z1350,(R (R Z5495 u48 48) u112 112),Z1350,Z1350⟩,⟨Z2237,Z6412,Z2237,Z2237⟩,⟨(R u63 Z3266 63),Z6945,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4812,Z7663,(R u15 Z631 15)⟩,⟨Z1499,(R (R Z5743 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2609 49),Z6580,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3467,Z7081,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4973 u76 76) u90 90),Z7781,(R u15 Z761 15)⟩,⟨(R Z1812 u100 100),(R Z6024 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2920 49),Z6727,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3656,(R Z7308 u88 88),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R Z7316 u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z787 79),(R Z4980 u76 76),(R Z7796 u118 118),(R u79 Z787 79)⟩,⟨(R u36 Z1819 36),Z6032,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2943 113),(R Z6734 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3874,Z7457,(R (R Z193 u76 76) u100 100)⟩,⟨Z1142,(R (R Z5189 u48 48) u112 112),Z1142,Z1142⟩,⟨(R u36 Z2049 36),Z6248,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3162 127),Z6831,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z376,Z4464,(R Z7553 u88 88),Z376⟩,⟨Z1364,(R (R Z5505 u48 48) u112 112),Z1364,Z1364⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6442 u118 118),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3291 127),(R Z6951 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4821 u90 90),Z7669,(R u79 Z647 79)⟩,⟨Z1506,Z5751,Z1506,Z1506⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6588,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3505,(R Z7086 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3716,Z7355,(R (R u65 Z34 65) u81 81)⟩,⟨Z949,(R Z5035 u76 76),(R Z7832 u118 118),Z949⟩,⟨(R u102 Z1899 102),(R Z6083 u44 44),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u106 Z2994 106),Z6768,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3996 u90 90),(R Z7494 u88 88),(R u65 Z238 65)⟩,⟨Z1200,Z5245,Z1200,Z1200⟩,⟨(R u106 Z2115 106),Z6298,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3201,Z6855,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4720 u48 48) u112 112),Z7577,(R u1 Z415 1)⟩,⟨Z1398,(R Z5536 u90 90),Z1398,Z1398⟩,⟨Z2344,(R Z6488 u118 118),Z2344,Z2344⟩,⟨Z3327,Z6976,Z3327,Z3327⟩⟩,⟨⟨Z694,Z4856,Z7691,Z694⟩,⟨(R u86 Z1546 86),(R (R Z5869 u48 48) u112 112),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2701 49),(R Z6634 u44 44),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3550,Z7108,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,(R Z7399 u88 88),(R u65 Z70 65)⟩,⟨Z987,(R (R Z5098 u48 48) u112 112),Z987,Z987⟩,⟨(R u102 Z1965 102),Z6122,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z3057 127),Z6789,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4144,(R Z7512 u88 88),(R u102 Z288 102)⟩,⟨Z1274,(R (R Z5308 u48 48) u112 112),Z1274,Z1274⟩,⟨(R u106 Z2172 106),(R Z6352 u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3232 63),(R Z6877 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4753,(R (R Z7625 u44 44) u118 118),(R Z484 u42 42)⟩,⟨Z1414,Z5587,Z1414,Z1414⟩,⟨(R u106 Z2393 106),(R Z6526 u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3395,Z7002,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4907 u76 76) u90 90),(R (R Z7725 u44 44) u118 118),(R u15 Z727 15)⟩,⟨Z1631,Z5972,Z1631,Z1631⟩,⟨(R (R Z2779 u22 22) u38 38),Z6672,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3585,(R Z7126 u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,Z7430,(R u65 Z130 65)⟩,⟨(R Z1048 u22 22),(R (R Z5134 u48 48) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2009,(R Z6151 u44 44),Z2009,Z2009⟩,⟨Z3109,(R Z6813 u44 44),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4356 u48 48) u112 112),(R Z7532 u88 88),(R u79 Z340 79)⟩,⟨Z1304,(R (R Z5450 u48 48) u112 112),Z1304,Z1304⟩,⟨(R u106 Z2188 106),(R Z6387 u88 88),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u127 Z3254 127),Z6920,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z577,Z4782,Z7648,Z577⟩,⟨Z1470,Z5662,Z1470,Z1470⟩,⟨(R u113 Z2531 113),Z6555,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3445,(R Z7032 u118 118),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z749 79),(R Z4936 u76 76),Z7753,(R u79 Z749 79)⟩,⟨Z1712,Z6003,Z1712,Z1712⟩,⟨Z2863,Z6713,Z2863,Z2863⟩,⟨Z3633,Z7157,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3683,Z7332,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4989 u76 76),Z7807,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z6050,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u113 Z2953 113),Z6738,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R Z7466 u118 118),(R u1 Z200 1)⟩,⟨(R Z1176 u88 88),Z5210,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2066,Z6255,Z2066,Z2066⟩,⟨(R u127 Z3166 127),Z6835,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z392,Z4512,(R (R (R Z7559 u44 44) u88 88) u118 118),Z392⟩,⟨Z1375,(R Z5509 u90 90),Z1375,Z1375⟩,⟨Z2304,Z6454,Z2304,Z2304⟩,⟨(R u127 Z3297 127),(R (R Z6957 u88 88) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4827,Z7674,(R u79 Z658 79)⟩,⟨Z1513,(R (R Z5832 u48 48) u112 112),Z1513,Z1513⟩,⟨(R u113 Z2635 113),Z6600,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,(R (R Z7090 u44 44) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R Z7365 u44 44),(R u1 Z39 1)⟩,⟨Z960,(R (R (R Z5047 u48 48) u76 76) u112 112),(R Z7851 u118 118),Z960⟩,⟨(R u102 Z1906 102),(R Z6095 u118 118),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3018,(R Z6774 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z258,Z4040,(R (R Z7499 u88 88) u118 118),Z258⟩,⟨(R Z1204 u22 22),Z5257,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2125,Z6310,Z2125,Z2125⟩,⟨Z3210,Z6862,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z437 65),(R Z4734 u76 76),Z7587,(R u65 Z437 65)⟩,⟨Z1402,(R Z5541 u90 90),Z1402,Z1402⟩,⟨Z2358,Z6495,Z2358,Z2358⟩,⟨Z3353,Z6981,Z3353,Z3353⟩⟩,⟨⟨Z707,(R (R Z4890 u48 48) u112 112),Z7697,Z707⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5915,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),Z6640,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3559,Z7112,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R Z7404 u88 88),(R u1 Z91 1)⟩,⟨(R u116 (R u82 Z1000 82) 116),(R Z5102 u90 90),(R u116 (R u82 Z1000 82) 116),(R u116 (R u82 Z1000 82) 116)⟩,⟨(R (R u102 Z1973 102) u118 118),Z6130,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z3071,(R Z6795 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4176 u48 48) u112 112),(R (R Z7517 u44 44) u88 88),(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5419 u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u106 Z2176 106),(R Z6360 u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u63 Z3237 63),(R Z6887 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z512,Z4760,Z7633,Z512⟩,⟨Z1429,Z5605,Z1429,Z1429⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6534,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3412,Z7008,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4917 u48 48) u76 76) u112 112),Z7733,(R u15 Z732 15)⟩,⟨Z1655,Z5980,Z1655,Z1655⟩,⟨(R u63 Z2826 63),(R (R Z6681 u44 44) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3595,(R Z7135 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3849,Z7435,(R u36 Z150 36)⟩,⟨(R u86 Z1057 86),Z5142,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2016,(R Z6162 u118 118),Z2016,Z2016⟩,⟨(R u116 Z3114 116),Z6818,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4376 u90 90),(R Z7538 u88 88),(R u79 Z346 79)⟩,⟨Z1311,Z5458,Z1311,Z1311⟩,⟨(R Z2214 u44 44),(R Z6399 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3258 127),Z6928,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4801,Z7653,(R Z587 u44 44)⟩,⟨Z1480,(R (R Z5702 u48 48) u112 112),Z1480,Z1480⟩,⟨(R u113 Z2537 113),(R Z6564 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,Z7056,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4962 u48 48) u76 76) u112 112),(R Z7762 u44 44),(R u79 Z753 79)⟩,⟨Z1765,(R Z6010 u44 44),Z1765,Z1765⟩,⟨(R Z2882 u52 52),Z6719,(R Z2882 u52 52),(R Z2882 u52 52)⟩,⟨Z3641,(R Z7166 u44 44),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,Z7337,(R u65 Z21 65)⟩,⟨Z917,(R Z5006 u76 76),(R Z7818 u44 44),Z917⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6058,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2961,Z6742,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z213 1),Z3883,Z7478,(R u1 Z213 1)⟩,⟨Z1181,Z5221,Z1181,Z1181⟩,⟨Z2096,(R Z6274 u44 44),Z2096,Z2096⟩,⟨Z3188,Z6841,Z3188,Z3188⟩⟩,⟨⟨Z401,(R (R Z4636 u48 48) u112 112),(R (R Z7566 u88 88) u118 118),Z401⟩,⟨Z1389,(R (R (R Z5517 u48 48) u90 90) u112 112),Z1389,Z1389⟩,⟨Z2326,Z6464,Z2326,Z2326⟩,⟨Z3318,Z6964,Z3318,Z3318⟩⟩,⟨⟨Z671,Z4836,(R (R Z7680 u44 44) u118 118),Z671⟩,⟨(R u86 Z1528 86),Z5856,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u116 Z2682 116),(R Z6611 u44 44),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3525,Z7095,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R Z7378 u44 44),(R u65 Z62 65)⟩,⟨(R Z965 u81 81),(R Z5054 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1951 102),Z6106,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z3025 63),(R Z6779 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4076 u76 76),(R Z7503 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨Z1236,Z5265,Z1236,Z1236⟩,⟨(R u106 Z2164 106),(R Z6330 u44 44),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3219,(R Z6867 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z449 65),(R Z4739 u76 76),(R Z7595 u118 118),(R u65 Z449 65)⟩,⟨Z1406,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1406,Z1406⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),Z6502,(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,⟨Z3373,(R Z6987 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z715,Z4897,Z7704,Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5955,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),Z6652,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3564,Z7117,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R Z7410 u88 88),(R u65 Z115 65)⟩,⟨(R u82 Z1010 82),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6799 u88 88),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z305 15),Z4204,(R Z7522 u88 88),(R u15 Z305 15)⟩,⟨Z1289,(R Z5430 u90 90),Z1289,Z1289⟩,⟨(R u106 Z2180 106),(R Z6370 u88 88),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3244 63),Z6893,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4767,(R Z7638 u44 44),(R u15 Z531 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5639 u48 48) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6539,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3418,(R Z7017 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4923 u76 76) u90 90),Z7740,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5986,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2841 127),(R Z6687 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3614,Z7144,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3860,Z7446,(R u36 Z161 36)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5147,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2025,Z6166,Z2025,Z2025⟩,⟨Z3124,Z6822,Z3124,Z3124⟩⟩,⟨⟨Z359,(R Z4412 u90 90),(R (R Z7544 u88 88) u118 118),Z359⟩,⟨Z1344,Z5463,Z1344,Z1344⟩,⟨Z2229,Z6406,Z2229,Z2229⟩,⟨(R u127 Z3263 127),Z6938,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4809 u48 48) u112 112),Z7659,(R Z591 u44 44)⟩,⟨Z1495,Z5730,Z1495,Z1495⟩,⟨(R u49 Z2549 49),Z6575,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3462,Z7072,Z3462,Z3462⟩⟩,⟨⟨Z758,(R (R Z4966 u76 76) u90 90),(R Z7771 u44 44),Z758⟩,⟨Z1791,Z6016,Z1791,Z1791⟩,⟨(R u116 Z2902 116),Z6724,(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3647,Z7295,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,Z7342,(R u65 Z27 65)⟩,⟨Z938,(R Z5010 u76 76),(R (R Z7825 u44 44) u118 118),Z938⟩,⟨(R Z1893 u38 38),Z6071,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2987,Z6747,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z227 65),Z3922,Z7485,(R u65 Z227 65)⟩,⟨Z1190,(R Z5232 u90 90),Z1190,Z1190⟩,⟨(R Z2108 u42 42),(R Z6286 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3196,Z6847,Z3196,Z3196⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4696 u48 48) u112 112),Z7571,(R Z405 u88 88)⟩,⟨Z1394,(R Z5521 u90 90),Z1394,Z1394⟩,⟨Z2331,(R Z6475 u44 44),Z2331,Z2331⟩,⟨Z3323,Z6972,Z3323,Z3323⟩⟩,⟨⟨Z689,Z4846,(R Z7687 u118 118),Z689⟩,⟨Z1536,(R (R Z5863 u48 48) u112 112),Z1536,Z1536⟩,⟨(R u116 (R (R Z2696 u100 100) u114 114) 116),(R Z6624 u118 118),(R u116 (R (R Z2696 u100 100) u114 114) 116),(R u116 (R (R Z2696 u100 100) u114 114) 116)⟩,⟨Z3542,(R Z7102 u44 44),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3747,(R (R Z7390 u44 44) u118 118),(R u65 Z66 65)⟩,⟨Z970,(R (R Z5069 u48 48) u112 112),Z970,Z970⟩,⟨(R u102 Z1957 102),(R Z6114 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z3049 127),Z6785,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z4108 u48 48) u76 76) u112 112),(R (R Z7507 u44 44) u88 88),(R u86 Z281 86)⟩,⟨Z1256,(R (R Z5299 u48 48) u112 112),Z1256,Z1256⟩,⟨(R u106 Z2168 106),(R Z6343 u118 118),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3226,(R Z6872 u118 118),Z3226,Z3226⟩⟩,⟨⟨Z471,(R Z4748 u76 76),Z7604,Z471⟩,⟨Z1410,(R (R (R Z5581 u48 48) u90 90) u112 112),Z1410,Z1410⟩,⟨(R u102 Z2382 102),(R Z6515 u44 44),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3380,Z6994,Z3380,Z3380⟩⟩,⟨⟨Z720,Z4901,Z7714,Z720⟩,⟨Z1617,Z5966,Z1617,Z1617⟩,⟨(R Z2775 u22 22),Z6660,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3574,Z7121,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,Z7426,(R u65 Z126 65)⟩,⟨Z1023,(R (R Z5123 u48 48) u112 112),Z1023,Z1023⟩,⟨Z2002,Z6144,Z2002,Z2002⟩,⟨Z3100,(R (R Z6804 u88 88) u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z328 79),Z4320,(R (R Z7526 u44 44) u88 88),(R u79 Z328 79)⟩,⟨Z1295,Z5440,Z1295,Z1295⟩,⟨(R u106 Z2184 106),(R (R Z6382 u44 44) u88 88),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u127 Z3250 127),Z6897,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4772,Z7643,(R u79 Z556 79)⟩,⟨Z1452,(R (R Z5649 u48 48) u112 112),Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z6547,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,Z7023,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z745 79),(R Z4931 u76 76),(R Z7746 u118 118),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5992,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2850 127),Z6700,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3618,Z7152,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3864,(R Z7451 u118 118),(R Z188 u76 76)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5180,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2030,(R Z6238 u88 88),Z2030,Z2030⟩,⟨(R u127 Z3151 127),(R Z6827 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z369,Z4440,(R Z7548 u88 88),Z369⟩,⟨Z1351,Z5496,Z1351,Z1351⟩,⟨Z2238,Z6416,Z2238,Z2238⟩,⟨(R u63 Z3268 63),(R Z6947 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4813 u90 90),(R Z7665 u118 118),(R u15 Z634 15)⟩,⟨Z1500,(R (R Z5747 u48 48) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2610 49),(R Z6582 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R Z7082 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),(R (R Z7789 u44 44) u118 118),(R u15 Z763 15)⟩,⟨(R Z1813 u100 100),Z6027,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2921 49),(R Z6729 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3660,(R Z7309 u88 88),Z3660,Z3660⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33117 ok33117)
