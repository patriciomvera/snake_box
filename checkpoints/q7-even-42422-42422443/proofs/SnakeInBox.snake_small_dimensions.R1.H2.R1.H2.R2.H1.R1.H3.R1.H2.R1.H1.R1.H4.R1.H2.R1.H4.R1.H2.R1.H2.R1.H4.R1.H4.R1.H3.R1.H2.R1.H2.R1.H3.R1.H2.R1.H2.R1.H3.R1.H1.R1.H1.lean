import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s33145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 909828284765110284) (lf 57349)) (node (lf 100617059377319) (lf 6346382602065745772560) (lf 846777890384609336) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 1008923977160769600) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091627) (lf 1062972119552196658) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11342520453) (lf 3309933) (lf 828743702276407316) (lf 11342520453)) (node (lf 7449468967) (lf 1117015862554853392) (lf 8117459212916736180292) (lf 7449468967)) (node (lf 63228026200147) (lf 1004393985495842824) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135043461982863588) (lf 1004418178912763974) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 123156242333724) (lf 972875381952888868) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1116988376374771758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885015) (lf 129749620613132) (lf 16711885015) (lf 16711885015)) (node (lf 68726792364093) (lf 122610311299164) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280084) (lf 123158390063162) (lf 882796791798988838) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 9298239971626505338924) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 6980100132) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 846751502105542664) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3342667) (lf 1062957271447273484) (lf 1597579)) (node (lf 12349415560) (lf 1134999474738790416) (lf 891813888269008952) (lf 12349415560)) (node (lf 12175256455500754599946) (lf 9298122896727891165262) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211023) (lf 1099000916973879352) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 3441021) (lf 8117450179329202356244) (lf 13624500363)) (node (lf 4362444817) (lf 1008900885000323100) (lf 9002983993249698086980) (lf 4362444817)) (node (lf 1089990970752647314) (lf 122604673957896) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 111057050402890) (lf 16577781943) (lf 16577781943))) (node (node (lf 1761431) (lf 131952670957680) (lf 882808885621522468) (lf 1761431)) (node (lf 8120705081) (lf 123158188589120) (lf 8120705081) (lf 8120705081)) (node (lf 8191345281055680184474) (lf 1004413777510744084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527069) (lf 801715503818178568) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990895282853224596) (lf 1135012670153392192) (lf 8117414162626811232298) (lf 990895282853224596)) (node (lf 1135012671898615964) (lf 1008919577906233390) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7852564549) (lf 105014501179430) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 1062924286098735112) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3408215) (lf 801722100888141844) (lf 13221568645)) (node (lf 8633913991695816810658) (lf 8043564121643404345360) (lf 972878681561825336) (lf 8633913991695816810658)) (node (lf 14765605060) (lf 1117024657037197396) (lf 14765605060) (lf 14765605060)) (node (lf 7584194665) (lf 1062952873400983612) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745239183) (lf 878301992559493136) (lf 945837292588253204) (lf 11745239183)) (node (lf 1089973376620322978) (lf 8043708243428550230044) (lf 1098993765584617552) (lf 1089973376620322978)) (node (lf 48933972254741) (lf 6375637004) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775554745) (lf 122609640030288) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14563844233) (lf 1135001675037114412) (lf 1098986069003108388) (lf 14563844233)) (node (lf 94905178124558541550665754) (lf 131956429095024) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 105014500835364) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 666607518621007880) (lf 2105591) (lf 2105591))) (node (node (lf 1826971) (lf 15033720916) (lf 8707691962986127622194) (lf 1826971)) (node (lf 1153027620231151800) (lf 1080963973643927606) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 882810541734133802) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 93461307228172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 9002776801278559600660) (lf 13355901063)) (node (lf 7315234853) (lf 9150449830861283524624) (lf 9002920938456868274236) (lf 7315234853)) (node (lf 131405532717199) (lf 9298276037806919712880) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 1004423676336767044) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970662170760) (lf 1135014318145765392) (lf 91266444738596) (lf 87970662170760)) (node (lf 7852236857) (lf 864785697729937452) (lf 9003002018643323879512) (lf 7852236857)) (node (lf 119311441748167) (lf 108858027065356) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 1004423677276291154) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 927841589735833654) (lf 118754235842596) (lf 6107389979)) (node (lf 35738222026781) (lf 9150449846254446313516) (lf 35738222026781) (lf 35738222026781)) (node (lf 9445746397716005191840) (lf 111063492804644) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067569) (lf 7231925392399170682888) (lf 8658067569) (lf 8658067569))) (node (node (lf 1843361) (lf 1080983768276009050) (lf 9002902918560800620594) (lf 1843361)) (node (lf 11953940565910645915652) (lf 8043744288718243676218) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 1004410480989077554) (lf 15906726091) (lf 15906726091)) (node (lf 3408183) (lf 1062940778772611084) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 90119) (lf 3293509) (lf 1062950674377408524) (lf 90119)) (node (lf 127005875364007) (lf 1008892088101863440) (lf 9002857885863061717048) (lf 127005875364007)) (node (lf 14564237449) (lf 1080987068757049408) (lf 14564237449) (lf 14564237449)) (node (lf 15906726061) (lf 1004406083345154104) (lf 15906726061) (lf 15906726061))) (node (node (lf 1384585) (lf 3277173) (lf 7305757411287486660628) (lf 1384585)) (node (lf 131403384971407) (lf 9298275985030361579536) (lf 9002920942854914785348) (lf 131403384971407)) (node (lf 102158438020456222141603906) (lf 846751503112175624) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138555110105316) (lf 1004423676470984774) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5704425491) (lf 1116999920441557020) (lf 1098976173398310948) (lf 5704425491)) (node (lf 135802102669491) (lf 981884785599922230) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843417) (lf 105013292859412) (lf 1843417) (lf 1843417)) (node (lf 114852675792889672121417788) (lf 1098999263142862940) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386186389) (lf 1135009371618508858) (lf 9002893904764476096550) (lf 103914386186389)) (node (lf 139101174472891) (lf 8855256906177794457646) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925283) (lf 129757338239012) (lf 1925283) (lf 1925283)) (node (lf 3252619) (lf 8707745983091911983112) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 3490127) (lf 6979977228) (lf 1089541)) (node (lf 58827026554891) (lf 774698306382430224) (lf 909828286778523704) (lf 58827026554891)) (node (lf 15772278987) (lf 1080987069696573518) (lf 15772278987) (lf 15772278987)) (node (lf 16175194343) (lf 891817742196850748) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 891794095449096212) (lf 9887580933094851559428)) (node (lf 1369155863667130412) (lf 7084333436405832597532) (lf 9003074065242245660740) (lf 1369155863667130412)) (node (lf 64327403610195) (lf 990866691188293640) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440295513) (lf 1004421477716131914) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14429642887) (lf 878301994438541356) (lf 972880879511109668) (lf 14429642887)) (node (lf 136901614297257) (lf 123159128113230) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810525) (lf 1004418175557320724) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 990866690986311688) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221207) (lf 963883580894396494) (lf 8707746001783609655338) (lf 221207)) (node (lf 516143) (lf 8855401021365870575662) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 1004423674323501094) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 801722100888010764) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3211609) (lf 891794094777729044) (lf 1006706695)) (node (lf 1417261) (lf 9297942718657935556624) (lf 1062950674377801784) (lf 1417261)) (node (lf 15839494340) (lf 9150566962934502342742) (lf 15839494340) (lf 15839494340)) (node (lf 140753663541484) (lf 1004411581708681284) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222791) (lf 878307490117713936) (lf 8707836061681529323540) (lf 11745222791)) (node (lf 4094107699) (lf 123155771981852) (lf 1098997064119550032) (lf 4094107699)) (node (lf 64327672045589) (lf 105014769303564) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641107641) (lf 120959097602128) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14564139169) (lf 864786796906020910) (lf 111057654333476) (lf 14564139169)) (node (lf 138001394393267) (lf 1135039058768003184) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353181) (lf 105015306240036) (lf 16980353181) (lf 16980353181)) (node (lf 2056439) (lf 828737101985251336) (lf 2056439) (lf 2056439))) (node (node (lf 1564815) (lf 138549404860500) (lf 7969840214434912895026) (lf 1564815)) (node (lf 565315) (lf 1080987068085960758) (lf 565315) (lf 565315)) (node (lf 1621361843598311524) (lf 93464864358442) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162407) (lf 107756703219724) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188959098322862084) (lf 3309923) (lf 7305712375291212873748) (lf 1188959098322862084)) (node (lf 33538124849165) (lf 8043708236831480463376) (lf 1062952873400860732) (lf 33538124849165)) (node (lf 1071978770998050958) (lf 105015977697340) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 122608700686404) (lf 16846315699) (lf 16846315699))) (node (node (lf 10738606216) (lf 783715955829489692) (lf 882798990016725028) (lf 10738606216)) (node (lf 4093943829) (lf 981879288041783340) (lf 1099008059235991656) (lf 4093943829)) (node (lf 8191327264458147414166) (lf 122609103093772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980598971) (lf 1062972121699680338) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 1116999922186387510) (lf 129749620686884) (lf 14698127515)) (node (lf 8389107771) (lf 123156845723692) (lf 8389107771) (lf 8389107771)) (node (lf 876645) (lf 6375997476) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 7969795155348894924808) (lf 8657969217) (lf 8657969217))) (node (node (lf 303139) (lf 131956429054064) (lf 97863514849330) (lf 303139)) (node (lf 15369543813) (lf 1117015865373425722) (lf 15369543813) (lf 15369543813)) (node (lf 16846250155) (lf 105015306485810) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 990885382684229644) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 909830483788398604) (lf 1138821)) (node (lf 8486322021408760414342) (lf 783718703803252752) (lf 7969876246530466807864) (lf 8486322021408760414342)) (node (lf 118760544960648) (lf 9298239982621621616704) (lf 118760544960648) (lf 118760544960648)) (node (lf 139104396091565) (lf 1004413779926663224) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2885787659) (lf 3449251) (lf 8117414150532183326740) (lf 2885787659)) (node (lf 1071961176664260750) (lf 123156577878044) (lf 1098986069003206724) (lf 1071961176664260750)) (node (lf 102158438020456222074355730) (lf 891817738707189768) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 1062958376529264710) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 107213927809068) (lf 909828284765110308) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 864793394311331898) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278219) (lf 1004400583371014164) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 129757338239080) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506840682645) (lf 963877535526600768) (lf 1062940778772955174) (lf 121506840682645)) (node (lf 106115557073053) (lf 7600923345159537033262) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876069) (lf 860285396503117862) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 972852292208951304) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3293521) (lf 118754235842572) (lf 4630585349)) (node (lf 102816082665643) (lf 9150359758868735950864) (lf 990893079265935416) (lf 102816082665643)) (node (lf 129207314800843) (lf 123159664312404) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 103360469008444) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652997286160605188) (lf 3539327) (lf 945837291111841812) (lf 9887652997286160605188)) (node (lf 1466419) (lf 7084387479601361141788) (lf 1098989367538090058) (lf 1466419)) (node (lf 51132995624981) (lf 122604674154504) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528305946681) (lf 111057654505546) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14563860629) (lf 878307491996762156) (lf 1098981670956531748) (lf 14563860629)) (node (lf 16711688377) (lf 136350717116500) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 1004423673115541524) (lf 68725718556701) (lf 68725718556701)) (node (lf 9335178535360133824700) (lf 6567707497755597504520) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319067) (lf 123159128334414) (lf 1062942977796407338) (lf 1319067)) (node (lf 1564847) (lf 1117015864568119342) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 1062954526560845862) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 891794094777597964) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 972858889278357524) (lf 4765048839)) (node (lf 7315234859) (lf 7084387473004291375120) (lf 7748515319844572790844) (lf 7315234859)) (node (lf 61028331806791) (lf 1135030265761988694) (lf 61028331806791) (lf 61028331806791)) (node (lf 17181843692) (lf 107764957970500) (lf 17181843692) (lf 17181843692))) (node (node (lf 1187857) (lf 981874338628845584) (lf 1098959680724336660) (lf 1187857)) (node (lf 4094058533) (lf 1008926173768138780) (lf 134148204068944) (lf 4094058533)) (node (lf 1761367) (lf 105015708942348) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812229816) (lf 6980100176) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320429716) (lf 1080959579020197934) (lf 6979977252) (lf 972878685320429716)) (node (lf 7010609527555859234970) (lf 1008901985585709100) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 105015977410596) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 74772159692808) (lf 2023647) (lf 2023647))) (node (node (lf 4362346525) (lf 123159664943190) (lf 9002857882564526833714) (lf 4362346525)) (node (lf 1614019) (lf 1008911882130030650) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 1062972119015325738) (lf 7449976939) (lf 7449976939)) (node (lf 3326251) (lf 115454224138252) (lf 3326251) (lf 3326251)))) (node (node (node (lf 145136608681988) (lf 3228009) (lf 8707664924895688933396) (lf 145136608681988)) (node (lf 130304812884139) (lf 1080943082922999824) (lf 9002983988851651575868) (lf 130304812884139)) (node (lf 184725470322766) (lf 74773166129160) (lf 184725470322766) (lf 184725470322766)) (node (lf 68727597867093) (lf 1098986069003329604) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570453523) (lf 878304192388087836) (lf 1062942977795899428) (lf 5570453523)) (node (lf 11363716799950966112292) (lf 1135001675372658732) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1777753) (lf 122609640030220) (lf 1777753) (lf 1777753)) (node (lf 16846250171) (lf 1004423677678944344) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 927843788759089210) (lf 7231925408891845099558) (lf 14698111115)) (node (lf 4362575917) (lf 1008923975818592300) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 122609640030244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 6936804508817045258248) (lf 17249050817) (lf 17249050817))) (node (node (lf 1368227) (lf 138553498820732) (lf 9002983983354093436978) (lf 1368227)) (node (lf 12027736546106338197510) (lf 8043708263219759530048) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68726792478765) (lf 1004418177570586674) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522875) (lf 828760191729549324) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 1062952873400696844) (lf 1138823)) (node (lf 12349415590) (lf 92368641097744) (lf 9002893914660080746552) (lf 12349415590)) (node (lf 50033081278475) (lf 1080977167783460942) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906676909) (lf 101162049855544) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 3219847) (lf 7305793440084505690132) (lf 11476787339)) (node (lf 7583686701) (lf 6420241642551826022428) (lf 8707809066472044118084) (lf 7583686701)) (node (lf 133605361344659) (lf 909801897895477256) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130743) (lf 1098987173548294214) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 105564391891008) (lf 990893079265738788) (lf 5838921751)) (node (lf 1515577) (lf 927847087629516864) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 1004406080929234964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719069) (lf 1099008066416705644) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990879889489084564) (lf 1080969474624847936) (lf 1062940778773151782) (lf 990879889489084564)) (node (lf 864795044787617948) (lf 1008911881324724270) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7047258149) (lf 860290894061338662) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 1098953083654373384) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3227987) (lf 129749620686860) (lf 2483200005)) (node (lf 129205167038635) (lf 7084333429808762830864) (lf 7969939296925250109496) (lf 129205167038635)) (node (lf 15906463941) (lf 1117012562409111636) (lf 15906463941) (lf 15906463941)) (node (lf 8855513644349823500462) (lf 972882535489667132) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154239499) (lf 774708755769425936) (lf 1062930883168305172) (lf 3154239499)) (node (lf 133603213631667) (lf 8855301932278463594524) (lf 8117540281008563880010) (lf 133603213631667)) (node (lf 51133264076869) (lf 1098953083654496264) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445950943288) (lf 1098989367538212938) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805747849) (lf 1080958476085461027) (lf 972885277557686308) (lf 10805747849)) (node (lf 33539064487979) (lf 1117010366607327318) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305051) (lf 1062972117538930708) (lf 15101305051) (lf 15101305051)) (node (lf 1007711) (lf 7305577260705321746440) (lf 1007711) (lf 1007711))) (node (node (lf 1826977) (lf 117658683621460) (lf 7748461271151486107698) (lf 1826977)) (node (lf 96718788228421268288241696) (lf 1008911881861595190) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 860285396771553322) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 81370839941132) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3178845) (lf 1098959680723779604) (lf 13355786375)) (node (lf 33538124898317) (lf 864770298930003984) (lf 8707746011679214305340) (lf 33538124898317)) (node (lf 100949364644900102929432590) (lf 1135030266030424154) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 1004418178778546244) (lf 7718199347) (lf 7718199347))) (node (node (lf 5435957261) (lf 1080971122617221136) (lf 882796790993436708) (lf 5435957261)) (node (lf 7852154917) (lf 9298239962830412316700) (lf 9002984000946279481426) (lf 7852154917)) (node (lf 65426780905495) (lf 107764957872140) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 129757338239056) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 1135014320159031342) (lf 990907372917112868) (lf 1269787)) (node (lf 9224227823600260169882) (lf 8855274919476792344620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 122608700391460) (lf 1827031) (lf 1827031)) (node (lf 1827007) (lf 8707610875103090622472) (lf 1827007) (lf 1827007))) (node (node (lf 12953329821) (lf 1135024764781297750) (lf 8707746006181656166450) (lf 12953329821)) (node (lf 1613893) (lf 1008919578711539770) (lf 1613893) (lf 1613893)) (node (lf 8255266891) (lf 846774592856358962) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 129749620129804) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9731907717) (lf 3178861) (lf 7305739396888977145876) (lf 9731907717)) (node (lf 129754989961386) (lf 8855401004873196158992) (lf 1062952873401057340) (lf 129754989961386)) (node (lf 184725470322704) (lf 1004384089891045384) (lf 184725470322704) (lf 184725470322704)) (node (lf 112434676557187077582389332) (lf 1004413780866187334) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161191059) (lf 107212853379100) (lf 882803388063301668) (lf 14161191059)) (node (lf 31339772796967) (lf 927837192024866862) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248486510676) (lf 122610311200780) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 68727732019261) (lf 1062972122102333528) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537050976269) (lf 963872585778118714) (lf 828753596270444582) (lf 33537050976269)) (node (lf 68723839311917) (lf 1080987067414872108) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876163) (lf 120959097602084) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 8117396129536604045320) (lf 17248952545) (lf 17248952545))) (node (node (lf 10773348923200854310916) (lf 1135039058432458864) (lf 9003074055346641010738) (lf 10773348923200854310916)) (node (lf 13893165191) (lf 1080969471202066496) (lf 13893165191) (lf 13893165191)) (node (lf 13429734148749317144620) (lf 105015306682418) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440961) (lf 97863514603532) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 101160438923276) (lf 90117)) (node (lf 96218610196615) (lf 6420169578360718196752) (lf 7748479288848530505784) (lf 96218610196615)) (node (lf 14564253893) (lf 8855401031261475225664) (lf 14564253893) (lf 14564253893)) (node (lf 16175177963) (lf 1098983324385181746) (lf 16175177963) (lf 16175177963))) (node (node (lf 11342585993) (lf 3342701) (lf 8707691946493453205524) (lf 11342585993)) (node (lf 91277957943849737030778894) (lf 1135030261064368144) (lf 9002902928456405270596) (lf 91277957943849737030778894)) (node (lf 63228026216531) (lf 860280996443275272) (lf 63228026216531) (lf 63228026216531)) (node (lf 138555110105330) (lf 972886377539240006) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14161436819) (lf 123158389817372) (lf 990889780730806308) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 1135002774884286510) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777879) (lf 129757338238988) (lf 1777879) (lf 1777879)) (node (lf 114852675792889672658419804) (lf 1062970465587028060) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280076) (lf 1080966176089964602) (lf 7748515307749944885286) (lf 85837127663781805736280076)) (node (lf 68723570745373) (lf 9298276000423524368428) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892515) (lf 14966128676) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 882780299124572168) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3408207) (lf 1098986069003108364) (lf 1335443)) (node (lf 1400875) (lf 6420241635954756255760) (lf 8707755016679445807160) (lf 1400875)) (node (lf 12175328513094792527882) (lf 1008926177123582030) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584210991) (lf 882810542942093372) (lf 7584210991) (lf 7584210991))) (node (node (lf 909820593553129611) (lf 3506557) (lf 882786897804951572) (lf 909820593553129611)) (node (lf 7583834157) (lf 8855211860285916020764) (lf 9003002007648207601732) (lf 7583834157)) (node (lf 8929206034056095482002) (lf 1004418174752014344) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 122609103142986) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 138551552704636) (lf 891816085010481188) (lf 12282159251)) (node (lf 106115288719529) (lf 1080969474960392256) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675162) (lf 105013293219860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 828737101985054728) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270363) (lf 1135014321366990912) (lf 8707709972986590625834) (lf 270363)) (node (lf 532543) (lf 8855364992568851546158) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 122606687223846) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 9003074032256896827400) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 828743699055018004) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 1008901983706660880) (lf 8707836081472738623544) (lf 8633859947400709554314)) (node (lf 15839346884) (lf 1135039055815114836) (lf 15839346884) (lf 15839346884)) (node (lf 7584194641) (lf 1062972120223285308) (lf 7584194641) (lf 7584194641))) (node (node (lf 13892722831) (lf 837759150552727568) (lf 8707809040083765051412) (lf 13892722831)) (node (lf 1089971177395601554) (lf 1008919576698273820) (lf 990910671452045392) (lf 1089971177395601554)) (node (lf 64327403610133) (lf 14965571596) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775325369) (lf 118753162035263) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14564139157) (lf 1135014320024813612) (lf 108857020432420) (lf 14564139157)) (node (lf 94905178124558541550600218) (lf 136354475606136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980386013) (lf 122606686879780) (lf 16980386013) (lf 16980386013)) (node (lf 2105583) (lf 8707529810309797806088) (lf 2105583) (lf 2105583))) (node (node (lf 1237135) (lf 15033983060) (lf 9002839868166017318962) (lf 1237135)) (node (lf 9445602264933595545760) (lf 8043744286519220420662) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196226605860044900) (lf 882798991828877354) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227941) (lf 97859890610188) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 6789203541226405904404) (lf 13356032135)) (node (lf 4094009357) (lf 9298023783451228373008) (lf 972880879511273532) (lf 4094009357)) (node (lf 131405532684431) (lf 122605479125012) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 107759119401023) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731948680) (lf 107213659275292) (lf 1062940778772611108) (lf 9731948680)) (node (lf 3825508373) (lf 927836092513239084) (lf 1062968266563846232) (lf 3825508373)) (node (lf 135804116164807) (lf 122608834625548) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 115455701016658) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 107214598209590) (lf 1062968266563715108) (lf 10537361555)) (node (lf 68723839311931) (lf 9298023798844391161900) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 111057050353700) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 7305712368694143107080) (lf 8658067521) (lf 8658067521))) (node (node (lf 12953329809) (lf 1117012567442522202) (lf 945853783786258482) (lf 12953329809)) (node (lf 11953940565910645915652) (lf 1008923976758116410) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 891817741525762098) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 846770192460890124) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 1098979471933243404) (lf 155655)) (node (lf 6715398561535624495238) (lf 8855139796094808195088) (lf 7305793459875714990136) (lf 6715398561535624495238)) (node (lf 14497136836) (lf 1117015865776078912) (lf 14497136836) (lf 14497136836)) (node (lf 139104396091621) (lf 882810542673657912) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1138699) (lf 3252619) (lf 7453331363877431509012) (lf 1138699)) (node (lf 131403384938639) (lf 774711505353801756) (lf 972885277557784644) (lf 131403384938639)) (node (lf 102157552558725185994768402) (lf 1004406080123928584) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 108864469794886) (lf 2023543) (lf 2023543))) (node (node (lf 5704491029) (lf 1134996726765027356) (lf 846777889042399268) (lf 5704491029)) (node (lf 101717107859607) (lf 123157517500470) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 122605478903828) (lf 16711950553) (lf 16711950553)) (node (lf 114852565098911132447113276) (lf 1099000919389798492) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506572230805) (lf 1135014320964337722) (lf 891803991053746214) (lf 121506572230805)) (node (lf 103916399599773) (lf 7084387489496965791790) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990851) (lf 134153237332004) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 9002893888271801679880) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3178833) (lf 129749620490252) (lf 872488965)) (node (lf 90068884532267570048622626) (lf 8043555114444149587984) (lf 9002920936257845018680) (lf 90068884532267570048622626)) (node (lf 13893197963) (lf 1117015866715603022) (lf 13893197963) (lf 13893197963)) (node (lf 16175194319) (lf 1004411581171810364) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 8707754996888236507156) (lf 9887652990688889487364)) (node (lf 1369155862459154448) (lf 1008901984511967260) (lf 1098987168514834502) (lf 1369155862459154448)) (node (lf 48933972369429) (lf 1004423672310235144) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926621122665) (lf 990902975072010314) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429905047) (lf 837764099630121004) (lf 990895278289027108) (lf 14429905047)) (node (lf 16711622839) (lf 1080977171541786702) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605909) (lf 972858889748545556) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131196) (lf 1062924286097981448) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778267) (lf 963883583041880142) (lf 93465468338218) (lf 778267)) (node (lf 1581247) (lf 1008926174976098350) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 105014501376038) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 828743699054886924) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1543577607) (lf 3227993) (lf 909808493555646484) (lf 1543577607)) (node (lf 3020251173) (lf 7084369458605781860368) (lf 1098979471933636664) (lf 3020251173)) (node (lf 1695823) (lf 9298140915524447191126) (lf 1695823) (lf 1695823)) (node (lf 16175186156) (lf 909834889686761540) (lf 16175186156) (lf 16175186156))) (node (node (lf 13892706439) (lf 89619862028304) (lf 9002983966861419020308) (lf 13892706439)) (node (lf 3825623077) (lf 1080949679992766492) (lf 1062970465587003472) (lf 3825623077)) (node (lf 64327135043605) (lf 122606955347980) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956054201) (lf 120952655151184) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14564139145) (lf 878307492130979886) (lf 115454224498724) (lf 14564139145)) (node (lf 103916399583387) (lf 1135043456814514296) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135030266232520860) (lf 122607492284452) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056431) (lf 846751500763168776) (lf 2056431) (lf 2056431))) (node (node (lf 1826959) (lf 138551552344148) (lf 8117414167024857743410) (lf 1826959)) (node (lf 581699) (lf 1117015865104990262) (lf 581699) (lf 581699)) (node (lf 1621361844068098150) (lf 1004423674591936554) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3309863) (lf 108856349065228) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188959098322862084) (lf 3342691) (lf 801722102901522452) (lf 1188959098322862084)) (node (lf 59927477723173) (lf 1008919575892967440) (lf 1098981670956695612) (lf 59927477723173)) (node (lf 1071978770998018190) (lf 122608834625599) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 1062957271447494724) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 819744752848519196) (lf 93463857414180) (lf 1204243)) (node (lf 7852236837) (lf 123156846411820) (lf 7852236837) (lf 7852236837)) (node (lf 9076798002144061571222) (lf 12818448396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315739) (lf 1098993765584724050) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 1135014320695902262) (lf 134148204068900) (lf 12550627475)) (node (lf 33539064438813) (lf 1080958476085788716) (lf 33539064438813) (lf 33539064438813)) (node (lf 876647) (lf 14965932068) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 801715507442368520) (lf 17249050873) (lf 17249050873))) (node (node (lf 319523) (lf 131956429316208) (lf 1062947375842721842) (lf 319523)) (node (lf 1630279) (lf 1135030263882940474) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 97862910869554) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 93465468026892) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 103359462211596) (lf 1204357)) (node (lf 8486322024707295297670) (lf 819747500822282256) (lf 8117450199120411656248) (lf 8486322024707295297670)) (node (lf 14497136776) (lf 963883575726997582) (lf 14497136776) (lf 14497136776)) (node (lf 16175177901) (lf 122607895183416) (lf 16175177901) (lf 16175177901))) (node (node (lf 5033271307) (lf 3506553) (lf 846758100785922068) (lf 5033271307)) (node (lf 1071961176664227982) (lf 1080956280015552540) (lf 7969939303522319876164) (lf 1071961176664227982)) (node (lf 133605361377491) (lf 891787499385962504) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 1062958370959122502) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312389) (lf 95668787241006) (lf 101160438923300) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 123157785935930) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626206978123) (lf 1004403881905946644) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067180221) (lf 134148204068959) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719763613) (lf 981891934036115520) (lf 1098969576328790054) (lf 121508719763613)) (node (lf 139101174472877) (lf 864786791604420654) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315726437) (lf 1004400584578973734) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 990866690986868744) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 1062968266563715084) (lf 1409392645)) (node (lf 96218878664843) (lf 9297933711458680799248) (lf 101162049732664) (lf 96218878664843)) (node (lf 129207314768011) (lf 1080981565829988436) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 122608163618876) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 734172510832263184) (lf 972858889278717972) (lf 1171471)) (node (lf 3959873587) (lf 8855274910680699322396) (lf 7969939306820854759498) (lf 3959873587)) (node (lf 64327135158341) (lf 1062924286098661384) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926621024345) (lf 122609103339594) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12416376969) (lf 94568939421740) (lf 909834881834975268) (lf 12416376969)) (node (lf 16711622825) (lf 138549740404820) (lf 16711622825) (lf 16711622825)) (node (lf 1567320846287716436) (lf 81370840555540) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 9445872510601273245884) (lf 6789068426640514777096) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319063) (lf 1117005970372755534) (lf 6936804531906789441586) (lf 1319063)) (node (lf 1581121) (lf 1135030263077634094) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 1062972118746890278) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 81369229328396) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3440987) (lf 990873288056274964) (lf 9597689991)) (node (lf 33538124898341) (lf 1008908580776525840) (lf 7969876248729490063420) (lf 33538124898341)) (node (lf 61028197556295) (lf 9150666042126304673878) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 107758515519556) (lf 1990771) (lf 1990771))) (node (node (lf 44531361898505) (lf 123156242235408) (lf 9003074038853966594068) (lf 44531361898505)) (node (lf 4094058517) (lf 1080987066341130268) (lf 1099008059235991632) (lf 4094058517)) (node (lf 48934106587207) (lf 122607894986764) (lf 48934106587207) (lf 48934106587207)) (node (lf 1121531563521802424) (lf 14966128720) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 972878684649324680) (lf 1116988376039227438) (lf 129749620490276) (lf 972878684649324680)) (node (lf 9224227824150620029098) (lf 8855220876281263800364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 122608163455012) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 972852292208590856) (lf 2023615) (lf 2023615))) (node (node (lf 4362346513) (lf 123159665205334) (lf 882803388868755506) (lf 4362346513)) (node (lf 1630403) (lf 8855301948771138011194) (lf 1630403) (lf 1630403)) (node (lf 8255283307) (lf 1099000916034355242) (lf 8255283307) (lf 8255283307)) (node (lf 3522863) (lf 118753161674764) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11342520455) (lf 3260777) (lf 9002812830075578630164) (lf 11342520455)) (node (lf 12617883818) (lf 1116971880478834704) (lf 990895279094595644) (lf 12617883818)) (node (lf 184723389923344) (lf 122604673400840) (lf 184723389923344) (lf 184723389923344)) (node (lf 8389599349) (lf 1099000917779185732) (lf 8389599349) (lf 8389599349))) (node (node (lf 10134659219) (lf 864780749122306076) (lf 1098971775351734308) (lf 10134659219)) (node (lf 11363716799950966112276) (lf 819750800967778350) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 66526426882133) (lf 118753631862796) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846119099) (lf 118754235899992) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 927848738104918074) (lf 7305712385186817523750) (lf 14698373275)) (node (lf 4362575901) (lf 8855401020266358947884) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 118760074313764) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 7231952413996934955016) (lf 17249018097) (lf 17249018097))) (node (node (lf 1400995) (lf 138553499082876) (lf 9003001997752602951730) (lf 1400995)) (node (lf 12027736550504384708614) (lf 1008919579114192960) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930605) (lf 1004421476105519154) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 882803388063301644) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 909834881834975244) (lf 1204359)) (node (lf 11342758024) (lf 123156577779728) (lf 7453376419664914595896) (lf 11342758024)) (node (lf 58829174300683) (lf 8043744299713359953998) (lf 58829174300683) (lf 58829174300683)) (node (lf 16980484269) (lf 122607895380024) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624270987) (lf 3375485) (lf 882786896194338836) (lf 13624270987)) (node (lf 4362461201) (lf 6862963500321660567580) (lf 9002956971651933814852) (lf 4362461201)) (node (lf 1089990970954113218) (lf 1004413776705437704) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880279) (lf 1098987168514957382) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237139) (lf 117660831776854) (lf 101162049536036) (lf 1237139)) (node (lf 4362543159) (lf 105564391243840) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825607806998102042) (lf 882786897200971796) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224719037) (lf 666607512983797768) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615939732) (lf 1080971125838446656) (lf 6789203553321033809962) (lf 8117414157133615939732)) (node (lf 1135012671898730668) (lf 8855301942174068244526) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7852630117) (lf 1004410480183771174) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 7969939270536971042824) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3277139) (lf 134148204068876) (lf 4630683653)) (node (lf 102816082649227) (lf 7600842263873569800208) (lf 8117513249515194957880) (lf 102816082649227)) (node (lf 15906611403) (lf 131956428636244) (lf 15906611403) (lf 15906611403)) (node (lf 1974385) (lf 1004421476776607804) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 878296495001272336) (lf 1098959680724140052) (lf 5301985295)) (node (lf 133602945163411) (lf 9150449837458353291292) (lf 9002983996548232970314) (lf 133602945163411)) (node (lf 64327672078421) (lf 1099000913752653832) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445950812216) (lf 1099000918181838922) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12416458901) (lf 1080958479508570156) (lf 990899676335603748) (lf 12416458901)) (node (lf 67623924949035) (lf 123159933419610) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 1098983322371915796) (lf 139103322218715) (lf 139103322218715)) (node (lf 974943) (lf 7453151213295266594824) (lf 974943) (lf 974943))) (node (node (lf 1269911) (lf 117660831105108) (lf 7969822200036403380274) (lf 1269911)) (node (lf 106115557171361) (lf 8855301946572114755638) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911015) (lf 1004400584847409194) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 1062930883167813644) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3244381) (lf 7231871355800711905300) (lf 11208351879)) (node (lf 59926403964941) (lf 7896071233846752313360) (lf 9002893916859104002108) (lf 59926403964941)) (node (lf 100949364644899552838074382) (lf 9150666044325327929434) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577896691) (lf 972885278027612228) (lf 16577896691) (lf 16577896691))) (node (node (lf 44532435656713) (lf 1116982327450206224) (lf 91264834125860) (lf 44532435656713)) (node (lf 7852154901) (lf 783720904437121068) (lf 9003002015344788996178) (lf 7852154901)) (node (lf 103367511432038939215151174) (lf 107758515421196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389615731) (lf 134148203995216) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959660571) (lf 837769597188259894) (lf 115455700910116) (lf 3959660571)) (node (lf 1548349) (lf 864785692092792876) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 108864469516324) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 765686710423339016) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15100813469) (lf 1135024766928781398) (lf 9002893911361545863218) (lf 15100813469)) (node (lf 1459221260487139394) (lf 123157785247802) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7181262891) (lf 1004406082942500914) (lf 7181262891) (lf 7181262891)) (node (lf 3375413) (lf 134148203511820) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9731907717) (lf 3195245) (lf 7453313349478921994260) (lf 9731907717)) (node (lf 15839232173) (lf 1008926172962832400) (lf 1098981670956892220) (lf 15839232173)) (node (lf 1728595) (lf 105012487553032) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 108864469598278) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 963859940924637212) (lf 891810587452260388) (lf 12013723795)) (node (lf 31339772698647) (lf 95668786593838) (lf 31339772698647) (lf 31339772698647)) (node (lf 189124053770326) (lf 12818645004) (lf 189124053770326) (lf 189124053770326)) (node (lf 68727329366109) (lf 1098997064119607384) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 963877535123947578) (lf 8707691956389057855526) (lf 51129237020685)) (node (lf 68723839311901) (lf 1117015864433901612) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 120952655151140) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 828737105206640648) (lf 17248952513) (lf 17248952513))) (node (node (lf 1368103) (lf 1135039060579942512) (lf 7231970454783723536440) (lf 1368103)) (node (lf 15503909063) (lf 1116998268757901376) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314407980) (lf 97863514972210) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506497) (lf 1062947375842476044) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 972878680487821324) (lf 286725)) (node (lf 127005338443943) (lf 7084252365015470014480) (lf 8117414170323392626744) (lf 127005338443943)) (node (lf 13356277897) (lf 1008926176184057920) (lf 13356277897) (lf 13356277897)) (node (lf 16980484331) (lf 1099000916571226162) (lf 16980484331) (lf 16980484331))) (node (node (lf 1187977) (lf 3285391) (lf 9002839851673342902292) (lf 1187977)) (node (lf 96218744414351) (lf 9150666003643397701648) (lf 7969903274725300846660) (lf 96218744414351)) (node (lf 50033618214931) (lf 860288693024784392) (lf 50033618214931) (lf 50033618214931)) (node (lf 136355885498596) (lf 1004421477447696454) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 7748434236364146507923) (lf 1080953531236483100) (lf 97863514603556) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 864791195288076342) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885015) (lf 134148203995148) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658419772) (lf 1062972122370768988) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663780156267462668) (lf 1080971125435793466) (lf 882796793409601574) (lf 85837127663780156267462668)) (node (lf 106115557187757) (lf 7084369475098456277038) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990891) (lf 129755190755364) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 7748515291257270468616) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3440975) (lf 118753162035212) (lf 1597587)) (node (lf 32438747504683) (lf 7084324422609508073488) (lf 9002902921859335503928) (lf 32438747504683)) (node (lf 12175328519691862294538) (lf 9150566958536455831630) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 882808887433527356) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740957921293) (lf 3539325) (lf 8707745989688981749780) (lf 24740957921293)) (node (lf 7583670289) (lf 9150359765465805717532) (lf 1062957271447568452) (lf 7583670289)) (node (lf 51133264076883) (lf 972852292678778888) (lf 51133264076883) (lf 51133264076883)) (node (lf 9150697582724241866934) (lf 1004418179181199434) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 783720904101576748) (lf 909830483788398628) (lf 14429642899)) (node (lf 12953526455) (lf 1116998271979421760) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 81370236452884) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 846751500762972168) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270359) (lf 113255335444515) (lf 9002857878166480322602) (lf 270359)) (node (lf 516155) (lf 123156979941422) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 1004418176765280294) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 81366276538380) (lf 3326221) (lf 3326221)))) (node (node (node (lf 107762072748165) (lf 3490135) (lf 846758097832935444) (lf 107762072748165)) (node (lf 8633913990596238000266) (lf 8855220860888101011472) (lf 9002983986652628320312) (lf 8633913990596238000266)) (node (lf 15839494346) (lf 1008926177660452950) (lf 15839494346) (lf 15839494346)) (node (lf 7584161873) (lf 1099000917242314812) (lf 7584161873) (lf 7584161873))) (node (node (lf 11745222795) (lf 878304191582781456) (lf 9002956945263654748180) (lf 11745222795)) (node (lf 1089973376418857106) (lf 963856087936303132) (lf 118754235842640) (lf 1089973376418857106)) (node (lf 64327672045637) (lf 105014500835340) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283609) (lf 118753631862864) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12416458889) (lf 819750800632234030) (lf 1098987168514752548) (lf 12416458889)) (node (lf 103916399648939) (lf 138553498861692) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101304989) (lf 105014769303588) (lf 15101304989) (lf 15101304989)) (node (lf 2105567) (lf 9002677715489687502856) (lf 2105567) (lf 2105567))) (node (node (lf 1564823) (lf 131952334995540) (lf 7231970451485188653106) (lf 1564823)) (node (lf 1153027620231151776) (lf 1008923976489680950) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196226605860044900) (lf 891817740988891178) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 101158828146700) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3162467) (lf 6936777493816350752788) (lf 1122313)) (node (lf 7315365933) (lf 927820693713305616) (lf 990895278289190972) (lf 7315365933)) (node (lf 1071978770998051014) (lf 105013293342740) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 107764958167108) (lf 16577880243) (lf 16577880243))) (node (node (lf 10738606222) (lf 774708756574732316) (lf 1098969576328445988) (lf 10738606222)) (node (lf 7852204069) (lf 94569274966060) (lf 1098997064119681112) (lf 7852204069)) (node (lf 118211661586583) (lf 111063492804620) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 122609640210514) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 123158390030390) (lf 1098997064119549988) (lf 10537361547)) (node (lf 4094124077) (lf 1008919577772015660) (lf 4094124077) (lf 4094124077)) (node (lf 1153045214564909216) (lf 122609103093796) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658034801) (lf 801715505831755784) (lf 8658034801) (lf 8658034801))) (node (node (lf 15100813457) (lf 1135026963804553306) (lf 972875381953134642) (lf 15100813457)) (node (lf 1876165) (lf 1008926175781404730) (lf 1876165) (lf 1876165)) (node (lf 16040943819) (lf 1004411580500721714) (lf 16040943819) (lf 16040943819)) (node (lf 3506487) (lf 882798990016725004) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 882808885621522444) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 9297861653864642740240) (lf 882806687403638840) (lf 8486322024707362447522)) (node (lf 118760544960648) (lf 1135030264285593664) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175177957) (lf 1004410481391730744) (lf 16175177957) (lf 16175177957))) (node (node (lf 1006739467) (lf 3375481) (lf 846758099175309332) (lf 1006739467)) (node (lf 855780147877691534) (lf 837761900137103388) (lf 107759119499332) (lf 855780147877691534)) (node (lf 102158438002440724053245970) (lf 882780300131205128) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 108858631249990) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704425477) (lf 1135014318951071772) (lf 882806686598234148) (lf 5704425477)) (node (lf 135802102669479) (lf 1080963977402253366) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040025) (lf 860278798225293332) (lf 2040025) (lf 2040025)) (node (lf 139105067245805) (lf 129755190755432) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121508719730843) (lf 927848738507571264) (lf 972868784883367974) (lf 121508719730843)) (node (lf 139100906021037) (lf 1008908582789791790) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990819) (lf 134148203995172) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 9002902895471056437256) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 134148203872268) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 1008900884195016720) (lf 945857082321141816) (lf 90068884478223274941366282)) (node (lf 15772377291) (lf 1135030265225117774) (lf 15772377291) (lf 15772377291)) (node (lf 16175194287) (lf 1004413780195098684) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652997286160605194) (lf 3473791) (lf 9002902902068126203924) (lf 9887652997286160605194)) (node (lf 1369155863667130384) (lf 8855220867485170778140) (lf 9002956972751445442630) (lf 1369155863667130384)) (node (lf 51132995625029) (lf 105012488110088) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077785) (lf 1004423676739420234) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10134659209) (lf 878304193461829676) (lf 103361072824356) (lf 10134659209)) (node (lf 12953526441) (lf 15033761876) (lf 12953526441) (lf 12953526441)) (node (lf 51133398294557) (lf 1004421474092253204) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345000124) (lf 1098953083653816328) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 778263) (lf 981897979403911246) (lf 8117540263416377835562) (lf 778263)) (node (lf 1564859) (lf 8855419035764380090414) (lf 1564859) (lf 1564859)) (node (lf 134156258156740) (lf 91266445205542) (lf 134156258156740) (lf 134156258156740)) (node (lf 3375389) (lf 846758097832804364) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 81369229459476) (lf 2617319431)) (node (lf 4094009387) (lf 1008906381753237520) (lf 9003074058645175894072) (lf 4094009387)) (node (lf 44535523139655) (lf 1080987070233444438) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541484) (lf 909834883244310596) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892968591) (lf 107212048072720) (lf 9003001981259928535060) (lf 13892968591)) (node (lf 3825623061) (lf 8043744272225569259548) (lf 1098999263142838352) (lf 3825623061)) (node (lf 102762974726248130400632900) (lf 105015306240012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058410315284696) (lf 122610311200848) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 828750302433935496) (lf 95668451049518) (lf 118753162035236) (lf 828750302433935496)) (node (lf 138001394393259) (lf 7084333445201925619756) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 105015708942372) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 882780298319003656) (lf 2056415) (lf 2056415))) (node (node (lf 8191210140627507527822) (lf 981902377450422358) (lf 846774593460338738) (lf 8191210140627507527822)) (node (lf 614467) (lf 864793388674187322) (lf 614467) (lf 614467)) (node (lf 1621361844068098148) (lf 105014769811498) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3162411) (lf 111055640756236) (lf 3162411) (lf 3162411)))) (node (node (node (lf 145136138895364) (lf 3178857) (lf 7969795161945964691476) (lf 145136138895364)) (node (lf 59926403915789) (lf 8855364976076177129488) (lf 9002956967253887303740) (lf 59926403915789)) (node (lf 8781650092016033906830) (lf 14966128703) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 1062972120760156228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 878301993364799516) (lf 990885382684229668) (lf 3422724115)) (node (lf 7852236821) (lf 1080958479844114476) (lf 7852236821) (lf 7852236821)) (node (lf 9076798002144061472918) (lf 6375997452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315707) (lf 1099000918718709842) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 864793393975787578) (lf 1099008059235991588) (lf 14698111123)) (node (lf 68723570860077) (lf 1116987273641623596) (lf 68723570860077) (lf 68723570860077)) (node (lf 942183) (lf 115461539381284) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 8707664918298619166728) (lf 17249050865) (lf 17249050865))) (node (node (lf 352291) (lf 136354475565176) (lf 1098976173398556722) (lf 352291)) (node (lf 12027736550504854511682) (lf 9150666026733141884986) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9224444023324234301610) (lf 122607492530226) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440955) (lf 1062942977795899404) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 990895278289027084) (lf 1335429)) (node (lf 101716168335497) (lf 837761899331797008) (lf 882806689014251576) (lf 101716168335497)) (node (lf 14497120392) (lf 981897974504915022) (lf 14497120392) (lf 14497120392)) (node (lf 16980484325) (lf 1004418177973239864) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033385995) (lf 3539321) (lf 8707709960891962720276) (lf 5033385995)) (node (lf 4362461229) (lf 1116985077034582044) (lf 8117513256112264724548) (lf 4362461229)) (node (lf 120410953375891) (lf 1004411577682149384) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 1062972120894373958) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771907383428) (lf 107214598897718) (lf 945857082320945188) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 1080966176425508922) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626072694859) (lf 860290892853379092) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067049149) (lf 134155384815720) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730837) (lf 123158188548160) (lf 9002956955159259398182) (lf 121508719730837)) (node (lf 139101174472861) (lf 7896071250339426730030) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852597349) (lf 860288695038050342) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 74773770665992) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3162451) (lf 1098997064119549964) (lf 2483134469)) (node (lf 129204361732267) (lf 6715398548333900709904) (lf 1062950674377605176) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 123159932780628) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 945860937725395004) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 878287698908119056) (lf 990873288056635412) (lf 3154255887)) (node (lf 92487031319406406267060242) (lf 9297996768450533867548) (lf 8117513259410799607882) (lf 92487031319406406267060242)) (node (lf 46734814781461) (lf 1062972116733624328) (lf 46734814781461) (lf 46734814781461)) (node (lf 66527500640313) (lf 1062960569982378058) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563860617) (lf 981879287706239020) (lf 107757508788260) (lf 14563860617)) (node (lf 1116998273120780456) (lf 123159664984150) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1567303803656110108) (lf 122605479460884) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1056891) (lf 6936642379230459625480) (lf 1056891) (lf 1056891))) (node (node (lf 1319055) (lf 1135020366734786638) (lf 7231952437086679138354) (lf 1319055)) (node (lf 4362575929) (lf 9150666020136072118318) (lf 4362575929) (lf 4362575929)) (node (lf 7047274535) (lf 1098983323579875366) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 945837291111350284) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 81370840072212) (lf 10134560903)) (node (lf 24741897609229) (lf 8855274904083629555728) (lf 8117450201319434911804) (lf 24741897609229)) (node (lf 100948774286038799349235726) (lf 1080987070501879898) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679251) (lf 122608700489796) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140957193) (lf 123158389719056) (lf 828753594659684388) (lf 1140957193)) (node (lf 7852236851) (lf 1117015863360159772) (lf 8117540285406610391122) (lf 7852236851)) (node (lf 65426781003847) (lf 103360468844556) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315055288) (lf 129755190755408) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 972878685320429704) (lf 1116999921649516590) (lf 134148203872292) (lf 972878685320429704)) (node (lf 9224227824150620029082) (lf 8855256905078282829868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 107764957872164) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 1062924286098178056) (lf 1958111) (lf 1958111))) (node (node (lf 1319069) (lf 1080981569252753494) (lf 7969876243231931924530) (lf 1319069)) (node (lf 1663171) (lf 9150449853951027707962) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 1004403883919212594) (lf 7315742795) (lf 7315742795)) (node (lf 3244337) (lf 120952453365772) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3309929) (lf 6936804515414115024916) (lf 1122439)) (node (lf 129754989961386) (lf 1134986279256752144) (lf 8707854098070271393852) (lf 129754989961386)) (node (lf 1513271052884099088) (lf 860268901815189512) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121131093) (lf 909835989198389318) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094675) (lf 878307490923020316) (lf 828760191729549348) (lf 10403094675)) (node (lf 11363716799950965997588) (lf 837765199477293102) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1549304248486510676) (lf 122610042732556) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 9298289549712696230074) (lf 122610042863704) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 102265520816186) (lf 801731998506172454) (lf 8043618171440365453450)) (node (lf 8389140541) (lf 1008926174841880620) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 118753631862820) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 828737103596027912) (lf 17249018081) (lf 17249018081))) (node (node (lf 1466531) (lf 1117024659922944112) (lf 1062947375842918450) (lf 1466531)) (node (lf 14430101703) (lf 8855365002464456196160) (lf 14430101703) (lf 14430101703)) (node (lf 13429788193594314408036) (lf 990896933328093234) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375425) (lf 891810587452260364) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 107757508788236) (lf 1597575)) (node (lf 101166412513416) (lf 1080956279210246160) (lf 891813886658396216) (lf 101166412513416)) (node (lf 58829979607051) (lf 1008923978100293710) (lf 58829979607051) (lf 58829979607051)) (node (lf 9298240007368016167084) (lf 1062972119954849848) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476885643) (lf 3391869) (lf 7748515297854340235284) (lf 11476885643)) (node (lf 7583834159) (lf 7084324429206577840156) (lf 8117540277710028996676) (lf 7583834159)) (node (lf 981902380672499858) (lf 105012487913480) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880247) (lf 1099000917913403462) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237127) (lf 15033761955) (lf 1062950674377408548) (lf 1237127)) (node (lf 8120639543) (lf 963875884648546368) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439179) (lf 1004410478975811604) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224653501) (lf 74769206706184) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 990895282853224602) (lf 1116998271643877440) (lf 6936777505910978658346) (lf 990895282853224602)) (node (lf 1135012671898730652) (lf 9150449847353957941294) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693637) (lf 1004411579695415334) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 9002956938666584981512) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 1099008059235991564) (lf 4630814725)) (node (lf 129205167022219) (lf 783705505637187600) (lf 9002956965054864048184) (lf 129205167022219)) (node (lf 15906611397) (lf 136354475212884) (lf 15906611397) (lf 15906611397)) (node (lf 62129856946281) (lf 990896933999181884) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956875) (lf 783715955024183312) (lf 7969939277134040809492) (lf 9731956875)) (node (lf 133603213598867) (lf 9298023790048298139676) (lf 9003002010946742485066) (lf 133603213598867)) (node (lf 51133264076821) (lf 122605478772748) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643491687329514818043960) (lf 115461539381328) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14563942549) (lf 1080958476085649452) (lf 107759119400996) (lf 14563942549)) (node (lf 94902964506261946789871642) (lf 1080983768611553370) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980353243) (lf 1098959680724262932) (lf 16980353243) (lf 16980353243)) (node (lf 115457138689183988937637950) (lf 7748299118475156291592) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 119857706909780) (lf 8117396152626348228658) (lf 1269903)) (node (lf 141300197728441) (lf 9150449851752004452406) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781959) (lf 860288695306485802) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 1098959680723648524) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3277149) (lf 7748380189865518874644) (lf 13355835527)) (node (lf 4094009381) (lf 1008911879311458320) (lf 891816085681651772) (lf 4094009381)) (node (lf 131405532717255) (lf 1117024664016584816) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 1004421477313478724) (lf 16846332147) (lf 16846332147))) (node (node (lf 5435957257) (lf 1116999919636250640) (lf 945847186716147748) (lf 5435957257)) (node (lf 4094107685) (lf 819749701456150572) (lf 1098993765584797778) (lf 4094107685)) (node (lf 103367511432038939215151126) (lf 122608700391436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615707) (lf 134155384815696) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 878304194132918326) (lf 1098993765584617508) (lf 6107144219)) (node (lf 4362575931) (lf 1008911881190506540) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564942040) (lf 108858027065380) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105473) (lf 8707628889501600137224) (lf 2105473) (lf 2105473))) (node (node (lf 1319057) (lf 123159933378650) (lf 891810588123512882) (lf 1319057)) (node (lf 1459212463387459588) (lf 1080966172667183162) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040960235) (lf 882810542271004722) (lf 16040960235) (lf 16040960235)) (node (lf 3424565) (lf 846767993437601804) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11342520453) (lf 3244397) (lf 828743700665794580) (lf 11342520453)) (node (lf 1433647) (lf 8855419019271705673744) (lf 9003074060844199149628) (lf 1433647)) (node (lf 50033618231379) (lf 122604673597448) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 108858027147334) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 981874339434151964) (lf 97861903990820) (lf 14161207443)) (node (lf 65424767508519) (lf 123156980629550) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272279) (lf 6980100108) (lf 15101272279) (lf 15101272279)) (node (lf 68727329366077) (lf 1099000919121363032) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569869) (lf 981886984287633466) (lf 846767994779959334) (lf 51131384569869)) (node (lf 4094009373) (lf 1135030262943416364) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 122610311200804) (lf 1925351) (lf 1925351)) (node (lf 17248821441) (lf 8707691939896383438856) (lf 17248821441) (lf 17248821441))) (node (node (lf 10847144907794593103878) (lf 1135043458626453624) (lf 7305757431078695960632) (lf 10847144907794593103878)) (node (lf 14430036103) (lf 1135012667535818816) (lf 14430036103) (lf 14430036103)) (node (lf 13429788191944845590572) (lf 122607492726834) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522881) (lf 1098976173398310924) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 101162049536012) (lf 548869)) (node (lf 100617059360903) (lf 702640712344371216) (lf 846777891995222072) (lf 100617059360903)) (node (lf 14564253833) (lf 9150566950839874437184) (lf 14564253833) (lf 14564253833)) (node (lf 139104127639725) (lf 860290895269298232) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11342585993) (lf 3482023) (lf 7231970434992514236436) (lf 11342585993)) (node (lf 131403384971431) (lf 9298239956233342550032) (lf 8117477227315245695044) (lf 131403384971431)) (node (lf 63228026183699) (lf 860290892048072712) (lf 63228026183699) (lf 63228026183699)) (node (lf 138554908754148) (lf 990900776048754758) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1220629) (lf 1080971123422527516) (lf 1062947375842476068) (lf 1220629)) (node (lf 101717107957911) (lf 963870387090407478) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950553) (lf 134155384815628) (lf 16711950553) (lf 16711950553)) (node (lf 114852675792889672658288700) (lf 1098999268176199772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736230924) (lf 1116999922454822970) (lf 8707745999584586399782) (lf 85837127663781805736230924)) (node (lf 106115557187741) (lf 1008906383766503470) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925315) (lf 129749620613156) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 7969876220142187741192) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 120952453726220) (lf 7158066364012550996100)) (node (lf 25841543503883) (lf 7600833256674315042832) (lf 7969903268128231079992) (lf 25841543503883)) (node (lf 14698537163) (lf 9298140911126400680014) (lf 14698537163) (lf 14698537163)) (node (lf 16175194347) (lf 1004410481660166204) (lf 16175194347) (lf 16175194347))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 9002893894868871446548) (lf 80999653353768227677749252)) (node (lf 7583834129) (lf 9297933718055750565916) (lf 1098986069003403332) (lf 7583834129)) (node (lf 48933972369477) (lf 1004421473286946824) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 972888576562495562) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 819749701120606252) (lf 103359462211620) (lf 12282159239)) (node (lf 12416639145) (lf 1135012670488936512) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956382669815962) (lf 122605479264276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104127525053) (lf 882780298318807048) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778273) (lf 113260637093966) (lf 882798992432857130) (lf 778273)) (node (lf 516151) (lf 1080959575597416494) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 1004421475300212774) (lf 16443613413) (lf 16443613413)) (node (lf 3227925) (lf 747678904554258444) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3178841) (lf 882786895388770324) (lf 1105927)) (node (lf 8633913991695749628042) (lf 9150368766067990708240) (lf 9003002001051137835064) (lf 8633913991695749628042)) (node (lf 129757137682628) (lf 8855419057754612645974) (lf 129757137682628) (lf 129757137682628)) (node (lf 140753663541484) (lf 891820484734795844) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 8117540251321749930004) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 981870486714220572) (lf 1062968266563715152) (lf 8929061901273685835922)) (node (lf 51132995510293) (lf 122606686879756) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956283577) (lf 122610042732624) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14563942537) (lf 837765199141748782) (lf 111056043720740) (lf 14563942537)) (node (lf 103916399648923) (lf 1117024660258488432) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218653) (lf 122606955348004) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 801715503818375176) (lf 2105535) (lf 2105535))) (node (node (lf 1826967) (lf 136352529055828) (lf 846774591849726002) (lf 1826967)) (node (lf 1153027620231119008) (lf 1008926175512969270) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1621357445551800420) (lf 105014769614890) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326245) (lf 103358119837708) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188959098322862084) (lf 3195235) (lf 7231925398996240449556) (lf 1188959098322862084)) (node (lf 7315234829) (lf 7896134284241535614992) (lf 103361072988220) (lf 7315234829)) (node (lf 999912930287337614) (lf 122606687084582) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 107759119622212) (lf 16846315731) (lf 16846315731))) (node (node (lf 87970662170760) (lf 878296495806578716) (lf 846770192460890148) (lf 87970662170760)) (node (lf 7852204053) (lf 963864889532268588) (lf 9003074076237361938520) (lf 7852204053)) (node (lf 9076798002144061571270) (lf 111057050353676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599003) (lf 1062964968028889170) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 1080963977066709046) (lf 1098999263142838308) (lf 12550643867)) (node (lf 4094124061) (lf 8855364991469339918380) (lf 4094124061) (lf 4094124061)) (node (lf 843877) (lf 12818448420) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 7748434226463977652232) (lf 8658034753) (lf 8658034753))) (node (node (lf 15101075617) (lf 1135026965952036954) (lf 990889780731052082) (lf 15101075617)) (node (lf 1613957) (lf 1080987068354396218) (lf 1613957) (lf 1613957)) (node (lf 16040943787) (lf 1004413779524010034) (lf 16040943787) (lf 16040943787)) (node (lf 3522871) (lf 93463857414156) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 891816085010481164) (lf 1106053)) (node (lf 8486285992611741450374) (lf 774711504548495376) (lf 7748515317645549535288) (lf 8486285992611741450374)) (node (lf 13289160840) (lf 9150666030031676768320) (lf 13289160840) (lf 13289160840)) (node (lf 16980517101) (lf 1004411580903374904) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812045835) (lf 3424633) (lf 7969840197942238478356) (lf 1812045835)) (node (lf 1071961176664260774) (lf 864783497901375516) (lf 1062957271447371844) (lf 1071961176664260774)) (node (lf 102158438020455122562727954) (lf 1004410478170505224) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 122608834904134) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 94569275613228) (lf 891813885987192868) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 1116992774421282870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 1004393986301149204) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 129749620686943) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914654638229) (lf 107215269298240) (lf 91266445082662) (lf 103914654638229)) (node (lf 139100906021021) (lf 8855274920576303972398) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 134155384815652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 9002920909869565952008) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 1098993765584617484) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 8855211853688846254096) (lf 972878680488017976) (lf 90068884532266470469812234)) (node (lf 14698504331) (lf 981902372551442516) (lf 14698504331) (lf 14698504331)) (node (lf 16040943823) (lf 105015977574460) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887652997285959254020) (lf 3506559) (lf 9002920916466635718676) (lf 9887652997285959254020)) (node (lf 1369155863667114000) (lf 9297942725255005323292) (lf 9003074066341757288518) (lf 1369155863667114000)) (node (lf 64327672045651) (lf 74773770788872) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077753) (lf 111063493050442) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416376981) (lf 864785697394393132) (lf 1062952873400696868) (lf 12416376981)) (node (lf 136902151184553) (lf 131952670539860) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718605853) (lf 990873288258060308) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513899808129212) (lf 666607514057605128) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614215221262) (lf 123159128072270) (lf 9003001993354556440618) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 1080987067549089838) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 122606687420454) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 882786895388639244) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 945837291111481364) (lf 4764803079)) (node (lf 3020251149) (lf 8855256889685120040976) (lf 7305793462074738245692) (lf 3020251149)) (node (lf 61028331806795) (lf 1117015867252473942) (lf 61028331806795) (lf 61028331806795)) (node (lf 17181843694) (lf 1004413780731969604) (lf 17181843694) (lf 17181843694))) (node (node (lf 7600842263877932630150) (lf 963859940119330832) (lf 1062930883168501780) (lf 7600842263877932630150)) (node (lf 7852204083) (lf 1008923974744850460) (lf 129749620686928) (lf 7852204083)) (node (lf 102762974726248130400632852) (lf 122607492284428) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410315284664) (lf 12818645072) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 972865490509791368) (lf 123158389964846) (lf 120952453726244) (lf 972865490509791368)) (node (lf 138001260109995) (lf 783720898799976492) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 122607894986788) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 891787497707962376) (lf 2023663) (lf 2023663))) (node (node (lf 2214830097) (lf 981902379597906006) (lf 8707709977384637136946) (lf 2214830097)) (node (lf 680003) (lf 8043645209526441345082) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 122606955855914) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 5369004044) (lf 3309867) (lf 3309867)))) (node (node (node (lf 145136608681990) (lf 3211625) (lf 801722104512135188) (lf 145136608681990)) (node (lf 59927477723149) (lf 123154966675472) (lf 8117540273311982485564) (lf 59927477723149)) (node (lf 62127843434513) (lf 12818645087) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 1098986074036666436) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 837759151358033948) (lf 93465468026916) (lf 5570207763)) (node (lf 7852040213) (lf 1116987276863143980) (lf 7852040213) (lf 7852040213)) (node (lf 9076798001593970114710) (lf 14965932044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 990910671653404760) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 878307492936286266) (lf 6936777503711955402790) (lf 12550627467)) (node (lf 68723570860061) (lf 1135001672419541036) (lf 68723570860061) (lf 68723570860061)) (node (lf 843811) (lf 115455096930340) (lf 843811) (lf 843811)) (node (lf 17249050849) (lf 9002812823478508863496) (lf 17249050849) (lf 17249050849))) (node (node (lf 417827) (lf 136354475827320) (lf 972875383026942002) (lf 417827)) (node (lf 12027664488512300269574) (lf 9298239979323086733370) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941613) (lf 945860937054306354) (lf 1941613) (lf 1941613)) (node (lf 3506491) (lf 1098971775351734284) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 103361072824332) (lf 1597573)) (node (lf 101166412513416) (lf 864783497096069136) (lf 8707746009480191049784) (lf 101166412513416)) (node (lf 1663051) (lf 123159127425102) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 105015709335608) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5033517067) (lf 3187075) (lf 9002857866071852417044) (lf 5033517067)) (node (lf 3154485265) (lf 1134999475544096796) (lf 945863680867319876) (lf 3154485265)) (node (lf 133605092909203) (lf 909832137216704520) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 1098987168514752575) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 107214867333178) (lf 972878680487821348) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1135009371954053178) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 846758100181942292) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224719085) (lf 1099008059235991647) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 846764701413228692) (lf 123158390112320) (lf 8707836071577133973542) (lf 846764701413228692)) (node (lf 139100905906333) (lf 8043645202929371578414) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047258181) (lf 1004403883113906214) (lf 7047258181) (lf 7047258181)) (node (lf 3260681) (lf 1062924286098538504) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3195219) (lf 1098999263142838284) (lf 4630618117)) (node (lf 102815948431499) (lf 6862972500923845558288) (lf 1098979471933440056) (lf 102815948431499)) (node (lf 14832722117) (lf 1080983764853276756) (lf 14832722117) (lf 14832722117)) (node (lf 16040714415) (lf 1004418178241675324) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 92369916657680) (lf 81370840432660) (lf 5301739535)) (node (lf 102816619585683) (lf 1008911880116764700) (lf 9002956974950468698186) (lf 102816619585683)) (node (lf 64327135158293) (lf 1098983321566609416) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943320) (lf 1062972121162809418) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14564139159) (lf 123156846370860) (lf 945863679390810148) (lf 14564139159)) (node (lf 1531963) (lf 1080981569588297814) (lf 1531963) (lf 1531963)) (node (lf 1567320846287716380) (lf 1062930883168428052) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1056863) (lf 7231790284410349322248) (lf 1056863) (lf 1056863))) (node (node (lf 1564833) (lf 1135020368882270286) (lf 828760193340211250) (lf 1564833)) (node (lf 8657575993) (lf 9298239972726016966702) (lf 8657575993) (lf 8657575993)) (node (lf 6912794663) (lf 1099000915765919782) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 972858889278226444) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 1062930883167944724) (lf 11208302727)) (node (lf 59926403964965) (lf 7600923328666862616592) (lf 882808888037507132) (lf 59926403964965)) (node (lf 100949364644900102929465358) (lf 1117015867520909402) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 945863680263340100) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361882121) (lf 1080953530431176720) (lf 846767993437601828) (lf 44531361882121)) (node (lf 3422855189) (lf 1135030261869674524) (lf 8707836095766389784658) (lf 3422855189)) (node (lf 47834326425623) (lf 122608163454988) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410180837560) (lf 129749620613200) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 972878685320413320) (lf 1135002774548742190) (lf 972892974139195428) (lf 972878685320413320)) (node (lf 9224227824150619963546) (lf 7084387488397454164012) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 107758515421220) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 1098953083654012936) (lf 1958079) (lf 1958079))) (node (node (lf 10805813393) (lf 1117010368419266646) (lf 882803390479368242) (lf 10805813393)) (node (lf 1728707) (lf 9298023806540972556346) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 860290894866645042) (lf 7315742763) (lf 7315742763)) (node (lf 3326257) (lf 6979616780) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11342520455) (lf 3342697) (lf 7231952420594004721684) (lf 11342520455)) (node (lf 15839109290) (lf 1008923973939544080) (lf 9003002003250161090620) (lf 15839109290)) (node (lf 1513271052884099088) (lf 666607518017028104) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8389566549) (lf 909835982755938374) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013707411) (lf 89620667334684) (lf 846774590507466788) (lf 12013707411)) (node (lf 1499191) (lf 864786797241565230) (lf 1499191) (lf 1499191)) (node (lf 189121973370964) (lf 120952655151116) (lf 189121973370964) (lf 189121973370964)) (node (lf 2072701) (lf 1062968266563772504) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 107214866645050) (lf 9002812839971183280166) (lf 1286173)) (node (lf 35738221912093) (lf 8855419034664868462636) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990885) (lf 122610042732580) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 7969822176946659196936) (lf 17249018049) (lf 17249018049))) (node (node (lf 3020201989) (lf 1117024662070427760) (lf 1098976173398753330) (lf 3020201989)) (node (lf 15503843527) (lf 123158187900992) (lf 15503843527) (lf 15503843527)) (node (lf 110016824881924623630630956) (lf 1004423675128807474) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3408193) (lf 97861903990796) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204363) (lf 3260747) (lf 107759119400972) (lf 1204363)) (node (lf 101166412513416) (lf 1116985076229275664) (lf 7969885253729721565240) (lf 101166412513416)) (node (lf 12175328519692063694914) (lf 9150548944137946316878) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 1098983324787834936) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3416479) (lf 7969876226739257507860) (lf 13624369291)) (node (lf 7583686673) (lf 774704903452196892) (lf 8707836088069808390212) (lf 7583686673)) (node (lf 1089988771729391762) (lf 74773166686216) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 111063492853834) (lf 16577781975) (lf 16577781975))) (node (node (lf 1499287) (lf 15033983144) (lf 1098979471933243428) (lf 1499287)) (node (lf 66524816023607) (lf 981890283158061120) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 1004411578487455764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224522429) (lf 765686706262343688) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990895282651873428) (lf 1116999922857476160) (lf 6936804527508742930474) (lf 990895282651873428)) (node (lf 1135011022429847708) (lf 9298023799943902789678) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315693605) (lf 1004413778718703654) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 9002983960264349253640) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 747678904554389524) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 7895990169053459496976) (lf 8117540271112959230008) (lf 6862972516324592599178)) (node (lf 129757137682628) (lf 138553498501204) (lf 129757137682628) (lf 129757137682628)) (node (lf 62129722695761) (lf 122608163815484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956871) (lf 819744752043212816) (lf 8117513229723985657876) (lf 9731956871)) (node (lf 837769598262853778) (lf 927827290783072284) (lf 972892974139195472) (lf 837769598262853778)) (node (lf 64327403610181) (lf 12818087948) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775554777) (lf 115455096930384) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12416360585) (lf 1116999921515298860) (lf 1062957271447273508) (lf 12416360585)) (node (lf 94905178124558541550665770) (lf 1117012565630582874) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853149) (lf 1099000914557960212) (lf 14832853149) (lf 14832853149)) (node (lf 2105595) (lf 7969660047360073564168) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 119859854393428) (lf 828760194950823986) (lf 1564827)) (node (lf 869299194305118368) (lf 123157516812342) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577781927) (lf 1004403883382341674) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 91262015537164) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3342685) (lf 9002758786880050085908) (lf 11208417415)) (node (lf 3020201997) (lf 8855301925681393827856) (lf 8117477222917199183932) (lf 3020201997)) (node (lf 113813078204559) (lf 1135039062526099568) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 990899676537126980) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662170760) (lf 1134996725959720976) (lf 972868784883023908) (lf 87970662170760)) (node (lf 4094107669) (lf 837764099965665324) (lf 8707854113463434182744) (lf 4094107669)) (node (lf 103367511432038939215052822) (lf 108864469516300) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615675) (lf 1004421478253002834) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644179) (lf 878307492667850806) (lf 990910671452045348) (lf 3959644179)) (node (lf 35738222026797) (lf 8855301941074556616748) (lf 35738222026797) (lf 35738222026797)) (node (lf 1013431976714764448) (lf 122608834625572) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658067577) (lf 6789203534629336137736) (lf 8658067577) (lf 8658067577))) (node (node (lf 1581217) (lf 123159933640794) (lf 8707755013380910923826) (lf 1581217)) (node (lf 1459221259480481796) (lf 1135009369000935482) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 882803389875388466) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 882796790993436684) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122437) (lf 3260781) (lf 7748461254658811691028) (lf 1122437)) (node (lf 3154468903) (lf 1080987065535823888) (lf 891820483728162884) (lf 3154468903)) (node (lf 63227757764691) (lf 860278797419986952) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135043461982863588) (lf 122608834707526) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013756563) (lf 981891931620196380) (lf 945853783786012708) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 1080959579355742254) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272279) (lf 14966128652) (lf 15101272279) (lf 15101272279)) (node (lf 68727329235005) (lf 120953259155548) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85835946946058649289785356) (lf 981891933633462330) (lf 9002857875967457067046) (lf 85835946946058649289785356)) (node (lf 8389107757) (lf 9150666019036560490540) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 12818645028) (lf 1990887) (lf 1990887)) (node (lf 9482761497348356702400) (lf 9002839845076273135624) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10847144912192639614982) (lf 756690508969115664) (lf 7453331383668640809016) (lf 10847144912192639614982)) (node (lf 127008023109831) (lf 8043744292016778559552) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314358828) (lf 1062947375842844722) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3547567) (lf 882806686598234124) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p33145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5e02b86d6a8671d6c14581cca863018c2e08400a85f0324062802687c30f241f0542d875e1a6408f8312a857507c3235429a85212a426184bf213950a6a1484b70966427aa14d0bd09964a4a8c1c3d7093d4176a14905d0996460aa14c4b70966416aa13c4b725294a5e26584b7252d1ed63ff87b4a84b0584370847d0a31508e3748352a7d74fac89b9047096244eaa10c4f31669507e31486270b1d50761d7811f061d223e448888ea837429c95084ab2535506686692a3096a4b6a24fc66b093d505e0b28196a32b156434f83fb09d9417e82f9195096a4622a0acd3f1dda12d47395413a12e49b425a925aa82307842848150893f040c24f540f8a5a315aa06c3d50bd6163aa05c5550a1207843b7856086ab0eb41aa5409836206ec0a654078a1207842b047d18fe61f42a02c1b9038e0532a01c0f9094150069fb93faa7ff12ac25a8d77081235628abd157095a129489c5157a2ae12e489b53fd9afa35c42528d76858f0b1c013823b02de0d5a9fdc05704214fe62ab855909354fde2df85bb0eb54fd61188352a7e707540a653f1853e2e729f7c3d701f2127a9f6c6e906a94fae9f5904f095a414a9f5c4c7096a45629f4c3d7093d4f9e2d9804f0b9201b49f2c8750f3321843cc5283a5064a24226929086af0eb41ab53e3875a1ba41ab53e182ce06729efc5eb014209129eec75f0ce61c1a9edc1d701c90a4e1d88292a7b30eac0ec83bea7af165c2e453d5851e4f4e31a86310b1d0f761e483dc845f07b4048822e8acb1de42b247cd84b61f321e3c77d078d4f462cb83e0a79f036406e8f22a79b1d2439f86d4a7971d8438353c9824213aa9e3c3ad0cba19841ac53c5806e0f8a9e1c1b10376053a1f1c59d07c51f362ce85d7079207b40488037045e1f341f1480990c220229e0c1b1037605529dfc5a70e461a029dec7250d054eee40587ab8fe61eaa9dcc57d0afe1bd298ec5c126394ede0858180a76b1df40f383c4a767030407253b1872a4ebe3b883c4a75b1d8c1dc53ab83c60f129d4c3c90b3a0f7a9d3c09110f91b8e371876b0eb54e961e9855b0ab210029c8c1e527214e8e3be93a08fb3025c11640e9912e1f62071c0e9036a038a9d0c55503ce15920abc1570b46167c9544157a27e166c8a0415382a606cc0ab44a38206128a180c3a706014e7e01883df273b01a49cdc79310054e6601883dea72f0f4c02e80cd08014e2e1e9855b2716368a9cac30526394e4e24a8c148f5f227c3d746e582420552371c6e50dc6163a9c8c0c101cd4e3e2f28638841f07c4107531d83e24c729c6c3ab078d4cfe2ad80cd267d11a61e9829308d24e2e0318400a713047c0ef832502a94e1e370816106814e162ab83ad0de61d6a9c1c66b02060b0a9c0c0c103c6037a0d0c65b0b1e1a54342419f833e06c40d0537f8b6e01441f9537d83ba03829bdc1f926f301ac9bbc7c10f2722643c953758c5a193236bc06308211b4e36b87410da54dce9ad87c2a6e31bec2fe487d8056035c05547898f1221f42fc536f8f0620029b6c24b03f14dae32085f8a6d309b49b3c63f26cb17542fc536383be05429b0c34b03994d7e1ef85fd26bb20149adc88b10f94d5e32085c68f9b4d5c3e6524585b249129acc6a302560c4a40cc81926af225c4005355827204b40e653538b4200ec26583e2a6a319a437982c4a69f1a8c09584ea8f5322143d4534d9032225c3ce534b82f602c29a4c62b0c994d1e3168292a68b1b9c2914f559eaa098412f8f2a9eab3c741338f548bff15542b245fb8bfe15a42fd53438276194609781cc8c97192c3a18650a68315ac2e340f381ea03cc0e653358b921f2699a87c8a67f18dc234533d876218dc149473387620a42398c7310e7e1cca985c1f526154cae003800326554cee2ad8468902b218440a480d912e20623c1c78310194ce600280010b6a07f299bc80d266b225c4365333912e1f32998c80f10354cbe00280030bae08b241dc12103991e2e3c5883aa65b001c000886f8b660fc23c3c78710dd203e3c3880ea657175421153298bfa206444b8878851b0ec41465327912e1f22992c5b50b914c8e07c8114825304940948026824f049c0918026a643047408d8026878b0eac1e2531f8dce05a4291531d80c6084298dc557084e11a298cc38703b20f1298bc7e91152226a98ac0f705851a263a3874304660a42341c6890aee1a0a587d31506420c6c5875315964a0c74582531384c2097c1258feca623458c1338fd2a61f45b41338fdaa47348e425284b9241d48e690884ad24714c36322864324914c2e07b866105854c260d981bb03394c1e0ea811f02a94c160f8801d0b02084a980c1b5037a06720fcc1e903f14bf60f8857f0572084a97dd2fd26024bea97ad2f5260a0b2416e90fca60b471c1659126a6034c0489882cb23a14bf697e82e105920b7488453038e8e1cfc0b38354a6030b3c17290f6a5f74bf497d52ff81ee009c2c582c4a5fb4bf416a82eb21e94bf688f82d1238528de14e82a7146d4bee88591b305b2482297cc6430c8a49e297bc6430c8a47d297ad1b722260b4490052f38e8e1d14978c05b00be0732523c29d054e291a977c7450e7e05cc29152ed98ae13cc62252eb894e12e485f4f1ba5d63c6c015802f1f493c6e9758f2f006a3c6a975c02d006600e478e40778b1a162c03b8081004d) (ReplayFast.packedGroup 6 0x2aca6ec7a51015536e40583dea9b31e1c40154d787ea11aaa6ac03f2802009aa69c3f508c95346938908f0996494aa32c6e728c9533e1fc8466a99b4c7420954cb823e0542a64c575298f161434248a5848608fc2f588a4a98b0fd420554ab8f661feaa54d4ab04620f140d881b52951530e0888196a983081c15b8026a7571dec9d554a382b6528aa5fc16302ca009aa5ec16b0399528e1b794a2a75f078c9d7482390a2208aa5dc16727c552e62d58684a96f1e9444154b58d361d6aa59c6650eb552c62e494af8f0e1f02a56c771287152ae118873f0e860d5c0de9476a95351dca53c74b06ad52960ad94a38dbe0d0aa50d38306a9527e2f182409fcf097c7f3483b8ab220eaa4ec77928bd526e3bd864ea93322243fb5497822604440135495905221a2a49c4ff0dc9151e3b78546a9231df4a3e548f8a8a076ca46c77d0ac5522e0b49464a9131e1c43d548783f6086aa29c76f0a86514a318c28d052618c412254638a861dbca3154858f8e202aa41c1c3029952060938314a8ff1bcc293547d83be0cb49c6547b8c26192a041c08326f951e608f8312857b1bb40b582bd06b151de1188732a8eb213c3d648a582e614923dac7b5114951ce04380e2a8e306d40e1814ea8df047c18a546d80ae083a2a3c1db0a8e158aa35c5430ac551a60b48524a8cf17bc2245465884e1492a31c1e70ac55186213933ea8bf076c3e8545d82e61bcc292545b87ea119aa2cc0c10e65515e060944ca8ab054c08f8334a8a707942b1545182ba1b74a27c47d0a3151363168732a89718dc39954498f16201aa22c3850589510636e8518a86f070c0aa543387560f1aa12c509283707842ff47d18a8a158a3dec7d10f795006029805503994fd60ef938ca7ab06bc43453d18c5611aa9d6c3f509d94e9e316828ea73f040c33582c4a733003c00d8114a7170ec4a2242c783ea0b1a234c3b108d14dc61d89432a6bf0f249af429183e20a429b6c3b127a94d2e0f89400a5ff0f249cf48b1810a4df2457c02f26f522b60f89436915750a4a0d48a980664d2a44fc59b26e122760fa92fe91330eb4a2048978a9e5092448c03127a1222e1d893f4910f0e8c9d643e387920f8a437c5592715218e1e493988fb3176c3ec486184b64e9a42ac3cb10dd1ffe2cc936c845707b4115422d83da08b21f6c3cb07d90fce1e583f286070e9c18141ff83d607fa0fec1eb03f9108e1e6842285ff0e9c17f433f874a0cfa141c3a905050ad60f782b487730e8c1dc43df87920f7a1edc3c907b512361e7848c87df0f2c1f743f187960fc2244c3cf091112461e7849089170f3c24544578aa6115a28bc54f0a2d1ee63ff87b88ffb1ffc3fe47f18ffe1fc23f3c7ff0fcd1f4e3ff87d2835f218c0d7483f90c620fa3d9c8630f6520a643188288fe7218c42a400d8fe600323ebc7f30fad1f1e3f987c68f4b1fcc3d2479b8fe61e6a3c6c8610f1920c643088308f4721843d14827910e209a41ec89110791f7644887dc908722444214889913e2272428c89f10a11fae44f87ea90cf22a4433478f91521e3a427c8a9109d1fa645487e88fbf22a43ef4885910a222242ec88510b92136442884c90b7222c42d482f911620ba40ec88b10391f5644587d48f43222c3d0484991322122416c8991059219644b88648f03225c3c04835912e20d239ec8ad0e79229e458873c90d722ac39e4869915e1cf2433c8a70e7915c6433857090cb21942b847bd90d615c23ddc8690ae106be3dd81ae8f731ef40d747b78f7206ba3c7c7b7035d00363c7800c8f1b1e3400647858f0a00323c0c78100190cf61d2833c86830e941a04343874a0d0a28dc54f0a3514662a7851889b7154426d44dd8aa2137226fc55109bd11562a9845488b7154c22d44598aa61162210c3cd084110961e68424883f0f3420f448f879e123a975c4c125d5508e1d69422a68b155c9a245658aaa15921e3c1e7078d501e2aa9406a7f707c49fd53c98ab24f22a06c1f328194fb61d693eca8070f5ca0153958b824e529d9c1e32765128e33584a2a6a70f249a9535183ea4d429c3c3a5270d4dfe1e5937ea68f0ec49a3531f8a824c7a147c3b1051d11b62ad846c847f07cc11f424383e6090a120c1f30481147e2ab851e886b0f5421a531583ea4c52233c55b08cd11962ad846488d7156c2354311875e0c4218ac3af06290c5e1d7831689370f5c24d4359875a0d621a9c3ad06a50d461d68350842307c4108420d83e20832109c1f1042509160f98244857f07d415f42c383ea0b0a24ec3d70939082e0f8820a89df156427744ed8ab213b2275c55909d50c3e1d7830e86270ebc1894689818a1a2298cc3ad26310b060fa82c0858b07d4162424783e6091a200c3d3080112861eb84a089cf156427344e98ab213a21e0c3ab07810f0e1d583c2877f0eac1df45618aaa1582293c5570a4d148e2ab85228a43155c29045258aae14922afc5550abd15762aa855c8ac715542b1543187a650c2a16c32b28594fe61eb93f8a7bf07cc9ef53b183b24ec29a7c559269d4e0e0fa9382a6b30ebc9ac54478c5a193a148c20b042216ec148544581f203cc9e49396a88700ec1f0484590c621123f1c8910fc551061188350a87f0214a1ec0c126f9417e0b38196a0bb417482f543b83b20f12a1cc1df078950de02d942f041d50d6300860b0b1d)) (q (ReplayFast.packedGroup 6 0x1ffc1248d411b7155861d783ab2ac1569613081f8ab47355416c8ddcab43013c036559f8f821e1c9ab559d875a0ebc1d8959b85820afc2bf95998036084aacbc3ad075e378c6868e98ab2b04541cb8686ab2702440555591aaee0ebc1d885af0b66084c02b8c90ab1f00bcac6c04f2b0d562e1d683b12b1317ac0508246ab0f202c3cd806ca9c7538c2e45585a95e171aac1c5db08455606017802d1a113af62268ec90a223af2691cec902f6348aabfc48d2afb1e2c409557ba6ee07e2abcc7570e8e193c0e4846b19f6337c672844d0c8a29b2abbc3af076255a62e080630425527e2be8db58032084a6d8c7bf0f8a1f0c40687a326b6108c055846f0bf136ae2d983ec9b4318fc2fc4d99812602ba6cac65f0cfd331666280aa9a830eb41d8949e960b2c146a04d918b264daa686c66105810ce604880ae845f0ce42eb822e98ff164c32085cc960b2c146d58d91059636541998c7e998b1e843e14c7f9b4236ac6c882d91b6a0b446cc82cb1b2a0b5c686813f18fe00bc66287c503f2167caba8db09b4336ac6c882d91b6a0b446cc83ad075609241cd87232ad133163cc8dab1b220b5c68682cb1b2a04fc63f802f1b423312abac7230d0555ce3e2880907bd55c639086829b4301c406b8da0aadf1f043c387c326b6166413086410bf215ac2e2556d8b66013c1f9556b811208729ebc5b327ad559627093eeaabb02240aa552d8cb203c42464dab875a0ebc16094f50cc234341778db4960b2c14aae8d90960b35046d5952d075e0ec41d582d7059634346ca813f18fe00bc5828af32aca0a540fc55699b6209b46625561aac20cd26d5cdab0b323502ab3c723073555963e28799053601c2ab1c65f280555863a387532abf1b3c0a186ccaa5b557caae8d91075e0eac6a082cb05ae0b641688d951a1a36d46cc83350d920eb43a381b72a5a1c942b08b12aa5b0eb43a383ab073a0654a968b12aabb0eb41d7955caabf0eb41d782b31b22557616094f50cc234346da82ef1a81556e1d783b12ab3015c105555786ea221aaaac3a50dbe219aaa9c1b5037a065aaa8c03d07b65216a4281f8aa9f07cc0f8828eaa9b125c277554b8ef651f2aa4c7730c9152ce33494b2aa8f1a3c159831d05fd551636f8708aa8741f491b82ef222553ae013942f29d555063998293046a08142c7553f836a4ceaa9ec121029d54ee04d844283af075c0ce553983be0efaa9bc04d006201b4a9ad39b07b954ce0b986f30a4554c60f0946b8ede51aaa97c15b0dbe0d029f1c38d27c552360f3948caa5b076c2b0552b87220f12979c74325e60a4a181c69102320c0aa94c1e32a3f0cbca8f552787060dbc5ac55258fc61fb2a91c7eb10d554862d283e0aa3f1ddc9c6551d8a5e14b461f551b84ce09847eb551984ce09847e25517a012097c88e5515a2d2097c81c5513aa26492435892e8aa271ab435a924ca6234c44130825f2065544609584eeaa1f1a3435d550d82c6065aa85c10101fa0732a52cb15169252945495509833a4f840b28244aa0f0eb40b381ccaa0b059c1ab550382d254062168524a9ff1cfc32754fd98ba2a042378c2aa9f718dc066846aa9f329845238a848e17046438554e1880a0882a5dc5e3048550061c794baa6a30e5c30d827aa5df059c9f64c078cc21a125fdc15d0a5a4eda452d4ef02e622941ab4bd58192081c1494bbd8e7e4bba17ac2f502da0afa4cec5a70d011ec602681fe8d1318dc3d843c7851a070c18b42f5a706267416042178dba1c22091c2f5078e29846078123042e53dc1528b6082472fec33b86f70d0629845ea821718161a2409183271649048e5308bfb0cee2f5460582170dee1a0c0918689977a0acc344816902c6301c15f852b23e5267633485228d1315544ce899f053e0a945ce8b61076206640888113285e073499081310d121582091c123181522763a493510625085e2a28c0a824715142aa899d133e0a7c1528b25173a2d8410094e10466048c0dd81bd062a1d3c1494123875e066410b940129aa00fc44e8123061d53de1c593e08fa30c3c34e82c4878f0f1c540877d0fa1523e1599386878f523c1e3832d168553d607b82bea9e704ac27643c787560efc1e3839118ba0a945bd54f1824213b2a49c2a515dd3c1ea17829295770f5c1ea85208f630334149470b8d220c0224fd33f27be512a17ac2f515762fa456a42f585ea2a04530877d28fa287a17ac6f7039e0bd43d8899f133a302c2aa868317f614c433b810b0e16301c29c93cb1e0e49dc1d0839d053e1bcc0b98b25173a53bc291823101f20d64a6a849f27060c9ca49470b82ba1b7438554ef885e05c42924c5b884e316a9e5c677021643323d8c7b10a5214c4a468c3c98b71cfc3a18c538a4a2fb60de933a8f631ec45f48bec83071ed40c14bed853e0a945d894a916f51ec60e787b117d314249d147b1987a2fa433b810b02b61b7c385c1810f6a4f2a17ac1cf181e31749da8bed070a2dfc1d583c706321df42b185290a72316c620815d0dba19dc08593b70f621ecc3ee88a305ea09843854bed839e2fb40ad877d2746158c294853918b631049db87ad109e225c27e8c52a9db165c1ef54eb84661ccaa74c1212759539e0ae8518a9cb06f429254e38f0e15c2a70c201051e0a343a794a183860c52977c17329424bbaa54c3852951512e066944aa9bf) (ReplayFast.packedGroup 6 0x34ee32c848e9a471c8468ac5a70d0d33ae14f81fc99cb169401e83de99b31b2434147fd8ffa2252666d32703f933262eb85f898f70f849ae85f898eb007c15f4ba3875a0ebca7a4b0584da07e244fc5d7113d029e58280a7049208fc5d18cd9014e092c63d40a797462c1463a8ba318f62c1405380352b3a3332053c0a7199231ec2cc81f90f821e1c5fa4cc997462c14abb8cc899bf16cc02785c700d611bc1f84cd9ab3a36e2664d59d1bc533169b985f8995b013c6564c75ab3a37a23e7c5f90f9e220a5d1ccd918ea31ec0538599160a55dc5d181f9198a1f0c9ad8d450bae17546e2958b1ce9331605385b31746336463a8c7b0b32567c0fc4c918b66320e31f85c697472e8c58295771d22336463a8c7b014e16640fc87c10f0e3b545fac5b319092e8e66280a7160a55dc3ab81c90e8e06dc1d883ab087211ac072864f1906337c6758ce52af219142268bf505362e8a641c1c9036e33140728439087a336463a8c7b014e16645829577075e0ec498281f1037e320c03280571a760104ac8821303f215f43df87c50f8220343d187871922028c0138cc90122564c19c80d91cf63a7c69185db01f2109475e842299931d5c3a3864f014e371c6de80d90c8a3582648ccc5087a336463a8b05075a0ec411f8271048e022c05580af01b23322641c7570e8e331432781c9036e039421c8cd918ea31ec0538599160a55dc1d683b1192203540fc87c50f46564c0558c83011635b2664cec902fa38ba641ccd918ea31ec0538599160a55dc6648dc51906371c02780d726f533666ee8c7a998b31ec5828cc5049208fc6e0825f18f5331663a8c7b014e16640fc8c7518f6029c2cc87c510120f7c3e287a319b235e405580d91ca1321632285c698eb31ec017803d160a55dc16582d9198a31d46428cfb8286104a662cb050e8e0ebc3a983b100ae34ec1098e0b1c3e15cc2bf84090daa1a12656c44d07e1029e58280a71a76385c63d82cb1a811f3e3e381f8814f32b467d8d5b1e1a029c2b487ce814f33ec68a8d5b1e1a32b45828d670b9e33146e685db1d5e10e40534cc59a2a31ec01783ad0762091c04580d5198a07e268acc7b160a092412a823f1b991f3e58295771d16013c2b38d1508723b3c757844d01261f3c1f84d679ab63c3467d8c7b195a00bc0fc8b052aee3a2c3df87c5101a20246b38e6508723b3c757844d0126108a6b3cc7b005e0f7a6adccfb18f632b41368d5b1d5e024c6b387c50f4621f47674d6798f609b42cf802f03f1356e63d8cfb04da167c656802f2b1637340fc80910f8a1e8c65fc0d5015531ee6bf8c7b197e175c2ea8d8a997f2c1465f8c7b04ce55dc6ad8e031acd3556226932b26624cb263dcc7b1b0a2c14abb8d5b1afe1d5c0e48747036e32fc01b8df91aa9381e14b82a117351e7e3cf879300d535861d783ab0b96297c18f8a4e9a8b164c58286410bf209241288267047e332264ec59326ad325e2d985c698f731ec3ab874707620eac6bf8cbf1b0a164c64e8d450bae096c13b86490c822d4c5af85f90536325c4404c9d9afe19046bf8b052aee356c11f82492b1635842ea85930b663272701c5930b6618fc64ec5c7291217e264bc7a32b2532460e4875708d6324464e8c970c8a03642268a6c98f731ec58295770eae07243a381b71afe356c6aa8cbf1bf310e42358d671ac211346fac64f01ca191406c8a6c8f9f4cc4211422f845e1f3c3d1833898f70f645828d151afe0f7c401878718f537765828249047e097c6e0c24b199131d601c958118e9362e6a2958b1ac135e604880931b82562c7254d7380624e741f04d6d8bc6091a6a6d57303f1352601895869a8356746fc423f875a0ebc1d88241293e08fa68acd150b32165c6aa4d159cca16946bf4d0995b60a6c5704cb78f0e1712643c2a7053e2e4a63dd5771ab616cc2e386451acd1ffe2d387210cfd083628e849a838b161434040a7ab3a029c6aa8ddd2b460b441658e6f1c46382c2d387230419029eace95770ffe356c6a48cb71a9a34ec63d8031009e029c6c582db05aa34246a881c50e4e35e4262958707c107161d683ab073a0e6c0bb8195049209c46bc8cbf1a8a131464383e0814f55dc3ff8d5b2b3a352465b8d4d1a7631ec027803103de0f241d683ab038a342407682d31aa21c8c1ce839b02ee09241388d45197e024406a87810f3a029a0e2c5a72aee356c69d8c7b009e00c46bf85b3038a1d4c0a184ed1ae608343908d7909720f84400878307e6134c6b68cd18cbe4fba65bc3ad07560b3c1648d8b1aa21c8c1ce839b02ee09241388cbf1a8a00dc1ef8c87a9ba0ce23ffc3ad075600f43ff8d4105a20b5c1658cb70b4e37d4643839b049209c40fc87c50f460eb41d5839b04920e740bb820d1b7a0ce4668420d875e0ec434386830afe0ccc1064c87807a55dc7148e071a2a050c71c8d3b190e563c1f084a70d0e197c71a4df5807a55dc39187211c52381c68a8e3d028638e425c83e12b1e321c69dc2152ab532de01e95771d3234ec70f9561042a32dc0278defab0e0f7a6ebc7230d0d3506ace95771c06565c6fc8d41007a37bc0fc4d41875a0eac1248d411b72094cab38dd69bdf169c3e287c110121e1c1f093d70d4e1a14341865f0e4237bc2568df48fff00f4ace957705b2378c6fc87ff0f8a1f04404878707c219d49eb47ff83f2))) (q (q (ReplayFast.packedGroup 6 0x3bd42048cb11b0634d4a0280ef005a0c6436484031da6191c74784d709aa11340278cff1042206c3cd880f00d20fc406880db01a615bca7e800d0d7a025444787b699ff38fc77a8ed302f23acc2018e8f089a09e46e28cfe9b0716ac0a18e1b0a1a301c6fe82cb1b0538fe59a85590ab6134c74794311b5e1014658804d1c7e00bc6c14e3f84f201b43c987c11b06167c0fc826d19fd373e77283d709464c147988dfd1a6a0b6c78a427999fe3c440bc8e3f04f2110413c8f0102f23acc0e581b90aae156c7698f311dca14445638d351b9e129477a8141080632c40708e8f26bf035c2268a68958f06e40e08557020e05ec0cc851109622b1a13cd48526be34d43908b3507b21a0c691857f0cbe19847728dfd04f20b343648e1aa6bf1c8459a843d260a3b943418d230afe143413c4e3f9e223c549af8f011c7e10f4a448e1b26a7050c09f84149c7f3c5469a95791dca38fc3d4880726a538fe077949f006615542ab810f05da05dc71f87270a9555e62ac9578aae7128cab9549f899652129a9d353290b10f4734535f9e2a4d7cac38d34a6bf05e478a93051dca12bc6e7ceb31aff144444fc5550aae30d21eec25b113d05e62ac855702f23b942ad83dd086a007c24e43dd82f23b942c293f882f305e467f42798ab2156c77a8d7f293d08be2aa8c3e82f3567c6e781791a6a0f7478885d70e9a07046c1859f04da00d4a42827906ae56a411786f7086e4d7c734422f9e2209b4ad48e3f006a15542ab854b02ee044411795a72b1e37f2ad4ce3f1e221d343a281b903823c04397819d0e0205f455355a79c7e0bac78a5485806a0f74788826d0b3e567c6e78091290a05dcad180aea90b00d41ee8f1104da167cacf8dcf290a568e3d187c503f1567e2ab855b2b1b02842f58434a90b00d40bc8d3507ba3c441369593290a39a4ac68cb101ae3b4aac6cb3502823bd426984051d1d52161e785550aae521425684b32b1a3c02a42c03504da167ca4293c4ab2303dcac7c66105890f762ab855b0bc210e421d8ed3086a39a4780808b014200dc2568dcf07ba202c3d28e1f04aa360a0bcc0ef006605e47888439087639a478084b502f6043c3d4880707b905e60bc958f2b2239a408381cb037207042048cb1086e3c040cc8ed301c212c4acbc0d7140d564601980ef079e12d49dd93c4ab1f05e401980ef020e0f3c59a81c703723bd40a784d309563a3c08787a9080a201c9e28e6882f315542ab817702f605e47808e3f2b0e563678a958b8e4a152aac3c2ef1b05560637b854aaaf3460cab9c2db1bf9559e20280e0aa4315642ab8ed4aa231984343549f89a63a3aa44c2e51b052cd659a87550e8a15542ac855727ae527c7808c452a224c147728511095a3acc7348439291154460e381b91a6a0544a0284c7081239a2a6cc50d0d05527e9eb949f1cd22cd43aa87451da65364323843b1d66386c0e385550ab21d442ab855b13a630742268e8f286236bc18a8bc505f237f42518ee5096a12cc69a930b1e2953667578ed2a93f1d543a2843d29133b4c3238eaea7af15642aa8c30a7774eec087539d9092200a59acb3526f71d543a2864ea6e71d543a28648a663132c25a8f1526533cc477252fd80d202a475ec7a10f292cd62aa85591d7a313463681cb0aaa156497e8c01054e2cd40418a76a5fb156c2aa8559183a18842ab8c450e8a06e42a6832506620f141c28bc5189e0d6c5f1868f0eca1b84a91948e9d7b15542ac8b71189a0a8c59a832d18013abe0e585550ab206e42ad8c1d189a11bc53b808501c13a7e02692fe9d2300ac06a825f1cf755ec0384e758ab2156c67f85971d3e33d47578ebd1cea1ad46698e7b07c2202c3cd813f18e656347484e759d3e33d47578ebd19fe165c73a4ebd894e4c146784e759cea21d44048e7b07c13abe65e8ebd197a33fc74f8cf509823abc353803b0b2e0f8440187871ce93abe65e8eaf19ae4efc3308ccf05ae330a757d32919793a7e67f85971d5e335c74f8cbd00764bf41f088030f0e39d4353932905da341a994c5a70d0a19841698cce9d3f33fc74f8e7b260a33c42cb8e990f36202c43b83e11cea12b4353957119f13a7e9828cf119fe165c6838e7b09663a7c1f053058ab2155c78652fd899612d46838cf11e63197c9fc4f0d81f2127276ac3d709453b2639381950a953abe73d859707be200c3c38e750d4e3abc65e95751d7b341c1778cc299d7171c675806a9d5f39ec2cb83df1d3f202c3cd8e989d173a2c6714e998ab2156c0a08c732b423a460368ce3009a3a2ea188cc69cf700f46614e758b2e15642ad93d719c650c49928cc69cdf165caa84e658de605cc1ab4c7b8baa167463d4e5183be0cc49c64e4b83e2086271ec7730da938e619383149c6b53642e34e2f8d6a1722714c30525fa0b0a711c05103f9387e06c80aa8fd71fac1a04e179c2e0b6416d8f2e9c2f3cc41778f469b63024c2ea8db09c170c141aa4e038d5a13d26fcc593192237a6a5781f89bc7024c0554ddd829204dc0e64dcd868a0b126e2c0931b89371e2d9804f07e137162ea8422995b16cc6564dc1860a08426dec5b50f6136e62d985c89b170c141614d858d4654426bfc40100b210526bcc0930baa4ca42114d6d806a00bc7934d67807a54826b0c7671ab70ee43fe86ba9a8b1b249de4d3b81e234ea6a0c5a52aa1) (ReplayFast.packedGroup 6 0x165c1ef88030f0e202c3d2855b0ab23acc2aa85570b92171c3ca854b02ee02a4693846f01ae307460b8c7909e6101c69647958b2e00dc1ef88030f0e3acc2ad85592862343c2e487211a7e1ab469684071a4e31e406b8e9e8d57348404a80370c8231ec1368d0a8bb3347c0dc81c10bb2065c3558d1d012a30e463c840700b21e549d28d3f0ae615fc3928686987300dc2cb855b0ab2347ca188d0f009a37ba2eccd1f0bb23474355c40518f202543aa81cb0e8a06e42ab843d1a4e038469c864701ae18fc53e45d9812a17640498597006e0f7c400880d084a17543558d388f2b025469687450aaa1d442ab866f0d5a1b3462b46ab9a5a02543a285550ea2155c2a587211a7e1b3435684bf187117662ad85591a3e50c468780931d66318c2aa854d0aae101c63c802b1a6a34742ec859707be34fc400880d0a9610943908dce8bb31654026802b01260f7c400880b10064c9c406879b0f0e07fc0fe8425084201ac2e485c70d1e02ec31185d901ae1aaca4a845881b702542ac855b01b61e546988d211a7e16546368d1d006e13141f0880b0f363a3c7518d1f2862101c6878c791da701340364ea39a7e34c475180931a7e34c468e84c50b2a00dc1f08801101a10842268d269d4715642ab85111a520f5c2518d119d463442759c5590ab616d42d98d0f2862347a751c2d91a153a3e69f8d311a3a131404a87450aaa1d4469686cd0d5a30f2636cd3f012a1d142aa875118da34b436686ad1d6531b66368d290a2234d26e7c5d51a7134d669381cb0372155c2ad84030812347c63c80e126bd31b61e88093079a15642ab84a31a224fe424e81ef0afe03ac00d8409274a31e468f8d27005611340278785101e371a3cac0db039615540dc855b0f2a11049828e8f1b9e34d4201840901c231b406d879508823a3c6e78d351d4612bc76e81cb0372100c2048e9d01c232ec13cc44d01ae09e2751c0db0f2a3a3c2888dcf1a6a1d143a885571d4630e269ad3050e8a1d442ab86cd1a6a3b4c28884a518713b4e2aa8eed1d6712ec61e4d358aae3bf476f84af1a69373e3ca80db08823a3c9828eb30aaa155c7698efd1dda12946e74ed3812a1ab476f84af1afd3ace9828095039606e42ab855b0286050420180e11d663bb465d8edd1d3a14449af4eb38aae156c3578e151c26383c2578511089a3052747c0951d763acc74786af0d5a38440a18ea89d671d143a8955e9d47050c3674e8f9d764c1475284af1d0b155461e4e798ab2156c2da85b31b3e50c473c4e698286353a71fc5590ab616d42d98d9b2862392270dc25f1aed37f62ac855b1b4e50c47424dcf8a2230d26c1c5590ab636dca188e9c9a6b144461c479581b63c2c9828ee11d5a072c0dc855b1b06398476687951de2102420180e11a691e5625487949b070f642204cff9b5250c474440db81b61102653c037015e29a63d294da94cb178c30e40db9e6215542ac855b088a299467f80db1de23b84766879514d2101474484d3089a3072534cecd039615542ac81b90aae038465580d71b0629ea3d0c33302a91e5676681cb0aaa15640dc8c3109a63a2420280e109ae32aa06dcf31039615540dc855b01b63b043ca8c17089a3a0420280e109ae328a3cacec10126072c2ac81b90ab6329c2268e81286210146d280e11946013401580d700d629a43ca852d0f4202a2653c555037207042ab855b184614b42958ac3185a1c8c0ce40db8aaa155c2ad85111afe12947638dcf01ae036c6534dcf9d8e072c2aa81b90aae156c53480e101b7101406d8e8499ff072c2aa855903723a947548ead1d46129461884d31cf2101407084d7193529962228f31039615540dc840901c233fc7528ead1d46326c53280d714de15542ac8d8388fa29da67fc1cb0372102407084031e62156c67f8ee11d9a34d6655856f1d1133fe0e581b9081203842018f310aaa156c532851118db3b046518e8101ae11345354a65837207046368cff166a06745324cff8aaa155c61a85550aae14c45ba861b18b131b60e581b9081203842aa855718da32c60528a7a98db06e42aa81c10aae2cd40ce8ad0966b1c8ca6c4a698aaa155c53d4a658aaa155c568489f81ee0b123dbd30b1c011af6182930a8673096c19c94dd07c515be06b844d04f2299226bc0d714dd121602885b707e110662ac8557093a4fe400d857f274909e62ac85570ab6299c23e8a6882f3210c3db40d380b24e9204ac2790bde1d543a285590aae3b4c32380d3113e10646e78279012a39a42ce8b35090a120c26b8cb102f220041ed417984f20254734859d02f23acc2ea83cd0ab2156c4068423089a3a3ca1880591b5e4e940f585af10c9135e13c80951cd216740bc8eb30baa0f342ac855b0062218c400880d0846113474794311b5e07ac02687808833034c13c81791d66156c20c86431831034e13c80951cd216740bc8eb30baa2cd49988d35260a3b9423e84a71dea0504658803110c62004405880d0f361094004806c812b1d5413c85ef0e8a191c76980d31dca2cd404a847d02f23acc0e585550372156c60b8c3b089a11bc747956714dd02560698ee5012a3c540bc8eb30aaa155c2ad889f09523bd42018e8f1da6036e2268c2281a7155c2ac80951e2a4c1469a83d12ae50256994866f04f217bc0bc8eb3079a2cd463687550e8a15542a6855b1c7e)) (q (ReplayFast.packedGroup 6 0x32560e581b919563b84782843919f23ab476680e104f1012e02584878ab2156c2434c6b805e16649ab82610d7b21dc3e38c388bb3071c0dc814e8097012c64a85991d223a2a2b6c38f0e59123e07b8114809717642478e2b1b3a15b46af804b05d232f2025c2d105ba012c35e8e98891f3c042ec8d9d1abe015c247857f0eb2072c16b82e300963a64182821518cf0b04148c345052117662ad85592862350c2ad8559286210146cd84071bfa176465e84c10b2e00ec1f088030f0e368c0248c848bb3041c780456d8e8a15643a8855b1b0615b4a188407080a37f43668d9b0d5a12fc742456d9abe360c1778d9d091e15fc65e82d905ca012c74c83052629123e0698d5f01a636742478f0089bf04fc65e40498b5e16d42d98049192a034c78885b50b66012464a85af1b3a1764247c2d705c6012c7648e98891b0d641cd4049809213c403281c703723c44083814e809316cc2da8dfd1e2a31ac2d985b500923b946c1404b8ab2156c75b40498b6616d46fe8f1502863acc77a8e3f0062319c2d885670ada15347988ea3096a03bc1f08801101620d43d5879b091a123c087815d00e201b40e7804b009205e426f4f159e2a3c42994d30b1b253c56032810728093bd62d985b51dea3a6478882e30bb13c462d985b51e0300147454ef598d6100c2d985b51dca360c36485ab0d0a19846f282d70bb13b9617785d898d7050c65e4c678ab2156c635943118cd3b2610a80571b813ade6f294311b253a8e2ac855b1b4a50c47404c958ab2156c64a943119013a662ac855b1c1e50c46cb4e8b8ab2156c7454e8f842a4fea73cd3270f2139d60028cc28bb315642ad85d88f9b00143e68cc29bdf072c1494d7f8b4e375a3e6cd7f000a1f3467c4d7f800a35fc69d4da19b420b2c16e8dda9b4338241688dd49aff32f49828005012a10e46778ce919e235fc204840318e6338c017804f089a215474c879b102d35fe67a84a51afd34ee73a8cdc997b001465e4c858b323212690c59918f700f41ef880b0f8e5692440c86d0b852186665959f19d11f3673a843d19b902be1618358800f3adc2888ee8800b0014acf8007015e10e443087cd1a8d218601b8d588f9b35ac21c80951ab253b440587a501b2093cac940af800e342c6908007000a02543aa87450aaa39e498280af27fa191c6b585fd8c7e30ea057c0952b3e351c73c8d7d015e35642eb825b0b2635ac6d088810f46218463d40af8bae096c0488593079200dc6f78d8f260a35c425693c50f9a20044058805066e20d43d2935b2b2202bc2fe8d4b0a5e34ea73fc52f186939e6acf8d470bae096c2c984371ab200dc1ef880526b636846b54e1f8df619e26f7c3c9098a0f749ae93c49ba319d46214d21800e362253ec01f0229036e13682551ba102a6ac281f8800f00d404a8599000a155c2ad825f0d561f143d18809000e178421c843507be022c70f8e54800f0014acf82770eaa1d1432480950d561f143d1825f006a001c6e88d212b25001e2aa864116f1001604a80db0152001401a800704be1aac3e287a314fa3adc04980ab1a43036476c4a7d812a166401a825f0d561f043c3864114fa39e42e34a7d8baa024c6904a698aaa155c7644007887a00d404a8599260a1aac3e2880926f60f7c0038e588d5700d42cc825f03f11206a5881f8800b036c05486ab006e00149bd9305087a396404a8007839606e472a80e50c8a29f2002c02b006e02543aa87450c92001c0028e6d081232d2002d305006e00ac04a87550e8a1924003848114d2001263dc40918f929a601581cb037210240728c7b1941120672c84091945001e0158037260a29a40038ea51cb2328c2028e811aaa3b02003c1cb037200146f780e518f63b1a002c593006e001c00180050ab2393c71f85d50c82099c9b58879101a21942128483090230ca6f7c1b90396039401585550ab231ec6508641080a39fc2698c4c98f718fc53ec0d90ab2155c53e4a69a60a3ba47368cb51df2101476c8e9509a63aba355cc7b1b12036c05485550aae1aac1318ec91aa51aae06d80a9087a1aac6ac80950b2a4c146b88d650966024c1f08a691ad5121622684848d57036c0548c7b1b123a3c04a8df51bde1aac75d4e8f84c6363c3dd8d529bdf37bc6fac43d1ab137be04980950b2e1aac76e83df14d30364a6f46ab8b2e29a43554c7b8152099c6b285ef260a31ea6e7c5931dba360c9b38d39889a34d643c880d1b8931ee04a85930eaa1d146b5864726ce31ec6368879110220344048dc507be11346ac8d2d880a357a690c5550aae1f143e187a326b602bc2fe81772b01343e2da804d03f929f65388a7d08fa29e263dc0930b264d9ca5b887c98db164c2aa85591936328c65080930baa18fc9b38879101a109461d847d1899318e35a94fc987316640fc47bb832a15542ab958a8f2b178c12246ab8aaa155c390854b02ee02bc0498d648bb316d42d984879a8650c46af40a99a4202a4693844d1a4e02543aa81cb0e8a06e42ad8df48153348406d80951a3e17640548d1d090e10f469c44878ab61564a188d0f080a31e4026802b083234a40f58093079a3acc2c985d5090e21b46418d26890f1e0424388648153036c69085d90ab6156468f94311a1e07ac04983cd012a3acc2cb803707be20240548d390baa1eec32993f91a52120435540a9806e) (q (ReplayFast.packedGroup 6 0x165c4314eaf8122175c1164ea989820f82732c5a107c139562c6858b0252009c1fe84ec9ca303cc08a4e2d8856031c2334dfd8d4653ca6e9c1d92a55373e34783009b8f08c47324db78ed61b526d9c1690a4536a60ed855e9b4f0b8c1738f569b4b1d3c3a5866d283d368e0dd81b3033117962f2843488b701740e640bb8176189422d41fd8b6a07f26cfcd9f05ae0bbc8f64d9fa1760b648354d9d9b3a0b6416b90ac9b3b41a417791e09b37366c8fb82ef20dd366e16c82d721a1365e9fb92f10421364ea5982c49b07216c41c4d738aa2313a69ac2b305e5332e327821b0c52084a663d0b5229e0bbc966462f8c5e163a650c539084e316c2b181b1036a14943a5933a993702dc237862108b132560f3877d0ac132063a1874b0e5131b63b586cc98cf1ddc7284c1983ca0392563c1d90785107625584c30982107473949a585460a9c51648179d76567c6e9429185de0b6c6a54109809606e40e08291102e269467a8005020e04245638199000a3bc40bd855515912b1e3aa87450ab610dc21e8ea91df2191c60c8ec6934b205c798804b0eaa1d142ad89a5158e33c47708005086e10f40848ea51dd2191c7608c19889a18fc60c4ac78096134c5638107000a1f349b98eaf19dd2b1e02584d30aaa156465e81091861269602589a5094a134c9eb49a58a523cc42aa81b9038233c4002817b020e04240cc8ac8902f012c1f582910815128e6f982d71aed10767988e5885230a4420e84a31cda1f3420e8291094639b42d38d5905d2389c39182e305ae38346f086c90bfb198434044a38522107472a8291083a128c26bc00519b9128e148841d1ab2012c01c82611bf110763aa87450aaa128c40b8109083a17bc32385fd0092269220ec8170946102420e8d6b1db20b8c70986c905d255d4719441d8212041c02581cb037207040708ac7089a135c21b81990872340c20e8f0489af155426b8ce8958f15542ad8c16902f00143e68d03000a128c0248817134b31ac6b5483f8a1a1a1240bc5930096324443688770f061f1c6e3844d198633a401781f92b3e095c66544a38812128c3d5c00518e5128e798840919460424251457184da37e2251cca10ae232d49b9863f094515c621e843918e632ac5638c9a8947155461d429189460a442b8800519860b7466b457185c6133616f8d52894715c414884a30b2e042401d80ef07c2202c3d582e3099915c61ec8cbd0f9a1eec22444cd821e15542ab81772b16330c0bd8d7c8523165c266803d0522334c002810907c2202c3e386aa8523133401e8597001a1b240a18cbd02120f8440587c705ae15c43558ccf052231ca2b8c4cd007a165c0258143197a04241f0880b0f8e012440187870b8e07e402782a51ae513366618d4f0096165c002803302120f84405879b0296568463e44a38b2e3cc46788005006604241f0880b0f8e1aac6b844838906352c1748dda89070b5c1698d52801b13346d3800d197a350c2418db705ca050c6cb4483838e1d440a18d97062a0b2c994400d899a369c0258109001a366c2cb883f07c2202c3cd8d4305c6365c0a595a1190100362518da518ce04242668da70096155c2ad84091902368c01684831b3e11340068c150b2614446d9843d1b51120e6d18c81020e072c0dc81c1086e36a40cc8cc701c210760bd9596801b013c1e580490ab2155c2ad844d134a304c60a8dc70906205c407800d083a15c2251c5590aae128a633c5590aae03bc0768da51daa364a41fc03d1a85128e1eb84a31e62364c16d8db6899b331c41f8d9f0096001408484cc912718fc619483f809613c41f5883f086e102a41fccc7000a04240838da90aaa06e40e08cc7033205ec56444cd8aaa156c6d1844d182d0a463a281b900ae08541828dc1066a15fc16083c5060a1d640e5829088ff015c10a83051b8215fc633441b89a630c213cc23127c50426025810904f2106c79882e905c6133472c8e0d08fe12ac0a58e5c899b3cc426084c7096a3b7c7708e371a8a385223fcf310072166472c8c8f1c4e12c49f38e610d4e4ef220dc2790212106c1778e72883709e408481070ab2155c265941507ae128c75b4279821209e46ac84cb1b1d09e613c8f311ae109e608484b51ab104260258109081237f421e843704f2106c26184ab08fe3cc475d8d071e3209b46e7441b8b323aa467a8ec708363be223fc59919e23a947608ee90837113469a936884f34ffc6bb8d7109863cc46c7410987b2041c02581cb0372156c64a84371e3609e4798843d26e6038420d8109198635946c48d831ad5106e63e82ef197509e621b87550e8a09e463e8c73087a191c65a826d18d909e60838f1b086e0f640e581b90212330c6b28d7101c209e46b54109809e14a41e5804903d21664ad093e70f221e6c353878310ee371c1f985c709e61a343b282ef05d20b8c08486bb0f02224c41f84cd08fe219420d8ebb277a38b264aceb3192a12c46b88ca31d821664017804f00da1e443cd878310ee371c648844d1dd210e47524c959afa3b342cc8d9d0f3621dc6488c949d670f442ac855709463cc475984c91d93363c75bc2d71c093ace6be8f0b05b237da745cdc71d0b20543e24dfd9bfa3cc47428f0b09863bc2742c4c9097a3bf26fecdfd1c7f12f42588ede9bfb3b842558ef09b3b32ac01695a09b07035c226863f14d9) (ReplayFast.packedGroup 6 0x56ec56f812315d92b7e130931304be570c1a2903d05b23fea091c1232b6a56eca5b83bb06b62b6c31b874b0e86283cadb81cf064a2b745718af107121ca456f852902b62b940c087ad0fd2523c574853b15d52b8ea5b8c6715de19cc57290bb028617fc5754123ab7652dc1c395c315da2b6c31b94b72b760e1cae18ae30aa60e541dd835b06320ecc2bb861f15e2319c19295bd0245570e2bb857504c24c4c12f8245207a007c16c82c51ff5570612e826104be4062adfc3310d052b960858ae4ab7b19cc3b08adf05822b7434782b32aaa47e444686410d7156eea5b95b98e8650e2adbca0f08de2b8aadac9ff054a2a2a56dd4c115b62bb2a5bd465296e2bb2ad9c40f082a140cad8d431272e0a329f5c0a1088502c69f580890161451615182a514b1298615182a514c102c6058874327ea45129bed0f505b6410a8a2d37d228a4faaa79ca1f054a2d1a9f5c0b129e64faaad7c2a5143156b68aa82e720994fae058822127d5291652282a3054a0a6451c530da61a48d43209232a7d74df4a32943d2b2d4d2e02f821084a309449f55145810a519287dd14520920b6c87d40b1816202249a5555faabe44faad5c16502de0e7aaafc2671f915306aaf82a505322842a32d4c105460a9450b534ba6960214058534ba6fa02c4a44955f04fa16449b4934b07ca51929a5d48929821d2c3aa8743064a4d2aa32d5ab04ce3f24a328fbeab5744fca3290e2ab5314f43945597ab2e0a8c14c8af6816302c4ad3c5750ae650f449ec93d0c7156960b98358ab2f2c8c14a8afeaaf3018c1074815a73601c2185c05f061502c69be80b1102a55e2ac3c325263955e61f28414a7d743c41278fd8902b55e43a1947d07ca561cabc94892abe0eec2b985ad081e1b240a193bd27d62052ac3d4892abe18dc1f285ad081e1b240a193bd28624fae27093eb165d56163e485c684a3099c1288fc0ab03385c7ab5579a9125304522863704360f94abac40f2ae7140ca184dd18ce63742a4fc1bd293e0a32ab3c17302d20e7aaafca1d052e2bfa703c347058929167038a5f052a2912a60d4c11439556e968864125a5205631b87570eaa10049cb8019102954be320928eaa2b54bca8a554d8566373aaa0d2c50c824b1aa97c6450c86433aa8ad0b90c8242da9bed48926fa54540448aecaa2b0884576537da6fa0224a8a552b8ebe19cc35d551ba77a11229bed4892a364df2a93cfcf01aa3d42a8dc74328fa2bb29bec0b129122d7ca8a857304360ccc5bf83272a362d4c109829b00b64df4517551b864e2d5410d81fb16be0c643a5828b050e546c0e98083145d546e3478b5f0ece0d6c1dc87f90ff61f8c3d982ff2a8e0ac45ac835902ce05cc5518b7717f62daaa8ad48915d9540e8aa82cf21f953fe3398d78a9e71d0c9fa54ed85b643f2a6dc2db220d4d8634185ac902b0184318936105191f2e3e5881526fd0c2e185821095b7283c14f8adaa9135224a6d9168a9131904a4454eb89fe53c2a6fd11d0c82446aa6ec78307e53d360168f4ca93f0d2c04e8630a7f30d2c122493d81864df249cd49314611b6e570829d15b511663b383a30c8224e449e861f0536074c5a983b90c6e08043fd87f516ce2d5441485530d1e219c2e980b70c82037422c85b3193a21b4438886526b61b6c2fb53e58386037a035d3e500d54f8e06c80dd1e554f5e0f1938ca5ff013c97f4b838d5e4b9a5b7c2a71461048e0918b8296db15d42b993810c72030c0734b4d96de19cc5b64a2394460a7c14e8a2494472d341538a2281634f5c058949e9c73080471c40b18e8644b413294db27c64fe489640ad8162000c05654db8c864542a60c2a1164552de50782a715c152c6060828ca93f4f5c8b453f986ea4fe45c0548b85362d4aa44c64522a552161438638a8a319dc33a8b829cf303ec1614d0f806201346878e7900d54f5e9eb945127fa0f94a448645290a1914890948b1e96021c517949581b23f1aa45ceb3100620143c3935b190615ac6c85489a7fa5222a32c5b528c952263229485225d5146a2893d6a90b4c649fcc74b0e861cbc2a493f8a8cb171c4368875264e202499c83dea8a319149fe8aeca88738d41ef54058d4e1a0a9ffc5b50b8d4ff69fe826504c63f629fecfc704ce44ba9f3c5750ae64f9a9fccaa306e64f8ea1c8b5ea7af449c9eb826522a54f5e9f191530c82449c98cc74317024f5c1ba838116be4c6455153d797022d649eb836328762d7a675c04d1002202c40193270f361e1c67553e7850e083c00c8242a7c71d2c3a1872f0a86454c893864104ca2de29ebcaa32a4e2e02234d39708d14f46aa794eaa7974f4caa053c58e9653fa9bdc1f52981395634d8e548ae300d42b84e1f8b36387a641c59319054dae01b83dea6d3546ca8a48a58de622929b3c53127954d2eaad934a9dcb3b9445b535f897e3992582c03516094d762cb9442a6af00dc1f04c918b263242998c59326cd4bce06492f2a65314b4a284eaf84b63aba98fc77b271946ae0178c389c73047c71c4d6d807a35b28c5c69b2a9942d61b7952ea0d314fca814f158a7a5192788c53f29150f261e493c491230f2444847d983da1f62780c0c327a136be2ab931e801b00346d74ef9a35609fc8c74ef5836206f40724ef18b6616d48c54ee5852e243a76cc919052a243a763c39b1d6f0e840b383589d67))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c1dc55f9a3da0b448aa55f7a24e471c16c926aabeb16e420055f3a4d2190493354dba9b6415a7cbd5f30c8a19047cb55f39f2a190c7d055f18cc20b0aaf7c0c308cd39ee73d8bd306ce2ae2af6c2d920e157ae2d98c9ca5ff167497f5541aa82191432192e2ab7b179c12354ab98222ae41b78bd2a91756f4a454ab586ba0dcc1ba8ab4a7cb06cc9f24f5b83e609da77cc27f20b905fe0e883732ba252ac0bf4e7b86e60d745594aaf9cf60a741b98375155d39ee1b9837515b115963ab874b0eaa1d0c7ad40bf8e8602fc7b589a50aca18b4a328e7b0c5a31ac5a04565934a02fc7b594c11a12077c2b28ef8abd3003c00880ceabcf03fc1a382bea9e3103c20a8503080102fe3a19425017d4cbe28194f0817f269405f874328fa51cc99782a32bbd4cbe4d2874328fa51cc99795cb854a2972997c0bf0e8651f46044f5ba7ee084a05fd3a1017e18b43a1947d134a4cbc316874328fa269414b8f5a817f572c3a1862d03ba0c9c05f532f94860a84997412b825656ec18b55e5a62e551205fc087017d1ed636e852f02ba1ed2af1c3d72a66279aaf0c019019218c2aefcc09054229faa8cc26104be3eeaa8bd5192a2d0f1e0f981f103ea0f1aadad5b5152524e649c8b46ab5f56bc59755dd90521feaae8c1d106e60ee24d2d3e313493d6628193c8934b57444d28f5928e62baaaedc57f0b0a18e25a7cb5b169e0a6c51447b583021ed49ee55d9836613aaaebc5490c1e320254dc37306ba2a6aaeac68125f5574e0d883c49fd714c47f555d18e8651f457555cf8bba1872ae6c1f103ea0c42435c55126521b74428886aab97021c1104a99853a2a629ebc32327ad18be319862e934b4f8c4d255c98a722ddaae3caa306f62e02ae2c75f0ce21aea4d2c9a50c5a2de2861d0c3094e4292adcc38115394e460439390934b26949f1c743284926969f195b916ba57144d253198e861d3c98c55c58182020aae1c43d082956f61eb83d309cd56ee0fa83d70cd6163aadcc74328fa4f8aadbc7430e9e048428286cd0cbe13aa9f1c62d27c656cea1f94b6ab4f0ae41aa558185da4592abac2db220153ce37081610a3153b60f981f12961522e09484eca87b197c34253e397d22baa9d0c1e10ac94de619382129eb33d64516532f9eb60a5c5cc53198666143436a531382d206628d4c6710e0d469e0448220a33316a420a44cf8cee042c2674b338cea19cc59945658a1215923c9c4ed0f26139a87dc099048543ce29381bb09dd418636e815d1fd71c1c7aec7b50301332e33b90d281cf3d7457e40bf81ce02fc6654f5d852a2c82128d31304a13d6e52e829514853d665ae829b16a13cae00f801b019d3c7e306864a9a1334245078a11052a285a684cd0905420a5c57b418782560c5a058c0b1030e192a77cca1b052e2bf20c3c60d016302c43a18e7b030e1d0c058947d16813abe08c84dc830f1d0c058947d0162061c3a18e7b8a124e820c3cc6b030e02c26dac2c11279367e0a184149b3b3ef416c8fa89b3743cc1278fda98d7286c1528aea927353cc49c493d96ce1914091cd9b127a048c8b54b679b3e4554a76904c96a72db4ac0412385b60bbc88240b1824652dc04280b08f2704942504123811202c60588123287a52da3c2c7930f09288e292851f02da4fa249ecd9b20a9209e6ce90fa8e7b418412590588163048c058821b0b5215cc39e48258a76149239ec2870c6e56ca091c1230bef29145118a2f29162d7a091c5750ae624f2058c1230162021cad345b18fbe2234a874459805e39ea22bc0ff03990aa677c8643233209fc8d8422b805e46ac02793788163048c058822b262602242ba8573043608841438a4504860c8c6da422b8246022405881231eba28bc3a1822b0c6e2d4c14d947d16bd08ae2c880b102463d74517821b03f6088418c85750ae618e45b3828704022d54115827d05522c1406a87bf0f861f04999935b0f0e3abc7ad833b8b8e15ac2fc42a98162048c7ae87430b22088410d81fb0aea15cc31c827d040251f45af8a2f06322d9c1438b5504564cbc78f8feb235631ac3e187c10ad64d6c3c385f70b9a1bdc98c8458845702dc13e861f1e5607e43df87c30f824ccc3ea878705524f8c11580d51f423d642e380910ad608b2115c3a70aa63fb481c87d90b8e173422b856b0b621d9c412882704561f8c39e833b05fd3e2609583149ebb1d0ca3e8f5c95cb2b9481c4f5d81123d72666cccd0f7d3d767ae9313148a0a1c10d4f5d944609f410d82871eb93cae01780351e553d762c883e5293e35b40fc87bf0f8a4ccc4048f5d0c82469c757901e9ebb46a48108f8901aa3d0a7accf5d050e3d62a4fc03d1a994c661ad9318a7cf55d420a532f8b22175c2fc887911064ccc3e3932f03f1469e1f28ce5234d388e2db8e229c0f03fc7034ffb83a20dec44346dbab2e1b6c576412382463dae04280e29e8700d4ad19592815b00d4ad180ac9e833d0c16b8f6c9c2f47d416b90ce842f05740c1821696db385c7a282d71edd2b8e5718f40830f02140f18b6c830b06140d1818695d300e40fc4123824602c2571c2d71ed5048e56d94b70e86048c5718aed262657049f3949f27ea0a242d587570eaa0eec0e68133026e1052571cae304c2097c9b48ae58c8a40aa571c123296e56e45758adf0e4a502a56fcc670d05048ea5b874327ea) (ReplayFast.packedGroup 6 0x11c29a4c5530a9e203421080931a093baeb508e71086e3baa77dc0f9004d3baeb518f092d4239c402183d10aa615449a4842f085a109cb5489af182e307409496ab1df61294775849314b70f441f28a5aad573c5cb508e710aa61544789863f0812100c2388cb91d3620ac3c1956cad5314247f75349ad523fbcb5485530a9e15449a484fd18354d26b518f171e2618fcb54854f0aa213f49a48c46ad535a8c78b854f1e2618fc3258c54ad4f1de42ae53498ef24d22b52c04f07dd5a8eb5084391ce15a866c685a50aa63394a518803105a11cc152949ead3f20bc3e154a38aa6528a248c65909211f862a487e0ad3b1dc41e044258baa10926a4c04d1a915a6e28284988bb71dd4a0341ed83da176ab4cc67b0cfa18bab4bc3af0d321d6ab4ac62d2cbd3fbe0f0855e9b37366c12f824b1fdd4bc69788212a1f343e417782d920cd5a4e34f84eca1f3411c16d90f8ad2352cc16049cbad22272c33a89fcad2319dc33989c6ad1f0a3c39980c904215a3600c80c504224d1a331c6670cc61d6a89bc4af226d5a2e2599158a9473394b448470a62f1d7c36f94a3262e1c1ab44c82f10095a1e32e865b0eb55a1637483588e071b7429587028c2f1a54349858e8c0f181c30b568386b64ed2b40c1e50efa4e32b3fc32b28dd59f634b967b87ea4eb4b3cc1c308d54d366f1934d1b8959de34c8e38aceb1dac39456739f4a0b6c7e156718cf631b224cc69709d901c624c852680df01c4000806eacdf4c242764a1194222bfc50e829b164529e66438a78acdb178421a56678b7a1d6a599cb332ccd2bde9e1819894232bdc153829d14212bde57b829f142d59ae0898111076250bc0e68165292d59a6aa78027285e015c1495667966219dc5a55665964a287c1538b469b530c9c9834bcd86d20dd45e6414d823e05320e2c5a7038a18725adc65f0935296652c8b5b054e0a845b54a599b5229628a2ca8505422dfa6d4ca71054628a25adcb5b228a2fe23ecc7d9254d303e2a28da896c32d845308c0e83b715140ed85090abd587e2b9857d0c391f861cb861b0e61085e0e78383014a085a0d2c5df0c39068e0d281a30fc10c063fc87f50fc61fa4b0f8300acc7047c18b410982120252285c1e10a1659863ba85feacbf1dcc327565d86621a12b2dca8f164e0dbc5884ad986c62b62ac1c2872b05596659d8b450a5e2a42754c02d1d5159462cb936a8b77179c2dd563b8b4a5942b1bc5ef2c7520963738824a6bf00c49af4b058b3e2c127c4c6a31f1155e62e09578a31704948c550698dde41a2977c38f25dd09beb1b826584ca09bc7e382571fc509be136826e825704ac9a75645915650a426084a72189560e02b964ca90b14cc96ec85b10091f6696e84b521a11ef63de964520b11ef625984cb209d176e2ed87bd0fb111662cc84588b7716eca424fed84d23fb28bdcae115de0c7c56e4d0f9efa45ec90b8d0f249109be12d826f21cd025e04b9582acaf12ac25e92daa17f130c25d84a9217d59561af8b5eaca707cc13a507fa0ee4214259907eaca316742cb9168ac9f16642cf85a5254959362dd820e89cb1394293564bac96132c25a923cac97486425b920eac93195432b8f66ac8f591c79b8f3d09663d12b23d647099612d47ce56479f1612dc7c25645896a4572a85d137208e12dc8a04af9852a2be20bad50b02e94e3e22e938eac874c840aa5641894e12fc7ce481590c600c440a56058cd65812b1fc0391e6d58f60178070ac7716740ab563984a22692b1bd0192346095489756358eae1d541bbd50b09390d7e1bb8aa306be2acab19d0bf0966428217fc68f05fd0dde1bb836116b13d0e12a8f4289b71a3426d5631846609dab17c23102ce0e2c1ab562d84620e3413a45198dba057429785189ebb3d74384562b81f219b2b14c5a70bf9589e3ee8d34ac4b3dfc06a900aac3b0224a43560bac164f8e9f1961cac1306ec0e180a326412abe6088aaf07025822b11d5fd04ed1f863f08dceabfb1d5c3aa85e7048e57f404c81cc8fcf0e94347831d0566229c3f387f12c43373cb0fc1a90681585613b834504f53046b0a82a718215876a39874328fa3022b0dd00301aa3dd2af2c1f304e5298e1c08a628fd701440ff47e18fd61f828cad5e52945296e8ca858e946b296c51a561986ce0da455e47b587021ed2b0bc6450c864ba23fec6730ebe074c19095570ffa543ab09c2e92175321e643961317f15856608829b176d584e14d8ba6ac2348cc3569236ac1f48bc96486af25892f3e36e8bceac1b022410d4bbba0ea46cc16b910a9493292453146178c2e163a52dcbbb054e296ab05d47b017d53a628194e894070a745015605820612825ddd6051775582655c9607853e2aa2608cc11053e2e7a525c5a5293d28d65258a35149d581614f8b84a9f319cc33a8a74941b0dd41b98a0ca7e306c42b14c0391ae0a744634a5b85362e2251ac29d14692926524829d150d28fe6018a5b147d302660493f0980753e414f829b1805302660482a72c0d53e65ca82a717514fc6b028a7e94f328f452c829d14e1296e52d829d14f13026604829b175d291ea7c8a47181e0a6c5da4a47948e4fc2abdd57b00d9581e14f8b98ac0b290c14e8a5cac07453485982ef259143ce3a5874f21e5580682880351f6d115e3ab875501f6115aaffc237014557f604e95bcabf7)) (q (ReplayFast.packedGroup 6 0x27c264cc6e70a4d324e23284670e9653925f6c51f0a421d2c5f64c8d82e651fa638c473110222a42a88553183a140433a8c2a98df14f428f488188e620bc02388810aa6153c60b89c1186a270c1fa8c4f21e6124c317488188e6154461844738a0e13f4454854f0aa211cc27e882f1152209465085530aa22202412c76f104911de2a9854f08ed209629d93f11049313e232933b09c20ffc0de86ef0a4d308687984648ddf1bac377858e94cf18ac99d482f905e109c2a88a670aa6142460e4a6794ce20bc213855309fa14046154a67905e109c454855309fa19d460b482f905e299a60fc0c308d5299e2a8854f1152299c239cc4908e6153c2a88c450ce254c46254a678a9e15442838c449103304c60f86711841212e2018407195e399c77180310b423a6a417c8a90a9e13f461a85918a0219d462b44fb8eda193223bcc250ce2309a02ec8a900ba16546e6405d91521654440805d1cd63bac77b8477098a132c2598f031a6e3b9c27d84e11d2636ac3c1880107be00dc68044fb81f2154424e85390a7a31442868671189d11de2ca8e6b1dd63bdc2a883db10021e0c41a8dab1ce23a4c77384e108e63c246ba44738a9e1544617405d89f6220402e84731152358c23b88a888e7336c7268d811036203c4168e83191a101c75c405d89f6220445485950aa601742398d6f07b511ce454888109f601742a9855119b638947238407191a3a0c41588351ce2395c2708d5d18dd017621d85911cbe12bc72b84c91a3603e466d85530aa20364239882b0f0636ac72384e12aca12742bf8427080e299c60e81e501c2017420045918b2a131467b803707be20044018783105a36ac65484071d0d13ee44088a909f610ec2c8882f1cb61314777482f8b2a3bac25d8e5e89f716542a88c710d5a3bac66d8e4d1b02207c42684fa8b23220445485950b22396c67980d91b05164644088a90b2a3bac2c88cdb105e212a638ce5b19e6339c7534881998232cc21c8c7119e63a9c6c0881b101e20b47418ca5080a2202638cc9310561e0c4068c991b0231c264cc4090aa239dc64c4c9388123ad440d880f18e23a0c2018dab192531c6204855118e255b42018ce09d6b102475a4ca999ee3a0c6544eb59d6a3a0c6c08c989d6b154c7898c709cef55b42018e769d07154c7414eab90ba14d2659ccc11dee154c2048cb308063a4cb588daa998322a42a98eab198212ec78184371a023ad46c0881b101e20b46d584731d26035c2028cb29d5710f421c88a90aa6330425d8cf71d56360440d880f105a36ac2398e8701ae10146544cc19152154c66085909e2f1dd42ae4d2f9a5e130c7774d2b897613246954e8381ae11ca6b1c5950aa6358c6b783de9ac7154c2a780030842358c40d4ce7806e360440c83de88ef1654673803708ee5a241ef4e259b562044417c82f08ef154c32280d908ed380e2a9854f0aa231141fa8c229bbf1dbc2ae4dcd8c7e154c238882d106221ec43a85cd0b8e19cc2b585f49b87154cb598471105a206a6abc5530aa230746b9862b2a9122066d58e828b23154470144258f062202023c3e5008d107e4068424808f16440238dc3083e10ec726441f9aae107c7334dc3808e39ac4548cdb1aae370c1778d1a9b87355c2bb80d9006a09b42a9847310661e94ac982eb1b860b647128ddf01ee37326bcc6771af116460238e67008e22a472f85530aa2164472d86ad097613d4660c84b105e5a8a2c8ce5f0aa6153c2a885911cae195425784891ac620da2c8ce5f0b223c5c2bb85530aa233046d58e4709c2357424d4cc199b6153c409885d0a6a05ec6608d1a9e2f355c20f8e4c9d7336ac723441f8aa6153c3228471105620c44068875083e35ee2b58c848b2315dc72f8d570992346cab28e470b661642660c5772aca391c2d98d570b2336ac3c1886d1909011e4548047198216426bac5530aa210fc6aec427182516462c885531aba35be4018d63905a5a8a6aecce507b613146bd4cc1808e22a42bb85911d72330401b8eeb1d360f7c4008783101a36ac6c08d6f1aba358c6ba851d09c2126a660ceb919813c2629c8c309dd7154425f86ad07b64e7427a4eb9808e363632294a29b03154c2a796ac808f22a40238591195e360477f84c501ba360a6c0c59100623a6c771857710c6500c69984cb18dd218e2a9854f0a3a3ac44318801101a10840498cfc808f011c4544c6f8aa6153c2a88c15185e30d41fa84fd08150fbe2a78d8c808f360467288010f06154c2a882ef1a6631bc023805907de3a32637c591007a3a6c77180f9007e31bc6728801101a15ec2bc85530a9e1534013808b08423ac404f809b26a93a6e25983e1289239c62a785510caa12226c1c55308e65a241ed45338a9e154432a84af0a66360c24445338a9e1bec25785329a7b153c2a884b30caa34f41f14d8d8df614ca69ed449091134163c183ee908f154425584f7091620d44234cb9909a204a454d6a11ce23bac69e85530a9e3a6c65c96ab105620cc40687a51a0a035c45496ad1d7122a621b84391e123c5c454826d1b195ace2a9854f0baa107ab58c811105e3c4e06e84729d373c4cb55882b0f065a847388dab080a3a6a6d5c5530aa236aab55d6ab1e255abe42684f6ad5b024c210534982f614d2245c54f0aa203bc2454eeb9e263bac75c934910565aae2a996a38c8a) (q (ReplayFast.packedGroup 6 0x315c362967c83cb017427e83fe839307942af407780ba1d0c3a080470cde198432f81c908661dd43b7877d08ee13c403b87410e76153c0d387370aa2312c5ff8c4909ca356c2a8854f09de2ffa23bc05d08661df43b787750392011c33087410cde1ce42a781a70e6e154423b8c4b17fe31247f7852909ca124c277c319063e51e45e144e58a9e15441ad837b06c62b349818be089271c1ca4c95fa88ef0174023865f0e861d0403b44338392011c32f805d0e861d042a78551188a01de1fa80768393011c32f805d0e861cfc21380fd88ca11dc99d4077909611aa02ec04701fa017432f807707ea218a03bd42500ee153c2138c3480bb03f4a12807709ca072402e89c1086618bc2138c4e88671394218c427008e169c219405d81fa011c02e85ab2989017607e84e50392509403b854d138201720e4c3d707aa0f4c610405d8c5e017444086ef0b1e10c499d81c909261d6a272d42500ee153c61a40fda84a1544618807781fa01dc2a1940700ed11ce3228f0e81fb011ca0280fc88c3197432f8db280ef03f435380470d06153c2a88077188a011c29e854f0aa2311437384271446197c5f640fd80ee011c33787390a9e15340d581a70e6e1544a128c4513a627446b980fd159e042c230835b1fd6314437396990cf619f439284e5144633442188c6508e5139637396990cf619f43929345144606fc218847383421d6a0bfc1ab0e6e0c640a2817f01ae31da230d4250aa201dc07e8acf021635cc2a78c45008e15342398c691a2e3344272846103ba04e453b8c8901ae3352272c54f0aa231145e2930b1bb20acc5f181730de60d52230c699285a047c330889f02e632349c284610399138e19883c088e70e041b98c51180219ec33e965d078103f6a1280770aa2011c2a78c451ae607542728c5102d203f427184ef0d0e11cc1ba8c0106622b1a277c5510cc21974a168355178a2f8c1b482b31bb1138e03b94250aa2011c2a78c4503aa139407e835b08e61a1c32e8551284a01dc2a78f11188911ce02385510b56169c2718d57189a190c77384b51cd503f60ea854f0aa231140b48d73008e153432f918327d21a1ca1680fd0aea169c6ab8c4d08e61bcc1aa83592a0e0e2c06690fa89cb05a46d7854119a20662271c0470aa216ac2d38d57189a190c7358d371c8233440ca8ee7095a3c0a239c55117c62f1416082b31bf618fc6ff40778a9e011c03b847309c60fd40da8503105e558ca9e80891675138e03b81b509fa17fa249c74909c611da239c473084e534a239c07703861d3c23184ed0a021d3c03b81c308c613bc023865f08c2324c0de87ff1e2a19fc219c5ab088501de281804700ee535c219865f07ea20ba219c74f07ea1e4a206c3d50b2101de98d874b00ee06ec21384e508cd01de3a793ac808f011c2398fef00ee14e402343ff8e861d04b3d405d8afe160c1ff8880808f11cc02e88a9137a1034219855118e2011c21984730aa232a2023c43300ee11cc023855107ae124c219855118e126f6219807708e6011c2a889bd13e231c41e88551092730c424989c1110127c6239843300ba26f445489f1194932a64178c30994b15442098c7187ea30c24f8c5530aa21014a7d8ef31d1a3b8c7388837101e21241f6937f09ea16bc6d686b128da085470c49bd93e222a4023847300ee10cc4de805d18e23bcc2618d3298e3109c1e88551008603e46388c9307ea0fe44e880270dde53ba638c0f9008614fc08a49f191520174638847300ba3bca4dec43300ee0fdc319842708c910ce2a9805d08e601dc4de89f10866305c4548ef3195e3ac425d8eff087a33f429e8f0f01ae00ac6168dc30be64d32638c4a91dc510ce2a98433182d30ae0b68026886727c44de8553136226bc2a88c1d00ee11cc02e804711523bcc20984a907fa0fec7718495092614742c78433004e010c6958d2e93e311cc20a89bd915201742398077137a154c60b840d881a3bca4f6c42d0a7a181421f49bd8aa6154460e84051de6305c25d8eff0a7a30b4090969b0ce230aa440c62f08ca11ac21881c32d26163a23bc1bd08be149a03bc4730aa6153c2a8807708ee31146118e03105f13a427381c30e9e11aa23bc54f0aa227b423b89f1189511de4f6807708e622a44178881137a0fd423b49bdacc21a5caec482f937a11cc03b84eb0366598427389ed11520fd441749bd88e6154c2a787410e9e17fc0da89bd267630524dec47300ee1d042ff81b309d20f4c34f86970d3627b402388a90a9e20bc4de859093db11cc4ee407788e6153c2a8807713da31c44ee8c4a98e301dc2a8854f13da27c645494250eea31243388c2e93db11cc03b88a90aa6153c44083f5182a27b433b8c2693db11cc03b89dd8ede150c2ae488183c259842ff87410e861dbc2769679105f154c2a784771829103625f8e6680ef11cc023854f0aa6308c7018551188a27741eb8e2d105e03f409484a107ce103403b8b3a905f5a4c9d6874f0d3611942c8c4290b1d11ce454854f0aa211cc440882f0b223112431c46508ce1d3c425c1c309dd20be417805d115231c4431884b08ca119c3a581bd0a4d218e638882f10c611944178c7110c6324c29e89ec90c7220402e88a90806101c7338caf0b4213144318efe93db31c44408473008e22a42a889ed0cee31424f6c3d70926140431789ed0ce2) (ReplayFast.packedGroup 6 0x31de3b6864e98e3446c356911e98d34b149ff918c98cb200c4028c4f8f0e4d6c19d4c4b81b211e2624c7410e9e193a623c05907a60754382479d8f2a090404c8292812300dc04880ab0f3a1e94999880b045a15a41ef4c2baaf24c74a2593592861309e91786452481309631595f49843009c0ea94972a19306e060829294cf030c5334c1982421a5c28284ea97ff183c3b6937482eb0ec40f0883b09fe027ca3b81db02e92fce08f934a8e17269432441878d46061a246c73f077a1c74246451d8f1245021dbc51d2c090bf60ef814c85f708e43788358850308d49b6408f86d20acca4795250e15023658287c30faa1f143d187bf264e167c01a826701b2190c05680ab05560abc2a08009011a023c14081d1076e15ac2e981ff05f60bf49ea4bf18b6a38ba39cc73928612fb62d5868697c7197c28e84a097c30b6417582ef20c92f665ec82d705d247425ecd09705a241ca5e2d277099649525e1c50d0c792e860f0811f064e5572566c6992cfd2b1e196953889c71ddc2714a278aea161434349f194420a9c59349ed956a586455849c18cbe1a1a4dec4c526ad26be1c983c491530424b4348a58ab252d2446c0c127b5221e0608c18867b056c19e41bfa5de0d54376868682eb07040df81bd037606c42ff855f0e8214e40ba84ea910300fc77d4851803e006416282bf273e15fc9a7933f0801212e3bd83c090830e4cb4e482f87120f123ffc5730afe1a1a3efc36902bd1f6e5a48b27152e0a741b08b0304622c5a3d3d64b20fd1e7e220966d08911e360ca827a8f1343e48ed82d7214d1cee32193648e734d3c98e42f386420dd433982f28e6f1a641894705a97e065a35cc5090c7b02240a945418b3e3314582433f807e39440c5935486030c04864929f096a4b5a180d0c3098212ac94c42f19afa33e431e8e6105e23ab421c8f05160a1f0c9ad959f1b96175c2cf833f0bf2190c76642f185e2166404a42f199f2024c2a08cab0c7a398401a833f03d207e400283010f8a101474483cb000a0bc43c68051021118f667c8035067e16940fc87c510120f8431e8f0b1e623b8425a80048c7b132c2598d31260a3b822a0ccf9006a0cfc06a863d1d5a024c05585410f3d18f6acf8dcb1e8616942cf8e6108723c122a0c5590ab601340278cfe86831134513433f84be33e2180c2ef1e150bc607780ed1bee548477041ad82da04120d5c599235652bc6dc41a3999a07e20afc31d05661a3c36f875f0ce615043ed888d113634d4178952b0d721c1c3828039097a164c0d187ed216a0d0419f81ab02be175c12b87e70c7a043c3c487a6815300e405441a38ce61b7c3af82b3063a150444d87050bde1c1c294868f111a1ae43ed8d352a5612f427881070602068c44382f70d4e1f8c6e78117035a1f9c30f863d0e6e3fbc5fb832d26c51cde39b8c95066a07840a8473796822c842c8c77b0c91068e18e82b3034515063ef87e92c4113be15990b50216589c3f644e58a56225a23bc52d29cd11862968bfb28ea225a218c69709cd06de4288840834f0ec431a875a81fb3c8479682d91e390176a0f864e808f011c28480fc808f03f49d1805d008e19bc39c85530a9e06ac0d387370aa206dc60d8bf1086214a42308c2703c259846128c150a8a2b041bd8feb092611ce083831902425042230c54301f910c67f780fc836f03f40db80470a161a0a0dbc76f0a76157207ec5510aa6017460e84610a021a5c02380fd0cbe4f2207ec55300ba154460e84610a021a5c2a78c23036e4f2424a80fd02fe1054021811482ff00fc08a40fd8aa601742308431182e05fc202855300ba26bc2a88c1d08620fec07e89b10b1e153c611804713da1a1a0bfc5510aa6017460e81210a0206dc561814f02a6077c0ee810b17e605fc53544618aa2154c02e8c1d01fa011c23081bb0d0a197c32d850309d511862a9805d01fa153c61189b1135e154460e843107f61bbc02384610a4614f434144618aa6017407e854f184626c44d78551183a10c41fd86ef008e197c2c79501008e03f432f867f0aa601742a7853d184505c60b88c2a886301742a98551183a011c218865b265d10c602e855301fa154460e80470862048424c8684886315442a98431183906de02e85530a9e308c29f81b6885f04840f2c1d5029d06de023805d0aa6153c6118551183a03f40db89af13621184834858f0d3e0f9c1fd8473291659bc21781e5088911ce23084318a021a120dbc04700ba154c2a78c2301fa26c44d78551183a153422481b717b21bcc1d6846120d2163c34f81e50d0e1c5c30d875b27a622920dbc5510aa6017460e89af008e153c611846101fa26c4834858f0d3e05a42a681e5033a075c0db81d914d62fcc2188c2d0e2e1b9c30d875b16ca4f4c14a8ba088630d8c06c8cd483cb11846eb4183a5ba14d207ec0470b56169c07e8f0f1cd636346c340fd8c86017402385a70aa6192c614407783061c1a02ec47300ba0ffc23981e500ee01743a1873f008e10c462d84270e324cec07e867f036a070c66886c702a110c621881e488e7079402e80470d8a316c38c86828867078c1df41e580ba1d042a7855103ca53a462241e58aa201743bc854f03ca311c32180470866169c239443380ba1dbc21986a700ee19fc023443380ba10cc2a78551188a1dd4624443383ca01743a180470a9e)))) (q (q (ReplayFast.packedGroup 6 0x31a420085730afe16f4a408085264252dcb328a1105260a3c0de81b5039608c40a88b6111021a145b785f519322c02634c6892676030c5084c65a862319499f80892af1319639b8c5d0c961014203808918ca55046348b4706422c8a632d431011255e4a2580a108be319267fc7250891319602c85c1274a55dc39b88ad0c960f4c67f9489261a319401382e32a2a04e40794cff968e2cdc2798b2e8e6f022420386d319fe07ec0848cfd263a55e42e08c5d115a192c02c83d3010a01fc5f9942d296e2d849e880f702a206d439b4cff915a101c1e980030026007c67f932103aa04440a84cff99fe06d40e581c30006007c10c8407279a1b4c62e88ad0c9601641e9808502a228444408689183210042b9857f0b7a34040d34cff8e6e22b60f8802300051cde2038cfd011222b467f8d2b0b821cda695c40719fa022462e864b0526346e0428a10998b0494662473780b24e942038cfd18ba192c1e99579263a1ccc2f5873728ee101c67e93cd2d2e1dac1ce827a8e6f52dc122807b26f6049c39b4d178daa34063b5868699ff101422148ad880a0f4c008801f00061704abc88ad27d61cca250c65f094133f63a787430da933e6b27963b227e164c89e4cf78cf619f42c74c5d81123172679c39127b13386a448cd5ac9e527c664ccc90c8a54ba664d28d0c864a9263dd1610d5e45925c1cb8325c531a69089243222e58ec63d4c5d810a101c9d1864b18ba54e40ef8c67271a1d043b8946f0d0631a41c28b4116de524c50f4c698c9617d45b78b4298bb31743a093f498bb4fd402c85c1274a55e41d583d30e861dc462e8011003e03149e8953903be2fccad581cc98bb101c03f8c5c98cb00fc5f3d48917ce4c3262ec0590b824e9498e957903e20f4c013812703be4e2c0a84be785c654525e4cc5d1792317c3ef8be696df550498686b52a261ac432192d096c30754b35815094c32d848a28a6116dd313ea688c4f210e12fc84b4c4f8982130c92d4bd785264cf43a793c92be92c0673d8b37164628745498b15167a2cbc0e9846095ff0a9c58d4ae587022f5a3edc7db13da0decb2d4805a5f257ca2facb49162a2d1c3ef8b0c883f2c0414f8a1e87b7483c254921883ff07fc86484bf21a507fe26084cb25cd02ee0018405080e0f6c20f80bb100a4daa05dc41f01760f7c01d80011fa6129c0ff80f91f4907fe86e904f0b6a03dc2e390ff10da4c9c0ff82f9027e445220fd13521b216d42e388751062312c7e443db880a17d420f80d907b643642da85c710e321d4418847887b70f6c402caff1006438c3c393fe8beb44d486d83db0b6a38d220fc405080e02ec1ed8fc88177200c402878726b6171c2e6856b0b6a1a9c86f90e30d5a17d4872808d8dee1a0a001c08d0176165c438864515ca31ec57f8c6507b6023405d8ae515fe165c63d8c4f09723f5405d8c4f097e1304253887115ca02342cb864518f62bfc63293a900063efc7ed8fd11f4a16d45f195630b8e3f34287841f10d9319640187870b8e16d47df4ae5811a21c432280bb0b2e2b9487185b50b8e21d4404936b1fb12b9604688710c8a02ec2cb8ce51016200c3e387870d56171c2da8fe090e3313c04680bb0b2e31948a99191007a16d443885c71c5e4c34634880b0f8e1aac5724c698b2e0f84260813f217121c643a880910e131962cb86411a42436c2da85c710ea20249b58fce989f023405d8597080e550462792c7229a31a4130803d1bd1313e203808d0176313c8b191970b6a17e48194c4f8b2e101c63d8fd315ff19042cb826718ca4daa4d2c5bd0d2e1002438c59726d640aa05dc08d080a02ec8c3928f0b6a408489f85f9990a0aa6a5786aa845b21b443b93270f8e4ce40fc40bb817608b413384051f9108b605d808d0c82164c20282a90b6a171c438935b045a07cc89a85f9266244ca116c08d0c8202ec15485930b6a171c4369333264e08b420290e8845b09fc2eb81fd001208b22fcc40500b20f4c66490e901420abe03f80268553101486c40bb87a60164202808d04c2164c05d86ab03f23f7c80e80290b6a32144368871264e4d6c99c933104fe406c66a8fe4817719042c980918f86313c3e0408d880a0fac048964f26d2527c94691851cc6399c952901f01b2190c0468035160a02b43e287c31b6220c43ea935b08ea0aac15785fb017657747fd4091880a101c2fc89a519e6338404a8aff2a8233dc22180a1013e0aa4048928d1d9e13049aa95148123190c06c92a52362093c0484cf7a072190c8144aff8c96110c0508cf701122bfa67bd0ef04fe4382679c5f9080a54ec67049a58bf226940628ce18c961014203805907a644f48b0948926d2129c26084bf22b641548b5865f007e22040f9857b1276565413a49a58bf21014203805907a60a4c14681f3227a45849b484a7098226948ad90550466220266dc393295917e6325840500b20f4c89e948922d258ec1ed880526b64da42fc8cc919b61754877807b19aa452266dd15100b20f4c2fc8cc90baa43bc8a481f30142009c7eb808101b2287266ac1f30142009a666c4010afa10d2662c69709d50a061e9828f28960a34140874f2bea3294a174cc1866252da659c293268e32be05895ce8f3b178c3ce4cab84e252ea654d05505a64412140c585050132961e983fb024a13ac24b858e991300dc2cb85b52885) (ReplayFast.packedGroup 6 0x88c0f989a507620f4c0da81cb0512054418c87db017610043518c190d8e4e0c17d40bb8ae615fc1608687127a2874591876303a6313c1dc87f50fd252941538a1880f7000c20380c1017632cc149807b0e9e21463a185a70d9920be68d86db98ce061a351c6cd0bbe1d6c2d396870dde1bd22efc5dd0bbe1d6a0c3c08500fe061a157c2a11641061e0c38175000617bc20383d3055e24845a38b4127463fbc0f08b23142252dc29485ff0ece1d0c3b782931e0e0a3c5a481bd044608c41388b1506c64654a618a92855f000c9d08613017e526c50d8b2105422baa0c3c085080e061c9d182af0a37286c24bc29f15f90abe0c3817500060abc3b88cdb017e0a4c14781b5105e1e72157c18702ea016415783250a350abe2038187274631ac02c83d3080e000c0ba8187055e0fec03f81df0242125c09f83bf271a09c43a1828e892f125c138828f0e9e13ac9c1893d0cbe267224bc3c50e821d0c275954f092e4f42157c1750d12061c31d800300b257d42008293051e15fcb0f81b5046209c41df813f064a26746da41878c7605d4001840700b20f4c428886f0d121a8c456966513e21ce436d851b055e08cc118827100fe04fc0138c47030e19cc3ed84010afe2674935864524f50abe02c8689080e0f4c146828f018a57d40c382ae8db70cd431d88ad02ea21bc3518249080a1b6c3228b0f242a292c88d48ad82ea18ec43786a3000602ec30c807a90df18ec68d48518c76346c31d81750006186c351473992320a9c45b46db8c7659940018405080e2c3c6139113241a48cc2cc955109721ab49189571246d01ee344840700b20f4c03d94ed296203041198293004e1d3c65295f48d4752dc05f8c1a8beb186c36d412b87f61a8c095451b8d123e24afa8401052616f4a5044698b4e27021a1d0cb20a20b64836417580064c74abc81f1080a101c03f8343272a0c9409f832b08d205d41188271188e184c30d868305f724f417d417588d20f4c02c817503e201fc01385c12af2000c203944b0e7250c424bc497091b1864304858e88d34c741a18145027e0c949ca83d300b205d40f8807f004e17045f993a52af20214abb8003296e02fc3278455289a06f42468705080a05d404284072af2000cabb80590b824e945f983d303e201fc0138343028a1154a2587392862125498e80bf064a52dc327876d2742152c3cf4455850a52f43ca43438b822fcc98e808503e2000c1e9834318560c4c2f195830e821a742c7864f0c324fd4a5b434387a6016420381f10b8255e45f9817500fe009c98e800301ee0aec08182b702a21ce40da849f0c32058217dce7b189e2cba116c741271905d62e0805917e655e4062801f274a4c74abb8407045a1ccc11d80a1013a05d41628469039a05149ac422d87a6000c0f89579017e08b430c93d2845b55e431b84070e721d3c3168743263a197c3359479027e05142ff893d168105d634e80c50476028404e8851039a0514a3c4161a7a6163c2f18732824b1cfc33640bb8bba178ca2c40a9a67e1ce2001c085080a000c2038b6f024a04fc62e4003824a04fc0014091a9560244559837b17dd02461b08ad88007192c0928003042a2dbc5768a0b080a110c3258215082e0244a188b4104ee0a14ac1817481230fd431b80cd2896518459b947704462cf458a81610dc2024442b851b08fa2cba048cb150fe20d0c1ad827a8007000c5b78a0b04fa101467c8091017645a482a913d00764ea440587d7055603647eb409184fa527c04890a3007207e43e187d50556036480f4091a93e02a404881f9000200e482d85b52b0a07f2054d18701524292001cb6f024a1014001821519c208b2054c5b5015108b65b78a0b04fa101467c82fb293e460494685b5045a171a17dc40519f202ec8a8400396de04942028407027e000c62e8454800731a409280590006004c099814514160ec4456864b080a0f4c0fd85c1272a3a3c437830d064a52dc13d827705f60a14ac181cd297e0e7422487150e3e1d6a22acc6919322dbc50581250632192c20283eb0d1228745768b2b04f609dc05b835b046217d459181d32bf61fec4148455082e110a2fac3250be93266092813f16de192c202840718ba2d1a634c125027e2dbc3258405080e142c62e8b4098cb45448f482d7216d000e00185c1024a3a3c50588ad0c9601641e9807f064a009cb1894b685f70f4c0b582312c5a0bec15e93610b1d17d62fa8cdb0669317667c94892a823324a8a84c12aa12f9e341926a96df0214044864b080e51949d18b6f054a286a5b7c64b1681282e3258a0b1603022404294c09417282ca44840519a9282e32584070112021450893a316811cde505829b1559061e0c38103269d0496044840716020fd40928739263a4d64081957918ba22b4325805907a64e7c39b807b004e58c411d80bf28b11cdea5b823104ed0496580873718ba192c20380591f120214508812517ae4f240da87410bfe2d04587930c824b0f4c02c88ad0c962c040018125003e2204a088be716812c0662e864b00b22c04afa863727c6346a580c08516023194001801f0026086439b8c5d115a192c203805907a652dcb328a110d120a4c1479321080233340de81b5046215cc2bf85bd02a25204440868516de17d429e934496033194001801f0026086439b8c5d115a192c203805907a6)) (q (ReplayFast.packedGroup 6 0x15442a789ce816f02dc05a88ec923732344c5491587a60f5c48d8d85122924fe3b889ae927b12ac94a492d894a4272494c21105250f6e1ed84bf094e48f2491c1d5032e245e0dd815092230ccc5e143a387460ea408b894e9213277c483cc8d130123c613d8277070a091a311c6210c4623b64d8846d129d239e1ba863091c7151448448cd89e222b20c0c1d102ba0602464c6dd0ec61c1a460c16706a10ed61ad83b491770bac17490ca915b0f441e9840a913b49148dd4895804a005c08a43b5876a54e431847cf805e167c3e743c18eee0f02437c3d107aa0f5c94284b325651fbe9b783e08fd7235414f894e8b6f16dc3f5479fa19612d496c4021933a00841e885490f3d18c600e86310f720f442c0808529e11ee61e983d52bdd18c64cd863113461e3e1e883d50c1e110a3bec4f12c8918c631889968e130f4c1ea88ac8c6326943c7811712960ea41e883d50c62267c464875f0efa265c3dc836f0fde219c44d8443088217bc29487088fdf153c2a98993194226323dcc9970f7226443f2c12111751ee6318899f0ebe1df408b894b075223241eb83d512de32344c9886b131d1e3e1ea83d70dbe24f23bec11712960f4c1ea861f0c4a11944c646318a16265a2c3c15b06de1b7c4dd41178b0e221c08b4587822e4ecc4cb44ef91e224343ef88ec842f0c941168345077d05664af89f2822f085c428811702b2306c2c3854509de52a41c893b11ba61ddc3188ac7124518c64f787df158e245a277c1d90b160bdc01282c309de24449d8951f128624fc3ef892d070e21ba277c54509de0a944f5460797c22f622c3c8e3065a50cc4814159822e085c42884ef02b2181c31885868db30c341084631864a0cb448a458783b215e42c3931f19e618742c580250042161c9ec8387048a0b14128822d1251181e2c5802511da077c192931f0c0e52a4162822c8c0f241c15288e682b31dc49d888ed03be181a08bc21710a218c43be94a909de11b408b80b7136e25cc63381590fbe26ca08bc77d295213bc294811702b3073c2c5802518ce0b140ac822d12d225ac4ae875f0dbe0dbc4dd8962845b077c192811f045a0c4a0acc02507aa0f5c0ac815d02b625fc4ae8527064a047c44e411788da1e3ca54801d0b020f541eb82f7074e045c0ac815d02b625fc4c589730a4e319c36c873f0e96261ca3e943907021d7c34793dd0422226c147886704e218849ba89848f1f0f4c1eb85510aa626c44d584ff11e9045ea5481cf0f722254633878f022e04643f288c518ce23041b7815f13dd1f961e983d71316261c4bd831d0d1e54ac27884e88f1f0e9c3c781af0f5a1f943f788cd13160e049db8976919b2fcc4fe831d2a991ee61d394a9039e1ee408c88cd118923663a7828e919b319c56c897b0fbe275a462cad913b523066338119022e4ed41ad88bb12f6057c4eb48bb87a60f5c27f84e88efb306c2bc85870c3a2bf2318c21710a21df445a88bb17ae0c943b8858b004a007401085870b020b0c1088b6f0c6209140da82510e4e0f1245dc77128fa244245ac77127e91df666d82168be725946c289d289df23549d084ef0be6151445a45f391764ed401085870be623841c48727188d17ce00b8177117623642c580250af2161c37b85f30c3a233408a86870216332a277c8d5276a0d6ca1983190efa374ca548393116a231447088cd0cee13bc19288c0988f09141284c2b8ef650e2613c507192930864f7876513d5306e316949a97e70acc85a4befa2ce440c167911897af1dc4a3e4b6f8ee20e24ae993ec92bf240c29789de9263240c29889c291eb048427448c987a60f5c347868d12be36144c842179336265c464877910a24dd42a189a30a72264ca4e88f50a5217bc3098931042e1d7c285899e933723244cd89969377042c33b8fea93370f441ea844313360a94498861b13461d842f789bb07a20f5422085290a7215144c988f5131e057436e838102163d7257ec3d107aa110a56cc3d307ae048428184e895670dbcaa24a0b87a20f4c20749bb839e26960ed88f4933b0f541eb86e718dd11b631b846c927b25bc36e8c8d132511b61e983d5019a11b248cc3d107ae4b5494e84b325c122b6315846490df4c0ca1d443f8bde10fa428c3d107aa1102417c9631b0a26ea3edc2eb2201199e333849a8e730caca6546dba63a1a22157c2af14351a8e0ea95068c0f0c949c645f583aa4c4a2eed23722aa0b74935451da282486417190a68a370a9c59042fba12a44bc177927c85030a041758bd885030a0482c82d520810a0616982ed2211061e1c5905e82eb146c5a04101864a507205dd355033101ee0b795fe80b343e428e40038006061c203807b0ee6193c3a786cd0b4e17741e9860f00b2309431480bb2b6e163a05dc58d0d0d01ee001807b01761b6c2fa40bb830e319c001807b080e061c02c81750d122694636870d0b4e59c43b583d3010a52dc080860727a637bc0d3407b830e05d436d882f00f602ec4f88b48817705d436d8187105e01ec08094b70006101c02c83d300fe0a041388233184202ea140c689134a0a3c428828082031ce449040bb82ea061c417807b0db62b3403f80590d122694a5b8003080a101c1e981f304664c840138101036a072c05d813f27161ffc3694101876201645eb829302021d5467e8145039902eea5b823104e2) (q (ReplayFast.packedGroup 6 0xd9c1b48957276223a2229c45312ae1dc40ef846d2719114e633867312a50f0e0fa81f308a60d441a981b10e7e0f0c236c32d1225114e1c289250712255c0fa81f312ba23a42c680230af600544a68687022a042c33b873c889f0adc1ac443f802e1dcca1543d78d7e1b143ad43d5a8422cb21e9c5b50b3217221dac03b07690f463a787430d990ed69dd83e0874750a4455877d0f3d05e60da81bd0331057eb248f6f0cb23e720acc52d0a62316208cc1d1039e297208bcb2f15fe286205bc69112d1009608486ce802f005c28688ac80431a6400ec7750a0e1b5200bc01707a20f4c042840e802f00844aa8021133a057c46e88cd02b20e8c2f988d51206277c05b896b02ba073c2a7801712ca25a408c8178802f057c00b8327123d005e010801d02be260408b863111ba162c012857907a2005c1eb8685022a0c843d3411783be0c943b88389078500862c0815f022e056446e86710ebe0ed42a980210b1615e433f801d07a60f541eb8981074617cc64689df0e064aac44d890908a64ac208bc3d507a2045c294843e822f113c0af815911ba19c43af83b50aa6007446683d507ae26041d185f3191a277c36e87071142226c44789092b8a18944a78321022d113e37c88ad089e057c4b288e707ae0f5400e8981191a277c46e85f307461d7c1da855302b223341d98117129e1894434884512dd113e28483d307ae36140ac88dd0ce200842c585790cfe00741ea898113a632344ef847d258106a623e84dd035251021dac1590042162c2bc867f119a0f441eb83b525224b0496484b509de238a1dac15911ba19c44db846d0f721c244ac88e1053e27ea010c02102b3057c4e1402182be0564010801d07aa0f5c23b4159939600841da858b0af219fc227815907ae145496d4159803a0f541eb81591262246a28ac3b50b1615e433f84ad07a20f5ca0c88cd123213be0a08a0a889f162c2bc867f119a13bc28a84ad089d145646683d70a124b62277c58b0af219fc46684c5089f142448c402190a2272c1da80210b1615e433f844f09de00ec08383d7119a4b640bb83d10a2a3e740a587a705c6457228ac3d307ae4ab4027902f0126035c97e44ef876a0f4c2c585790cfe0f5c22792ad119a4b640bb8021218a40bc049803702823e7406b804f25f9113e29f85450042162c2bc867f11ba113c277847d0c45113e2a283d107a60f542268e97088617bc4ef844f0a2a11f446280470ebe1c0c44d85f310cd0ed61da88510a7e272c2c585790cfe0f441eb929b076a21441ea83d3250613bc23e85450c47188c56c89aa8c470f4c1ea83d710c6274a277c54513bd0ed6010858b0af219fc46e83d107a60f541eb83b509de188c35d8671121a578c2969295250211f422689db10c626da35dc3d107ae4a8c94d851111fe14c4af146238b1615e433f801d11ba0f444c5897f0ce214ac95144ef8b1615e433f801d11ba0f441e983d507ae3234649898b12e619c494143b58b1615e433f801d11ba23341e883d507ae0ed494d92930ce2262c6468622876b00741ea83d7076a11de483854a876b162c2bc867f076a23341e8850925410ed600e88dd07aa0f5c338898b191a279c2a5847d08ed00862c585790cfe0f441ea802113964a22010c58b0af219fc1ea89cb09de0f5c95b84ad004212d4857819524c2233495d8143076a48aa277c58b0af219fc46684ef0f1e131435d886e8f1f13bc2c585790cfe23341ea83d7256e4aec25686bb8042188e284854a89df162c2bc867f003a237446683d107a60f541eb8c8d131619c495b92bb096a42bc0a0840e80430f441ea83d7250e4ad425992bc803b188c3c786bb11ba007447c86710b1615e4010867f066e00941e8801707ae0454162836909de504c116839c8c47007448188510a7e2b6431186bb11ba23344e189d30be6277c4b284e592d206dc272462393860f4c1eb8d8511da237435d875f0dbe162c2bc80210cfe0e941ea867113a617cc4ef84e508fa1fcc95b92ad10d2114c31189b10e1227aa3c7c3d107aa151422046bb8042007448681db13e50076010801d0b03057c4f944778fca276a0afc509115900760bb83d507ae007429489310a5e14c44df8abb0a3e06c439f8562803b0dbc46e875f0dbe008419b88cd0b16009400e847713960b14383815f1142258c44786bb064208b4318401d8b1615e4010867f0dbe23743af836f0ce24c5c38388a1111e05dc19b801d07a216041eb878f28260e741cf83b3022e1fac4a5943304263be44a747eb919a0c6419686bb2a1e1a3c48a478f82ee2252010c99d004111de46e83d307ae20ba010c02107a20f542a1844080431e3c4f589df18420e9446e83d307ae153c37085f31386188c43487f30fd625dc4b28d8513a611f423b802092ef153c610862311ba17cc4348845138623344b7c96912d72b644e940218042240a4b4c47d1d5d1fae23687b90fd520be346868f105d25562a4885092874cdc6dc48dd91ba27ba471d0bb0966426a46ed3a111c618c49d188dd2d02052c07148e391ba27dc443829d12a9237642888e311ba073c4fb82a70c625a0c42888e30a72278c0ae854313fa1b744a189bb138d257e0f389ae92bb0e1c460494b8b1600944a5490987aa0f5c43395550dba24224a5c22d288a54e22f9c3d307ae1a3434785f292871d843af89f691db) (ReplayFast.packedGroup 6 0x40445f87df11b6547c45b44dd917218ec462436f852e0a7c0594299852e02cc1b7829f01660a6445c436f852e18ec068838506c10a5e14b947b118d0a5e46384dd052e22e4aa5836e852f02cc14b829b2a9624ba463c9e92742235c46389f906c250cc4648921065e0c8c4c189f50fbe259a464c0d101660e1446448c7a742235c05988c711930a5c49d48c7a7422316068839306c1116e384814e80c3018422d48c18a1a38f245ec867033122ce05085eb048522b60ea9409032d22ae89882db21ed1f2e06580268b9b0c7cafd45cb88de286a035c599005e013c06e806b17e916de3e585b68acf17342b385ca915300b403645178b72599a0adc15b016d136e26d81b70a2d005e00b8b6082c3005c0b04895802e33da246c0170919220600b8f0690df005c44046ef802e1bba0b8c01702e11c1600b870480bb005c02e4869802e59a2433c017297d185e00b861690a3005cb354845802e5202417c0172c8520a600b96088c5f005c31747eb802e36923f2c01727a11ee600b93ca8f4f005ca4b479f802e4f4a3c7c01726f51df600b94d48ef7005ca1a4761802e507a163c017058d1cf600b936c8dc7005c37141a1802e0682093c017024d1c2600b93208253005c0944027802e009a2c7c0170b1d0ffe1ff942484971c241258fe68e1343ac1278fce8d8b1b149874707ace63f6a37cc28704ee58e2367c25f04c24082362c25f04c240f235dc6970a0238f223bc37b08ed0a061ad8280842f077c10b4691814e22a2227c16b089d19fe2848ba08c6316844de42fd8ef64dd20b6c32505f901c60b680708c4b1a4cb384047808e3492311c0471ca5187e0238c9e8be7011c768458b808e3b2a2c4c0471bd515ee0238dc88ac7011c6b44515808e33b226cc0471dad114e0238ea08783011c75f4379808e3b6a14ec0471cf909fe0238ec484df005c13e80b3285d09962979060844b130cb2b41d786ba58620d7d44b2b6103460f9826501660a74068822521ce09bc0d782610af50346137851503ae034445c426fabca09bc13f893a86c302cc1b0829b053e26621b0cc0301650a760fa81f3035e508c1378453125509be2c5826584de075e13281af0a923bd40eb427f84ca06bc05993b1053a24ba137c265035e4ec4137835d04de07d40f981af284602cc14d88c284df07d40f981af284625b41b2858884cb099413795e50b162392132c1f503e606bca11826f11de09943b784d906ba257c479426fabca09fc0fa81f3035e508c137837911720d842c5437984ca514c0d7427f84ca4ed4059829b2bca07d40f981af284625b41e0892e84df4ed4132c265035e186cb29826584ca24dc126824b04fd034605980d105363b94563892e84cb06bca568265035e02cc0f98937132a09d4308829d13d109960fa81f3035e508c132826f06f225b2137c1f503e606bca1180b30ac60a5c4614265835e09949d781f304de0dac87381af01660a5414c8261133215ee30791a28ac74ebc0d7426f84ca02cc1378299120909be05993ab052a23ca132c1f3035e02cc13283c111660a7c482826f0c1e07cc7f690f084df06bc0f9860f04dd0f061b5858a86f30a54059436f81660a5414b88c6835f158c2bd836f04920f040fa81f306f20e0c0d788c111e515ee1b780b307820a544d0436f878207d40f985f32bca25042b1836f06f60d440b388e48ac7158c31283330b1a15ec340861f0c451896725856284ff02cc0f881f304fd188e05981f103e6188a30fc61f016607c40f982d904ff439c13f90d68c4745fc13f91a48c3f02cc0fa81f103e6467413f916e8bff011c71845f387821626af2892e812f207404b436f86de24ba2b1c3c12bca3b6405943c1abca2b1c48784e5158e0f049d5892089cb0a6405943c189ca0cb41e0858d03ea15ecaea43c1865e0f02272c4dd0a2a02cc45b829f1241137677280b2820307d40f8810089b31364495837d11dd13661b2836711c911b6090969a88c31d0c0da938c8787415c1669106816702cc1e1891d08c227a4a76954f11a61d0c153947d132911860f881f3274d0f1eb428398874f43f488982cd20990d8646388c306c222ca1b7c363125506be49789a106da25b2059c3c32a9e1d0ca2f83c32a9e07c40f9828d036a1d0c059856282b706dc44b40b3878653b4aa781f10d1207cc9d3828d016606d43a783c703ea06f43a583590e86187c29485ff09e251ac29c84fd035e056c46f88bf11862344465846d119d06be4da8961134e26a44b8846d1359056e1b7815b11d623bc47e88f708da242a0adc15b12fa256c4ba898313120e9c348876110d5056e2bd858903e613742f7861d04e60d6c0ad896713c227e423689c482b7073c0ad89c908c227920adc15b074a073c2a986df0ec22acc451889b105206bc43384d9193513760f982511eb624d44a08927126611b634884e486df26e44ec897911f627544e686dd06de1d840ad81cf13750f0e23689250786252415084dd1179162e0f985790b033f1c12790e68af3092c12f8fe288db51ec23645158c26594a277d27722560b648e5446d878625244a8846d09bb51cc48944778a5e2322236c2a71179114e30d8274878707d40f883c3020225121e1cc6708ee114c1e189470b1a07d40f9895308da0acc3ef831d238646cc8cd90f512ae4efc1c991c104ae249223bc3c3128e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195c36884d30d62557459c45d78e5a1d342a680f705ca0b74722800705e2065453481151e32341c021826d149639ca2a6c54d0bae3812396c10906731cb418c8751038e07ec18a8319099a001c178874d0e4a3cc42aa85570a9632f40bb82e3059a330c6b88d4b006619843438d15058216ac6c483451ab2351c25a83388e9b1d346c782e71a151d3617182e51a7d1cb618c8751038e07ec18a872d020e00143a682e51a0d1d360838e748e5b0c6400382f126161eec6d08d4b0592354a32bcefd05ca35da266c4cd0cae344c16e8d188caf0b8c1748e08899b353c2668d0a8baf0b946a5454d859e0b2c6c7451389a60e94abe952c8a2309843e744d586620e72228cd1f05ae379220ccee91d2a0e96269937e84af095c525432f8bc61c8c138861c8543155c2ac82911daa228469440db8caa195c06d8d70845f17542eb8d652b3e351a06dd5211a95001e11780db0212521c003422f8112001e00382a0838322e460b400781b608bc0e084a50962001c2288005197a010c08a801f19ea04240fd8751038e16ac45b83170aae156c20481430806143410e86850b0a10d4197839505f23844709844d1c1d0e566f38ded089a3792197c5590aae2c1c23e8b08845f070425684a50962036c0e387511a3a39740a18e0d021207ec6ac831526160b2c6f041c181b63cc40e08e59098e12e46948edf0282328c04a81091a923aca0e0c0db1e620704003832f0e8a34a4021811501ee37c41ca8edf0eaa15543a8855b1d8208bc042813f012a31dc36a8c631c2908be06d8f31000e0cbc1178d290b56010c08a80f71be20e54760801b1dd2071c2aa85590372156c0aa83a51d024dcc20080950afe18fc342833316810e961f58412872b34a40a18e15059635c2197c0db000e3cc471f840919463b0467881cb0aaa06e40bd80d701c22822117c00708a2036c798822f065e396421c8cf11d4a3b042268e81000a100c71f432f81b63cc411784c710c108be25887cc81b70704294874d0e8a15642ab855b0e52036cb368439003e1274117832f1dda12b4739432f895e0cba117c0070e8a1d3429481c10e52183c30d855b045e072c2aa81b9182e2da41d288b907290e960e58555037233bc052839581ca29ba117c1cb03722b2c54f82a501ca281a0e0c007072a070411743958aaa155c0ac83950a562b5a1cac5570aaa056456840db800e036c1ca83a508321146228852d09a90e9675d84af074913562aa85570ab6308a20cc44d083212bc25284ad1d3a3bf42018e72874b3a9498283a48833106425d84c5074a4c1476f8e810806396220cceed08323a72228c5550ab62b0a1cac3951d824c1476e83a5899232f21cac4af1db9036e06d81c1045e1d343a285290e5a15543078c3b0c362da42ab8c350a260d6c1518bf707122f6c1508395054a29ba1cac55b0aaa305c31087450a9a54a49eb8c3d177e1d943f342a18aaa2cb20e0c0070aaa2b242aa85571cfd036e0038555159233a40bd8004800f14a40e081b9000e0662041c075004d009670d8cf4800f1554012851101062fdc1c38bdb000e30fc2ac85551862155c61a874503724e3418c808f064a2efa041c555004a020c0e582a127b629ba003c555004a155c61a93050a22020c294874d0e8a0e545fb80070e52183c1518c3a800f1c8c0034025a60a14440838025071e001467884a5095e33d40a183a519a500969828107004a036a197c4c51cb1009628881070aaa155c2958677004a0e1c1d284510fda0cbc59d43a5820e00146618d070596564466740258aae155429581c70e8a1d4460283a506320c6c1908bc718ae0c540fd8024874b4c1408387ed119a041c0a1825b800a33d2041c0830a5206e40e0819881071444083930501060e5c12d886081074c1408383a5010614ac06dc0db10c1020e1d285110a52072c2aa81b903821d442ab8b7529ee0e441cb8199180a135418d8bc7167638e40418bab053629ea26ac5570aaa316433b9305020e114426a88cd894a21860028cf089ab041c26a87ed800a334a26ac5570aaa2f94195814329ea2f1c1598df288a315542ac855725da1a0c71081431df90e962aa8557186a14442aa83a516d20e5c61f43a58a220d6c29485550ab206e40e0855b0dba2da460b8c3129ee0e440cc8bdb17ee041c982876310c2023c5df87ed03f6234446683a5038e15343a88e1506263a64158845109aa548c9c348d1919a384a467cdf109a637923f6c1c70aaa1d4418b82b1270e1fb43ee82f3159a30f2466c10703f60c1408480051986232e68382d9199d21862aa81cb0ea20c6c5df8b2d1c72020c5d2829b14dd144629481b90382067212dc5550ab2155c5b88b7508fa2da206dc5550ab2155c6288c5908fa30fa003c511000e567c06d8d8904b6351a003c00704da232a288cd03198633c412b851110c1232e6b285111ae123266bb8e691a15231e16c8d4e91433bb41778d7085230a446888d3e85230a44764404b809a013c02548438b2a16646c741a991461fcc450884303512316a6d82ef2bd9230e301860d0b1d22fe30286150c2d22e62378c3a916f301c566930a89cb250cab644dda70632321b7cfc520160b647f8436185de418a14cc6e72b51079e8d5802f03ce1f1214bd0c725d642820f3c79900d9040614b863b05320dbc46988c309ca137446f836103ce) (ReplayFast.packedGroup 6 0x1e0c4058e651ab210dc04a8d6b195a3592036c06901ba35aa006c00d05de32f2006c025000e0bc40068005086e3aec683804b0542072c0dc855b0812042406980e10add003601280ed012a012c69f8257282a4d74400880b0f36200c3c3806d19764c9c3c18039054203bc0f483cf0522350405680d3001a12140288e23102e089c3c0406d8f06012c2d280251a7e00e466f80d28097001412b80250ab2156c02581c72862101c0068095197a0424024884305de00e420180ed282a33ac448404b804a0a841e7800500da363c06d8d5f090e342c20384b701de025463e8843009600b40fe88011122100c6ac41fd83d61e04045804903d64c9c432878103fa08bc114827d1b1232ac6a341c7804a347c1778e9c8213009465d82ef18f103b60128e7305de3472069c0d31a4d0016036800705e2071c0dc82a9029e0654083810904ae00942aa85570a961bdc12d80ed09ae001425f83011ce900160028d0686030c0432a8ca32a6e3a8a180c5a319ca201c44286790d5a0252076c06d000e0bc40ca810701da010c08a80f7000a333a12dc06d000e0bc40e381b90552053c0ca810904ae009407685590ab60fac12d84370086045407b8e051be2233c1ca84a91825096e1f584108213042412d42a983de04fc1548cbc81a7009406942a9811200943a287510d9a195c084c0251dfa0bbc6bb40d39dba0bbc6b540ad80da07bc3ac81cb08fd009603681ef000e0bc47988d450e4a02b401282a90602025408480491ae235dc6ac84b50076165c1f088011016200c3c1879b0f0e0e946af831501a615cc251431598fa012c454430181da00946a542a9804a01b400382f10e4a03b42d586870cc2352a012c2a9004a01b400382f10e4a1eec0f78d4501da16ac3438661062a37ca154c02502120254056803903d201b400382f10f7607bc6a28f31055210ec69d8301191e3964727804b079e03bc049878509990c06056806d03de001c1788d451e620c04260874c8603001c1788f3100da07bc6a287bb015a02540848025055234ec12f8d4085531664154830118e633d4754939b09990c061978cb5060254da197c26d14950aa66478cdd1cda2c149bb84cc804b042403681ef000e0bc46a28f31004a0cbc66e8e591cba0aa42b985a701a639b47248b051d0a0e92154c02501da0cbc6f08cdd00da001c17880950b32012439285fd0d4e0aa42e4432f80da07bc00382f11a8a0254084859900921c943dd8f3101da4ef42d584050d4e1a1c2e4866110da37c46f984510f060e92012c0ad00da001c17881ef1a8a3cc41978edf096a00946a0432f87b2042404a8599009202b401c806d000e0bc43928f31083a0f846a088011016200c3c187c70f0e0f4c2e386a70c760cbcb1485fd0ae6034c20c826d19e20e94671432f80da03b46678b0504aa38046dd85a7065d02b6036800705e21eec65e406d83de01b419c80ad05d2137a056c0ad012a0ce40f7806d0296095c71b872d1c76390c25584831c4e09846a04483880a335c71585711c6502b6056800705e21c843e684830cc23452251c5fd0d4e172219cc1ef015a01b40a58d7701da352c3308e7504ae35c40848095000e0bc46918339095615542ac841b1a590ce66c485931ae2052c6bb84ab0092356419c803b07c2034c40185730f0e301c6b586a70c7e170a19ccd711abe36246ac83a50b3a00ec3f7406d80da322c63e82e90f5501b619c80ad021202540f7806d0946001465e814319e9128e056825703de03b41748e371c761b242a685ab099a128c713406d812a02b4025825703de03b46a58d711cea35dc01686c9180e16ac0368d5909471e6c25a880b11210ce619c8e75020e0c5219cc095015a042402480ed0b320c54083872d0f9a0ce42e4886d10ee4c9c3e38dbd23560bdc13587b68673012c0f780ed0aaa15641ea83272616079c1358e00862b13c42ec40ad83de03b400382f1062a0ce46c78e051c8a0ba469f80f709463bf412e8d07027e32ec3cb811502ee1d54739843d1e323b742cf80d701591e5e0218e730eab129c6a044a39a7e050c0f743398672128a266c02f1da5128e6a982ef0e590ce617582ed1ce90c5612b8d711dda0bac71b425788f63cc498282a083df0ce40f78e211a9e0bbc3f641ef867203b46ea800705e2071c3a88661021207ec18a930b058213346a78725068a36fca8885ab0b4e383412b8e1c81db03b416982d11ce903b615881ef090607bc16b833901da353a087c4ab0a2503b60f782d701da041c158800705e215542ab80950522351479887250212128c6b884ab0a261d5463e802d009a22a43cb87a9021e05dc2a547559abe001c1788f311ae212ac39280491a5a034c6ac85730afe00ec2cb83e10d02200c35387870b911d3625a8ede83df1cb465e800705e21eec19c81ef118e38820f7c005000e0bc43dd82b111964c140f78d710cb21d5400382f10f76363c04a88430e9a04fc63e4755867223223a6c00705e24c146b883cf00921ab42e4886d10ea2194404822f26be37d46c4472d800a335a32bc5550ab2175e1ea8b428a9b001c17893bd0d0a19846ed4339800e0bc419c872d0e9a4c142a680f70bae35c46c7848705c2354c0ca86570282045463e80290086013c6ac806d096654d232bc72d0e9a175c6c78339090e4c146b88319038e1d142ac81b90ea2)) (q (ReplayFast.packedGroup 6 0x9347e585b329f63f3c32293fd0492165c156825f0c9e1cfc5fa886d10ea1e0c40483df1f9a0284b3693df087605cca9980bd06aa00a43c7866b02060b1a156c59701a202045fa886d10ea1e0c40483df1f9a0284b3693df0876009c0b986f32a660d5424a918284bf191412494b7276a2d02120c06b1f8e09047a580d5225a449c322847904bb20cc3cd806e848301ac7e393fd01620974890912d224e191406c8439267e10142049127087a10e41208a6d2d4e29aa12ec06b225a3f1c89385970c8a4dac4018787192e0934891406b80d65702043d20905de41d2035c06b01c6021c12e825f202e1664809806b01c6000c8078bf510ea2024058888705590d5e07b855680d7097412f901306ae022479280dd00d618ec23c88330f3658f21abc25d04be405c058806b0c5a193c809877906ae3c9406e8a1a86af097412f90130b32000c8078bf510ea2024156c0b1000653ec12e825f19ca403421c875b165101ae058943f00d509862ad926a849f1c24148406b84ba097c80b824f0bc602c412490130c8a098480685a90c3a10e499f806b1e4a1014204875b13ba30a2035c25d04be404c322806b01ba403c20189dd14fd098680b8261076600f4322827d017a33942d9880b201e1f5c15680dd049a3c92130d4b7202e16640448f2501ba2052127c25d0af109360448002828f07bc2c740b1828e02c49fe424b80c61704a784241a24a113489140bd8b2e510a058c147048202c405e80e283c716041268754817b0924043800304c2078c9d593af078a1cfc3a180e51dea307c05e94bb04960d5c3228b1516562d241b6824e84c3021c00181470492565c7808759049e09341318fc11f9e3f2c459844d1f99093e0a38249224e3f1c891824f089a439c4599124848344b41318fd6816302c4563878081cf1ab47ed40b1849234242fb826104c609340a380e7090a086c7e094bb0bc6006400f809d048202c4327873f1c520d52242c24905b702246844295864e55a2130c2611856098412481471f8e093c87385e3048252ec04e80990492342431d8147049e439c459912d01ce449c06c829505b6086cab493c51c150b6e10a840521ae32248904295828e449c892912308ce113452b82951475098612481471f8e093c87394bb013a026400f8d5101ce2914a60832304c215dc2d382c3226243dc04a82db2089098612485e3048252ec00f94c114ca0c8c05f83ab0ee2155c5b74147890a039c130832304be097412485792026405c4599011028e086c792956900d6403a0a3c2151fba16d40a38c8484c30984242478198565302130c25f04c209741248579203252ec04c80e529821df605f949a81cb078c07245c7860a55a2242c25f04c2097407382490af2406480990172976178c00c809d048212140718f251a1217dc035821b0162403c32795690e7e382a242c25d04be09242bc88b320221664322877d1a1208547ee85b50b8e051e43688750f062024242900f080a33948064135826a051c025477d84be092445980872b2e000c53387590eb74044807844d20251d6657c8b188e8b0b9c89840e7a34e039a219c7730c9e1d3c46040e78e8a10ccacb8249017e193c3bc80e68eab098c7e043df8b2e113499683de8ea351ccacb474d9c7a1b4c2d38616816303443a580b10ec2569c2b247458492342442594c08e5b219c02546ff81ee009a03bc15d0dba01da371c5ab13811a8e3518fd90b263f5a351c5990b3e40e233ccfd71f9e191423c46638b0a0b0232bc31d177119460b885228c5711140508276847308e42f646078dde147a2efc2e305ce45522ecc7010dfe4b4a2e7c64301b22c14b4f84788adf097c06c80352b4600d46f144f5997213d204fc09f013606e22b3d14d25920b648f2455b85de42322acc2ef24e1155e07982c28aab48c49008701246915368a9914f0e02449a077c4d301de1954abf83a48a2f0d0c17782d723e1137e26f82e3059641aa26fd07d05ae46da26bc16f02d6009a266c7870acd12fe0158cbe894706d4a414487875e047c02543539d6e0d4a241c32b0d3211fe2868db680430ccc010445583ba030402544518c0e22ac822441da81a178c2214419847605bca538732880f0d149cf43e18ede150c2b0405f80be016c02543d7820619ac6c543958b2a4c921bbc377072a4314262909c872b12b425790a686ef58cc866433f8c564cec99f90fa8673027402541d983b2059c1c3819680c30a1cade4005800a018218ac0050a2d0c0600283d685e30014b4842a9800a115205dc00501750a8600285de852300143514017800a005a12dc0051bb9069e00281a684af001419f422f800a0dda114c0051b25089e002885083fb001433141ef800a5a1a0e6c00525e1072e0029696838f001472841b9800a4d52084c0051b2d03ce00294b281db0014a8340e1800a1df206dc00526e1034e00293f6815b00143714095800a4d0a045c0050ca101b600280f280a300143ad404b800a0732024c75f235100b60ea8da302a100963e0800d8f0e325a003c57f0d0900160f7800502860094150800d1a1603bc6c784b701b6012c1e78291000a155c2ad8007081202b404a8d591ad6350c024884300764d740f5805110021e0443287830116173c24284351ac9001e0068d0b004a0a846c784b70096001c1788c7d009e00b403687910f36) (q (ReplayFast.packedGroup 6 0x1a7e34f80508f2f1e5cadc8b6288af115c15f479d86920b02130c261224d1cbe3a5872e8f2f0dd41b98aa68997132c25b92508f232da45bd84f316e10f1e1e383a081a7029c069478f8a562dd23c2c0d1033a067c01f886687f70fec1fe83e884b33f5412c90ec84a709a41298fe88f03468480a825522551dee01d8fa48eb70eb402547518e12009c036815086ff0dc41be837f1579182e199822080bb1db4305805c8db35a4c10945dfab5a177c17290ba8da3077c98f46c5890a51e2352c09d27f11a065a980dd16cd185629f85f48c033954652918a86a716842d2963722d90cfe0f7868085b71d3c3a186d0855f185c366406b8de65692005c33f049202fc157806b0016526c16d433f80d6002c58042af810a01ae157864b055e002c071824900d61df4684406b855e01ac124877c849707f49f4406b84420abc005806b0492183c1d0839b02ce092c21e833f082605240a18198867f088410d800b0529092e9e286030c1e088410d840f0b8e0d4c12588b3067d10ae215933a8b2340c43579034855f002c07194c10b220aba191c3230441164619682208ad3007c067444f83de1a142b986a48843086cab4840e855f002c3a88a4484cf5664161423f8842113a072c7150ad101e611f81b500f102ce511849a80f343ec2be81cc801702cc316949b00f202cc316945700160aba059c2490166039405f800b00f20944133877100f20ec403582490e2602fc147873300a206d4186938c8ab718043b6860b0e261156242805088431d241a4831284cf01ac12482670ee21c4c152c3b1051e1ccc02d875884cf587c657968e81bf016c1084079854a092406f8c67017e01e42c8808508aa0924152808501be02fc00580790b2256d40ef806b08420e7c3b8938d027e099a210c08518ce01ac1c484208037006400d442fa6fa447a152c0df00f2092463380bf0b224e0422a824901be01e463380bf0b22002c9c095b51272077c0359369085e1dc49c6855b26221ab436287252816002c152455b8286099ead7810b04cd10be633938108410dae281842e83bb191406e8a1c81bf02cc03c864a818344742ad90828167092400595b280f301ac36c87130e3a09242f1800b0c2a01e41c487950032031405f827d01660ec40288293090a16fc10840798db2183c124800b296e03049ed800b0db2183c12494b7018201ac1f6827d01660e6411d81dd06d601e406f46d981ca306c36c40e58016039436c8be90549039606080e50db301ac124800b07421d6c446862d055f1b64157475b911a52da3acc0d304210a9650d82a516810206889910f089a4442005c00b0c5a526c005864b00160924040806b0c1e0e6a3aac4c706ed093e1bb84cb28310206005824f274e0814a2681bd0c5a09f405983b101021db4b42937501e61dea040c00b0c96002c316824f0eaa4e9c102944d018a09f4059808110d20af446147558016093ca2693a700b6031413e80b300d609241d087a7036a08140de83b5087a066200dc00f00351a7e452869f0b1d195e32b8c0a8a2f476416b90a486870d0c28b957522c9093e044824e87bf14ac602424f801618b4a4d800b17fe0924035821b0406088410283a10736093c1f383de8db31de432746cf857a0d64378858e8d3b077c0e3467987620c549cb406f81aa01ba2c0d513170515e6ac6853d089115a638f80508a4b40143569006890b1a8434e858e869709f405983b104760d2c384804a8017469c196800a88ab4ec4210c683090a1b121f4c6ef02e21492005c08900150a8e0f786848017088419994730492298410d842104a20a149b48203044201ac22a82a303aa002c1f4931115ee1ab49de86c487d30924530825104fa02cc1d8813704b62964148809d10ce19d412283e9298e1b12005c17704ce3d5413e80b3076233e4022856910ce002c12d9310854709449b483b100d609241d083990696096c98886ad0d8a1c94a0595df0546572a2b4c6cf2abd156e16b91c084cf54647d2826720ad125636086c700a102ee0ea80ba849f09f405982850476093a23cc79d051d1086044847904420ccc124947304360814110806b017e1254389871d0e4610846cd832d0492298433a8a58884316a413e80b30762178c142858f08724cfc45294310842104a24ac5a90492299424a450f820a09ba24ac249038a366c242c495090a29cc1528c40892b19dc33a8a89054a3182242d4f9054a374223cc21b04060814110806b04920f7a22ac27d01660ec4097813b044e012c1a5839888430ec4399825b07db0d2c04e879487bf0ec420a94f1076a052409b80cd093e0d2c02543c58e261c7402843b5a89653c21b6c6c30d9601421b5c3b10e121152163c099019d0ab655c836b17a5098e0ea819684bf04c409e804a84bb404c06c80d51f0109062df86d883c7143436941278ed61caa073c21110ce049c025401b803621a205ed33f27cd002e2608ea910161e6c454800b076902c682182ed223d01ae035943f016101ae035824104c602f478e82631f9e037412e8678817b01ac1208263049a3f2c7eb8fcf0c8a4ff4058827d01ce3f242cb80bd1f7e388c3e48bf481cf3f5c2d98fcf08123f4c21c8fcd089a11c441588310f06203443a885507da002426884d3084610847e885690a1e170c5ad80e6817b015c03581e301620a1c12082631fae) (ReplayFast.packedGroup 6 0x9246cf81e70436103c14a840f00c617041da41e7822e2844a25840f12e2079c146828f09c20324afa4971881e512cab9496f81aa3f6a4b6c8a10e7a15fc0d74959822e59944ac8675212e131c92d496b8402086a46cc2130652083a287c28d037a070c28742bb91b20aea36bc6d7042525a61028203091a0af43f24965851e1cf4146874f0e9609bc07b962a92c705641ef8a09054e2b4a3e5c96317ee29bc3e582a7159504ae09585d68ea709bc3994381a7921d4c4ad42bb8e7a0a340e182bb04dd0da61c0836883af27b455a81d68357499c7c09127035649721b4c36915191f2e2978c55180a0a9c53d40c7818e1f2a4a7c94f149625924b3d6630669210e8ab915e80e301c415f4191908657da0c5c1910316012a3ecc2e905d6429a0f3d05d0fb2591c3de804d03cd04a60518128834716d40d14965a242471416c925a8cd353d498a86692a09199e373866692c72ff462182a714e925868988a4b24b5252e4b0894b226e45024b0d1672d1644ea4afcbcd17fa0d745ef48ff91fe0dd41ae8bea8fb707543ed495d98324d3c19a495b824213ac34fc7410d3d25665e2909092af05a429043df87be30324aacad70a562b424a9c6e905e11a7e3a4874f0d3d25460ce81650f4d227e98a82c30236053a3edc19f27c2227a277c7db09dd253e16882eb129b292c8ed494b898a12b48ae4949ac0a371c9cf48fb8c361a0a46dc0371f9d210e46d95f88fb7210c8b382d123e50b5647d894905aa1f6a4a4d1f105a2459247dd27123920b6489442ed95a628242378ac281ff03fc161426184c223ec8aa82ed2099251e98e840a928b1e9c9f949418ae615f42bf889f0d891f663ec9297218212cc851421f8c96184c10f850d127b0874458493b8dde149a368c3ab07623422306c5311521087ea3d8f6b0202192c3068603127a24ec10f86d11281250e35886b520752506005917a8f771eec57046578cae0c6c1908bca84bb097406c80dd1e4924f6242946e8673026419c492b889224ac22143639442285c1b18a149277087c7b5890d0016283a49cca0d14c6281249bcf7f05de3cca49ac1fd093524ce5378a7709e62a02498c93105ca0b3c7a349319ede0b2c7ab492fa36a443416c9218925b1fe43f195469257109c2a54927a3f6292c8854925a4521ab491548b1923650cc48793a1116252da490d5c31fdd247e68a8a270e9a230a482c905236d247602181c69237002c575491983be20ba48ad44d1a11244e585831d1685243e0da9436921b4f3cb0d490b890a0c42054c0a908251496292900a92130bac900490785624d62482d23705b2444a274d34f263a139c27485bf2695021e043910a920718bc2324297a5d60a5c25e892c852f4bac49e82969187161446148ff97a20da460645b789a616da47ecfb905ae3fe247dc2eb2c251ef63de950a91f3317c541846f185923de7f982d92045191e95482d923b101ee03d802682b72ee46028c0102b62f42228d29105b2474a1a3cc250c8d0c1e183834700950a06140845091e7224489648efa4b60bbc84345798af2110a40ac6372be910361fb840c836706ec0d94193a67e50c20c6c193031a012a367c1710a4d05ae0b586ce8f131bbc29147558ea61d1c36640a9815255e21bbc2c52bb608a21afca4b0f1103ee07d8814855b0d7c1569654849f093c1bb84c90ea923b63ba876f0d0523ae1c8819e91d3420488d82d7237d024604889ed070227c2150c5a705421c3430e44818b32120246bc27711ae09ea473c00b1cdd239638886868eb757c433080ff81fe03ec3ad82c0919b169c46648e38016292a469c8d32299238616c91e891bf1c8c2344317912a152a15dc2bb062d1186233846108c9237607b92fa91b70b5417590fc87a71af41e9430b834e0c2c06d47598e22232a0e5c1cb0eb1235e118839c91ab4b9416c91ee91a7292c94548d1a67e172a2f4d6150589179e2f485e709292336513861c8db700f44664455875e11522bac6db29f510762be85750839233e350946c8ef700dc3bd48cd806a00e47d748cb8e921cfc36648c98e9e1d2c336862e918f089485f9096918715dc30e48b9853e2bca20fc41f168d172e5a085cb165122ae317846a91532f543f248a5a4e2423c264926e914355e42e081ae9123224417482d120dd22468e682d721252236b0080331fa515060b9854a836706cc0cb44cf8a62133a0d4c52b035105862a081608e0b0344382422783aa089a3cbc37115350dfe1bf879680f30a1403c4881aa9e2202385c00b0e151ee60058d908f3b15043dc473d8a821cf2155c00b05551bae334879c8833031420c43ff89fa0ffa1f6c27107d901c63758070910f3dac0804541a9da0402069c1fb01a506fe0b381be825704ac6fe43cd84da15020f6c3cd03d921a60ea8af690cb14149d14861a6b20824add485185d20bac842484ba0b60b5c8b8441d8b0a10722efc5df2a8521163bc941a90870bac16a9102848f09dcb0a82468eab12c43aa929a89271d7c249482bab9a211240bc38d048d205607f804a90130b2c8f240af803e05bc05748038b6617e23f7c00308151fb65858b4516861f7c58947e797662e1c5d887df1719075e0eb8ae48faf04a4275409d813a091a3e6c0231949093ea0c824f284e0dda3e4cab52cb51eee1908aee8f6f0c6c56e47ab8d2e36da3d4c2212639)))) (q (q (ReplayFast.packedGroup 6 0xd94558470588824f7c05088b32a6659b401383f929f518ce0cf800b14c2296431986750216425c382837d06e62d72382caa106e22ada335c0dd01b23ca2319ca9d154617761538a008b6302fc23c85f68abf085420a4559817e0a3c2fb450796f20a9c5ae448d819a096a129c2530f010b863cf873285772f54103874f105502c614f8a50810f021c15d80b10e8a4112058c2e105be4162043c08710a202c2242c1d5115a505ca86808380fe020a1f4c3e90bba0b84172912686d30da458b8367152d0ebeb0783af2c210fa62ee890922250ebe35886b525a10bd6204822085770b8c16e82e5212d0a2e492922684bb50440a9807f105107f607d82be8327064c45d958120a107761fb863308c9064e84785592251056e0ad8bf6815319ac0818964812301ec048850703ba3c5a048c61b017a02a403d8091087210f40c9809104e201ec0fe944b049b0ccc2e54193998e09341c58b67273e09740c984c9095e42c212ec333022d09361ce945d198e258c3e541fd86662842048c07b0a1a186c13980a903ba067c0fe824d142202444a48280849b0ccc03d41dd887a02f20a2c2a72c0d024608b88c7114901ee048814b00f602f420283351bfa16a43048101090a0ebc30d843d028a157c3bf8041087202a4508933f04ba09c415d830500ae082445e848d07d20e74376866d049a24d20b0d26324ce1ab493540918c3602f421e807b015216a40488271066a28440ee83050516058414641dd96a6048c0ee8b6685170c1415c873c8123186c05e843d00f602a4139819f142208c4048425d8b960982048c09104ba5aa450d407b80f658320b0c179073901ee0fd8215064e02a408080bd06320bd41388439087a186c30483e70b46058420984f10a0605242d8861b04e20814101848d117a0e744b482bd051601ea0b0c2150b52100c14a85c1286251c49e181610d36028c30045a3842a0c9c99f82950e090bd61398215064e02a405e8439087a186c0cf96a903fa097413085a30f920a04a2e82f4876b4cfcabc83b492cb031c440c62f2675168e895901524ee497c2d1856e8e0b1194233805b0ac916c64ba8a79148e28fc51a875f0ce216c418146358c6a00cc01c8fce8c6b413401a8fb28b7b599408b867525a23e6481691550b323a420c9d0bb258212c4966412ba18e4b8425b92d4815302f42d4843d028604ec09f80430c12186c0c9841301520444a7b812b06560f4498e888114210dde04e8272825755840888043027e050c2098fef025e04ec080877f066a12140958189009609bc063957906ee259a095c13f0286104c7f7813b0e0a262403183f90b9604ac31a8b2c815302f402185a9027e050c20986090c3610e40c9843d02022594138839d022a0af407b80f501f212341ac80a90b7a232c4b349658086050c7f789651196262408a851f01ee59642774965828604fc0218101066a262408a8485015203dc4b34193832609c430480bd087204042d4813f043604bc0a1804308260a54031822726464cfc4b28215040a104c2c787550801064e05e843d0326262602180f9027e04ec0a1811508260674382816907fa3c3247dc3d108c9064e30480bd087216a4080813f02860c9c1c0821b0826064cab448b9840622e23aac69b279118d696192c9095e4afa2a0c8fb06690ebe1d78755066907f60eb823103f9093631a874b0e9e0a2c6e08540817b02f40a5824c930f0ec4508424d849a102a4c2c30906920142235c0c708d51146228913493070eb415f417182e224ea49cc233127110ae01380c70855093612680bc930344e48ea82d124a5095e85182d723ad065e12b819692ff0ef43bf497d96062d2414f8a2092f3291c339897492ef284c50a87df14410b56140814305a925d66088a4892bf1cf415e893892b33e2c16c8f6092a3037406c8f1d14963c9a26ec4dd0581253e1478a1089673e7c2598f9a88bb073c2c340bd88ba02f224bca4b20b1115eacd82f10516115a05ec0bd065a0c94198849707260e143f6449781c6125a4a5d33b0b95125e05e8ac7064a138c30d8a1b16821fb4a548496927309bc14648b9850e1f923e4ca6f150614ac53d470581a2254443446cb91722c3231cca81150629343ef8a528ad3409c06a8f928a8358d433640bd817a11762848414867f4e640e3856902290ca65238a3f09e629e2100d397052507f65578938813b06749f0809c83cf064c2074031806200ec79740bd81c602f40fe84150c36079c2f18271081e16e431c83f908c611742208757026e050c0a4825b008a57f4382854083fb1054286841503ce02f4143821b0c6e172c3a782710c3225d205ec0bd03fa103a079c0f3043507f614a8a1081e70ca4ab440bd882a186c0f38271017a186421d80f30a1a08c41d8877f067e050c0cf81d712b103ce11883b1082a092410d8201040a50344bb86cb03fa03cc36481911296253c537895f292902f60f3861b017a110430c933f04620ec420a840f0bc609c40f993e7052625e4280836d272e4ee429f87c912f7097450d49798b960cd42428974817b02f410d49618d062ccc4b0494b929e252a095c12b066925de3bf868305e2050c140497592ce050c603826092e70c14acd4971914206bc9bc4295852a086a1aec35d151923ee242896683cf038c0f384150d9223ea1dac46708ca032cb2641e7882a) (ReplayFast.packedGroup 6 0x23ca15ecb5706ce2a72150c7490e7e0a82154c24122d2166c8b542418b3216542c9916c83cf3d3c7b182d91f1904deb0a8663048d041608f814e81e7070c08280c681a72c5457a829f1429021e069808901a60ccc069832d02d603cc04381c50e2e1c342d386850cb608ba043c4150a12105428180d3064e04dc207846b0436021cabb83ed048104de0f38503028603cc069832702d604dc21d8632847f230c532873d0bed08be05f85f7076201420f3c32d01a504de21081e7043503ce0698137081e5a54079413781a6086c20784151e3e183c08081370d0608fa09bc30b01a6103c2e0841500c655dc0b581010c9e4f9c1fa8c5b04824d4c0a48137052a25c40de82a9045e0af2185c0d3082a10ec281840f05ab168ca18423f8c5a171c031823e84bb260c2ab42418436018c200848d052908060058b4e81a7034c28687ef0829034e069814b0fdd034e0b580bf04ba10540a48503040205ac20782d50e3a1c4c0698adb0cf20a4a069c0d32af2018c4b8824107da0c2a16ac25d040205aca5694b6840305ac05f816b04ba1054b0f840f0a062b6ca5b958704010af6022870484bb183c15e87ef04b90af60a5825d82d6105427885030efa002c5738a0f15c22bc43fe8aee847f1fac2708c2482d7186c03d91a700f60ccc0b541bf91f219c40e0416b80f6469c309807b0d060cb4048408788d6021c20740bd9f3e3da416c8f5281474b248a682e5245d01ee30d807b0146184c05e827102d6143463386d319fa1ffc6bf8661285a4fec4a7416b80f6028c03f80bd04e204040df82bd28663fbca0d81e10e8e182430c81db087610f41ce825d081608fc4af833f022a123c1fb816a857b06fc0518613017a01ec13882bd080a10e416a85cb2896118450842d58d060ebc5a142bd837e1fbc051423f8816251cabc88a10f96256a0dfc0a30c2602f4284814129b2286c5a085df16660364322903a82df51b44a095588147186c05e807b04e204040b7850d02a64f0448786d319fa11a460c8413082a10e402180a326761ffc4178401031e4e620b7c1bf017a01ec309827102020af40a98415008610f421c88291fde05540c7839d02de08fc08a42bd8a1253642de85cb28962842139c60d168906fe05e807b072221041c2943303be4e343ae8a1b165a2c4c5a2845d152105be587890d143502f603d81bf04e204040b783910c2602f404885a90dc609cc0a1813f12ba104c4b68a1084e70754341843d07ce14344348075117906fe30881be82df01ec13881010c2602f413983e72b7e35fc341839d0a1a4f1c15e81b102de0454013829780ea116a139c613017a01ec048838506620c9421e96a90fd909860948498837f0e4c3918090835b184c05e407b8c3601ea0d3c8950c2e069a03dc1bf234e06fc309807b0b4e040416a9539035a10e43718261087a1a0c68a87ff04e65aa4303850d0cc208c443081d7022e1bfc452426180f606b437182d5037e0404130804100ea10243418d1504e633f433082330fca1c2408281b102a106b616a83b1037e01ec08081ad0d06143414b8111022609cc430826f04661c240c5429780f6184c0df82d5035a345432e86611116289c2d381010d8a11a4341850b0a1a1ffca9c83b12732075c1088689052e22b40de88b30a464bd445282ed02b2070214bc101278222cc2919659114906b60df953905aa184c03d85a704920404130807500fe289c23486831a2a1ffc286850b0cc2121436293fb0a1e045c11982970e12009c0d6831685ab06fc309953914210986a6c8152837f01ec34183330c2602f403d8101087a1a0c3648f170872169c3ff86e30c0e345433082d504c204fc1b181bf11fe25ea130c07b0c2602f421e86830d921b1c68a8661087209cc13082d51e2e19740cf8a1111161a240eb85cb10550d8eb2c819314350b56271868284c307ec1da85bb0d2101ee30d861300f5064e3358568810f06bc210407b8f020d8c21e96a90872021c03d943903be1d0c0c9813f080a01d43c2846504c1064e3c0808700f650e43a181df064a24241b188d1087a5aa41f386190c1253341bb82d5032654f42eb42d58202045407c80f70702175c16a4377a6020a4c1bb408786c6234421e83e70202021c43088dd022923461b18781087a5aa421c890911a201ec0a188eb28721d0c12c826091a354e450888d107d10d8e48480bd06c6105403f807504e6021ca9c8a1125f608cc3004363817a021c1398781017a54e44848141049228441f48961046225441b14909958e02448d347818c26078c271809084c31e0413048c7850a0b1a45dd1e724ca0b448a746ff82b210aa14bc2970dfd22ce21d893b0a951d163a281c0915b01fc09c81c6914b44ac8e582cb240921860ea811326120df403a815490a30fdc455484389e62b3a415d08d224e0b5c8e346ff9086292c4c04565a73251e42b2429789e20a5a0b5c02302d5032e06594ce80f306f403c460183ea1bfa073c1f101cd113e3a0844e8a5f15dc30042a9803e0aa203bc52f00ed1f2e4308f8880bb0174325469d87561a722c0c3190b011e060e082ed26ce23e2215c955159107060e08a6e87f30fe4215446b881e170410d43f987f211aa220cb79145a11bc5b242598882100c232425384a609643c041298376070c094474585da14c447c437d90ce06721b2c37d0f2e)) (q (ReplayFast.packedGroup 6 0x192c50e44cb88060a72264c4cb282508962b78225099212c496c4069909213da015c0d700561e6c3d28069001221f22c6c5b31b721204436800129b90df62c2837c86af2e8c1ab415d8a5a0572297c3d90b75016e02d88c685c308442bf81f10ae60b8410542a38b560a8a1bec58d0a5d0346068837c896759042594457ab3a115a054c1f501511b667e28a4b1ffd1b2e365864a8da3010c99146cba936184c05f43a7874e2da235ec1d511791a4604481e4868f1dcc1a3466985de4a9a332c27b102e09da295c1c111f214ac3e48c2308de31522b7c225025513761368d40892f125c26e8f44892f3ef486880d50ade434c0058065092e42ec07186650c8a28ba332c0650d2115be85d85cf20b1013e02786bc892f125c7de90a721a241642cc90bb0c9615bc21c90ae88e320b423843cd8b3218fc9a083cc89bb434424b90a7080a42b42d990bb20b217e47de44978016125a223c2cb00f50ec606b88ae80e3152c21b938309ba323403843adaa7e22f21d5d00302f641f206fc1c30626037a1a8d5690db10ae63658a12851b2ae40a28a04847b1d043a4874f0c59029e7b580a70da21d5c3a383b1075628440b5864883b3143458740a7ac3a029a099c78f16f9042699a8dbc81071de4a23402781c20754286873912223dac36381d901060e5c084813328e2079408e811b047a04041468233082a0f9c013423d922203847b58331142104ce070833112223dac4c38f6b020201fc03a81d5117a038409981d901060e5c0b58055047a0ae424a962306970a2413b42b98cba289c29f86f4821304243ff93fa821307ec053931d03aa4f0c20881090cba2fb211ec1d51ed6040403f80750266063445e408383aa1434a0b81d51ed60404131950d01064f0a0ecc0e112223dac66040e1922214340a98f6b020207540a8807f0e12319ca5b8a1102d658c2048c0cd14210156286809101c2054c03f81d50122143407081510e721b4c9e681c3057202bc67e80550ee63dac0808709047a1d34324405583aa1434048873901c21b4c9e6815103860ae40a9805519fa3dac0ec8923071e289c3ff8351069617da1a8c01100fa24a412142b982ce1cc2070c0e107160ccc7b58331017e597ca5b4197886e1842070c1d50122417a05dc333296d02be0ea818681233dac0888113015e0ccc198812f052209bc684850d015e059c1c5809125de0d5437688cb1a2a09ea048c32b066204fc0ea8f6b113e4c2c33286cd0ee6024413d40af822604442868167075a07540cb80e106a2027c057942d0d320ae422e86d30b56169c22340af875a059c0ea850d0222044c07080bb015d0d4605d81d5075a059c28681110226038498380af8da64f349e380ae817707541d681670a1a044408980e1032e026411b80bb0bb903867b5810101c220ba0cbc113022214340b38f6b0202065439e8351279a0d5498582db032e0fe43344197832a044c0888167075a07547b5810104de08ec0cb882e8cd306541a8811302ce0eb40ea8f6b020219a407681970e1208dc2ee46699ed6243c04c805286a3059c33483508e7b044c088850d02ce0eb40ea8f6b02022b34243805f04de031c16393cd2a091cc63ad8358896f4a6495484b721491cbe7bf82d91ebd1abe90092670d5e49aa395d1590956414a34fd3cd19fa072a273c69f09cd1c160da81c302a11bfe2cf86088d7b002c45746798d561166356956e80f7442403d80351ff901ee03d917723ee16d488491ed0457002c35e8c8480f701ec8f680d91ff901ee884800b129a44248fb800b00f611647b7407b845601ec8fb8085081208548f691f123861b4c32286b5150908ae03d91f704563dbc0428679143908ae88491f7001646ac11587c323c21f54abc91ed04fa1914155407b80163dac37f8a0f00f6192a37fcf6b23ee002c37f8f6f0812085432591f10da6470c0b586b514611bfe88491f700161162012c599004a2ba2358c5990a3f013c28f469181c605aa33cc64523d919ae7b5816a8cc72c141e687c10ad632da319c7710eda52da316c051060253240d04619a9921a140d0865f0fad1846232933b080a100ca38460d82d609ea26fc7d909bd1826026851e8bcf31c435a86b122d5177611088b082bb0574a2745bd954216f455085dd17d22a722eecf6b0bb90d962f386090c1a1844550943306c918465538a8b06660cb4552837f074219cc5f3460daa622a82304d3a11541181e0f084ff07c1179e7b580dd140116f69d08aa287031a0c388838086cb2a8c54e8365054e28049c88a8a8b771b6c3bd4595a472484c91d84a7247d15a63a1872e84e709cc596430980a20c241784557806a07e228fc02f2af509160f98709048a090c1378290819f15240cf405380a6033a079c1bd01e50ddeb468794861b0c341bb44858a921cc2092c7410249049e3b5848512a6049a287d0b725a20bbc8a844df91de4482133c5730aee099a24cc5b9271d0fb6ae38b5e86cb002c1f68a9c857b1e5c1b282bc891b062404544858e861d2c395446b868a07f2234c30f119e51e2230c5ad055d117668b86d2828f16ac36385e7028d113e2548f848553167c15444218e3e25fa1f6ca9915450d4e46291f922da0b5c869415786a6055a1d3cb7d0a622a821c0c44f00a1001e2b9800686ef16ec028436389be0e9a18bc51f0e26559a185c8911952) (q (ReplayFast.packedGroup 6 0xf2413f84c11032114c5f1820d07ea4e4a1e4c17b09b217cc0c1829d06f203ac1e080690cbe0f64270820d0885060e28a8069006e18c20bdc5f300d214542a7859702e2162c263817b03064d5a0b8c0690b2e145421d8ce708a503ae28a8069096a122c41c878b103a216c40383c909b2153c6c0845308764d242c5406980d21454311804701d605c42c5817b06f216ac2a9854f0aa20f9c1ee8ac312022b44567842707f6324a1eec58b06f216ac2a985510bb654c46ca83c109622afc1ff8ac482e3011c2a983dd02e22b0c0858c1682e310dc1bc85ab02e2516c1fa80c308ca218c080865f0c5d05c621b80cb03ba0f9c1bc85ab0a9e154462289d102e2197c317819687bb0de42a785510a720f741ff8c2f16b60f04255850904fd0f762a9854f1582042c60a40eb82ee011c075827f07de162c204861f07ba21643c1872d09950f761bc854f0a6e14d437b84b107b90fbe1bc84370a7e152420186e30a8a154c2a785511846218c62240eb808e0de4075858b108e0f042a486e281d705dc075861f0be6101c42c83ee880f1e0c6d58405053903ae278852900ca21a2034c515080e188c20284030c3e17cc13f84910b16158c034817707de216442f880d0f8e20b440b84d880d3154436880eb078220dc2528068892310f421b84d908a65acc41087c7102e158a203c29d06f2153c2a886230be636ac40988110f16217440e882d1b0213642298593086e162c07581770a6e0fbc37b827f0d06102435384e50c3d03ae021854f0aa21b44247811507821624075849087df0de42a785350a6e129437b83dd8dc60f021dbc85d100e1fba1bcc51506f2168426c83b70b16158c1ee82ef008d0f761ee827f0df6131431184f509950f7629983c109760fbc42e887f05d60f7416c85ff0af6101c2c444f58f4a09fc25d84f50be51e962a981410be620ac30f43b786f2168426c85330782158c3d28623101e0edc229480f8b36154c41d88188f4b10dc3d28452876f0b641db47a58aa6371441087a50a660f0401a826d05de366442480468a672184311880f08a614cc21b858a901f218431185531b8a207c40d878b101e39c4254827f0be6100c6d5829c90c300dc69e484982ee1b4241dc59b04da35e2415ce8b102d13d62a886ad09ea36aa40bc26d235518c640b93a88b430de441586230b42145467384530876162c31885f2905720ac20185150be60a746d58811103a20b621c8d8108a520ae1bc85510a2a09fc21c843d08a6162c6c084bb2d5e207a412c80702f63aaa318c6311017202c3e386ab0ac513162a78631098a521240ccd8110324d5a40bd36f1b550ede1db85888fdf359c2b1472d8aa61544b52472b801607e236fc6df179d013e36c829701aa013c886910f25fe4472027ca4b242e482c2cf804e852f3dcc5258f4880fb51540f24019801e006414b404b9ed604041378233009501ce7b5810100fa01cc396404b8e12012a08bcf6b022d0806100872b172508061d98f6b040251ec3f747fd8112104a3f7c72b17262e9c7b582a71479027e04f886e8e572e94a488afa86e30dcc1b885bc897b02fc0f7442f8e56129425e904e844b02fc39985f6825704ac11290bf092d0d862178361092e1f6e16b807a86c30b641b044af8b7a07440e78a24825708940958497095e42f211ec3050dd5029e053823c813f029c04f4339814e0ce21c0c0a7070118b6053862c89cf029c273469f814e1a7a093c0a7024d0c260538308860f029c183430d814e0c32246c0a709191f66053891c88d7029c2354147814e051a0fec0a703f91f5e05389848ab7029c2ad418b814e062a19fc0a7067d0a8e05382a28497029c12540fb814e03ea0c6c0a703190a8605382a08397029c0e543c5814e0f123a8c0a70ea1039605380e484bf029c12f4135814e04d224ac0a709290db6053836c80bf029c02f40e7814e039a002c0a700090c5605383148603029c18042f1814e0bc212dc0a704b508a6053822883df029c0f741cd814e07320e3c0a7038d1f2e053883a8373029c0dc40ad814e02b204ac0a70129022e053808a80db029c0364051814e0142025c0a7009510ae3bc8539280d0566215951d02b230d23e4c10b0cea125a3cbc2cb05c641ba3c7c2cb05c6419a23fc2e5092d02ee23f83311ed602ea34cc01114f9138e195869911821e5c271878e8f3700fc247479798ce1e5c02a848307411e5e241839a8f1f3daca5b96770bed1e060088780834716640d14785846209d2396c0a703aa1cb23c0c01f12711df621b8fee8ef7103444040ed81da57822b8c7db091d0d96849908d208a15c479a8365001646aa1b2c57106ca425479a90450c7e1f043c38c830a2315ac28843cd879a52bc5824571a11a1dec843840521120d9484a90450ae23eb21b2d08d06ca002c21d843d1f5a422c843803701b2024c05587a51016594484943659ed61df4848908d06ca3cd4202908902d602fc00584391f5a422c1a0c46501b20d021b2c16b0016037421c819f06ca28a42968531145628b44128a328efb421c3bdc8e320891d5e7b5808685bf0214202808685930b7416482df20811d3629c96a8814b2a4c0528aec8e93179c63d9116821316d408443d3805e0f4a306cf6b0c191d1e0b582768e7b06b413d4731894a144a37ac06f1d7a12fa2ddc0c708cd15be27488a089ef) (ReplayFast.packedGroup 6 0xec01c8f4c86bb09ec04140ef898603ba11fc2e905d6125a0e4c2e5088d064e0e481930589072642289dd032605ac0e4834123310726490819302d618742f08a65118604040e48fef087a14e420581e1011201fc4148151280615ba0e4c19302d650cc11f4193810a105421e81c882f70b140b5800b010e10f41d3816b068a064c0bd434582d60d060448082858b021c21e96a8826704cc5b442c38df6499201bc7d3006d0ae60b5808281c71c6c0f7409381c6024c83b40e38016292c821409381263ccc83e908100161014042907901c6420c21c816b1f5641ec05f834081c7191464888751062312c7d540938126420483e80dd00ca1914071822109ed038e03280e28127002c21c8fab20f6024c37a4097995a113404b88108107002c5758be91ed6020a15bc0bf2cbd020ea5b8d090106246a14ec6c1031a19ec33e879e8417082c106893684173d246d38f2e83db4b2c37e92cc82df1c3c38c8050825b06c448b40cd9a724cc200bc0fb03be3dac09f803f002e033414e81bd025a0a149c683bf091e1cfc3b883590e8e0e7a096c057002e033409f812d04161e6c23440cd827e0654a9c401780ae00fc0a0813f025a077c7b58101019a005c433816f070e0672066c13f025a015c3cd80cd08d2082a066c79b00ae00fc0a0813f03be3dac080827d056e21bc3a884e9037a0a14066822d18ce4e341df93fb0e7e1dc42be85af0ffe0d64291839f02b210d4124816b0bae4b8496a92b9235a4b7c32a859b03d90ade3cd812d00ae077c19c80c5045a0b8212ad1af206e09548b3429d807e1a7206dc57f0cba036c109427f8a464d143ff86ee842f010c330848f0a922fb2069cadb070a034a07dc29d01f615d413f40fb853a085c07d827e853b1b2c147cf6b286605d2069c2b9083e25f43ef80d284ff1b2c7b594330b9609fa12fc49700f60b341b0421783be4e343a094790e860adc10b807f0ea503ee0ef938d0e8251e4066849f01f6097a13fc1df271a1dc463386830bbd097e0ef938d0e861d0416282bf0afe51bca36805700fe1f9212ec6f92c1509160e98d60847710c432f879284530acc03d4227805e58fa112c25d0fae08a2106c2e308fd07d61018226828b05145014135826a2a3c1b38b10826b0dcc1ae40538c5e014a067cf6b019d011612f81350089033e39180cf19fd06e62148902819f198406782c10b56120c342419b874a3ed2067c0cf0cc216ac0fa87610e361932067c6610e4a033c07b838d07120d142d5871b0e2201cc0fa819b031a1a1431681a10d8254c42f6842904a216f422081b90c7a0a720dcc3ab2461066e3308e070e4a033c0819345003e16ac0fa862f0bca1c9422240cf871a198416185ab09c61a1204ccf6b02021d82039c09900e6083204cc1d501321c8c390807326a23dac9d89301033a4f840b2879504fd01ce7b581010132033c39087170e1a1c8c2d393092602066c3a7865b03aa01cc31687a10d09066e04c80cf0e1a1c5c9a880bf00a1063e0978226806f00dc453418d8e361c4402841838286050411040cf819e15240cf8099072e0ccc112814b0e360c9c0c1836b0701060e9a880be819f15240ea80990222044c8d38327066604fc00380cf0ad212340c4826f039a086a067d3510222044c8d3812f01320ccca6480cf028604fc1938f6b27621d4c1bb800705461b5c10d40cf83aa0ce412240998fc202647b593b106f217da04cd351031a152406781831ed6040404c8c810336063c147419b8a92063404c83c0831b07542a48f6b0202059ca00838f047606340cd92f30f4d026604c80bf03710e5e0ea81991b4606f403994088373033c0c18f6b020211e40c7c7330406070c0628089128902660ea8549019e060c2f180992a121a940cc81b904410636374856c819f15241db80cf071e0e5c0c6818f190207540cc81bd0e660f069ef8444876f0de406783971ed64ec42fb42259b4607540a78199037a01ca0c6c18f019e1c9c6d187130e3a0de41c783971ed64ec42d885f703aa06640c681bd04490de630795d709f5033e0c780ce854b18440e0418f854a12140c7854919021f847b593b10222044c246826f09f617da1bbc76d0bed0a963ab82a526a210f4307860506ee09a40ea950886ef4d447b593b104490a963ab93511ed64ec43078043022209bc2fb429d8f76138c3db8ae084ff2454a5b409981321e52134c18f091908369a88f6b276208320c6c38f06720a143ca818d0e51084602f82108307060c1c793511ed604049d894b71a1202fc319870b0e26156c1e28479054a16fc1bb420da96e18cc3854183a6a212147b593b10c1e52da0bed24722320b648de417b801605c67b58a2c81d740a4320902a80d3002c25f4047ab2219842478571071e015434140378be6011c26c851500d200dc40593a8808f011c0b885f2808f01a41bc854f0aa205ec26c804701d617fc39188df0ac60f046b38801106a12243298d1481d7011c2c580690a2a153c0be83b70a69011e0bd84d90b1601a41bc84ad0782197c6bf858b00d212b41e084b904fe03ac02383790cbe559414e85150bfe05f42b180690a2a154c2a885a504d233946538801001234120bdc06907b2519a075c51500d200dc2a7817b09b203ac2c584c7104a0f8a075c06902f613642ce837901d60f0432f85150aa6153c2f98183053a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2a00ac5730afa0824485401181e602643358099008a00444209433013209ec0218449032a00fc007892b29e1004604c8277001e0044021803f009e02b4022841d02e209ec2248195002a235c2bc87250e2a1c7c31b85ad08a9011604c804f007e010c009857f0d4217a418883130b8206ec0e18045082105c610788f1048e087c18793e51421013e079804e821f072449880d512de030e1678fc2809f02b402780f30186026413d8385108250cc087938d0eee1fb2087c1df009d03ce0219352809f02640218015018609ec13b80f3009e0cd47b58113028628441188235073a0a743b58460809f03cc0dc803f021e0264061827704f6010c118823502e2013c58781d90da505c604c80c304ee08d4118810f04f6002c01f8043263a05c40ec81a70d063dac4ee82970db2035450d41a7802a069a0ecc015161e069e089839d0ed61c4433e81a682e3004c04c80c304ee08c415f810f007e05c458782db121e0a4a0b8c0430186055c01f800b06ee0de44978a4b1d3e4352087c0f30132030c13b803f0086004c0ec810f263a3dac508827d04621a2415f817106f2287450a8a131a1e0acc32091be82e3026413b827b0086003c0fb86bf02e216e40c687fe83ef15e434141b99ed62842087c043007e103a079c64b018719ac04c40b38442284204cc099028600fc041821b0132010c2af40ad807e088204cc03f0442020a042d5e9067d00d60e48904806700cc01e8035203900ce46d91348053030c231810103de02b434340238ae615fc34a845c80033c6c2978389000210240dc400189e2008c78d852f07121b4c0148033087a02140b581930b564f3400084050782040421c809901660f1c217841a8167197c05940998d761eac5328260806714bc1c484f100463c6c36985ab00020f1420283c10b6618d404281010d4e0f2411d85930c7e355432f85c3087e21b43c1932d0896026421b904b00663f3204cc5db1222172a000c0230072024c01a852f07123c6c00086a7080a3ec47dc85b30b321724436878307e613442698fb523060b2c7d440238a5e0e2478d80010d4e008c08780f3080a18d40dc8099047600d47da8fb91f623eec35184d303ed08ee00083c5078e0f241e084d30b2607de31f85b3084a0fca04cc10f0372008c78d852f07121014218863501e6026401c83c5078e0f241e084d30956224a0dcd60100722232079c52f07123c6c31a8099087216a4087802300520214202819302d60404079843d037103ce07988fa837311040e081f7085e2232087c52f0712102478d40239e36008c29784090711008e78d852f07121014011410d87420d72011c52f07123c6c087823b1196008c34b810c804714bc1c48f1b021e08ec4658023021b01443ba824d1e3614bc1c4810f04760cac9c1809900021a9c31a8085021a112c2328439104e048c1a985b307e2090431f8424821b070447c810d0531008e78d80851e3614bc1c4810f049a1d04125863500461a4c24d823b0132232c1f282af085a06e48348a230a72070417688f902160a6633b8496849b3c6c2978389021e08ec63686970c4a1dac125849b00461dac45f82988477125436086e3080a1b9c11d8666821f14bc1c48f1b07a216ac371865f010a54c431a81010c5e093404cc52f07123c6c7b58101077e597c313809908120f4444a86e28133597c3a787730a5e0e2478d810f0132102436640998b56198404c410f9e3614bc1c4840506560efc747863b0d4e043c01c80351f4e3ed47dc8fb10b6a16642e2886d0f0614bc1c48f1b08120e94b00410f9e3614bc1c4840507820f1c29783891e360f1419583bf1d1e18ec35385b3021e410481f8409111a144c1d2842f0f0610f443683c90b26170a087cf1b06560efc74780331f863efc0878fd30d921c1a1e4cfd90066415a1e3d04f00663f421e2d05500663f5a1e0cfcb006641221dfc6292cbd0e2636d8fc90066411a0bec38902f908961128b6682e31404200408b8016141c0b840798732135c0458079078d06b621e81ac876f51445a643ab88ca16ec07b88c8874f167c331435d86ba0d160428344873f133443d4047842e011a1aec08906b903ce48184670cbe1984079437d8112172a1abc46f18990b361b28bbb05c60b3487b42df8cc2033c34342d58b5650f20d7c073010d04a608f8e78810f021c068c13f19f5021e7b5808705be05ac2d482d514ca587c06881af052a020a068cf6b02d6021c2d482d52b9e230c5328403008610e408083fb0252500c275934f0e820d5c1be813b010e16a40b58a6507fa069476380d102f50df6196808285ab180c7b5808708060b7c02185a908720ae410d82d50202086c2e0858f18921f341be812f02760a5419c826f28990ae67b582b8871f046455b4389863207245f7405382021e7c0294381870248bc06c900487030e04920922f0712002c05f8645145e193c3bc8a2c87030e040428f7687130e3c309839f071248421cfd1170492292a1c7d11724860e3c9088d2124810e3e32583899ed6401491780d9248219140058a2f245e0364920864507023ddc33584052486487c4388c90870f021415c4381a4820e04921922f222e0f348024381a45e19ac80280d71ed6064c0058a2c809f545c027437986ee589406a8ff105b23f121bbc72f1e910d9e28c8823193500c601e80308077) (ReplayFast.packedGroup 6 0x518c5a44077965e06140e181771ed628740c480a5039e518c5a4875f0a6219c403b8b3d0d0614e481b4185a8c6309c0c48b49165e14c4028838302ee3dac50e80a5021606143d6884f0a722cf49948865166d06269da8f6b143a073c1c9838516922c5463381c30ebe161c59740eb9f2e035407541818d2619b20b4c4ff29d61d04a0d4145851a051439b4167946e2e3c14d8a5482cb0044076415d809607920adcf6b12660d5c60e414b90862b52013c04b004d04ce31c87e7053e2f2208fc6410227002c0284111a2da0444926813f092e00e4974811f25521014957811325a5047e9748111249a04fc0a581ff11cd044610683190112050408841138b6608aa088c2950da6070a07fc1cd107d03b607b804b022902fe3bd88aa80a301445bc867f0105014604180ed066603fc05f86e916f201449da8b5f16fe1d9c2a385bd03a203b418c83712ba204443fd8b6b0a761ecc5fd8b76817f2dfc5bc80ff0a8e16f402893b516be0744076831916aa0ab45ac95fb0ff21fd41598f6b0fc61fa417f833d03f6088c2ac405196f2020c028949116bd01461ad8b7901fe151c2de876f01da0c6405f83b303a20e643748051022214a429d8b6b16ee042c0c087ad0f5e213c3fb83b92bf61cd45bf815d0d2e2dca088c0bf16f203fc3b780510d16151c2de81d101da0c640888b7f0aba2dac27886751ac1044605f836d1e2d03fe08880ff01da2de42ed8b8116be0dd418c8b5516fe1a3c33987df1ed6076c0f08b59145e12bc2de83a1048a555c27887f70ac222245de847716ed04465bc9491010503fe076852917020c645bc80831ed6076c199832d095e0fb45bf8b5f0ce6124c36e95c881db2d545bc943316be0c6c5bc94331ed617dc51780ed16d6044407f854316f203b4a198f6b145e17dc5b58111281603fe08385bd16f250cc5af80bf110e2e041f685311ff61fec3d980ff030206145bb80d50a721bcc7bc953329de006c437411196f21ae404140ff8b7a2e045af876303a2161c5ac40ed83b62de2073d1a70105031e13b8082806b241401a9502813b0d8412f82e503ed023e0b58439017e119203fc6170da9012611c858e802b012c0ed80c706b6027442b87f1002a01545e880490c2a3012024d387291e0ac4a168bb8802b027442b87f103b60124063835b0096075404781990bea0e5c0de816702ca50246028bd1270e523c1588bb9283a047c00a820700fe039a047c1db18160274427889b018e0d6c2948549181a4f7436e808e813b076c04e81db17ee03b429480ff00aa2f44047889729e6300423d8c1881ff03b429f81db1816031c076852900922fdc1ad8c0501fe2f440ed8111018d03fe36e93dd11361fa43ef8897270e2ee44838c0081db076c024804b072e2c82047c53f180901260ed8bf7018e0d6c02581d500e6303433b808f033217d40b18167180a0f7c36f8bd101da03fc1958c0b0092228c3f9889729e6300423d8d85049e100c09540ed981a0c64341832b01da2ee2047c1db00e6023c3418333164103b660284a101d9023e0ed8073181a031c0478333064e302c5dc87df17a204461c5800b16b9023e29f81db17ee01cc6068677063230140888bb9066a01545e882b3011e01ec600960518310446063835b03b601cc6068bf7180a1b74294832b1816012445187f301060e2c5e8889729e6300423d850312b903fe5dc95e7045103b660c808f1801031e039804b04c605a40cf852903aa543482f80c706ba4f0a063c1db17ee303433b88ff180a2f4402584f1018e14140ad8c01093a50b423e958f24d9031e5fb8c0d0cee1b8460586830fbe4f745dc88a30fe6225ca798c0108f636142019412813b01cc606402980521002022c4b3008900667b581010031026e1c8860c810f012c0ea81b3029d012e025808700b73dac3a3404b810e044408981d500b6012c0c4860c80b7026c04e808704e2016cac48444813b0754043809b04f6178c04e409b810e3dac0b5878d010d016e0b3805b010e0e2c0ea819d035a09ea02dc09b010e33cc02d409b810e0e2c0b3811102260754137962f1132121c37680fe80b7021c7b5816b00b63dac3258a10810f016c041405f8fa251ba02dc1110226469c097805b031609bc09f814303e6104a02dd1a700b6017c307808680bf192c02dc05b00be09ec8d3832d1ed617dc8d3812f0222044c0ea8f6b020209bc0c781f501d9017e0d791a680b73dac08081110226469c13480c704de06240ca812f027e050c19981db03aa01cc10d81f3034e017c02d857f2d261e9c9f7809b12ae021c341827704a21e4409983b725c107d67b5810103e90a56a8985810701025e9008f7123fe467c903809723f909860e4889c839b15dc0e642398de208e2126c00f057508262b982088497168c1da42478a5e0e2200ac583002908ee017872a844f033c2fe403d807a089a10fc74f0ac9083e18b852083e70a54110411f823e11a20a3c1f3028d08262bf885083ef0b3c173904083b3186c05d41cd8b0a198436240c386de07240618fda83872d0c5f481bb1686527454a8b31085654c44228b3f169613c427f8b39265211f4429883d099d06ee5a38b25054e3dac50f41a783aa36a40e64171a4421ab49124105866a078408240f3873601cc1cc40ad87021304049409985ce0b9482b404f887a021a022cf87089e)) (q (ReplayFast.packedGroup 6 0xe04165914c80c7068c00280790145015e02b8063082501e606f86a709e2052c03c94b9034e1d5203cc1210086012c24784f103e2069c08a939909d24d3c07a8351075e013c09d8095065a07d403c414b8086012c24780df0d4e13c408a80f5029650c40e881eb075e025422f824a83d71a0c38d82a283a350c40259399102a118c04a821e829713c406f86a702964ef47f787fd0bad052e2788413027e0eba06fc4f10086037c0e8814b034e012c09d811527321f640fb81eb082507de025804302761f649cc80ed1ed607c40e18327065a192c03c8a4703eb0a1413b41eb8b8233149cb88d88297037c0f580430096123c0f8803509e2010c2d582df277a1a0c3428007034e377c32d875528f2012c48793c102961a743c486572462503c61e41eb89e207ac2d5841305be50b43d441eb89e21b4a0e8c0df09e207c402781af0da6073611081c2835f013c391866b123e1a0a0bdcd7f0e4619ac46140df80ae04fc278808903861b4c34f804b027216ac16f87410fb2008c06f41098f821e1c6dc8405243900160d181af09e200140bd8109231e013c8c8813f0c96086c0e84109839a00140fa82410b6a07ac0d381090d5a07dc8a59153079e12a432a839529c621cc2ea8885228e387c21b914e83ef002c0e681090d5a00140fa84f107a605ec09f864b04363e5c03b410983ea073400292d30c961904084807683eb0014278804f02f5073600292d122a20594470417b8da60ebc10c81c28213086409f821a800b13c40848005082504262d588b7034e05ec084813f2225001602185ab116e069c0bd810909e2444c0278f6b009604ec080811527321f6400f80f5000a0ccc60c8347291201da084c4f10632454486d90fd22961ad417c85b72286101449e8f510cd604242c9915282f7069c2d588b703ea05ec0e6840503fe16645f8886d05961e0c8f183a523b9073618c84f1127a09240ff85990c1208a20bdc1f5034e16ac27880431ed6012c08081152732007c07a817b009e04fc09d809508260014353833318320d1c03b8083049207347ca86ff259d073602783d31f2d05ee0fa84f1246616640e68405127a05ec7ba41cda46616640d3922d0b5622dc27881cd243a10f49de84d3246a400c353826d0b1907d627881f722f2013c8c8918f034e16ac0218f6b027e012c09d8101082604549cc87d9003e03d4002833318320d1c0e8c64100ed001634180070d0a186438d800503dd06be0d181d103ea06bc8bc919321b607de2d588b7059645d20d7c1f703ea102410e81af222645548a88f510b5622dc2da90fd05f21ec4993886d193a020c3359152835f07d40d792d1246616ac45b81ff859647a20d7c1f7081216640ff81af1f3107fe0fb840903ea16ac45b81ff1eea08a61658f6483ff07dc2da81f5080600bc0ff822900161202114c599063a4874005851e83ff16d42cc87b1264e1efc11d41f783ea0e048a692c90b5622dc40441f5809e050c962918d229a4b1c2da8c9d10ee1f1c582902483a3068c0e8814303ca19bc2b341e5808603b20e8c1a3008603b43378034839b45e41c0922d246246dc398921c8207012c26a40ef81de452c081939f270609bc18340ef81de0e9426984ab22aa204c2d58227109a1a9c27c41b3802218020d7c00b0c11068e0d1947b034606cc80e81af251a01dc89a827d0d561f0c3ea82ab01aa07320d7c1a3035e09ec89a81af03a2068c224844304ee1264ac49615069a474c1658451241a12549de41d1834607440d7947b199201da0e8c089035e4a3c89a859f00163e0c01781f90f8a1e64ad0927e839b02247c141b38cd633220d7c66b0347020c0d1928f035b013c8d341a38bde4a34325811e82cf0e741ae40b182ce2e2c058816717a5067e1e1911c833b0b8c165907080d708c4035418d809e09ea0bdc2490c11053e34294c90cbe139a0a5c14b159100ee00480aa804300ec823401d80ee044c00e8bf9292230ea00ec01d0632469a00ecc3b004231040c687f90fc6007461980890cfe2f04083d4870605008619983b31ed629c4010876b01124c6428686d3121e07bc33e879d190d008600e8c3302f62b2c6218ffb18761fe401087e317820c0c0fd83332ad5007608383330d2e007461d4107820e078461d4107987613fc08383e11885041e0bd8acb09fe053c0838c41031a1fe43ee8f6b14e2073c17987b527320ac461b808907fe19fc3728bc10fbe2f740b986f306b2025411882c6829f04842818089029d06363b3817b2ba22b2a0bdc1db187505ae1f3848e81e706341ce404f8eae05ec039816b087a0ae4027819f1b4605e4196829101e505ae309816a82f706747b5817a833b183c0b5c2b9033a3dac0b5832d011501368938f8122fa499c017804d0345056e279815a834f012c368419d9ed60b120ccc5090325032e06583ac832b14b4658418f8a1607020c5c04b10d10626025836a830b078427f953c82ff19ac222407f8eee01fa002c00508c610020bbcc6714210386025817e80ef01dc54981db168101de0708b3702ee070c3468b2f09e63dac50e81cf0cea2d0403b8b2306e60c846b041778a162d02070cb410a16070c7b58a1d039e2d0403b8b2301c22d2459785310ce205dc3a68b3c82ef0dec3b186dd04ca11cc24940e18c0e2d02016c04b0059029602580e080ef062402880770706) (q (ReplayFast.packedGroup 6 0x70447c844105da013429881c5060206bc129401f8b5219acae783e7087a10e40808049009a11041fc80cb01ee007a026c4390b5209240d2843d009a51a453295cf00aa4cec0bc804301da007a02ac1c111f214ac33b8254809b092421e85a9034a573c21c804d02b2314c3a2404d8b5210e41248a65087a007c0b595cf04aa0f9c152843d0b52573c21c804f009a0964054812a809b06fc0f194fc803f013c026801f013a01540bd82cc803f01342d4804f0086069c02e84391ed619ac08082a1119a1c8c03995310c0a04540d081d92d3a1b1400f80f51eb2195c1aa82bd0f2a0d7404b840300ad01760d3843d009a16a41ec804f25f605f402e840308723dac3358005011e030c1078071291a54c453281a51d8d01c622081c10a5601cc0ca82ec80bb013c335805d080a177202ec43d034e01343358439009e4bec1078f6b02020f6400281930da605f402185a9075653f40e0852b0e92181413084e702b50136027804d25f619ac30782b70d05013602681a718924f147b581010b5251ec038866d0fd60174a4d804b074101c67b58101166a06ba026c04f00aa013416640558592024c17482d321e90136027809d0e4610cc34140498cd62332014c50d0815008e0138139027a04ec02181d503be06d40d880130bb63dac08080290b56123c0d38c1904fe008c9e6835506b206bc222958d0bd6082444a83a1046202ca011d3990b56040467e84130046100499d80bf087219ec0ac839d03ae44ac932927524e60f3480a4029804e04f409d86d2804f014c02a81a71832050c09f804b00860ccc1988027285a004c2ed8f6b08264c7402485ab0d821b1c0e39399037a00a41fb83150ffe0cfc05d82790eb209f412485cb009901260298333004e015409f81430826069c0258331009e004c2ed83d91ed6040446583d12cea0604053807102060e842e583e5081a0774024407184e613ba026c13500990156038835d0a1a006403880411ed6040400986bd00a60154199833107ca013c222810104ee17ac30b8a11009e235c14e8c6c80e3014c2868055009e004c7b5810107ce18ac22d405580a60cc400985db0115014e029891101060154009817e80ab14340298153008200647b581010e0a1d4421c80a104ee24440414053814a14340098f6b0202010c02986d3279a16ac02a8075080a022404f865100f201c41a04079820217acac6807f29f62842038c053087209da02ac90f038d014e0298043014a071a029c50d121e101467e84650112009c00985db07b23dac2e58094804f07942868f6b0e72009c2d5866100e2013c19895f10eb6343444f801f00aa014c24a86e906920d3c13a810c80e3009c330812902a1009e369873900260ccc19893830256045a009c0a300f2009c0f2832b06660cc47b586a70a1601c40ea8055057e0b0468681fd0026046c0b1857f042201cc048839b0002092421b850d02ba0f4420286111e56172cb01850f1de21204826914301de436a048c02700f20cac038805503aa07f40f2955280e3142c013807906660cac027809100e218941609615010501c62858079004e0cac03840918146009c03c832b00e21b0c364832b009e049c05d80e52bce0e3412d82bf05820d2c00f85850cc9009e7b5810100f2009c06d80910ee6013c32440db8d821b1c2d5816f03de289c3ff858e81230f640488b67014f00140c840918a16009c03c83331ed602440cb85ca8123142c03c83331ed6172c03c83330086012c7b58331027602440e34027804e14341e8402781461d2c03c83311ed6040436485ab086e142c1f38027014e1b8c3ff854b191a1b3c49d816727324f0a053c74f0e4a183405d40a380f2013c325408d826e09dc11b8c7480f3469c28686d300f2011c1ec808d012b001497a408d8a1a33f421e9549086e142c0468f6b121e252a046c50d00f21b4c02184370096142c9e68f6b020201d4202846d19a21b3cac5835c80f3143436980790a7a10dc9e6812d0dc6149a03cc50d19fa054c21e9549014a1c1431e80750a164f347b5854b0ed6072c149817680cf13241b240478086011a031c00503461bdc04a808d0812100c033806324d2036c34186a724ce164c92e85b307961bdc89381ab03d217c403c4063809e018a033c08d0a1a025437b80a3009e1a0c03340a383460234002809500c6037a046c0950346001405380a3011a1c0406d85ab0dee1a1c33088ba81bf155416e854c811b029c051835d1f02023435380df049215342cf802f03f255bc93340df811a029c05180db0b561bdc06f86c7097a1a1a06fc35d0bb9023605380a3011a036e03382c324d5029e02786f707d219ac2d4804f0d0e196c4618e3d0d05015e202893d00ae1704a18933f0425028e934915300ce16ac37b86870cc2028a04ac0050346025421e915324d20bac969821701470b448f540958346001404a843d00d1025621e92cf012a499c37e92d0812b085c93391e905a2454203cc5ab0d061a1c353865329c501a6325827b023d019e2ec81ec806b019c0048068800b068c0028079006a013c09f8143229a3e4496392c50b26002caa0823b0f9e1f042b587871939018e33582f5010500d60d1800500c6010c07680350a1a16ac0f880a700861a0c07f94b90e36012c09e8131022a4e6407a80da80c7068c002807900c616ac16f91e500f2) (ReplayFast.packedGroup 6 0x18fc35b402d809200b4986801c805b019400483d902920e04016814b00f20f6a0a5c065029200b401f80090702129c1ec80ed00f2165488a808923720b44901801b27790526044840900d20e1c0058ce0828b19a4851413785de5452087c0d5021e4c5410541338f0208cc170405587265362029c05500a502c602a80b0823f015408f411380aa044a098c055026d04b602a813282530154098411980aa0c3208bc0550841042602a81288207015408c40ff80aa040a07cc05501f1037e02a80de81b7015406d40f580aa1dfa059c055016503be02a8b9a81d701545d440a380aa028a050c0550141038e02a8bb4812b015404a409180aa0242047c055011d038602a8b8e81a301545d740cd80aa2ab2065c0551711031e02a8bb6804f01545d6400780aa012c0a1804f0d3204fc09d80cb0b56009c02187d9025a1a0c00394c901a24e5c0f986650486031a065c13f009e01440a4951b04f5031613d80508183015407581170cea125c085805502b902b602a813101c21f2406d409984ba038a040c2d100f5008e02a802280ef083404c916c805b02b40044015802a2aa2004c009003e485401692170c8201d602a8076809b1f0c3e0935b0f0e35ec3dc402d809a485403a81a28013007c0628409021200240448055005a0e043be83d502421014276869b01de10a407c402d87021014016808111da506a040c5ab080a1a9c0a583d4805b0e0407a81710bce0304145844d04da53fc0664009818a007c0048081080a00b488892292436200c800402d80aa056c21b802d1fde032c07f8023028a042c049415b880a53ec01440818112007a004c0490baa056ca6f911b0b26101420b8081221e16cc23885c3103621b42118783001221520b1c1592971056e005815a80ef022403b415b82b6167c39d859f10f2220c40687c703f24cac202844d2441056e31f839f2661042620483812466444c2c98109000a4804202826b243a056c2c684d109a60fa4668922c82b71a9c1d785ab180e4bd2084c15b2226024c91985930212002c574415b8d4e0ebc2d5815a82130424919415b86c6089c1ae40cda49609b40668405244903261778092818b007c02492352492447420292230b6617e4804408584fa00a200fcf75010a3dcc00f8f7d1ef618fc11080688027004c9de4085810a01247be408587b23c8c7a4832f1ee501ae1ff8173011207840ed81850f96021406280c9036601aa0acc1350293182c00d41358112006a042c1b5010902be02580ae821b012c34840f58bde0aa2075c01b0375039e0888fa281a70ccc00d408b84ee0564046405181ce013c325808301ce0cb4027800b00a2022c0ed81e101a60f841bf83a11009034e04180e7065a1424045403181ea00c409a40c18a4a250c2c840498cd60d14024808280bf1974472405b802209343004003810600a4001804d05fa235a001c077013e00a4041805b02b6190c32280dd000619ac7d0405b80b6027c04180290462034c00d81c306d2017c02782712c521aba02fc083005208c40758805073a017c0ef80fb077a0c940ac405f8052004430080f729ea0304103832500bd016e02d808281a7020c33580292c62020a014c055005206e49da810c8053015400d808303720e4c0698325051e06e200dc0550036319c0dc401b8a1a006c20a801b000600a205fc0550292009a00dcc6700aa008c02a80770036013ca8a802703aa02fc085811682bb02fc03b405382a6008c208401b8a1a015400d800302a6008c20a401b99fa319c02a80830052008c02981530e0a075400d829328ee1a7c3b5816682b753ec07c415983fa0a2417840d78a36027a05fc0bf054e2a3a04bc055037100ae06b802b106611d201ec2850f3900c60e98096804300c401e802080fb0e4403e41519c5225ca0a7d6172ab5052e443814e81633dac05841459ed6063a09cc887123104de7b5897882673dac09940859ed6021209acf6b071d034e7b580d282633dac0a2412d910e1862094cf6b045d049e7b5897682333dac4ba4115910e1502086cf6b02e9040e7b583288203221c22a40ff9ed60bb207ccf6b0b9503d67b5811881df221c52d40e5910e20ba070cf6b14f1037e7b58c0881b73dac52340cb9ed653f2060c8870e1102fe7b589fe81773dac50b40b39ed62952054cf6b1481029e7b58a38814b3dac52140a39ed629fa050cf6b14bd027e7b58a1a812f3dac50440959ed62a12048cf6b149d023e7b58a8680ff03040ce819e80f303e4070407580161914335805080e30b8c1b2406980aa01da01dc2d706c900be01780d700760ec200ec0550039017619081c2803f01347b5801e808f3dac02a926700ba49e400f804724ad01762f780550016201413d8050808f238c8964033808e3f3c2d2800b07b200cc6a64055809a192a023c0471f66015481682ef1f9d01567e780471f66015402782e32005015e2d582de80ab3f3c02b901d0b56011c7d982df00a9015e81580692051011e80e80052026015c0238ff705a23f3a02bd02d000a404c1758fce80ab0b5c7fb404d835a184c0414049809e088200fc01f011e100c00f808f080a19ac02788b1009e007ca70808e803f007ca98837d009e08842e5401f8092066400f4049887a19ac2d495cf0872013c024825908ca4cec202890e8093066421e85a90cd629940d295cf0202)))) (q (q (ReplayFast.packedGroup 6 0x2d4c24b8459047501ae035800b018601c46a2804f089101c6007835e80d7030c000821b009e016c033ccd90132058a02dc00b00023c6c61c87c326b6003c0548353092e190416c8fa9074e19cc2fd4059801e000479e82d71ecd015e00780011e810136007800115c501060078001012e3cfa019c00f00023ce416b8f628043003c0548353092e016416c832f1f51007600782eb0101003e00e8021001e50cc45a808319e6000a007c00f009a003c0f2801d0066020c01083bb077a013c000838502da022a010c01d001e008402680338092003c0f280408043003c02b801d0066020c014804904ee5854119802100b653d2019c00f03ca00cc00e80010106006c03e80c08067013c00e80c3014a01a200ec0010442013c062800f0066015c00e403383ca003a00ec0510002088410d83d7060a013cb0a8033047a023413b828706120a14235833303c2045c09580a5003900ce00082210436014418295e7009e02340198276809b16ac0264065817e0cd201cc39d03aa07f2010c077041a024c2ef82ef20160f34925401f816a02e4055400f80ca007c0078039009e0084000896b1a1a1e14028402180420196041801f0e7a00e2020c23f008e0bec01fc64100d10086005800f003e00044b5821b04060084a7a8419036500e6005801f0002088401c80c3009209ec4584021827a0102007c029007e007c010800f0002086a007c3d7060a099c026806701ee03b40078150809b05646034021807e008406180010436171c20840419a82137a010c0010042002c01f804f003e086c67c85c703f21f046a0878700820ba484c90a52bd6428a020c04724b257ac927403f80520004110403980e2024c1748926803f059400f80258002105200fc01f019e536200fc01f0016292c0278157028a00941eb8a4b000200840ab81f919c2068c00e804d096d00ce142825a804b0094005860923120bbc82d402580023cdc1778f8a803f238c10680c90a39002602780c4800301240628065003e0f640248001004a0014019800700120b2c97b80748067007c000802500ca07240354025808203b2006c15905a9000600f803f014e015c0248405004a5454034821500023ee486785cf18c9000602495150b3200e400086ab079a1f0400690a88003166402495150812002c0198fa71f6e3ec49ff8df910da00043c182d5033500e67dd90b9100642aa012c04905ae00947fc8c650b9e47d2012c2d70072002c2cc8c390f821e1c058864100d200949ff821522e502c68f58bf523bd02a617787da814f012403a80a5826e053a01fc01f00920f64032800905960b8c01f808f00fe0d8c1e68fa8807f007c03283d90012015c106401f807e04fc0058a4b0292007c02480a8807f012401f801f19f2002c12381f90f821e1c5258cf90a2e095c320806927fe0854425403f803e238c053401f807e002c525801f014a033c02486830656319c36386c11a1a1bacb0a8108814b052402480b1016e044a00fc1490092002c032801f05c642947d7859f0aae1f043c390a3014a31fa01fc03f01d902de0059615273e0e8c00e8d410163051432090a505de0442054c06500120b2c8ec91d51fe6475c35a8641074d029e032878f0011029685186b5213d01c616e8070811f1e5c474406b827e007a031d4a90029014e5f481df0052319c0ad8089127e0c8c0964027812a024404787df016500560298be90402009c0538053002a13c46078aa9039e01aca988b9f2d52142c29c8b9d0f6a2e5a00ac053004e01aca988b9f01de029c005801507fe13f45c8846f2166018c1ec88d2802b009c00a8027172a009c0299531173e00a4b54867f0a722e145cb9329036e02da035c20100a6009c0358c0f02162aa2035c50900a705040138b99014a056c014402780d6056401387690766014ca9880b106420a9c0988103025257443fb888908ee1d3405440b182b20ecc06d406b83b6014e1d980de804f009c063953101a1009e0148027019619fc068402780520bdc044805301c60c7c37b80d103b603347fd87f711121fe43f1802901120bdc089867301c211dc013806b020e03aa029c3330a1a014cab48218814b002c0528be916a1029601480b1001651f43ae94910136050c5d980a51556073c0924143aa6200a4196884116a102c60588b8d292200a20a0c00b16a104f6140938300cd04962c38200821f147c95740c380a2059c66d8c670d06050ca9c8385027a4e34a19801100964c8c0a08183039a000c0a5812701860494087837882cf050c0b381490441059e2848079013e048615380688177012c991405d80ba01e204bc2d71ed101e659081db151e2c84a988b27017601a40b98b1f1636025c58c8079163a13f40b4942502420fac3a0816f09d501e60348173163e2c8458d8079012e2c643109531164e05ac3b2868d09e621ac2848ec2812f2c8404b9531164e1b740b8816b02ce0ffc99f83eb163a105c23e84f309b501e60b58b212a622c9c58d867102e62c7c0348765017611bc58c83ff163a1a3499484f300f105ce3a68b2082e314a4b548b2082df11ec1b3416b8036070a0b3d4fb012d0576a7d84030891027604e84a303f901de03b911d01924932070c0e3018e03843ef80ca80cf1ef411f80668297026c0a5415b870a2b1a0a5c0030459007e016801e80f306a44298703111e) (ReplayFast.packedGroup 5 0x2c0618009000a00440348029010609dc119813901ca078406b400b800a00240078069011e190403f40058012020c002800900d2002c00380c3003a006c0e192f902c1002e00f800d0c8200ba002c0050016004c0038033001201a40058641006d004e004800f0026336c633822d070a070c09395bf001e00040548b6d01aa3672009c0050012000403c80210026006c0908105013d004e6a28448800b09dc004800f0026030c01180350462001466d822d27461fb2002c2770026002401a8231027604bc19c80230096004446b8335000a0184142806d11510016a98800907b21a2407c80048027000401a803b002616ac01e818b0082336c56f404184ee08d411982310012003c46b81590e221c6c19a811500c2040201ec5ab002609dc11a8009001e02fc66c805502ba045402f871b0232019201dc00f00b6048a01ac029001300040048220805f003c1858047000e0072004c04f001200bc003800b006a00de525800f0c8d00d601780090186001c008800f000200d44ac80fd09ba02ec02240358016013c004802f000e055c52580011ada07e43e287a30f3200dc06a8034806f003c47b40339496003c8eb82d9254d00261968051001200bc0618007006e069c0218001043600cc19981f311ea03fa01bc00f11a900be02780090076002c01780368077003c70b402f809a003c2cf8b050f8a1e8c0178c64806f003c47e4025809e019a004c32d0011007e168803a801b003c8e782e920e10026004806b004a00340d38043000e000410d8599009e002c007801f05b200dc07e815f01ce3e743558641023e03c43df87c30f8209dc01980e926b61e1c9b28f8f2b120cdc15a82f72ad2325c0f3403780a20034005801f05b2010c0038001043600cc01b80010b32013c00581f3021d00de8d587c10f0e1f0c9ad85990c820cea00fc051009e01ac0068007006e010c000821b0066007a01bc00f00f6000407e80bd0cf23db2019c04f04ee0a1445c813b00d9007e005806f23550036028806b00e216ac000821b009e09dc0068205050e08c401e81470cb64ef40c580f2801b002c0008f1b18721f043c387c326b61efc074822300d601c4006821b0b32013c00f82d7006e015c02c864126ca19640788f3b2b120cdc15a82f72ad2325c01940378016000478d8c390f821e1c01b800103e500de2cc851f009e01d4855401f802a0ea400580011e3630e43e1935b0f8a1e8c10d81fb001e01dc02b80411e421ee400f956f0ba2174c14186b30d5200da03bc00b00023c6c61c806f8f8a1e64005800f000207cc358806f1fe901d63208511193901c62cc804f001e000405483530686)) (q (ReplayFast.packedGroup 4 0x55408e8011027200bc00a400580020cb4001866b000e000466d80691666053a001c003000a000404480fa800b000c00080052a72000c000805502a5001600180012a720004001838503be053404e40038002026c0008003065a0212001c001065a000400293b519b656fc0018280800b0004031832500020e4c00d8683077a0eec335808b06a600fc09140018002001409a822100350016069800180020c648d3805c800319ac004800103b60754025807301ea002c044821b064e0014a6c8013030e115c3408026800b02240c483270436076c03980f50096075433582490ffa00640868087015e51c40109431003e062c08d8039277a112c002801d16a600ac112400b8cd6004c0344009805a00340078221007d000633580330112086c19380090306004c005840f00420002005c18d000200940144009864e022410d866b08260084009800183f6063413b802306b60024a988031000202440508095016624b42e640018002037406c800a806700cc03c866b0242004c0514033aa6219ac0428022805f09f4029401582660052014c27d0159008e46b801480030004a93402184fa07ca00fc81500290076000870680270004a44400f8002446a006c0012239002e0008f1c801308c400a400180920002002c353024618fc5b340018002) (q (ReplayFast.packedGroup 1 0x50cc9c68741000e51bc4894007a866005a001c003027e001600080050662088400280010662001a002c00504420014003c003018600040ef890f2712) (ReplayFast.packedGroup 0 0xa200046338005000600b400081df0112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33145 : (runProg 6 (evenMask 217) (s33145,get4 s33145 0) p33145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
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
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h26 h48 h70 h76 h82 h88 h90 h100 h102 h104 h106 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z6974 u70 70),(R u1 Z3 1)⟩,⟨Z948,Z4752,(R Z7636 u104 104),Z948⟩,⟨Z1817,(R Z5739 u48 48),Z1817,Z1817⟩,⟨Z2781,Z6444,Z2781,Z2781⟩⟩,⟨⟨(R u100 Z183 100),Z3816,(R Z7115 u116 116),(R u100 Z183 100)⟩,⟨(R u24 Z1136 24),(R Z4899 u48 48),Z7737,(R u24 Z1136 24)⟩,⟨Z2089,Z5968,Z2089,Z2089⟩,⟨(R Z3013 u90 90),Z6580,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4174 u48 48),(R Z7222 u82 82),(R u65 Z450 65)⟩,⟨Z1364,(R Z5220 u20 20),Z1364,Z1364⟩,⟨(R u100 Z2276 100),(R Z6095 u70 70),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3197,(R Z6692 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z694,(R Z4500 u48 48),(R Z7355 u104 104),Z694⟩,⟨(R u26 Z1519 26),Z5416,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2532 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z6832 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R Z6999 u70 70),(R u65 Z30 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4783 u20 20),(R Z7657 u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R Z1893 u38 38),Z5827,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2814 63),Z6492,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3876,Z7133,(R u65 Z239 65)⟩,⟨(R u24 Z1196 24),(R Z5084 u48 48),Z7762,(R u24 Z1196 24)⟩,⟨(R Z2134 u106 106),(R Z6004 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),(R Z6603 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4242 u20 20),(R Z7238 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1407 26),(R (R Z5264 u20 20) u48 48),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2343,Z6140,Z2343,Z2343⟩,⟨Z3220,(R Z6718 u70 70),Z3220,Z3220⟩⟩,⟨⟨(R Z723 u70 70),Z4550,Z7440,(R Z723 u70 70)⟩,⟨(R Z1552 u90 90),(R Z5484 u48 48),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2549 49),(R Z6266 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R Z6881 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R Z7040 u82 82),(R u65 Z65 65)⟩,⟨Z1071,Z4808,(R Z7679 u116 116),Z1071⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),(R Z5850 u106 106),(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨(R u24 Z2872 24),Z6527,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z334 79),Z4000,(R Z7160 u116 116),(R u79 Z334 79)⟩,⟨(R Z1283 u90 90),Z5167,(R Z7822 u104 104),(R Z1283 u90 90)⟩,⟨Z2151,(R (R Z6035 u70 70) u82 82),Z2151,Z2151⟩,⟨Z3101,(R Z6632 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z606 76),Z4310,(R Z7256 u82 82),(R u76 Z606 76)⟩,⟨Z1470,(R (R Z5307 u20 20) u48 48),Z1470,Z1470⟩,⟨Z2384,(R Z6170 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3249 127),(R Z6745 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4658 u48 48) u106 106),Z7576,(R u79 Z750 79)⟩,⟨(R Z1654 u88 88),(R Z5635 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2636 113),Z6310,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3489,(R (R Z6902 u70 70) u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,Z7081,(R u65 Z129 65)⟩,⟨(R u24 Z1089 24),Z4857,Z7711,(R u24 Z1089 24)⟩,⟨Z2019,Z5872,Z2019,Z2019⟩,⟨(R u113 Z2947 113),Z6556,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4048,(R (R Z7185 u82 82) u116 116),(R (R Z401 u70 70) u104 104)⟩,⟨(R u26 Z1301 26),(R Z5197 u20 20),Z7845,(R u26 Z1301 26)⟩,⟨Z2217,(R Z6067 u70 70),Z2217,Z2217⟩,⟨(R u63 Z3140 63),Z6660,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4438,(R (R Z7284 u82 82) u116 116),(R u15 Z634 15)⟩,⟨Z1503,Z5371,Z1503,Z1503⟩,⟨Z2503,(R Z6202 u82 82),Z2503,Z2503⟩,⟨(R u63 Z3266 63),Z6808,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4698,Z7604,(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1736 u36 36),Z5693,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2732 113),Z6412,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3574,(R Z6930 u70 70),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R Z6980 u70 70),(R u1 Z8 1)⟩,⟨Z961,(R Z4764 u48 48),Z7642,Z961⟩,⟨(R u100 Z1859 100),(R Z5747 u48 48),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u102 Z2789 102),Z6452,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3847,Z7119,(R u100 (R u76 Z187 76) 100)⟩,⟨Z1171,Z4903,Z7747,Z1171⟩,⟨Z2104,Z5987,Z2104,Z2104⟩,⟨(R (R Z3017 u90 90) u106 106),Z6588,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u26 Z469 26),Z4184,(R Z7226 u82 82),(R u26 Z469 26)⟩,⟨Z1371,(R Z5242 u20 20),Z1371,Z1371⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6102 u82 82),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3201,Z6699,Z3201,Z3201⟩⟩,⟨⟨Z703,Z4510,Z7361,Z703⟩,⟨Z1530,Z5440,Z1530,Z1530⟩,⟨(R u113 Z2536 113),(R Z6228 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3322,Z6846,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,Z3686,(R (R (R Z7019 u70 70) u104 104) u116 116),Z35⟩,⟨Z1039,(R Z4792 u106 106),(R Z7664 u116 116),Z1039⟩,⟨(R u102 Z1900 102),(R Z5832 u48 48),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2837 127),Z6498,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3881,(R Z7138 u104 104),(R Z269 u38 38)⟩,⟨(R u24 (R Z1204 u20 20) 24),Z5091,Z7768,(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2139,Z6015,Z2139,Z2139⟩,⟨Z3079,Z6612,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z556 79),Z4264,(R Z7243 u82 82),(R u79 Z556 79)⟩,⟨Z1429,(R (R Z5288 u20 20) u48 48),Z1429,Z1429⟩,⟨Z2348,Z6148,Z2348,Z2348⟩,⟨Z3224,(R Z6727 u70 70),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z731 15),Z4626,Z7451,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5496,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2573 113),Z6280,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3417,(R Z6888 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3726,(R Z7044 u82 82),(R u1 Z89 1)⟩,⟨Z1076,Z4812,(R Z7685 u116 116),Z1076⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),Z5855,(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6536,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),Z4008,Z7165,(R u79 Z343 79)⟩,⟨(R u26 Z1289 26),(R (R Z5174 u48 48) u106 106),(R Z7826 u104 104),(R u26 Z1289 26)⟩,⟨Z2155,(R Z6042 u70 70),Z2155,Z2155⟩,⟨Z3113,(R Z6638 u104 104),Z3113,Z3113⟩⟩,⟨⟨(R u76 Z610 76),Z4326,(R (R Z7269 u82 82) u116 116),(R u76 Z610 76)⟩,⟨Z1480,(R Z5311 u20 20),Z1480,Z1480⟩,⟨(R u102 Z2394 102),(R Z6182 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3253 127),(R Z6752 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4670 u106 106),Z7583,(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5647 u48 48),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6323 u104 104),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3498,(R (R Z6907 u70 70) u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3773,Z7098,(R (R Z163 u12 12) u36 36)⟩,⟨Z1093,Z4878,(R Z7716 u104 104),Z1093⟩,⟨(R Z2027 u104 104),Z5911,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6560 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z4130,(R Z7192 u82 82),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R u26 Z1305 26),(R Z5203 u20 20),(R Z7852 u116 116),(R u26 Z1305 26)⟩,⟨Z2237,(R Z6072 u70 70),Z2237,Z2237⟩,⟨(R u127 Z3154 127),Z6668,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4464,(R (R Z7290 u82 82) u116 116),(R u79 Z648 79)⟩,⟨(R u26 Z1507 26),(R (R Z5399 u48 48) u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2510 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),Z6813,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4710 u48 48),(R (R Z7615 u104 104) u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1754 100),(R Z5703 u48 48),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2744 113),(R Z6422 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,(R Z6942 u70 70),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R Z6984 u70 70),(R u65 Z20 65)⟩,⟨Z967,(R Z4769 u20 20),Z7647,Z967⟩,⟨(R (R u100 Z1868 100) u116 116),Z5751,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2794,Z6464,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z200 1),Z3861,Z7124,(R u1 Z200 1)⟩,⟨(R Z1179 u88 88),(R (R Z5069 u20 20) u48 48),(R Z7753 u104 104),(R Z1179 u88 88)⟩,⟨Z2109,Z5994,Z2109,Z2109⟩,⟨(R u63 Z3037 63),Z6594,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4192 u20 20),(R Z7230 u82 82),(R u76 Z486 76)⟩,⟨Z1389,(R Z5247 u20 20),Z1389,Z1389⟩,⟨Z2300,Z6120,Z2300,Z2300⟩,⟨Z3210,(R Z6704 u116 116),Z3210,Z3210⟩⟩,⟨⟨Z710,Z4532,(R Z7381 u104 104),Z710⟩,⟨Z1540,Z5456,Z1540,Z1540⟩,⟨Z2541,Z6242,Z2541,Z2541⟩,⟨Z3351,(R Z6864 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R (R Z7028 u70 70) u116 116),(R u1 Z39 1)⟩,⟨Z1051,Z4797,(R Z7669 u104 104),Z1051⟩,⟨Z1911,(R (R Z5839 u48 48) u106 106),Z1911,Z1911⟩,⟨(R u127 Z2847 127),(R Z6507 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3886,(R Z7152 u104 104),(R Z273 u38 38)⟩,⟨Z1235,Z5127,(R Z7802 u104 104),Z1235⟩,⟨Z2143,(R Z6020 u116 116),Z2143,Z2143⟩,⟨Z3087,(R Z6619 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z595 76),Z4272,(R Z7247 u82 82),(R u76 Z595 76)⟩,⟨(R u76 Z1439 76),(R (R Z5296 u20 20) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2367,Z6156,Z2367,Z2367⟩,⟨Z3228,Z6735,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z742 79),(R Z4636 u48 48),(R Z7486 u116 116),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5504 u48 48),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2596 49),Z6286,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3454,(R Z6892 u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R Z7048 u82 82),(R u1 Z104 1)⟩,⟨(R u24 Z1080 24),Z4838,Z7691,(R u24 Z1080 24)⟩,⟨Z1983,(R Z5859 u48 48),Z1983,Z1983⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6542 u104 104),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z353,Z4030,(R Z7171 u116 116),Z353⟩,⟨(R u26 Z1293 26),(R Z5183 u48 48),(R (R Z7831 u104 104) u116 116),(R u26 Z1293 26)⟩,⟨Z2189,(R Z6054 u70 70),Z2189,Z2189⟩,⟨Z3120,(R (R Z6643 u104 104) u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z614 76),Z4358,(R (R (R Z7275 u82 82) u104 104) u116 116),(R u76 Z614 76)⟩,⟨Z1494,(R Z5323 u48 48),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6190 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z6757 u82 82) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4678 u48 48),Z7587,(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5659 u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2701 49),Z6344,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3525,(R (R Z6911 u70 70) u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3795,Z7105,(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1111,(R Z4886 u106 106),Z7726,Z1111⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z5955 u70 70),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨Z2977,Z6567,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z426 1),Z4144,(R Z7200 u82 82),(R u1 Z426 1)⟩,⟨(R u26 Z1310 26),(R Z5207 u20 20),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2242,(R Z6080 u70 70),Z2242,Z2242⟩,⟨(R u127 Z3165 127),Z6676,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4482,Z7322,(R u79 Z659 79)⟩,⟨(R u26 Z1511 26),(R Z5404 u48 48),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2524 49),(R Z6212 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),Z6818,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4718 u48 48),Z7626,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1788 u36 36),Z5727,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2762,Z6428,Z2762,Z2762⟩,⟨Z3596,(R Z6959 u70 70),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R Z6990 u70 70),(R u65 Z24 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z4777 u20 20) u106 106),Z7651,(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z1886,(R Z5820 u106 106),Z1886,Z1886⟩,⟨(R u102 Z2798 102),(R Z6483 u116 116),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,Z7128,(R u65 Z232 65)⟩,⟨(R u24 Z1186 24),Z5073,Z7757,(R u24 Z1186 24)⟩,⟨Z2128,Z5999,Z2128,Z2128⟩,⟨(R u127 Z3051 127),Z6598,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4210 u20 20),(R Z7234 u82 82),(R u15 Z531 15)⟩,⟨Z1394,(R Z5260 u20 20),Z1394,Z1394⟩,⟨Z2318,Z6128,Z2318,Z2318⟩,⟨Z3215,Z6712,Z3215,Z3215⟩⟩,⟨⟨(R Z719 u70 70),Z4542,(R Z7395 u116 116),(R Z719 u70 70)⟩,⟨(R Z1547 u90 90),(R Z5460 u48 48),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2545 49),Z6250,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R Z6868 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3701,(R (R Z7034 u70 70) u116 116),(R u1 Z43 1)⟩,⟨Z1058,Z4802,Z7673,Z1058⟩,⟨(R u102 Z1956 102),(R Z5845 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2855,Z6514,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z314 15),Z3986,(R Z7156 u104 104),(R u15 Z314 15)⟩,⟨Z1274,Z5145,Z7808,Z1274⟩,⟨Z2147,Z6027,Z2147,Z2147⟩,⟨Z3093,Z6627,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z602 76),Z4301,(R Z7252 u82 82),(R u76 Z602 76)⟩,⟨Z1452,(R Z5301 u20 20),Z1452,Z1452⟩,⟨(R u102 Z2376 102),Z6164,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3239 63),Z6739,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4650 u106 106),Z7572,(R u79 Z746 79)⟩,⟨Z1629,(R Z5604 u48 48),Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z6298,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3463,(R (R Z6898 u70 70) u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,(R Z7052 u82 82),(R u65 Z118 65)⟩,⟨Z1084,(R Z4852 u106 106),Z7695,Z1084⟩,⟨Z2002,(R Z5865 u48 48),Z2002,Z2002⟩,⟨(R u49 Z2932 49),Z6548,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u24 Z369 24),Z4040,(R Z7178 u82 82),(R u24 Z369 24)⟩,⟨(R u26 Z1297 26),Z5191,Z7836,(R u26 Z1297 26)⟩,⟨Z2209,(R Z6062 u70 70),Z2209,Z2209⟩,⟨Z3124,(R Z6648 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z618,Z4368,(R Z7279 u82 82),Z618⟩,⟨Z1499,Z5360,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6196 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3262 127),Z6777,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4690,Z7595,(R u79 Z787 79)⟩,⟨Z1712,(R Z5683 u48 48),Z1712,Z1712⟩,⟨(R u49 Z2717 49),Z6407,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3553,(R (R Z6915 u70 70) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3810,Z7109,(R u76 Z178 76)⟩,⟨(R (R Z1127 u70 70) u82 82),Z4891,(R Z7730 u116 116),(R (R Z1127 u70 70) u82 82)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z5960,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨Z2986,Z6572,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z441 65),(R Z4164 u106 106),(R Z7217 u82 82),(R u65 Z441 65)⟩,⟨Z1343,(R Z5214 u20 20),Z1343,Z1343⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6088 u70 70),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3186,Z6684,Z3186,Z3186⟩⟩,⟨⟨Z688,Z4490,(R Z7336 u104 104),Z688⟩,⟨Z1515,(R Z5412 u48 48),Z1515,Z1515⟩,⟨(R u113 Z2528 113),(R Z6218 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),Z6825,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z887 u20 20),Z4726,Z7632,(R Z887 u20 20)⟩,⟨(R u100 Z1798 100),(R Z5735 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2776 u38 38),(R Z6438 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3616,(R (R Z6968 u70 70) u116 116),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R (R Z6975 u70 70) u104 104),(R u1 Z4 1)⟩,⟨Z949,Z4753,Z7637,Z949⟩,⟨(R u100 Z1846 100),Z5740,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u102 Z2782 102),Z6446,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u76 Z184 76),Z3817,Z7116,(R u76 Z184 76)⟩,⟨Z1155,(R Z4900 u48 48),Z7740,Z1155⟩,⟨Z2095,Z5970,Z2095,Z2095⟩,⟨(R (R Z3014 u90 90) u106 106),Z6583,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4176 u48 48),(R Z7223 u82 82),(R u65 Z452 65)⟩,⟨Z1366,(R Z5221 u20 20),Z1366,Z1366⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6096 u70 70),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3198,Z6695,Z3198,Z3198⟩⟩,⟨⟨Z695,Z4502,Z7356,Z695⟩,⟨Z1520,Z5417,Z1520,Z1520⟩,⟨(R u113 Z2533 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R Z6841 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R Z7000 u70 70),(R u65 Z31 65)⟩,⟨Z1023,Z4784,Z7658,Z1023⟩,⟨(R Z1894 u38 38),(R Z5828 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2815 63),Z6494,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z244 u70 70),Z3878,(R Z7134 u116 116),(R Z244 u70 70)⟩,⟨(R u24 Z1197 24),Z5085,Z7765,(R u24 Z1197 24)⟩,⟨Z2135,Z6008,Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R Z6604 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4252 u20 20),(R Z7239 u82 82),(R u79 Z550 79)⟩,⟨Z1425,(R Z5265 u20 20),Z1425,Z1425⟩,⟨Z2344,(R Z6142 u104 104),Z2344,Z2344⟩,⟨Z3221,(R Z6719 u70 70),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z726 15),Z4552,Z7442,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5485,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6268 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,Z6883,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R Z7041 u82 82),(R u65 Z70 65)⟩,⟨Z1072,(R Z4809 u48 48),Z7680,Z1072⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R Z5851 u106 106),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u24 Z2875 24),Z6528,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z335 79),Z4002,Z7161,(R u79 Z335 79)⟩,⟨(R Z1285 u90 90),(R Z5168 u48 48),(R Z7823 u104 104),(R Z1285 u90 90)⟩,⟨Z2152,(R (R Z6036 u70 70) u82 82),Z2152,Z2152⟩,⟨Z3107,(R Z6633 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u76 Z607 76),Z4312,(R (R Z7258 u82 82) u104 104),(R u76 Z607 76)⟩,⟨Z1471,(R (R Z5308 u20 20) u48 48),Z1471,Z1471⟩,⟨(R u102 Z2388 102),(R Z6172 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3250 127),Z6746,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4660 u48 48) u106 106),Z7577,(R u79 Z751 79)⟩,⟨Z1655,Z5638,Z1655,Z1655⟩,⟨(R Z2668 u36 36),Z6311,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3491,(R (R Z6904 u70 70) u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7095,(R u65 Z130 65)⟩,⟨(R u24 Z1090 24),Z4858,(R Z7713 u104 104),(R u24 Z1090 24)⟩,⟨Z2022,Z5882,Z2022,Z2022⟩,⟨(R u113 Z2952 113),(R Z6557 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),(R Z4124 u20 20),(R Z7186 u82 82),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R u26 Z1302 26),(R Z5200 u20 20),(R Z7846 u116 116),(R u26 Z1302 26)⟩,⟨Z2229,(R Z6068 u70 70),Z2229,Z2229⟩,⟨(R u127 Z3151 127),(R Z6663 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4444 u106 106),(R Z7285 u82 82),(R u79 Z645 79)⟩,⟨Z1504,Z5372,Z1504,Z1504⟩,⟨(R Z2504 u104 104),(R Z6203 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3268 63),Z6809,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4704,(R Z7612 u104 104),(R u79 Z792 79)⟩,⟨(R Z1737 u38 38),(R Z5694 u48 48),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2733 113),Z6414,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3575,(R Z6935 u70 70),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R Z6981 u70 70),(R u1 Z9 1)⟩,⟨Z964,Z4765,Z7643,Z964⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5748 u48 48),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2790,Z6454,Z2790,Z2790⟩⟩,⟨⟨Z194,Z3854,Z7120,Z194⟩,⟨Z1174,(R Z5057 u20 20),(R Z7749 u104 104),Z1174⟩,⟨Z2105,Z5988,Z2105,Z2105⟩,⟨Z3018,(R Z6590 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u26 Z478 26),Z4186,(R Z7227 u82 82),(R u26 Z478 26)⟩,⟨Z1375,(R (R Z5243 u20 20) u48 48),Z1375,Z1375⟩,⟨(R u76 Z2287 76),(R Z6104 u82 82),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3202,Z6700,Z3202,Z3202⟩⟩,⟨⟨Z704,Z4512,(R Z7363 u104 104),Z704⟩,⟨Z1534,Z5443,Z1534,Z1534⟩,⟨(R u113 Z2537 113),(R Z6230 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,Z6847,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R (R Z7020 u70 70) u104 104),(R u1 Z36 1)⟩,⟨Z1045,Z4794,Z7666,Z1045⟩,⟨(R u102 Z1901 102),(R Z5833 u48 48),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2840 127),Z6500,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3882,Z7143,(R Z270 u38 38)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R Z5098 u48 48),(R Z7781 u104 104),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2140,Z6016,Z2140,Z2140⟩,⟨Z3082,Z6615,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z557 79),Z4266,(R Z7244 u82 82),(R u79 Z557 79)⟩,⟨(R u76 Z1430 76),(R Z5289 u20 20),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2354,Z6151,Z2354,Z2354⟩,⟨Z3225,(R Z6729 u70 70),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z734 15),Z4628,(R (R Z7471 u104 104) u116 116),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5499 u48 48),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6282 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,(R Z6889 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3727,(R Z7045 u82 82),(R u1 Z90 1)⟩,⟨(R u24 Z1077 24),Z4827,(R Z7686 u116 116),(R u24 Z1077 24)⟩,⟨Z1977,Z5856,Z1977,Z1977⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6538,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4022 u106 106),Z7166,(R u79 Z344 79)⟩,⟨(R u26 Z1290 26),(R Z5175 u106 106),(R Z7828 u104 104),(R u26 Z1290 26)⟩,⟨Z2156,(R Z6044 u70 70),Z2156,Z2156⟩,⟨Z3116,(R Z6639 u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z611 76),Z4328,(R (R Z7272 u82 82) u104 104),(R u76 Z611 76)⟩,⟨Z1481,(R Z5312 u20 20),Z1481,Z1481⟩,⟨(R Z2397 u106 106),(R Z6184 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3254 127),(R Z6753 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4672 u106 106),Z7584,(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5648 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6336,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3505,(R (R Z6908 u70 70) u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3774,(R Z7100 u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨Z1094,(R Z4879 u48 48),(R Z7717 u104 104),Z1094⟩,⟨(R Z2028 u104 104),Z5918,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),Z6563,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z4138,(R (R Z7195 u82 82) u104 104),Z406⟩,⟨(R u26 Z1306 26),(R (R Z5204 u20 20) u48 48),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2238,(R (R Z6074 u70 70) u104 104),Z2238,Z2238⟩,⟨(R u127 Z3162 127),Z6671,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4468,(R (R Z7291 u82 82) u116 116),(R u79 Z656 79)⟩,⟨Z1508,(R Z5400 u106 106),Z1508,Z1508⟩,⟨(R u49 Z2514 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),(R Z6815 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4712 u48 48),(R Z7616 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,(R Z5704 u48 48),Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R Z6423 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,(R (R Z6943 u70 70) u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R (R Z6985 u70 70) u104 104),(R u65 Z21 65)⟩,⟨Z969,(R Z4771 u20 20),Z7648,Z969⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5817 u106 106),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u102 Z2795 102),(R Z6468 u104 104),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3863,(R Z7125 u116 116),(R u1 Z201 1)⟩,⟨(R Z1180 u88 88),(R Z5070 u20 20),Z7754,(R Z1180 u88 88)⟩,⟨Z2121,Z5995,Z2121,Z2121⟩,⟨(R u127 Z3045 127),Z6595,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4194 u20 20),(R (R Z7231 u82 82) u104 104),(R u76 Z496 76)⟩,⟨Z1390,(R (R Z5254 u20 20) u48 48),Z1390,Z1390⟩,⟨Z2303,Z6124,Z2303,Z2303⟩,⟨Z3212,(R Z6707 u116 116),Z3212,Z3212⟩⟩,⟨⟨Z713,Z4536,(R Z7382 u104 104),Z713⟩,⟨Z1541,(R Z5457 u106 106),Z1541,Z1541⟩,⟨(R u49 Z2542 49),Z6244,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,(R Z6865 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R Z7029 u70 70),(R u1 Z40 1)⟩,⟨Z1052,Z4798,(R (R Z7670 u104 104) u116 116),Z1052⟩,⟨Z1917,(R Z5840 u106 106),Z1917,Z1917⟩,⟨(R u127 Z2849 127),(R Z6508 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,Z3978,(R Z7153 u104 104),Z300⟩,⟨(R u26 Z1236 26),Z5135,Z7803,(R u26 Z1236 26)⟩,⟨Z2144,Z6023,Z2144,Z2144⟩,⟨Z3088,(R Z6620 u116 116),Z3088,Z3088⟩⟩,⟨⟨(R u76 Z599 76),(R Z4286 u106 106),(R Z7249 u82 82),(R u76 Z599 76)⟩,⟨(R u76 Z1440 76),(R (R Z5297 u20 20) u106 106),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6159 u116 116),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3229,Z6736,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z743 79),Z4644,Z7567,(R u79 Z743 79)⟩,⟨Z1606,(R Z5505 u48 48),Z1606,Z1606⟩,⟨(R u49 Z2597 49),Z6288,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R (R Z6894 u70 70) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,(R Z7049 u82 82),(R u65 Z115 65)⟩,⟨Z1081,(R Z4845 u48 48),Z7692,Z1081⟩,⟨Z1989,Z5860,Z1989,Z1989⟩,⟨Z2912,(R Z6543 u104 104),Z2912,Z2912⟩⟩,⟨⟨Z360,(R Z4034 u48 48),Z7172,Z360⟩,⟨(R u26 Z1294 26),(R Z5187 u48 48),(R Z7832 u104 104),(R u26 Z1294 26)⟩,⟨Z2191,(R Z6056 u70 70),Z2191,Z2191⟩,⟨(R Z3121 u116 116),(R (R Z6644 u104 104) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z615 76),Z4362,(R (R Z7276 u82 82) u104 104),(R u76 Z615 76)⟩,⟨Z1495,Z5324,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6192 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R Z6759 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4680 u48 48),(R Z7590 u104 104),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5660,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2705 49),Z6348,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3543,(R (R Z6912 u70 70) u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3797,Z7106,(R u76 Z175 76)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z4887 u106 106),(R Z7727 u116 116),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z5956 u70 70),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u26 Z2978 26),Z6568,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z434 65),Z4146,(R Z7201 u82 82),(R u65 Z434 65)⟩,⟨(R u26 Z1311 26),(R Z5209 u20 20),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2245,(R Z6083 u70 70),Z2245,Z2245⟩,⟨(R u127 Z3166 127),(R Z6679 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4484,Z7323,(R u79 Z660 79)⟩,⟨(R u26 Z1512 26),Z5405,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2525 113),(R Z6214 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),Z6819,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4720 u48 48),Z7629,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1789 u36 36),(R Z5728 u48 48),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2768,Z6432,Z2768,Z2768⟩,⟨Z3613,(R Z6961 u70 70),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R Z6993 u70 70),(R u65 Z25 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z4780 u20 20) u48 48),Z7652,(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z1887,Z5823,Z1887,Z1887⟩,⟨(R u102 Z2799 102),(R Z6484 u116 116),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R Z7130 u104 104),(R u65 Z233 65)⟩,⟨(R u24 Z1190 24),Z5076,Z7758,(R u24 Z1190 24)⟩,⟨(R Z2130 u106 106),Z6000,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3056 127),Z6599,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4232 u20 20),(R (R Z7235 u82 82) u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1395 26),(R (R Z5261 u20 20) u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2321,Z6131,Z2321,Z2321⟩,⟨Z3216,(R Z6713 u70 70),Z3216,Z3216⟩⟩,⟨⟨Z720,Z4544,Z7411,Z720⟩,⟨(R Z1548 u90 90),Z5461,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2546 49),Z6256,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,Z6869,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,(R (R Z7035 u70 70) u116 116),(R u1 Z44 1)⟩,⟨Z1063,Z4805,Z7674,Z1063⟩,⟨(R u102 Z1958 102),(R (R Z5847 u48 48) u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2859,Z6516,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z3988,(R Z7157 u104 104),(R u15 Z320 15)⟩,⟨Z1277,Z5146,Z7811,Z1277⟩,⟨Z2148,Z6028,Z2148,Z2148⟩,⟨Z3094,Z6628,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z603 76),Z4302,(R Z7253 u82 82),(R u76 Z603 76)⟩,⟨Z1465,(R (R Z5303 u20 20) u48 48),Z1465,Z1465⟩,⟨Z2377,Z6166,Z2377,Z2377⟩,⟨(R u63 Z3242 63),Z6740,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4652 u106 106),Z7573,(R u79 Z747 79)⟩,⟨Z1644,Z5605,Z1644,Z1644⟩,⟨(R u113 Z2633 113),Z6300,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,(R Z6899 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3745,Z7058,(R u65 Z126 65)⟩,⟨Z1086,Z4853,Z7696,Z1086⟩,⟨Z2003,Z5866,Z2003,Z2003⟩,⟨(R u113 Z2940 113),Z6551,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z371,Z4042,(R (R Z7181 u82 82) u104 104),Z371⟩,⟨(R u26 Z1298 26),(R Z5193 u20 20),Z7839,(R u26 Z1298 26)⟩,⟨Z2210,(R Z6063 u70 70),Z2210,Z2210⟩,⟨(R u63 Z3125 63),(R Z6651 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4422,(R (R Z7280 u82 82) u116 116),(R u15 Z621 15)⟩,⟨Z1500,(R Z5366 u106 106),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6198 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6790 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4692,Z7596,(R u79 Z788 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5689 u48 48) u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2719 49),Z6408,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3563,(R (R Z6916 u70 70) u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3811,Z7110,(R u100 Z180 100)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z4894 u48 48),(R Z7731 u116 116),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2083,(R Z5962 u82 82),Z2083,Z2083⟩,⟨Z2992,(R Z6574 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),Z4166,(R Z7218 u82 82),(R u65 Z446 65)⟩,⟨Z1349,(R (R Z5215 u20 20) u106 106),Z1349,Z1349⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R Z6090 u70 70) u116 116),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3194,Z6687,Z3194,Z3194⟩⟩,⟨⟨Z689,Z4492,Z7341,Z689⟩,⟨Z1516,(R Z5413 u48 48),Z1516,Z1516⟩,⟨(R u113 Z2529 113),(R Z6219 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),(R Z6826 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z917,Z4728,Z7633,Z917⟩,⟨(R u100 Z1799 100),(R Z5736 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2777 u38 38),(R Z6439 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3618,(R Z6969 u70 70),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R Z6977 u70 70),(R u1 Z6 1)⟩,⟨Z950,Z4757,Z7639,Z950⟩,⟨(R u100 Z1848 100),(R Z5743 u48 48),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u102 Z2787 102),Z6448,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3823,Z7117,(R u100 (R u76 Z185 76) 100)⟩,⟨Z1167,Z4901,Z7743,Z1167⟩,⟨Z2096,Z5982,Z2096,Z2096⟩,⟨(R (R Z3015 u90 90) u106 106),Z6584,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z455,Z4178,(R (R Z7224 u82 82) u116 116),Z455⟩,⟨Z1369,(R Z5236 u20 20),Z1369,Z1369⟩,⟨(R u76 Z2278 76),(R Z6099 u70 70),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3199,Z6696,Z3199,Z3199⟩⟩,⟨⟨Z696,Z4504,(R Z7359 u116 116),Z696⟩,⟨Z1528,Z5432,Z1528,Z1528⟩,⟨(R u113 Z2534 113),(R Z6226 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,Z6842,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,(R (R Z7017 u70 70) u104 104),(R u65 Z32 65)⟩,⟨Z1025,Z4788,Z7659,Z1025⟩,⟨(R Z1896 u38 38),Z5830,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),Z6495,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z261,Z3879,Z7135,Z261⟩,⟨(R u24 Z1198 24),Z5086,(R Z7766 u116 116),(R u24 Z1198 24)⟩,⟨Z2137,Z6011,Z2137,Z2137⟩,⟨Z3068,Z6608,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),Z4254,(R Z7240 u82 82),(R u79 Z551 79)⟩,⟨(R u76 Z1426 76),(R Z5266 u20 20),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2345,(R Z6143 u104 104),Z2345,Z2345⟩,⟨Z3222,(R Z6720 u70 70),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z727 15),(R Z4621 u106 106),Z7443,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5490 u48 48) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),Z6272,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,(R (R Z6884 u70 70) u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3722,(R Z7042 u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1074,Z4810,Z7681,Z1074⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),(R Z5853 u48 48),(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨(R u24 Z2878 24),Z6532,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z340 79),Z4004,Z7162,(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),(R Z5172 u106 106),(R (R Z7824 u104 104) u116 116),(R Z1286 u90 90)⟩,⟨Z2153,(R Z6038 u70 70),Z2153,Z2153⟩,⟨Z3109,(R Z6635 u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u76 Z608 76),Z4318,(R Z7264 u82 82),(R u76 Z608 76)⟩,⟨Z1478,(R (R Z5309 u20 20) u48 48),Z1478,Z1478⟩,⟨(R u102 Z2389 102),(R Z6174 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3251 127),Z6747,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4662 u106 106),Z7578,(R u79 Z752 79)⟩,⟨(R Z1656 u88 88),(R Z5639 u48 48),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2669 u20 20),Z6314,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3495,(R (R Z6905 u70 70) u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z7096,Z141⟩,⟨(R u24 Z1091 24),(R Z4876 u106 106),(R Z7714 u104 104),(R u24 Z1091 24)⟩,⟨(R Z2024 u104 104),Z5883,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6558 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z4126,(R Z7187 u82 82),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u26 Z1303 26),(R (R Z5201 u20 20) u106 106),(R Z7847 u116 116),(R u26 Z1303 26)⟩,⟨Z2230,(R Z6070 u70 70),Z2230,Z2230⟩,⟨(R u127 Z3152 127),(R Z6664 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4456 u48 48),(R Z7286 u82 82),(R u79 Z646 79)⟩,⟨(R u26 Z1505 26),(R Z5393 u48 48),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2505 u104 104),(R Z6204 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3269 63),(R Z6811 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4706,(R Z7613 u104 104),(R u79 Z793 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5698 u48 48),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2738 113),Z6416,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3578,(R Z6936 u70 70),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z6982 u70 70),(R u1 Z18 1)⟩,⟨Z965,Z4767,(R Z7645 u104 104),Z965⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5749 u48 48),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u102 Z2791 102),Z6456,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z195 1),Z3858,(R Z7121 u104 104),(R u1 Z195 1)⟩,⟨(R Z1176 u88 88),(R Z5061 u20 20),(R (R Z7751 u104 104) u116 116),(R Z1176 u88 88)⟩,⟨Z2107,Z5991,Z2107,Z2107⟩,⟨(R u63 Z3024 63),(R Z6591 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u26 Z479 26),Z4188,(R Z7228 u82 82),(R u26 Z479 26)⟩,⟨Z1376,(R Z5244 u20 20),Z1376,Z1376⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6106,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3208,(R Z6702 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z707,Z4524,(R Z7378 u104 104),Z707⟩,⟨Z1535,(R Z5450 u48 48),Z1535,Z1535⟩,⟨(R u113 Z2538 113),(R Z6231 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,Z6855,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R (R Z7021 u70 70) u104 104),(R u1 Z37 1)⟩,⟨Z1046,(R Z4795 u48 48),(R Z7667 u104 104),Z1046⟩,⟨(R u102 Z1905 102),(R Z5834 u48 48),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2841 127),Z6504,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3884,Z7144,(R Z271 u38 38)⟩,⟨(R u24 (R Z1207 u20 20) 24),Z5099,Z7786,(R u24 (R Z1207 u20 20) 24)⟩,⟨Z2141,(R Z6018 u116 116),Z2141,Z2141⟩,⟨Z3085,Z6616,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z593 76),Z4268,(R (R Z7245 u82 82) u116 116),(R u76 Z593 76)⟩,⟨(R u76 Z1437 76),(R (R (R Z5294 u20 20) u48 48) u106 106),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2355,Z6152,Z2355,Z2355⟩,⟨Z3226,(R Z6730 u70 70),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z737 15),Z4630,Z7479,(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5500,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6283 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3451,(R Z6890 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R (R Z7046 u82 82) u104 104),(R u1 Z91 1)⟩,⟨(R u24 Z1078 24),(R Z4834 u48 48),Z7687,(R u24 Z1078 24)⟩,⟨Z1978,(R Z5857 u48 48),Z1978,Z1978⟩,⟨(R (R Z2909 u88 88) u104 104),Z6539,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4024 u106 106),Z7169,(R u79 Z346 79)⟩,⟨(R u26 Z1291 26),Z5178,(R Z7829 u104 104),(R u26 Z1291 26)⟩,⟨Z2157,(R Z6050 u70 70),Z2157,Z2157⟩,⟨(R Z3118 u116 116),(R Z6640 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4342 u106 106),(R (R Z7273 u82 82) u104 104),(R u76 Z612 76)⟩,⟨Z1482,Z5316,Z1482,Z1482⟩,⟨Z2401,(R Z6186 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3255 127),(R Z6754 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4674,(R Z7585 u116 116),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5656 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6338 u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3517,(R (R Z6909 u70 70) u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3793,Z7102,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1095,Z4880,Z7722,Z1095⟩,⟨Z2029,(R Z5942 u116 116),Z2029,Z2029⟩,⟨Z2961,Z6564,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),Z4140,(R Z7198 u82 82),(R u1 Z414 1)⟩,⟨(R u26 Z1307 26),(R Z5205 u20 20),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2240,(R (R Z6075 u70 70) u104 104),Z2240,Z2240⟩,⟨(R u127 Z3163 127),Z6672,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4470,(R Z7292 u82 82),(R u79 Z657 79)⟩,⟨Z1509,(R Z5401 u106 106),Z1509,Z1509⟩,⟨(R u49 Z2515 49),(R Z6210 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),Z6816,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4714 u48 48),(R Z7617 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1786 u36 36),Z5705,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2750,(R Z6424 u104 104),Z2750,Z2750⟩,⟨Z3593,(R Z6944 u70 70),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z6988 u70 70),(R u65 Z22 65)⟩,⟨Z1004,(R Z4772 u20 20),(R Z7649 u116 116),Z1004⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5818 u106 106),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u102 Z2796 102),Z6472,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z212 1),Z3864,Z7126,(R u1 Z212 1)⟩,⟨(R u24 Z1184 24),(R Z5071 u20 20),Z7755,(R u24 Z1184 24)⟩,⟨Z2122,Z5996,Z2122,Z2122⟩,⟨(R u127 Z3049 127),Z6596,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4204 u20 20),(R Z7232 u82 82),(R (R Z510 u90 90) u106 106)⟩,⟨Z1392,(R Z5255 u20 20),Z1392,Z1392⟩,⟨Z2312,Z6126,Z2312,Z2312⟩,⟨Z3213,(R Z6708 u116 116),Z3213,Z3213⟩⟩,⟨⟨Z716,(R Z4538 u48 48),Z7387,Z716⟩,⟨Z1542,Z5458,Z1542,Z1542⟩,⟨(R u49 Z2543 49),Z6246,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3353,(R (R Z6866 u104 104) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,(R Z7030 u70 70),(R u1 Z41 1)⟩,⟨Z1053,Z4800,(R Z7671 u104 104),Z1053⟩,⟨Z1923,(R (R Z5843 u48 48) u106 106),Z1923,Z1923⟩,⟨(R u127 Z2850 127),Z6510,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3980,(R Z7154 u104 104),(R u15 Z308 15)⟩,⟨Z1261,Z5137,Z7804,Z1261⟩,⟨Z2145,Z6024,Z2145,Z2145⟩,⟨Z3091,Z6623,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z600 76),Z4294,(R (R Z7250 u82 82) u104 104),(R u76 Z600 76)⟩,⟨(R Z1442 u90 90),(R (R Z5299 u20 20) u48 48),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6160 u116 116),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3232 63),Z6737,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4646,Z7568,(R u79 Z744 79)⟩,⟨(R u24 Z1617 24),Z5506,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2598 49),Z6290,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R Z6895 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R (R Z7050 u82 82) u116 116),(R u65 Z116 65)⟩,⟨Z1082,Z4846,Z7693,Z1082⟩,⟨Z1999,(R Z5863 u48 48),Z1999,Z1999⟩,⟨(R u49 Z2920 49),(R Z6544 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4036 u48 48),(R Z7176 u82 82),(R u24 Z365 24)⟩,⟨(R u26 Z1295 26),(R Z5188 u48 48),Z7833,(R u26 Z1295 26)⟩,⟨Z2203,(R Z6059 u70 70),Z2203,Z2203⟩,⟨(R Z3122 u116 116),(R Z6646 u104 104),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u76 Z616 76),Z4364,(R (R Z7277 u82 82) u104 104),(R u76 Z616 76)⟩,⟨Z1496,Z5349,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6194 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6762 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4682,Z7592,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5661,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),Z6404,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3547,(R (R Z6913 u70 70) u82 82),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3799,Z7107,(R u100 (R u76 Z176 76) 100)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4888 u106 106),Z7728,(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5958,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u26 Z2981 26),Z6570,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4148,(R Z7215 u82 82),(R u65 Z437 65)⟩,⟨(R u26 Z1314 26),(R Z5210 u20 20),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z6084 u70 70),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3175,(R Z6680 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z669,(R Z4486 u106 106),(R Z7325 u104 104),Z669⟩,⟨(R u26 Z1513 26),(R Z5408 u48 48),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2526 113),(R Z6215 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),(R Z6822 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4722,(R Z7630 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1796 100),Z5729,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2774 u38 38),Z6434,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3614,(R Z6962 u70 70),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R (R Z6994 u70 70) u104 104),(R u65 Z27 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z4781 u20 20),(R Z7653 u104 104),(R (R Z1020 u82 82) u116 116)⟩,⟨Z1891,(R Z5824 u48 48),Z1891,Z1891⟩,⟨Z2801,Z6488,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z237 65),Z3874,Z7131,(R u65 Z237 65)⟩,⟨(R u24 Z1191 24),Z5077,Z7759,(R u24 Z1191 24)⟩,⟨(R Z2131 u106 106),(R Z6002 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3057 127),Z6600,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4238 u20 20) u48 48),(R Z7236 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1398 26),(R Z5262 u20 20),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2326,Z6132,Z2326,Z2326⟩,⟨Z3218,(R (R Z6714 u70 70) u82 82),Z3218,Z3218⟩⟩,⟨⟨(R Z721 u70 70),Z4546,Z7412,(R Z721 u70 70)⟩,⟨(R Z1549 u90 90),Z5462,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2547 49),Z6260,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,Z6873,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R Z7036 u70 70),(R u1 Z45 1)⟩,⟨Z1069,(R Z4806 u106 106),Z7677,Z1069⟩,⟨(R u102 Z1967 102),(R (R Z5848 u48 48) u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2860,Z6518,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z328 79),Z3990,Z7158,(R u79 Z328 79)⟩,⟨Z1280,Z5147,Z7814,Z1280⟩,⟨Z2149,(R Z6032 u70 70),Z2149,Z2149⟩,⟨Z3095,(R Z6630 u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z604 76),Z4303,(R (R Z7254 u82 82) u116 116),(R u76 Z604 76)⟩,⟨Z1468,(R Z5304 u20 20),Z1468,Z1468⟩,⟨(R u102 Z2382 102),Z6167,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3247 63),Z6742,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4654 u106 106),Z7574,(R u79 Z748 79)⟩,⟨Z1645,Z5606,Z1645,Z1645⟩,⟨(R u113 Z2634 113),Z6302,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,(R Z6900 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3746,Z7062,(R u65 Z127 65)⟩,⟨(R u24 Z1087 24),(R Z4855 u48 48),(R Z7698 u104 104),(R u24 Z1087 24)⟩,⟨Z2015,(R Z5869 u48 48),Z2015,Z2015⟩,⟨(R u113 Z2943 113),Z6552,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4044,(R Z7182 u82 82),(R u24 Z372 24)⟩,⟨(R u26 Z1299 26),(R Z5195 u20 20),(R Z7841 u116 116),(R u26 Z1299 26)⟩,⟨Z2212,(R Z6064 u70 70),Z2212,Z2212⟩,⟨(R u63 Z3127 63),(R Z6652 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4424,(R Z7282 u82 82),(R u15 Z622 15)⟩,⟨(R u26 Z1501 26),(R Z5369 u48 48),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2501 u104 104),(R Z6199 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3264,Z6791,Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4694 u48 48),(R Z7598 u104 104),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5690 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2727 113),Z6410,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3566,(R Z6921 u70 70),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3813,(R Z7111 u104 104),(R u76 Z181 76)⟩,⟨Z1129,Z4895,Z7732,Z1129⟩,⟨Z2084,(R Z5964 u82 82),Z2084,Z2084⟩,⟨Z3002,(R Z6575 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z447 65),Z4170,(R (R Z7220 u82 82) u104 104),(R u65 Z447 65)⟩,⟨Z1350,(R (R Z5218 u20 20) u48 48),Z1350,Z1350⟩,⟨(R u100 Z2273 100),(R (R Z6091 u70 70) u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3195,Z6688,Z3195,Z3195⟩⟩,⟨⟨Z691,Z4494,(R Z7346 u104 104),Z691⟩,⟨(R u26 Z1517 26),(R Z5414 u48 48),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2530 113),(R Z6220 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3300 127),Z6827,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z940 u20 20),Z4732,Z7634,(R Z940 u20 20)⟩,⟨(R u100 Z1800 100),(R Z5737 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2778 u38 38),(R Z6440 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3619,(R Z6970 u70 70),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R (R Z6979 u70 70) u116 116),(R u1 Z7 1)⟩,⟨Z960,(R Z4761 u106 106),(R Z7640 u116 116),Z960⟩,⟨(R u100 Z1853 100),Z5745,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2788,Z6450,Z2788,Z2788⟩⟩,⟨⟨(R u100 Z186 100),Z3830,Z7118,(R u100 Z186 100)⟩,⟨Z1168,Z4902,Z7744,Z1168⟩,⟨Z2102,Z5986,Z2102,Z2102⟩,⟨(R (R Z3016 u90 90) u106 106),Z6587,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z459,Z4180,(R Z7225 u82 82),Z459⟩,⟨Z1370,(R Z5241 u20 20),Z1370,Z1370⟩,⟨(R u100 Z2285 100),(R Z6100 u70 70),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3200,Z6698,Z3200,Z3200⟩⟩,⟨⟨Z697,Z4508,Z7360,Z697⟩,⟨Z1529,(R Z5439 u48 48),Z1529,Z1529⟩,⟨(R u113 Z2535 113),(R Z6227 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,Z6843,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R (R Z7018 u70 70) u104 104),(R u65 Z34 65)⟩,⟨Z1026,Z4791,Z7662,Z1026⟩,⟨(R u102 Z1899 102),Z5831,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2834 127),Z6496,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z268,Z3880,Z7136,Z268⟩,⟨(R u24 Z1202 24),Z5087,(R Z7767 u116 116),(R u24 Z1202 24)⟩,⟨Z2138,Z6012,Z2138,Z2138⟩,⟨Z3071,Z6611,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),Z4262,(R (R Z7241 u82 82) u104 104),(R u79 Z555 79)⟩,⟨(R u76 Z1428 76),(R Z5267 u20 20),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2347,(R Z6144 u104 104),Z2347,Z2347⟩,⟨Z3223,(R Z6721 u70 70),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z730 15),(R Z4622 u106 106),(R Z7450 u116 116),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5491 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2572 113),Z6276,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3415,(R Z6885 u70 70),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3725,(R Z7043 u82 82),Z88⟩,⟨Z1075,Z4811,Z7684,Z1075⟩,⟨(R u102 (R Z1975 u70 70) 102),Z5854,(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6535,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z341 79),Z4006,Z7163,(R u79 Z341 79)⟩,⟨Z1287,(R Z5173 u106 106),(R Z7825 u104 104),Z1287⟩,⟨Z2154,(R Z6040 u70 70),Z2154,Z2154⟩,⟨Z3110,(R Z6636 u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u76 Z609 76),Z4322,(R (R Z7265 u82 82) u104 104),(R u76 Z609 76)⟩,⟨Z1479,(R Z5310 u20 20),Z1479,Z1479⟩,⟨Z2390,(R Z6176 u82 82),Z2390,Z2390⟩,⟨(R u127 Z3252 127),(R Z6751 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4668 u106 106),(R Z7581 u104 104),(R u79 Z753 79)⟩,⟨(R Z1657 u88 88),(R Z5643 u48 48),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6322 u104 104),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3496,(R (R Z6906 u70 70) u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3767,Z7097,(R (R Z162 u12 12) u20 20)⟩,⟨(R u24 Z1092 24),Z4877,(R (R Z7715 u104 104) u116 116),(R u24 Z1092 24)⟩,⟨(R Z2025 u104 104),Z5890,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6559 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4128,(R Z7191 u82 82),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1304 26),(R Z5202 u20 20),Z7848,(R u26 Z1304 26)⟩,⟨Z2236,(R Z6071 u70 70),Z2236,Z2236⟩,⟨(R u127 Z3153 127),Z6667,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4458,(R Z7289 u82 82),(R u79 Z647 79)⟩,⟨(R u26 Z1506 26),Z5394,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2509 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),Z6812,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4708,(R Z7614 u104 104),(R u79 Z794 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5702 u48 48),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2739 113),Z6420,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3579,(R (R Z6939 u70 70) u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z6983 u70 70),(R u65 Z19 65)⟩,⟨Z966,(R Z4768 u20 20),Z7646,Z966⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5750,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u102 Z2793 102),Z6460,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z199 1),Z3860,Z7123,(R u1 Z199 1)⟩,⟨(R Z1177 u88 88),(R Z5062 u20 20),(R Z7752 u104 104),(R Z1177 u88 88)⟩,⟨Z2108,Z5992,Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R Z6592 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4190 u20 20),(R Z7229 u82 82),(R Z481 u12 12)⟩,⟨Z1388,(R Z5245 u20 20),Z1388,Z1388⟩,⟨Z2295,Z6108,Z2295,Z2295⟩,⟨Z3209,(R Z6703 u116 116),Z3209,Z3209⟩⟩,⟨⟨Z709,(R Z4528 u106 106),(R (R Z7380 u104 104) u116 116),Z709⟩,⟨Z1536,Z5451,Z1536,Z1536⟩,⟨(R u113 Z2540 113),(R Z6232 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,Z6862,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R Z7026 u70 70),(R u1 Z38 1)⟩,⟨Z1048,Z4796,(R Z7668 u104 104),Z1048⟩,⟨(R u102 Z1906 102),(R Z5838 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2846 127),(R Z6506 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3885,Z7151,(R Z272 u38 38)⟩,⟨(R u24 (R Z1208 u20 20) 24),Z5101,Z7796,(R u24 (R Z1208 u20 20) 24)⟩,⟨Z2142,(R Z6019 u116 116),Z2142,Z2142⟩,⟨Z3086,(R Z6618 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z594 76),Z4270,(R Z7246 u82 82),(R u76 Z594 76)⟩,⟨Z1438,(R (R Z5295 u20 20) u106 106),Z1438,Z1438⟩,⟨Z2358,Z6155,Z2358,Z2358⟩,⟨Z3227,(R Z6731 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z741 15),(R Z4634 u48 48),Z7485,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5503 u48 48),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,(R Z6284 u116 116),Z2594,Z2594⟩,⟨Z3452,(R Z6891 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R Z7047 u82 82),(R u1 Z92 1)⟩,⟨(R u24 Z1079 24),Z4835,Z7688,(R u24 Z1079 24)⟩,⟨Z1980,(R Z5858 u48 48),Z1980,Z1980⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6540,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z349,Z4026,(R Z7170 u116 116),Z349⟩,⟨(R u26 Z1292 26),(R Z5179 u48 48),(R (R Z7830 u104 104) u116 116),(R u26 Z1292 26)⟩,⟨Z2159,(R Z6052 u70 70),Z2159,Z2159⟩,⟨(R Z3119 u116 116),(R (R Z6642 u104 104) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4356 u48 48),(R (R Z7274 u82 82) u104 104),(R u76 Z613 76)⟩,⟨Z1491,(R Z5320 u106 106),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6188 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6755 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4676,Z7586,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5658,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R Z6340 u116 116),Z2700,Z2700⟩,⟨Z3524,(R (R (R Z6910 u70 70) u82 82) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3794,(R Z7104 u116 116),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1096,(R (R Z4885 u48 48) u106 106),Z7723,Z1096⟩,⟨Z2040,(R Z5943 u116 116),Z2040,Z2040⟩,⟨Z2965,Z6566,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z4142,(R (R Z7199 u82 82) u116 116),(R u1 Z415 1)⟩,⟨(R u26 Z1308 26),(R Z5206 u20 20),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2241,(R (R Z6076 u70 70) u104 104),Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z6675,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4472,Z7321,(R u79 Z658 79)⟩,⟨Z1510,(R Z5402 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2517 49),(R Z6211 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3293 127),Z6817,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4716 u48 48),(R Z7624 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1787 u36 36),Z5706,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2753,Z6426,Z2753,Z2753⟩,⟨Z3595,(R Z6945 u70 70),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R (R Z6989 u70 70) u116 116),(R u65 Z23 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4773 u20 20),Z7650,(R (R Z1017 u82 82) u88 88)⟩,⟨Z1871,(R (R Z5819 u48 48) u106 106),Z1871,Z1871⟩,⟨Z2797,(R Z6482 u116 116),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z213 1),Z3866,Z7127,(R u1 Z213 1)⟩,⟨(R u24 Z1185 24),(R Z5072 u20 20),(R Z7756 u116 116),(R u24 Z1185 24)⟩,⟨Z2125,Z5998,Z2125,Z2125⟩,⟨(R u127 Z3050 127),Z6597,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,(R Z4208 u20 20),(R Z7233 u82 82),Z512⟩,⟨Z1393,(R Z5257 u20 20),Z1393,Z1393⟩,⟨Z2316,Z6127,Z2316,Z2316⟩,⟨Z3214,Z6711,Z3214,Z3214⟩⟩,⟨⟨(R Z718 u70 70),(R Z4540 u48 48),Z7390,(R Z718 u70 70)⟩,⟨Z1546,Z5459,Z1546,Z1546⟩,⟨(R u49 Z2544 49),Z6248,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3355,(R Z6867 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3699,(R Z7033 u70 70),(R u1 Z42 1)⟩,⟨Z1057,Z4801,(R Z7672 u104 104),Z1057⟩,⟨(R u102 Z1955 102),(R Z5844 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2852 127),Z6512,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3982 u20 20),(R (R Z7155 u104 104) u116 116),(R u15 Z309 15)⟩,⟨Z1273,(R Z5144 u48 48),Z7807,Z1273⟩,⟨Z2146,Z6026,Z2146,Z2146⟩,⟨Z3092,Z6624,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z601 76),(R Z4298 u48 48),(R Z7251 u82 82),(R u76 Z601 76)⟩,⟨Z1447,(R Z5300 u20 20),Z1447,Z1447⟩,⟨(R (R Z2372 u38 38) u48 48),Z6163,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3235 63),Z6738,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4648,(R Z7571 u104 104),(R u79 Z745 79)⟩,⟨(R u24 Z1624 24),Z5507,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2610 49),Z6292,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,(R Z6896 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R Z7051 u82 82),(R u65 Z117 65)⟩,⟨Z1083,Z4851,(R Z7694 u116 116),Z1083⟩,⟨Z2001,(R Z5864 u48 48),Z2001,Z2001⟩,⟨(R u49 Z2921 49),Z6547,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z366,Z4038,(R Z7177 u82 82),Z366⟩,⟨(R u26 Z1296 26),(R Z5189 u48 48),Z7835,(R u26 Z1296 26)⟩,⟨Z2204,(R Z6060 u70 70),Z2204,Z2204⟩,⟨(R Z3123 u116 116),(R Z6647 u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u76 Z617 76),Z4366,(R Z7278 u82 82),(R u76 Z617 76)⟩,⟨Z1497,Z5352,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6195 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R Z6763 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4688,(R Z7594 u116 116),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5662,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),Z6406,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3551,(R (R (R Z6914 u70 70) u82 82) u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3800,Z7108,(R u100 Z177 100)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z4890 u48 48),Z7729,(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R (R Z2055 u36 36) u48 48),Z5959,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u26 Z2984 26),Z6571,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4162 u106 106),(R Z7216 u82 82),(R u65 Z440 65)⟩,⟨Z1341,(R Z5211 u20 20),Z1341,Z1341⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z6087 u70 70),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3177,Z6683,Z3177,Z3177⟩⟩,⟨⟨Z671,(R Z4488 u106 106),Z7331,Z671⟩,⟨Z1514,Z5409,Z1514,Z1514⟩,⟨(R u113 Z2527 113),(R Z6216 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),Z6824,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u26 Z881 26),Z4724,(R Z7631 u116 116),(R u26 Z881 26)⟩,⟨(R u100 Z1797 100),(R (R Z5734 u48 48) u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2775,Z6436,Z2775,Z2775⟩,⟨Z3615,(R (R Z6964 u70 70) u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3666,(R (R Z6998 u70 70) u116 116),(R u65 Z28 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4782 u20 20),Z7655,(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z1892 u38 38),Z5826,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,Z6490,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3875,Z7132,(R u65 Z238 65)⟩,⟨(R u24 Z1192 24),(R Z5081 u106 106),Z7761,(R u24 Z1192 24)⟩,⟨(R Z2133 u106 106),(R Z6003 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6602 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4240 u20 20) u48 48),(R Z7237 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1401,(R Z5263 u20 20),Z1401,Z1401⟩,⟨Z2342,Z6136,Z2342,Z2342⟩,⟨Z3219,(R Z6716 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R Z722 u70 70),Z4548,Z7423,(R Z722 u70 70)⟩,⟨(R Z1551 u90 90),Z5463,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2548 49),Z6264,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3373,Z6877,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R Z7037 u82 82),(R u65 Z63 65)⟩,⟨Z1070,Z4807,Z7678,Z1070⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5849 u48 48) u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2871,(R Z6524 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z331 79),Z3998,Z7159,(R u79 Z331 79)⟩,⟨(R Z1282 u90 90),(R Z5165 u106 106),(R Z7818 u104 104),(R Z1282 u90 90)⟩,⟨Z2150,(R (R Z6034 u70 70) u82 82),Z2150,Z2150⟩,⟨Z3100,(R Z6631 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u76 Z605 76),Z4308,(R Z7255 u82 82),(R u76 Z605 76)⟩,⟨Z1469,(R Z5305 u20 20),Z1469,Z1469⟩,⟨(R u102 Z2383 102),Z6168,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3248 127),Z6743,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4656 u106 106),(R Z7575 u116 116),(R u79 Z749 79)⟩,⟨(R Z1653 u88 88),(R (R Z5634 u48 48) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2635 113),Z6304,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,(R (R Z6901 u70 70) u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3749,Z7067,(R u65 Z128 65)⟩,⟨(R u24 Z1088 24),Z4856,Z7708,(R u24 Z1088 24)⟩,⟨Z2016,(R Z5870 u48 48),Z2016,Z2016⟩,⟨(R u113 Z2946 113),Z6555,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4046,(R Z7183 u82 82),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1300 26),(R Z5196 u20 20),Z7844,(R u26 Z1300 26)⟩,⟨Z2214,(R Z6066 u70 70),Z2214,Z2214⟩,⟨(R u63 Z3128 63),Z6656,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4428,(R Z7283 u82 82),(R u15 Z630 15)⟩,⟨Z1502,Z5370,Z1502,Z1502⟩,⟨(R Z2502 u104 104),(R Z6200 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3265 63),Z6806,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4696 u48 48),Z7603,(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5692 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2731 113),Z6411,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3572,(R Z6922 u70 70),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3814,Z7112,(R u100 (R u76 Z182 76) 100)⟩,⟨(R u24 Z1130 24),(R Z4898 u48 48),(R Z7734 u104 104),(R u24 Z1130 24)⟩,⟨Z2086,Z5966,Z2086,Z2086⟩,⟨(R Z3012 u106 106),(R Z6576 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),Z4172,(R Z7221 u82 82),(R u65 Z449 65)⟩,⟨Z1363,(R Z5219 u20 20),Z1363,Z1363⟩,⟨(R u76 Z2275 76),(R (R Z6092 u70 70) u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3196,(R Z6691 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z692,Z4496,Z7352,Z692⟩,⟨(R u26 Z1518 26),Z5415,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2531 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3316,Z6828,Z3316,Z3316⟩⟩,⟨⟨(R Z941 u20 20),(R Z4751 u20 20),Z7635,(R Z941 u20 20)⟩,⟨Z1808,Z5738,Z1808,Z1808⟩,⟨(R Z2779 u38 38),Z6443,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3620,(R Z6972 u70 70),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33145 ok33145)
