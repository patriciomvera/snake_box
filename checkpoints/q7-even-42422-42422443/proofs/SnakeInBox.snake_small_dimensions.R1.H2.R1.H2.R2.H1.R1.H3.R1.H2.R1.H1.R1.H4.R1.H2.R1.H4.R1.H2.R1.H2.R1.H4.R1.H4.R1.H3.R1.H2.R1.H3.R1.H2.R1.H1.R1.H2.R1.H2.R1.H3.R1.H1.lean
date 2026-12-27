import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s33334 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 765703200144965670) (lf 57349)) (node (lf 1400995) (lf 1008885487810838544) (lf 1400995) (lf 1400995)) (node (lf 59929625468997) (lf 7600959372857044434988) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792233005) (lf 909808494965243924) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 109960827576454) (lf 3342709) (lf 8560280157574954451026) (lf 109960827576454)) (node (lf 1071952929991475342) (lf 9298140877041540218896) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5704818709) (lf 900818887158333492) (lf 5704818709) (lf 5704818709)) (node (lf 16577880243) (lf 7453115184498247565320) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715085) (lf 119857706909720) (lf 10805715085) (lf 10805715085)) (node (lf 1107986675685277846) (lf 900822184887795736) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725987057755) (lf 109956800544840) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 7231871351402665394188) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 109964249694280) (lf 12550627475) (lf 12550627475)) (node (lf 1026930679425286276) (lf 7379508363183486566428) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 8265105228598277226574) (lf 1990819) (lf 1990819)) (node (lf 3522835) (lf 115459861659686) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1597575) (lf 3227987) (lf 8117513246216660074546) (lf 1597575)) (node (lf 7046897673) (lf 774698305845559312) (lf 7046897673) (lf 7046897673)) (node (lf 8781650092016033906830) (lf 8265069181109560524844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 15838576703) (lf 7584211047) (lf 7584211047))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 981870486713761816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553853078) (lf 9298086853637220974644) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664576181) (lf 108860778528776) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161240211) (lf 963859940924637212) (lf 14161240211) (lf 14161240211)) (node (lf 67623924949035) (lf 5637767192) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556701) (lf 1080973869248577608) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 8560172032700990390284) (lf 1056887) (lf 1056887))) (node (node (lf 86322065875085) (lf 963883583041880142) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151111) (lf 8855337961075482624028) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892455) (lf 1135030259721961556) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 108863597101106) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3244381) (lf 9003002001051137835064) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 810727105817378832) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 1080958476622889004) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 945857083193573432) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 702640716170477700) (lf 107212048072720) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864371) (lf 94566053412888) (lf 64325255864371) (lf 64325255864371)) (node (lf 5704851481) (lf 1135006070466347060) (lf 5704851481) (lf 5704851481)) (node (lf 16577650871) (lf 7453367386077380771848) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733704834072708) (lf 963864889196724268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570860077) (lf 123151745450008) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 113255335444556) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 97866467393556) (lf 1958111) (lf 1958111))) (node (node (lf 221207) (lf 1008923977362178134) (lf 221207) (lf 221207)) (node (lf 57729259970569) (lf 1134992876326518812) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 1135039055815180400) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440943) (lf 13153894460) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 8560235113882099269700) (lf 13355901063)) (node (lf 129753983303820) (lf 79172890886160) (lf 129753983303820) (lf 129753983303820)) (node (lf 1089988771729391762) (lf 1080959575597350958) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248952553) (lf 1062958370959122502) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706439) (lf 98966985670680) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 98961147199512) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 8855446061760190873654) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 7748299120674179547148) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910037) (lf 107214598209590) (lf 1677910037) (lf 1677910037)) (node (lf 614467) (lf 131949449314328) (lf 614467) (lf 614467)) (node (lf 942187) (lf 1008926169741606988) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 8117450179329202356244) (lf 3187075) (lf 3187075))) (node (node (lf 2214830105) (lf 131952335061104) (lf 2214830105) (lf 2214830105)) (node (lf 99740291179273090748661770) (lf 810742496027377708) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 828739303625916428) (lf 16040960235) (lf 16040960235)) (node (lf 3326269) (lf 129755660517446) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 7453367402570055188518) (lf 155655)) (node (lf 3154436103) (lf 6346382602065745772560) (lf 3154436103) (lf 3154436103)) (node (lf 12249124496039062568972) (lf 8265042159511796252716) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127639725) (lf 1062930883168428052) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2885787659) (lf 3424633) (lf 9003074072938827055186) (lf 2885787659)) (node (lf 1433745) (lf 1080943083460100112) (lf 1433745) (lf 1433745)) (node (lf 64327672045589) (lf 927840484519936052) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 81372987424776) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 131952334995480) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 102262634922008) (lf 3825655861) (lf 3825655861)) (node (lf 51133398294557) (lf 1080973869248512072) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 7231889365801174908940) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698373275) (lf 1135017068199903304) (lf 14698373275) (lf 14698373275)) (node (lf 47834058006599) (lf 8264952078723155656732) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 1008919574282502222) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 134151559610406) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335443) (lf 3359063) (lf 8707908135768241799218) (lf 1335443)) (node (lf 1400875) (lf 774698308798349328) (lf 1400875) (lf 1400875)) (node (lf 16175079631) (lf 981879282807242796) (lf 16175079631) (lf 16175079631)) (node (lf 16175194347) (lf 882796792805621798) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740957921293) (lf 3506559) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816485367955) (lf 1134992876326060056) (lf 102816485367955) (lf 102816485367955)) (node (lf 8120885333) (lf 1080962874132299828) (lf 8120885333) (lf 8120885333)) (node (lf 138554908754100) (lf 127552476479496) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 15944596496403) (lf 1080953531236483100) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001260109995) (lf 131948912148504) (lf 138001260109995) (lf 138001260109995)) (node (lf 105181121531399715726983196) (lf 8265105225299742343240) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1007727) (lf 8117477196528920117260) (lf 1007727) (lf 1007727))) (node (node (lf 121506840682645) (lf 1135020368882270286) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 981870486714155036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 8265123247394833252438) (lf 16040927463) (lf 16040927463)) (node (lf 3522857) (lf 127555295051826) (lf 3522857) (lf 3522857)))) (node (node (node (lf 882786900221427845) (lf 3408225) (lf 1062960569982206012) (lf 882786900221427845)) (node (lf 33538124898317) (lf 9297996761853464100880) (lf 33538124898317) (lf 33538124898317)) (node (lf 63227623530515) (lf 810743598491795502) (lf 63227623530515) (lf 63227623530515)) (node (lf 1657395039200723048) (lf 120952655151164) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 774704907479523460) (lf 1008895936393117712) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33538930286613) (lf 900815587817930776) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120967193) (lf 900819986669961270) (lf 8120967193) (lf 8120967193)) (node (lf 8121131113) (lf 7748524298456525225992) (lf 8121131113) (lf 8121131113))) (node (node (lf 810733704834072708) (lf 1080958479508570156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570810909) (lf 981902372551442456) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827035) (lf 1080977167783411788) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 108861583835156) (lf 8658067569) (lf 8658067569))) (node (node (lf 778263) (lf 117660831383638) (lf 778263) (lf 778263)) (node (lf 13490512009) (lf 8855446047466539712540) (lf 13490512009) (lf 13490512009)) (node (lf 108807751488355205487820872) (lf 747672311309844488) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162419) (lf 14764703804) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40133852209159) (lf 3375473) (lf 8707854102468317904964) (lf 40133852209159)) (node (lf 11142328850567594852366) (lf 8265069165716397735952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852433491) (lf 1008901980485746734) (lf 7852433491) (lf 7852433491)) (node (lf 7986913395) (lf 1062960569982378058) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035172900632860393480) (lf 107214866432024) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 981883680853491736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 900822185156345914) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 97865930522636) (lf 16846250171) (lf 16846250171))) (node (node (lf 3825410069) (lf 107214598504502) (lf 3825410069) (lf 3825410069)) (node (lf 1663171) (lf 7379472334386467536924) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 123153356161100) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 8707773011286746021908) (lf 3285391) (lf 3285391))) (node (node (lf 6509830169) (lf 702640708586242064) (lf 6509830169) (lf 6509830169)) (node (lf 129206509461643) (lf 8043591158634331406380) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 909804095509356556) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 127556905664586) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3539277) (lf 8707746001783609655338) (lf 1106053)) (node (lf 819750800901554310) (lf 702640712344371216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12322920488879339945998) (lf 927836086473424940) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135039063399416036) (lf 12348809272) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 1974445) (lf 783712100156669976) (lf 1974445) (lf 1974445)) (node (lf 103367511432038389123694614) (lf 1008905279020564532) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727597867061) (lf 8117233999950018412552) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82814444134824463330082835) (lf 138549404860440) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3825639449) (lf 109956800512024) (lf 3825639449) (lf 3825639449)) (node (lf 53332555767885) (lf 7896134315027861192776) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104664527069) (lf 882782497342455820) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537050976269) (lf 13086916684) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821732469624815622) (lf 7379517370382741323804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 1080981565829988436) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 115460130095146) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3178841) (lf 7453367412465659838520) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 8264925050528321617936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101141137) (lf 1135001672419541036) (lf 15101141137) (lf 15101141137)) (node (lf 16040943823) (lf 1044926379995160614) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017453136398098442) (lf 734172510832263184) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 6863008549520194945170) (lf 900814488306286616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510272537) (lf 963869284357554228) (lf 6510272537) (lf 6510272537)) (node (lf 2023543) (lf 6567788562548890320904) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 810742501865848876) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451504287914) (lf 963883575726948376) (lf 137451504287914) (lf 137451504287914)) (node (lf 139103322218653) (lf 8265123239698251857992) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 8560235083095773691916) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117288054694580748428) (lf 131952334995540) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4899528773) (lf 7896134290838605381660) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 1080981566367072342) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 107764488110136) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 7453376426261984362564) (lf 4765048839)) (node (lf 1351112876580225036) (lf 7896107262643771342864) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 102158438002440724053245970) (lf 900815588086579246) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194349) (lf 945863680263340100) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301739535) (lf 1134996725959720976) (lf 5301739535) (lf 5301739535)) (node (lf 101716973740181) (lf 963865983540641816) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900407449786155032) (lf 100061195894838) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2056315) (lf 8707908112678497615880) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 107214061338670) (lf 5838675991) (lf 5838675991)) (node (lf 516155) (lf 1135024762163740696) (lf 516155) (lf 516155)) (node (lf 12987084341976450695200) (lf 119852807913548) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 127553281785876) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319063) (lf 1080983770423492698) (lf 1319063) (lf 1319063)) (node (lf 15638012041) (lf 1134992876326813724) (lf 15638012041) (lf 15638012041)) (node (lf 131957033582820) (lf 909801897895477256) (lf 131957033582820) (lf 131957033582820)) (node (lf 3473719) (lf 108864805060676) (lf 3473719) (lf 3473719)))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 9003074065242245660740) (lf 40133852274697)) (node (lf 16040452267) (lf 981863889644453904) (lf 16040452267) (lf 16040452267)) (node (lf 51132995624981) (lf 963865985822670894) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986896947) (lf 1044956066809110620) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224996691971784712) (lf 113262784528408) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101717107859607) (lf 1135006070465789976) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 102262635069498) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 108861046964236) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 107214866645050) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115943860034904130) (lf 8855211860285916020764) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 138546787582028) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 9003001981259928535060) (lf 3326217) (lf 3326217))) (node (node (lf 15100813469) (lf 819734300642705424) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173196812426) (lf 9297969755648862617644) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15772246187) (lf 9932890132) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 129756465823826) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 8560181060790966075442) (lf 1597573)) (node (lf 8486322024707295297670) (lf 6420241635954756255760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893197967) (lf 1080958476085723180) (lf 13893197967) (lf 13893197967)) (node (lf 1135037413930598572) (lf 13556768842) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 85767007469592) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 927840484922605620) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676557187077582258228) (lf 97865662087176) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161191059) (lf 819744752848519196) (lf 14161191059) (lf 14161191059)) (node (lf 12416630964) (lf 1080973869248479256) (lf 12416630964) (lf 12416630964)) (node (lf 53332555702301) (lf 9298086864632337252424) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606910172) (lf 1062926485121630220) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85835946946058649289785356) (lf 10939727948) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 113812943986823) (lf 900805693018800156) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443613413) (lf 1080983764853276756) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 134151828045866) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 8560181064089500958776) (lf 4630618117)) (node (lf 102816082649227) (lf 810727102864588816) (lf 102816082649227) (lf 102816082649227)) (node (lf 123159128375440) (lf 8265123224305089069100) (lf 123159128375440) (lf 123159128375440)) (node (lf 16040714415) (lf 1044928579018416170) (lf 16040714415) (lf 16040714415))) (node (node (lf 95118293049483) (lf 837759150552727568) (lf 95118293049483) (lf 95118293049483)) (node (lf 8929061901273685835922) (lf 963864884028997656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510256201) (lf 1008905280631341108) (lf 6510256201) (lf 6510256201)) (node (lf 16577880279) (lf 8560090965708674318344) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371454885892) (lf 900827139401121836) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064504365) (lf 113257751363608) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232520860) (lf 9298167929425630068808) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 8707908114877520871436) (lf 2105567) (lf 2105567))) (node (node (lf 990879889489035404) (lf 138551552344148) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4899528713) (lf 981870486714220572) (lf 4899528713) (lf 4899528713)) (node (lf 15503777959) (lf 9298167939321234718810) (lf 15503777959) (lf 15503777959)) (node (lf 3506477) (lf 120958627840056) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 8560199085085080240196) (lf 13355786375)) (node (lf 11611234445) (lf 79170474967056) (lf 11611234445) (lf 11611234445)) (node (lf 120410953375891) (lf 9298059828740921819182) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175177961) (lf 909835982755938374) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892722831) (lf 94560953065496) (lf 13892722831) (lf 13892722831)) (node (lf 101167217918100) (lf 95665565057048) (lf 101167217918100) (lf 101167217918100)) (node (lf 104576584825608357357961290) (lf 8265069186607118663734) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255135803) (lf 6124985642184786214924) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 1008905283517022260) (lf 12282159239) (lf 12282159239)) (node (lf 2105529) (lf 1135026961187029016) (lf 2105529) (lf 2105529)) (node (lf 843877) (lf 138546787287116) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 7305712375291212873748) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269903) (lf 1080987066810892384) (lf 1269903) (lf 1269903)) (node (lf 43435877294091) (lf 7600842279266732589100) (lf 43435877294091) (lf 43435877294091)) (node (lf 131957033566408) (lf 1062924286098661384) (lf 131957033566408) (lf 131957033566408)) (node (lf 3391803) (lf 127556503011396) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110510650499207) (lf 3178869) (lf 8560280153176907939914) (lf 110510650499207)) (node (lf 96218744414351) (lf 1134986279256752144) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820741) (lf 1135002771931463726) (lf 6241820741) (lf 6241820741)) (node (lf 16846332147) (lf 76974940848136) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187983) (lf 13086916632) (lf 1187983) (lf 1187983)) (node (lf 135801968418983) (lf 1008906378532012056) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 8855446063959214129210) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 127552744914956) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 102265521111098) (lf 10537361555) (lf 10537361555)) (node (lf 97926681115943859833552900) (lf 7600842270470639566876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1080977167783460942) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 101166210285606) (lf 3440913) (lf 3440913))) (node (node (lf 319523) (lf 927820693310210064) (lf 319523) (lf 319523)) (node (lf 42336231399437) (lf 8264961094718503436332) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930661) (lf 828743701672427540) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260743) (lf 134155183489116) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 8560054953404329705510) (lf 90117)) (node (lf 1466531) (lf 1080943082922508304) (lf 1466531) (lf 1466531)) (node (lf 51132458639373) (lf 900814489111822380) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824881924623630630956) (lf 945837291984273428) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 109960827576452) (lf 3252619) (lf 9003002015344788996178) (lf 109960827576452)) (node (lf 1433773) (lf 8855446040869469945872) (lf 1433773) (lf 1433773)) (node (lf 7852433429) (lf 8855337974269622157364) (lf 7852433429) (lf 7852433429)) (node (lf 16846315731) (lf 8117197971152999383048) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187981) (lf 119859854393368) (lf 1187981) (lf 1187981)) (node (lf 1107986675685179542) (lf 102259682131992) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555816989) (lf 963880277192048712) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792886373586534460) (lf 7453232280287582666764) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 963880284506996808) (lf 14698111123) (lf 14698111123)) (node (lf 1026930679425286276) (lf 810733699934355484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8929278100447367282850) (lf 963883578008715342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 120957419880486) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3277139) (lf 8560235103986494619698) (lf 1204363)) (node (lf 162731479318536) (lf 7600833256674315042832) (lf 162731479318536) (lf 162731479318536)) (node (lf 15101190345) (lf 927836089292013612) (lf 15101190345) (lf 15101190345)) (node (lf 7584211023) (lf 15838576735) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 92487031319405306755432466) (lf 1008892084880637976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 963869282075836468) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 111059801817096) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161436819) (lf 963877533110681628) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 117653516156952) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718491165) (lf 109959216529480) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 8707745985290935238668) (lf 1056879) (lf 1056879))) (node (node (lf 121506572230805) (lf 1080977171206242382) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023044231) (lf 900805695434719260) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 131949449314388) (lf 7047274567) (lf 7047274567)) (node (lf 3375401) (lf 111062620389426) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 9003074058645175894072) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 819734302656217104) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033618231379) (lf 1135001672419835948) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242088) (lf 990893079467360312) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 774698310208405636) (lf 963859940119330832) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661834773) (lf 1135001672419213336) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120868889) (lf 837769591349788726) (lf 8120868889) (lf 8120868889)) (node (lf 1112522164304265398) (lf 7748515291257270468616) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85771907383428) (lf 981879287706239020) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860061) (lf 131948912214040) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 963883575726948428) (lf 778327) (lf 778327)) (node (lf 1153058960071049438) (lf 101165002326036) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 221199) (lf 1080981569252753494) (lf 221199) (lf 221199)) (node (lf 7047028745) (lf 8265105201110486532124) (lf 7047028745) (lf 7047028745)) (node (lf 8121098345) (lf 630578720997998600) (lf 8121098345) (lf 8121098345)) (node (lf 3457327) (lf 13288128572) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 8707809066472044118084) (lf 13356032135)) (node (lf 1433647) (lf 1134986279256686608) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 95665565302830) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1974505) (lf 945866978798223434) (lf 1974505) (lf 1974505))) (node (node (lf 13892968591) (lf 100066497314840) (lf 13892968591) (lf 13892968591)) (node (lf 93694038668630720082395158) (lf 927840484519739416) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439131) (lf 1008906380142968886) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 8707529812508821061644) (lf 16846315739) (lf 16846315739))) (node (node (lf 2214797333) (lf 1008906383028650038) (lf 2214797333) (lf 2214797333)) (node (lf 680003) (lf 1135039055815114776) (lf 680003) (lf 680003)) (node (lf 942115) (lf 119854821228620) (lf 942115) (lf 942115)) (node (lf 3195139) (lf 8707745989688981749780) (lf 3195139) (lf 3195139))) (node (node (lf 2214830097) (lf 131954482544752) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233316286277107722) (lf 7600869300864496861228) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846266603) (lf 76972189777932) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 134153707094086) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 8117450189224807006246) (lf 155659)) (node (lf 6912598055) (lf 6641530507245635469328) (lf 6912598055) (lf 6912598055)) (node (lf 12249124504285601153036) (lf 8855337969871575646252) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091621) (lf 11140849702) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033271307) (lf 3449251) (lf 8707908158857985982556) (lf 5033271307)) (node (lf 1974447) (lf 9298239956233342550032) (lf 1974447) (lf 1974447)) (node (lf 64327135043605) (lf 98961684267060) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867123) (lf 666607515668217864) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 131954482479128) (lf 3422724115) (lf 3422724115)) (node (lf 3825655833) (lf 1135009369000722456) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605901) (lf 109959216463944) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224719085) (lf 8707628891700623392780) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8043618171440365453450) (lf 113260637044812) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768226848834) (lf 8855247889082935050268) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258181) (lf 1080977168320561230) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 101166478721066) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3408215) (lf 1044936275599523896) (lf 1597587)) (node (lf 32438747504683) (lf 9297933711458680799248) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101190289) (lf 1008900880974118956) (lf 15101190289) (lf 15101190289)) (node (lf 16175194343) (lf 909818390569893926) (lf 16175194343) (lf 16175194343))) (node (node (lf 42333143965709) (lf 3539327) (lf 42333143965709) (lf 42333143965709)) (node (lf 133603213615283) (lf 783720896249823256) (lf 133603213615283) (lf 133603213615283)) (node (lf 5839167513) (lf 98964100251700) (lf 5839167513) (lf 5839167513)) (node (lf 134706416615604) (lf 129751499767816) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 29139004497941) (lf 89620667629596) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260109979) (lf 8053686296) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218715) (lf 8855401035659521736776) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 8560199054298754662412) (lf 1007711) (lf 1007711))) (node (node (lf 121506840682637) (lf 117660831105108) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466154191170060422) (lf 1008892084881031196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 8855446079352376918102) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 129754318340146) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3440993) (lf 1062977062656868412) (lf 1105927)) (node (lf 59927477723179) (lf 900799095412162576) (lf 59927477723179) (lf 59927477723179)) (node (lf 63228026183699) (lf 8264961095818015064110) (lf 63228026183699) (lf 63228026183699)) (node (lf 1657395039200706664) (lf 129749620613180) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1140973579) (lf 1080953530431176720) (lf 1140973579) (lf 1140973579)) (node (lf 64325524332597) (lf 95662612267032) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120770585) (lf 900819989085880374) (lf 8120770585) (lf 8120770585)) (node (lf 8121131065) (lf 8707754990291166740488) (lf 8121131065) (lf 8121131065))) (node (node (lf 98966516703364) (lf 94568939716652) (lf 98966516703364) (lf 98966516703364)) (node (lf 68723570745373) (lf 1008923970718318616) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827031) (lf 113257751363660) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 111060607123476) (lf 8658067553) (lf 8658067553))) (node (node (lf 778255) (lf 1135024764781297750) (lf 778255) (lf 778255)) (node (lf 128106595147913) (lf 1008892086491807772) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 801715506838388744) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227955) (lf 15570108476) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1140924421) (lf 3408241) (lf 9003002007648207601732) (lf 1140924421)) (node (lf 11142328850567594819598) (lf 927820696129224720) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5704933397) (lf 1080959575597416494) (lf 5704933397) (lf 5704933397)) (node (lf 8255348851) (lf 990907373118521426) (lf 8255348851) (lf 8255348851))) (node (node (lf 10035172900632860393480) (lf 109964249595928) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 1008905279020367896) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 900822185693216826) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 101164465455116) (lf 16846119099) (lf 16846119099))) (node (node (lf 3825410057) (lf 1135007172595253302) (lf 3825410057) (lf 3825410057)) (node (lf 1728707) (lf 7600833263271384809500) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 1135030259721961548) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 8117513229723985657876) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 774698303697911824) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173398212802) (lf 8264952087519248678956) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943787) (lf 909804096918732812) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 129755928952906) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 9002920928561263624234) (lf 1138821)) (node (lf 1035927981531652258) (lf 8264843985735028801552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12322920488879339913230) (lf 94563637755948) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298240007368016167084) (lf 778300) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 16174653585) (lf 810733698323546136) (lf 16174653585) (lf 16174653585)) (node (lf 135804116164807) (lf 1080962874132234292) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528305913909) (lf 9002677715489687502856) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10134659219) (lf 138551552344088) (lf 10134659219) (lf 10134659219)) (node (lf 8120639541) (lf 963880277192015896) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057749) (lf 8043708267617806041160) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 909804095509331980) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129237020685) (lf 117660831105100) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768159698950) (lf 819740899725983772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906709733) (lf 117655797940308) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 120957688315946) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 8117450199120411656248) (lf 1409359877)) (node (lf 102816082665643) (lf 8855220860888101011472) (lf 102816082665643) (lf 102816082665643)) (node (lf 16174882961) (lf 8265105209906579554348) (lf 16174882961) (lf 16174882961)) (node (lf 16040943791) (lf 93464864194602) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000834017453136196747268) (lf 774708755769425936) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8929061901273753084066) (lf 94563100622872) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120885321) (lf 8265123228703135580212) (lf 8120885321) (lf 8120885321)) (node (lf 8121147479) (lf 8560036922513145774088) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980732527781374738436) (lf 819749701120606252) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 137451504287898) (lf 981897974504865816) (lf 137451504287898) (lf 137451504287898)) (node (lf 138553499295962) (lf 8855419050058031251528) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105595) (lf 8707809035685718540300) (lf 2105595) (lf 2105595))) (node (node (lf 990879889489084564) (lf 131954482479188) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259987013) (lf 8265069172313467502620) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1135024762164019286) (lf 16040911015) (lf 16040911015)) (node (lf 3375405) (lf 108863999754296) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 8707755023276515573828) (lf 9597689991)) (node (lf 1351139265865949226) (lf 8265042144118633463824) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 102158438020455122562727954) (lf 7600959373956556062766) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194345) (lf 990899676537126980) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301985295) (lf 85764256006168) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025331) (lf 981880382318559256) (lf 134702591025331) (lf 134702591025331)) (node (lf 12691900401952093700120) (lf 1008906378532192310) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 8389615707) (lf 9003056017858387312648) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 95668451344430) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 1008926169741606936) (lf 516151) (lf 516151)) (node (lf 17248821469) (lf 123151745450060) (lf 17248821469) (lf 17248821469)) (node (lf 17249050865) (lf 129752305074196) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319055) (lf 119857707155546) (lf 1319055) (lf 1319055)) (node (lf 1044945627757707400) (lf 6641611587432091074604) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992019110461640) (lf 945830694914506760) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506487) (lf 111063828348996) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4899086345) (lf 3506545) (lf 8707773038774536716358) (lf 4899086345)) (node (lf 11745419407) (lf 1008885487811330064) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158341) (lf 8855446057362144362542) (lf 64327135158341) (lf 64327135158341)) (node (lf 7718199347) (lf 1062970465587028060) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971768328) (lf 5637431320) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135802102669479) (lf 100060658843672) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 1135009369000869946) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084797) (lf 111060070252556) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107144219) (lf 963872585778118714) (lf 6107144219) (lf 6107144219)) (node (lf 97926090784102505085681668) (lf 774704905868115996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 963883575726997582) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 8707908119275567382548) (lf 3326221) (lf 3326221))) (node (node (lf 1319057) (lf 837748699420622864) (lf 1319057) (lf 1319057)) (node (lf 8634058124478159274122) (lf 7379517379178834346028) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 747678908379611156) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162439) (lf 134154512400466) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 7748542335944778924082) (lf 1138823)) (node (lf 3825524745) (lf 6641602564839673528336) (lf 3825524745) (lf 3825524745)) (node (lf 16040714439) (lf 94566053675052) (lf 16040714439) (lf 16040714439)) (node (lf 1135039063399366828) (lf 14093639762) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11476885643) (lf 3473789) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 927827290380009496) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951430) (lf 7896134304032744914996) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 112434528969722038816768052) (lf 101164197019656) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 109959216431128) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 963880277192114248) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054703836) (lf 7453367388276404027404) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127537679366701088780) (lf 13087211596) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023060679) (lf 7896107269240841109532) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 1135026961187029076) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 101167015591986) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 8117477220718175928376) (lf 4630683653)) (node (lf 129205167055019) (lf 810727103401459728) (lf 129205167055019) (lf 129205167055019)) (node (lf 131955221397648) (lf 8855446056262632734764) (lf 131955221397648) (lf 131955221397648)) (node (lf 8855513644349823500462) (lf 882803389875388466) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95118293082253) (lf 89619861962768) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 981879282806915096) (lf 1482805) (lf 1482805)) (node (lf 8120967253) (lf 9298167918430513791028) (lf 8120967253) (lf 8120967253)) (node (lf 16577880247) (lf 990866690986704904) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371656237060) (lf 94568939356204) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33539064504349) (lf 1135020364117164056) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553297944732) (lf 1080973869785677896) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056439) (lf 9003074034455920082956) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 981902377450422358) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 1008892084881096732) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 1080987063925211232) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522861) (lf 127555697705016) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 8707773037675025088580) (lf 11208351879)) (node (lf 15906218155) (lf 963849490866470928) (lf 15906218155) (lf 15906218155)) (node (lf 133605092909203) (lf 927837185985052718) (lf 133605092909203) (lf 133605092909203)) (node (lf 17248952557) (lf 945864779774967878) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222795) (lf 94568939094040) (lf 11745222795) (lf 11745222795)) (node (lf 134152768102578) (lf 1135002771930857496) (lf 134152768102578) (lf 134152768102578)) (node (lf 104576584825608357357961242) (lf 1080963973643927606) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 666609714691473420) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 1080962877555081268) (lf 14429642887) (lf 14429642887)) (node (lf 17181376672) (lf 1080987063388209176) (lf 17181376672) (lf 17181376672)) (node (lf 876645) (lf 981902372551442508) (lf 876645) (lf 876645)) (node (lf 2105585) (lf 7453286327881157722132) (lf 2105585) (lf 2105585))) (node (node (lf 1826971) (lf 123156242038880) (lf 1826971) (lf 1826971)) (node (lf 58829979623499) (lf 8264925065921484406828) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742795) (lf 666609717040283660) (lf 7315742795) (lf 7315742795)) (node (lf 3440955) (lf 129755526299716) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79174032212100) (lf 3195253) (lf 8707854105766852788298) (lf 79174032212100)) (node (lf 131403384971431) (lf 8265105194513416765456) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852499029) (lf 819754096281436212) (lf 7852499029) (lf 7852499029)) (node (lf 16443662547) (lf 630578718649188360) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940489) (lf 117653515821080) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 1080963973643681816) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1008908579166224442) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 129751768203276) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361547) (lf 1135009371618508858) (lf 10537361547) (lf 10537361547)) (node (lf 125907571875973) (lf 783712102706954268) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 113257751412814) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 11140562982) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 79170474541072) (lf 352291) (lf 352291)) (node (lf 59929625469003) (lf 819749698234925100) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 81370236289044) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 129757942218856) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 801731997163995174) (lf 155653)) (node (lf 1368103) (lf 79172890460176) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 7896107278036934131756) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824868412175078228012) (lf 990873288258060308) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1006739467) (lf 3375481) (lf 8707908153360427843666) (lf 1006739467)) (node (lf 11745468561) (lf 1008885489422041104) (lf 11745468561) (lf 11745468561)) (node (lf 64327672045637) (lf 900818889574252596) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 8559919828922833928200) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187977) (lf 123156241842200) (lf 1187977) (lf 1187977)) (node (lf 1107986125593821334) (lf 102260219002904) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51133398294605) (lf 981894675969966152) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067245805) (lf 8117315066942334484492) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627467) (lf 1008916278633300040) (lf 12550627467) (lf 12550627467)) (node (lf 125357547602052) (lf 810733700471226396) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876069) (lf 8265123242996786741326) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 127554489745446) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3293523) (lf 8560280139982768406578) (lf 1335435)) (node (lf 162734700691494) (lf 774698306382430224) (lf 162734700691494) (lf 162734700691494)) (node (lf 16174932169) (lf 9298086849239174463532) (lf 16174932169) (lf 16174932169)) (node (lf 7584210991) (lf 16375513183) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559947) (lf 3408255) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816619602099) (lf 1080949679992307736) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510272597) (lf 981883680853753908) (lf 6510272597) (lf 6510272597)) (node (lf 138554908754148) (lf 115457848393736) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7748434236364146507923) (lf 1008892084880695324) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 119852807847960) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 105181121531399715726983244) (lf 1135017065582329928) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1056863) (lf 9002893890470824935436) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230797) (lf 1080977173353726030) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489772093634) (lf 927827290380402716) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449927751) (lf 1135039055815114836) (lf 7449927751) (lf 7449927751)) (node (lf 3424553) (lf 115460666966066) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 909834881834975292) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 819734305072136208) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026200147) (lf 810743596075876398) (lf 63228026200147) (lf 63228026200147)) (node (lf 1657386792662171752) (lf 107758515421244) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 774704907479523466) (lf 963877532305375248) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64325524299827) (lf 810743593928343576) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120967241) (lf 8264979114614571089974) (lf 8120967241) (lf 8120967241)) (node (lf 8121147509) (lf 8707745983091911983112) (lf 8121147509) (lf 8121147509))) (node (node (lf 98966516703378) (lf 1008900885470511148) (lf 98966516703378) (lf 98966516703378)) (node (lf 33538661785629) (lf 8053751832) (lf 33538661785629) (lf 33538661785629)) (node (lf 778319) (lf 981897974504865868) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 9932603412) (lf 2105473) (lf 2105473))) (node (node (lf 778267) (lf 1080981571400237142) (lf 778267) (lf 778267)) (node (lf 13490512069) (lf 8265123215508996046876) (lf 13490512069) (lf 13490512069)) (node (lf 7584161865) (lf 666607518017028104) (lf 7584161865) (lf 7584161865)) (node (lf 3506479) (lf 13556596796) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3260781) (lf 9002956971651933814852) (lf 7305658333200028598407)) (node (lf 11142112669538808283150) (lf 927820693713305616) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6241820755) (lf 927837186387722286) (lf 6241820755) (lf 6241820755)) (node (lf 2105585) (lf 990902975072010314) (lf 2105585) (lf 2105585))) (node (node (lf 7600842263877932630150) (lf 107214597963800) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 98961684070424) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139083) (lf 1080963974181027894) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 91268860657676) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 1080963977066709046) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 138546787581976) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 1135026961187029068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 9002893894868871446548) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 1135039058432458864) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 810742496564248620) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 882782499154460684) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 115462277578826) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3440973) (lf 9003056034351061729318) (lf 286739)) (node (lf 6912663591) (lf 7379400270195359711248) (lf 6912663591) (lf 6912663591)) (node (lf 12249124504285601103884) (lf 900814491527741484) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104396091565) (lf 11409285162) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5033517067) (lf 3473785) (lf 9003056064037875679324) (lf 5033517067)) (node (lf 16174669969) (lf 1134986279257047056) (lf 16174669969) (lf 16174669969)) (node (lf 1761367) (lf 963869282075770932) (lf 1761367) (lf 1761367)) (node (lf 68727597867109) (lf 7231790284410349322248) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570207763) (lf 10939727896) (lf 5570207763) (lf 5570207763)) (node (lf 8120639543) (lf 109956263641112) (lf 8120639543) (lf 8120639543)) (node (lf 51133398229021) (lf 1135017065582264392) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719069) (lf 7231925394598193938444) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1286173) (lf 5637767203) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 810733702887145500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852630117) (lf 1135020364117508174) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 11408998442) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 1098979471933276216) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 783705505100316688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174932113) (lf 1080958476085788716) (lf 16174932113) (lf 16174932113)) (node (lf 16175194319) (lf 945847187588923430) (lf 16175194319) (lf 16175194319))) (node (node (lf 42334217707533) (lf 89619861536784) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816619585683) (lf 810742494416699416) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510272585) (lf 1135006070466052148) (lf 6510272585) (lf 6510272585)) (node (lf 1135041812513980596) (lf 134149546344456) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46731190542357) (lf 107212853674012) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260044443) (lf 138546787221528) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709890977949) (lf 963880279473832008) (lf 123709890977949) (lf 123709890977949)) (node (lf 974959) (lf 8707773006888699510796) (lf 974959) (lf 974959))) (node (node (lf 121506572181645) (lf 119859854393428) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 1080949679992700956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 1008923972329013334) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 134152364916786) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 1099005860212703292) (lf 2617319431)) (node (lf 59926403964941) (lf 7600959357463881646096) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020456222141603906) (lf 837765193303277614) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192107241) (lf 891820484734795844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140973575) (lf 89619862323216) (lf 1140973575) (lf 1140973575)) (node (lf 64325255864341) (lf 927837185984806936) (lf 64325255864341) (lf 64325255864341)) (node (lf 12691900407449786155080) (lf 9298059833138968330294) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 8121032761) (lf 8707773004689676255240) (lf 8121032761) (lf 8121032761))) (node (node (lf 1237015) (lf 1135001675037114412) (lf 1237015) (lf 1237015)) (node (lf 11658617006051033448476) (lf 1080981565829988376) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1827023) (lf 1135020364117164108) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 115458653700116) (lf 8658034801) (lf 8658034801))) (node (node (lf 86441664369572614215221262) (lf 1135024766928781398) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638012101) (lf 9298167905236374257692) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388489) (lf 882780300131205128) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359031) (lf 15838576700) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1677795333) (lf 3441009) (lf 8707908145663846449220) (lf 1677795333)) (node (lf 11745452199) (lf 9298086833846011674640) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 95665565368366) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679251) (lf 1044950569250971730) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224988445433233416) (lf 10939367448) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107957911) (lf 1080962874132037656) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 900822188109135930) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 9395732492) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84626873552489231146975240) (lf 102265520750650) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1613893) (lf 774704903452196892) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 131949449314380) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 8707809040083765051412) (lf 3318163) (lf 3318163))) (node (node (lf 10805813393) (lf 783705503086870544) (lf 10805813393) (lf 10805813393)) (node (lf 981897982089117834) (lf 8855247897879028072492) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250187) (lf 945832893937762316) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 134153975529546) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 8707908131370195288106) (lf 1204357)) (node (lf 1035923583015338118) (lf 702640714760290320) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 963864884029259820) (lf 13893198023) (lf 13893198023)) (node (lf 1080994218402152620) (lf 13154115652) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 1974417) (lf 837755296490422296) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 98964100186164) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329169461) (lf 91268592222216) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10403094675) (lf 774708756574732316) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 981894675969933336) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767837) (lf 8265069196502723313736) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975724) (lf 990868890009960460) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51131384569877) (lf 119857706909772) (lf 51131384569877) (lf 51131384569877)) (node (lf 118211393167559) (lf 900805692481929244) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443580645) (lf 1135024762163740756) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 127554758180906) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 8560172056890246201400) (lf 4630585349)) (node (lf 102815948431499) (lf 783705508053106704) (lf 102815948431499) (lf 102815948431499)) (node (lf 16175079569) (lf 963864886311043116) (lf 16175079569) (lf 16175079569)) (node (lf 16040911055) (lf 882798991828877354) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017453136398098436) (lf 810737552788455440) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8929043885775664726162) (lf 927836086473162776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839069209) (lf 981883682867068980) (lf 5839069209) (lf 5839069209)) (node (lf 8121147447) (lf 7231889363602151653384) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371656237074) (lf 837764099630121004) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 137451504222362) (lf 1008919572671741976) (lf 137451504222362) (lf 137451504222362)) (node (lf 123160135155868) (lf 981894677983346760) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105591) (lf 8560280119092047478796) (lf 2105591) (lf 2105591))) (node (node (lf 990879889489084556) (lf 13087211604) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 40136939708425) (lf 927827293198991388) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 8855446081551400173658) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 111063023042616) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 7748542345840383574084) (lf 10134560903)) (node (lf 1351139264859291660) (lf 9298059812248247402512) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 102158438020456222074355730) (lf 900815588623450158) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974511) (lf 1044942872669577284) (lf 1974511) (lf 1974511))) (node (node (lf 9731956875) (lf 89620666875928) (lf 9731956875) (lf 9731956875)) (node (lf 134702322573461) (lf 1008901980485435416) (lf 134702322573461) (lf 134702322573461)) (node (lf 1794139) (lf 1080963973643862070) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 9003074032256896827400) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 837768497676632116) (lf 12282159251) (lf 12282159251)) (node (lf 516143) (lf 1080983764853276696) (lf 516143) (lf 516143)) (node (lf 15101304993) (lf 131948912214092) (lf 15101304993) (lf 15101304993)) (node (lf 17249050849) (lf 134150351650836) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826977) (lf 119859854639194) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 7379481350381815316524) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 990866691188293640) (lf 128108541542600) (lf 128108541542600)) (node (lf 3522871) (lf 115461874925636) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4899151881) (lf 3539313) (lf 8707908146763358076998) (lf 4899151881)) (node (lf 16040452263) (lf 1080943082922999824) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 1008901982096457774) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395719213236274) (lf 1062977062656868447) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9731956877) (lf 10939432984) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669463) (lf 927841584031383576) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675162) (lf 1008908577555513402) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 115458116829196) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644179) (lf 1008908582051905594) (lf 3959644179) (lf 3959644179)) (node (lf 97926681079912863791333380) (lf 6641611578635998052380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 981897974504915022) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 93469628776486) (lf 3375377) (lf 3375377))) (node (node (lf 15100813457) (lf 900799095143333904) (lf 15100813457) (lf 15100813457)) (node (lf 51132458688581) (lf 819749695282135084) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 765693306889125908) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 127558113624156) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 8560199075189475590194) (lf 1204359)) (node (lf 7046897703) (lf 6715389541134645952528) (lf 7046897703) (lf 7046897703)) (node (lf 13893165199) (lf 1135001672419475500) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 14764728412) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3506557) (lf 13624369291) (lf 13624369291)) (node (lf 63225878437907) (lf 85767544340504) (lf 63225878437907) (lf 63225878437907)) (node (lf 999917328870719638) (lf 8265069185507607035956) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676543674628493180980) (lf 9127297032) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161207443) (lf 89620667269148) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 1135017065582231576) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556749) (lf 981894675970031688) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153060609204256988) (lf 7748515293456293724172) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85837127663781805736280084) (lf 138549404860492) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118210990497927) (lf 8043681221830785957916) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 1080987063388209236) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 11945869362) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 8707773031077955321912) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 7896017190651223769104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131956429406352) (lf 1008900882584829996) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974385) (lf 1062947375842844722) (lf 1974385) (lf 1974385))) (node (node (lf 95118293049477) (lf 927831143100301328) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538930286643) (lf 1008900880973791256) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510256153) (lf 1080962874669400116) (lf 6510256153) (lf 6510256153)) (node (lf 16577781975) (lf 1044909887320457224) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 927836092177694764) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723570860085) (lf 117653516222488) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553499295900) (lf 9298239987019668127816) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056431) (lf 91269397528596) (lf 2056431) (lf 2056431))) (node (node (lf 270351) (lf 981902379597906006) (lf 270351) (lf 270351)) (node (lf 7047028805) (lf 1080949679992766492) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 9298240000213807661152) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 129754720993336) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 9002920942854914785348) (lf 13355835527)) (node (lf 130303739125901) (lf 1008885487811264528) (lf 130303739125901) (lf 130303739125901)) (node (lf 1089990970954113218) (lf 95663149383726) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 17248952557) (lf 990900776048754758) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706443) (lf 107213926793240) (lf 13892706443) (lf 13892706443)) (node (lf 134152566751380) (lf 819754091852234776) (lf 134152566751380) (lf 134152566751380)) (node (lf 104576584825608357357895706) (lf 100063611879478) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 7231790286609372577804) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 1135006073083625524) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 123153356161048) (lf 565315) (lf 565315)) (node (lf 942181) (lf 1008923970718318668) (lf 942181) (lf 942181)) (node (lf 2105569) (lf 7453367392674450538516) (lf 2105569) (lf 2105569))) (node (node (lf 1237135) (lf 123158389522528) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 783720901215895596) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742763) (lf 9396019212) (lf 7315742763) (lf 7315742763)) (node (lf 3178813) (lf 134153572876356) (lf 3178813) (lf 3178813)))) (node (node (node (lf 900799099506311300) (lf 3277173) (lf 8707908148962381332554) (lf 900799099506311300)) (node (lf 131403384971407) (lf 963849493148254224) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241820693) (lf 837768494790950964) (lf 6241820693) (lf 6241820693)) (node (lf 16443662515) (lf 7231754255613330292744) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940489) (lf 117658683621400) (lf 9731940489) (lf 9731940489)) (node (lf 828762948696850582) (lf 100063611633688) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555817045) (lf 1080966173204283450) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 134149814779916) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550643867) (lf 109962102145096) (lf 12550643867) (lf 12550643867)) (node (lf 125357748953282) (lf 8264925057125391384604) (lf 125357748953282) (lf 125357748953282)) (node (lf 1925283) (lf 1135020364117213262) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 107763280150566) (lf 3490065) (lf 3490065))) (node (node (lf 417827) (lf 963849490866044944) (lf 417827) (lf 417827)) (node (lf 51132458688525) (lf 837764094328520748) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930605) (lf 882786897200971796) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342663) (lf 134155988795496) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90119) (lf 3293515) (lf 8560090982201348735014) (lf 90119)) (node (lf 3691372583) (lf 1134986279256260624) (lf 3691372583) (lf 3691372583)) (node (lf 59929625468941) (lf 8043681230626878980140) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091627) (lf 1044916484390510612) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1812045835) (lf 3408249) (lf 9003056058540317540434) (lf 1812045835)) (node (lf 16174669997) (lf 9298167898639304491024) (lf 16174669997) (lf 16174669997)) (node (lf 51132995510293) (lf 9298059832039456702516) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 8707493781512778776584) (lf 16309182643) (lf 16309182643))) (node (node (lf 1319057) (lf 123158389325848) (lf 1319057) (lf 1319057)) (node (lf 1515577) (lf 1008908577555300376) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 1008916274136842312) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 765688906493804556) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 109964249989192) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 7896017197248293535772) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 8855446074954330406990) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 129753513033766) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597579) (lf 3342675) (lf 9003001997752602951730) (lf 1597579)) (node (lf 162734700691464) (lf 8264916043329066860560) (lf 162734700691464) (lf 162734700691464)) (node (lf 13893181585) (lf 963864884029325356) (lf 13893181585) (lf 13893181585)) (node (lf 7449731119) (lf 801731999512805414) (lf 7449731119) (lf 7449731119))) (node (node (lf 42332338626571) (lf 3473791) (lf 42332338626571) (lf 42332338626571)) (node (lf 100617462112403) (lf 85769960259608) (lf 100617462112403) (lf 100617462112403)) (node (lf 5839167561) (lf 1008905279020630068) (lf 5839167561) (lf 5839167561)) (node (lf 1135041812513980596) (lf 120955406614536) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1220629) (lf 1008895937198424092) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 123151745384472) (lf 102816351084699) (lf 102816351084699)) (node (lf 105180088500219139439820828) (lf 8043744296414825070664) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1007735) (lf 7748542315054057996300) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 113262784872526) (lf 88521223348365) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 85767544733724) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 138546787582036) (lf 6912794663) (lf 6912794663)) (node (lf 3506473) (lf 120958225186866) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 1062957271447273532) (lf 13221666949)) (node (lf 1417261) (lf 9297978747454954586128) (lf 1417261) (lf 1417261)) (node (lf 50033483997203) (lf 8264952088618760306734) (lf 50033483997203) (lf 50033483997203)) (node (lf 1657395039200723052) (lf 111057050353724) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 774704907278172292) (lf 981874338628845584) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987412501) (lf 819750793317302296) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510157849) (lf 900819986133090358) (lf 6510157849) (lf 6510157849)) (node (lf 8658034805) (lf 9002893888271801679880) (lf 8658034805) (lf 8658034805))) (node (node (lf 98966046916740) (lf 1008913530458210348) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570810925) (lf 138546787287064) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843423) (lf 1008919572671742028) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 107762072190996) (lf 8658067577) (lf 8658067577))) (node (node (lf 188431) (lf 117658683899990) (lf 188431) (lf 188431)) (node (lf 15638012103) (lf 9298140883638609985564) (lf 15638012103) (lf 15638012103)) (node (lf 8121032777) (lf 9127583752) (lf 8121032777) (lf 8121032777)) (node (lf 3522863) (lf 14093533244) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3285391) (lf 8560280149878373056580) (lf 1122313)) (node (lf 11142328850567594852390) (lf 7896134284241535614992) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5704933445) (lf 927837188803641390) (lf 5704933445) (lf 5704933445)) (node (lf 1990771) (lf 1044946171204460618) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 102265520603160) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 963869282075574296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 1135007169977974838) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 93467883945996) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677893641) (lf 100066497855542) (lf 1677893641) (lf 1677893641)) (node (lf 1630403) (lf 6641602571436743295004) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1080987063388209228) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 7748542319452104507412) (lf 3260675) (lf 3260675))) (node (node (lf 2214797329) (lf 138551552344184) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 7896017206044386557996) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 891789698409218060) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 120959835799626) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 7453367404769078444074) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 702640711807500304) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 9298059827641410191404) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 12348547128) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9597722763) (lf 3506553) (lf 9003074078436385194076) (lf 9597722763)) (node (lf 1417361) (lf 774704900767711256) (lf 1417361) (lf 1417361)) (node (lf 5839151175) (lf 981883680853688372) (lf 5839151175) (lf 5839151175)) (node (lf 68727597867093) (lf 7748299118475156291592) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570453523) (lf 13087211544) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 927851479636181016) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 927851480038883400) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653533) (lf 8707691942095406694412) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 33537051025421) (lf 10939433036) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217785703672605851654) (lf 9297969746852769595420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 1008923970718318676) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 107763548586026) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3473751) (lf 7305793459875714990136) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 783705505637187600) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16175079625) (lf 94566053740588) (lf 16175079625) (lf 16175079625)) (node (lf 16175194287) (lf 990883183862710310) (lf 16175194287) (lf 16175194287))) (node (node (lf 42334217805837) (lf 107212047581200) (lf 42334217805837) (lf 42334217805837)) (node (lf 133603213631667) (lf 819749693805658136) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120967255) (lf 8265105214304626065460) (lf 8120967255) (lf 8120967255)) (node (lf 138554908639412) (lf 6272640657369000624136) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 46732801155093) (lf 1134996726765027356) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816283967642) (lf 113255335444504) (lf 102816283967642) (lf 102816283967642)) (node (lf 139103053766813) (lf 9298122893429356281928) (lf 139103053766813) (lf 139103053766813)) (node (lf 909407) (lf 9002920912068589207564) (lf 909407) (lf 909407))) (node (node (lf 720662262378037388) (lf 123158389325908) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1646665) (lf 85769960652828) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 9298167937122211463254) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 12348522552) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 1099008059235991612) (lf 4764803079)) (node (lf 59927477723149) (lf 900799095949033488) (lf 59927477723149) (lf 59927477723149)) (node (lf 102157552558725185994768402) (lf 8264979110216524578862) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194349) (lf 909834883244310596) (lf 16175194349) (lf 16175194349))) (node (node (lf 3154255887) (lf 107212048367632) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299797) (lf 95663149137944) (lf 64325524299797) (lf 64325524299797)) (node (lf 12691792315561036808216) (lf 927841584031563830) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 113643749955258445950943288) (lf 9002956938666584981512) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691192343) (lf 95668451049518) (lf 3691192343) (lf 3691192343)) (node (lf 11658900734477227950124) (lf 117655797940248) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1843297) (lf 117653516222540) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 120956211920916) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319067) (lf 1080983768276009050) (lf 1319067) (lf 1319067)) (node (lf 13490495625) (lf 1080949680529866780) (lf 13490495625) (lf 13490495625)) (node (lf 1080992019110461640) (lf 891787499385962504) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424567) (lf 16375513148) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1677860873) (lf 3457393) (lf 9003056050843736145988) (lf 1677860873)) (node (lf 11745452175) (lf 963849490866536464) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045651) (lf 8265105211006091182126) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679219) (lf 1062964968028889170) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784716) (lf 13086851096) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135802102669491) (lf 98964099989528) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407790235) (lf 927843783054819386) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 107761535320076) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 102265520816186) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 8264916049926136627228) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 1135039055815114828) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 9002956945263654748180) (lf 3326211) (lf 3326211))) (node (node (lf 1319069) (lf 810727101253746704) (lf 1319069) (lf 1319069)) (node (lf 1053955576127045770) (lf 810742498980167724) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250155) (lf 1044912086343999500) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 127557442535506) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 8707746006181656166450) (lf 1335429)) (node (lf 1035927981061849222) (lf 9297861653864642740240) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 1008900880974053420) (lf 16040714443) (lf 16040714443)) (node (lf 1135039063399415980) (lf 13288333382) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 131953073684624) (lf 900805692213133336) (lf 131953073684624) (lf 131953073684624)) (node (lf 135804116164759) (lf 1135006070465986612) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434676557187077582389332) (lf 93467615510536) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013707411) (lf 810737553593761820) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 1008916274136809496) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057741) (lf 927851482454802504) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606975708) (lf 1044912086343712780) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51131384569869) (lf 131952334995532) (lf 51131384569869) (lf 51131384569869)) (node (lf 127007486189767) (lf 7600959364060951412764) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241477) (lf 1008926169741606996) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 129753781469226) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3342681) (lf 8707746009480191049784) (lf 1409392645)) (node (lf 129205167038635) (lf 7379508356586416799760) (lf 129205167038635) (lf 129205167038635)) (node (lf 131956429406408) (lf 9298122878036193493036) (lf 131956429406408) (lf 131956429406408)) (node (lf 16040911023) (lf 891806191083634730) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 819744752043212816) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061900174174208146) (lf 94563637493784) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120885273) (lf 8855446060660679245876) (lf 8120885273) (lf 8120885273)) (node (lf 7986667575) (lf 8560054936911655288840) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840614172431630340) (lf 900814494413422636) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1126002723126591642) (lf 1080977167783411736) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135030266232520860) (lf 1008916275747618888) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 8707854071681992327180) (lf 2105583) (lf 2105583))) (node (node (lf 990878240020267148) (lf 138549404860500) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7047028807) (lf 963856087936303132) (lf 7047028807) (lf 7047028807)) (node (lf 16577781927) (lf 1008926171352268890) (lf 16577781927) (lf 16577781927)) (node (lf 3440941) (lf 115461069619256) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 8117477227315245695044) (lf 11208302727)) (node (lf 1351139265865949196) (lf 927820693310636048) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 133605361377491) (lf 900815591039369262) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175177961) (lf 1062957271447494724) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956871) (lf 107212852920344) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025301) (lf 1080959575597105176) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278219) (lf 100063611813942) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 81373255860236) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642899) (lf 963869287243235380) (lf 14429642899) (lf 14429642899)) (node (lf 1515681) (lf 119854821228568) (lf 1515681) (lf 1515681)) (node (lf 1153045214564941984) (lf 8053751884) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105597) (lf 8707610881700160389140) (lf 2105597) (lf 2105597))) (node (node (lf 1269911) (lf 1135026965952036954) (lf 1269911) (lf 1269911)) (node (lf 50033081294923) (lf 783720898263105580) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957033582792) (lf 1044909887320743944) (lf 131957033582792) (lf 131957033582792)) (node (lf 3359035) (lf 120959433146436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760533807327459983364) (lf 3424627) (lf 8707809069770579001418) (lf 79791760533807327459983364)) (node (lf 16040452239) (lf 79172890951696) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158293) (lf 1080959576134516782) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 5460866824533992112136) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956873) (lf 5637693464) (lf 9731956873) (lf 9731956873)) (node (lf 100617327796375) (lf 100061195714584) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1080966172667183162) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 120955675049996) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 1080966176089964602) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115941660810297348) (lf 7379481341585722294300) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1008919572671791182) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 97867675353126) (lf 3408145) (lf 3408145))) (node (node (lf 1843361) (lf 79169937670160) (lf 1843361) (lf 1843361)) (node (lf 59928551710789) (lf 819749695819005996) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930667) (lf 801722103908155412) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227975) (lf 129757136912476) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3195219) (lf 9002920932959310135346) (lf 1335431)) (node (lf 7046750217) (lf 7379472327789397770256) (lf 7046750217) (lf 7046750217)) (node (lf 16040714383) (lf 927836086876094508) (lf 16040714383) (lf 16040714383)) (node (lf 7584211051) (lf 15570108511) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 92484965266054652776169490) (lf 963856087935844376) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1108007568553951382) (lf 927840487338524724) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434676557187076642734132) (lf 107761266884616) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013756563) (lf 107212853379100) (lf 12013756563) (lf 12013756563)) (node (lf 33539064422427) (lf 113254932774936) (lf 33539064422427) (lf 33539064422427)) (node (lf 51132995575837) (lf 1008916274136907848) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056891) (lf 8117450174931155845132) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280076) (lf 113262784577614) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 8265042150715703230492) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099008067021611204) (lf 123153356161108) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490079) (lf 107764085456946) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3178845) (lf 8707854095871248138296) (lf 10000343173)) (node (lf 8633913991695816810658) (lf 8264952072126085890064) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131956429357200) (lf 9298167914032467279916) (lf 131956429357200) (lf 131956429357200)) (node (lf 70926084186217) (lf 909828286174543928) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 6346382602072256233604) (lf 89619862028304) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31339638579221) (lf 1080958476085461016) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120868937) (lf 9298239976024551850036) (lf 8120868937) (lf 8120868937)) (node (lf 16577781943) (lf 1062924286098374664) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626117) (lf 94568939421740) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064438813) (lf 119852807913496) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 1135017065582624840) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 93468420816916) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 1008923975214694486) (lf 778273) (lf 778273)) (node (lf 4899512329) (lf 85769960718364) (lf 4899512329) (lf 4899512329)) (node (lf 7584161895) (lf 1135030259722158176) (lf 7584161895) (lf 7584161895)) (node (lf 3408175) (lf 134152767569976) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 8117513256112264724548) (lf 11208417415)) (node (lf 15906218125) (lf 1080943082922934288) (lf 15906218125) (lf 15906218125)) (node (lf 981902380672499858) (lf 1008901980485681198) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974509) (lf 1044943972181205062) (lf 1974509) (lf 1974509))) (node (node (lf 11745222791) (lf 95668450738200) (lf 11745222791) (lf 11745222791)) (node (lf 134152768102548) (lf 900818886352863256) (lf 134152768102548) (lf 134152768102548)) (node (lf 121510733439179) (lf 8265123229802647207990) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 7453151215494289850380) (lf 16980599003) (lf 16980599003))) (node (node (lf 963870385950048390) (lf 837769597188259894) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 1135030259721961496) (lf 581699) (lf 581699)) (node (lf 942183) (lf 117655797940300) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 7748515297854340235284) (lf 3162371) (lf 3162371))) (node (node (lf 999887088542466190) (lf 1135030262339436640) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 99739700883462732043010058) (lf 6862999537914772619308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181262891) (lf 765688908842614796) (lf 7181262891) (lf 7181262891)) (node (lf 3277117) (lf 127556637229126) (lf 3277117) (lf 3277117)))) (node (node (node (lf 900799099506311300) (lf 3309941) (lf 9003074068540780544074) (lf 900799099506311300)) (node (lf 131403384938639) (lf 8265123208911926280208) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433477) (lf 900818886621462580) (lf 7852433477) (lf 7852433477)) (node (lf 16577880275) (lf 7305541231908302716936) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715085) (lf 117660831105048) (lf 10805715085) (lf 10805715085)) (node (lf 1107986675685277862) (lf 1135007169977434136) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555817037) (lf 927851479636213832) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658288700) (lf 747674507984289804) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 109962102210632) (lf 14698127515) (lf 14698127515)) (node (lf 109964384813188) (lf 783712105122873372) (lf 109964384813188) (lf 109964384813188)) (node (lf 1990851) (lf 8043744299713359953998) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 111061815083046) (lf 3522833) (lf 3522833))) (node (node (lf 1368227) (lf 981863889643962384) (lf 1368227) (lf 1368227)) (node (lf 59928551710733) (lf 900814488574951468) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 891794096455729172) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162443) (lf 134156257230956) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p33334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152c24f42b984060ae2159c20305650ade10182b6848b080412243ad86ce0eb21d4c36707510e961b383a4874f0d9c1d343ef86d20fba1f8c36907e1118e1b584628937152c24d449d8a9612722abc5470aad13e62a484f889eb152427a44f38a9213ca27bc54909ed42761b4909ca3430d9c8d051638402458a86ec54b21b9440e1019102900f011440350d983fe43628e0c0470f95050601f9177028146fe02d911e8f1b222c3c651bda156085c2d783d2842b16e410a47998f3207328ddc03b06ed04e609c9153a2a60dda8dcc5950ba246de2b986a68f4b222c3d247cf91161f3a8dac17d035d46ce34d91b186ee1fbe3f7887ea35f042c8c251ad84de025c12051ab835e05fc29951a98f0a21fa8d3c05b01be447a8d2c1870295468e02b806307a509fe3a1827f03bd468603185b90759467e10186e10db60ae206fc0df01b600b21bbc35d06ed4676234848308fe3d7a8cdc6df0a5e1c5a230c36b08c146660b8819ca32f11dc82f51958b2617523cac7e50f29464e0bb86d90886136a8c8c6e106610e0e02083829d2316bc2ea4e8b898612ec2548b4a9d0718ac31485829113222c4444e77817606da0cace8b1d0606540cb8e769d073a440c88e829d7716bc2e84e8b9d1639ec0c98ebaa31f015c01f807aa31b09b411f518b954e2c2419f8ac09e5f0fdc2028f2ea3133d942359064a30f3dc48358475210546161ae803b026e454c1bb44618d0e048c2305183968a01bc53b5181a3022f2c2888baea303145428f8d68a2ff0da42f885828107010c12c8082a2fb2d740378a848f631f8c3d8517b8232118a8bcc03f028645de00e807aa2eb015c10b51738b6e16cc3a1517186d60464230516f8dc20cca8b6c75706b545ae1b58460a19319243ded0c90f7945a6067826aa2cf1b8419a516582fa06d28b1c5f1013e090a8b0c531087d457e3a386910dfd3cde31b86330b050dce1ae83729e53292c5ca80a917fd3c8e2658d289e3f12dc25884b51a6d3c6e78d8f231e3e0fdc79b4f239e363ca41fa8f229e5b0f042c583769e530fec78dcf2d1e52100478d515d8e921bfa834c3fd07f241a28adc03922ad45660fd808d045d455e2c783788fdf21143f74785908a1e128aac6610ca61d0a8a9c7f10f0f1f8c3c351518ae215cc37650ab8b7242aa8a7c131033945363ae81f706b5452e3ab8718a29318941aa80cf04d1451e3a486d30bf6142c3808647228b225c44c886aa28718942fe8646a28314fc3a885508e3b02ec05c871d00b600b289fc58d0dee1812150c66f0906042c09b82a10f921e0a89ec167090604da89dc2810132038c1f75139811a08b23e4c8910f9144de89b85fd0bfe35aa89bcc170bf630fa89acfdb0b1a3f72173c35305cd44ce01a8374842b07fc0318275042944c617590aaa25f12942588b46a25b02541f6512b82fe05ec1f651298a96186c016817903bd449e45187bca24b2124891c8990f1d441e35a9106a243432440940c98dba1b6c2c140c5818a004c064511f83fe085288ec09507dd42ae0ff90aaa23717b41f783eb004a1b8c2c151198b2a174288bc1c301dd445636f852f0e31444e0b984dca2231894324510f8c4a081c135510d812a0fc2885c52f0e3544262c985e50c29213e428884ea20f0d4c103862504d6071c17451058a921bac3a14381808e0e02881c68702460ad20dcc6770d5506de0db81cf037143d62b290f50c0944062d38051072143fe1e8807ea1fb00f407e80c0a1f71b843a150f98dea101c30250f78ec21f9a87ac86111222152876c03d21d943ce082807aa1e303f403d50ef817e06840d381dea1db03f406150eb86ea18143f588639106218a872c6f70d391eae87287aaa1c300f487047698ed221f434e50e98d82057418050e7820a01fa3ffc7ff21cb22443f350e38036004c03f50e181fa01f21c2c57f0ad60e1286fc477021a04e286ec6c102ba127a86dc0450701052e36f84f4828b052c00a81448107024c05f40818106004404050d586d2435286cc5af05e2017c10b50d7a19e050286ac5f1013e0fba869c6e906614346049826d0481433e08a811303bd433624c86c2a12f153431c84209f27092c7c9471d8342069c05c81df0226425a38dc71b0e661c7284bc1ff018200b40d081a7212d429610182d521491fee42287faa1971cc432488a12193228c43447f391221ffa3b0c7610fe5431e08b8146a18b22443d550c384963f02860c59b070942fe3fa880090471da4411485d8b460e3a3b2c76510b942f608c8142a177008c0a147f58eca1fd21bfc36506fd42e61b28382a16f0d941c248078b2e0d941e683808f970d942ce83848edb1db440347ad8f96220c3d650b583d214fc0378551216703cc858c84d0ef721c43bd461b82ae056c01646178c3615a430b415582b2055401650af8dbe05fc27a50ad8c0202b420550ab80c6085a44ac7d711462252854c09704de0912357c2d1022e0ad2354c6af0ad61aa2853c4bd097612945a750a5822e19f415a50a383a2075c0da50a1965635a42588d5ea13b05ec0bf83f0a08b1014822509b83a607640da42c1a13642741608fcea137426c16582bd1f59427e399817d06650b061608f9ca13b3ebc84dcfbf058a3e6a84cc73900b6425e02f81dea12b01141c2509380860522848d091212600c476b50939d12424601980371cf1) (ReplayFast.packedGroup 6 0x327c3ba862301a2204c44f51d783c6171403986452286475a78ac0ef22ae1df43118873193e191421185c519091e4619f87911e2932ae6248cbd14822e3464a92271982487c8a6830703c602ac06780ef0eea18943bb912310261de43d28aef00de32ac64285c5044d32ae2118c9f1956227c0968c7d02e2066a913ccbd14822e3464a80ab03c61d242fd922318920a0c64a8cbd0bf61bbc5208b8d01562fbc0628617244b0d2c78c5223819e18948ab5221a39e03ba90fca41171a32540558cb90a32487c65e86650caa078c145829118922fbc06780ef0eea1dec893884d24321544660872304d2220c114822b040e31f463d86e122ce0cc40e781db22da0bbc3a1521f815614643a890b515dd487606780eea4371cfc14052198a361d2c2a85217909a21bc3bd8847224e033c31291111106087c07852158daa0c92909c5e7047d48462ce90b8a3c710c42158c8523c6327a038c07101e1483e8f48c94913f1b8444f520d808a0dfa44fc41107aa0f5c65a852b113d482e8938774a4131b641eb84dca40f0554181520581a6104a901d14301dd480628d9124a3ff1bac27c512583ca02a48e19125109a070c3bd80eea3fb14f427b51e58c4647928fdc043018147ae2fd87490a4605cc36983d70e0247ac26e489f831213da3ccd1230f311e563ca889ea3f3015c88f51f78b360df289ec77d0f2644f407451f582fe13da8f9c623082147c636984dca3d71f8c44e512583ca449241bc787106d476e3a491eb2385228e36a88a30c4a08ac43491270fae476c13451efa24e09a28f6c1890dd613da325c73f0941191632587230c8947ae424884d10ee21bc38087290c8d47a62888caaa24b470c892819ea3cf213c3e251e581a210428f1c6230712104a3c8c1e30a56325465a80ab02e6067c3c8877b237a321403980f2a37b108c8de80eea3c3147c65551df815e17fc12b478ba2461e2a8eec4b91955476e0e18324a3b3463403f51d781e602ac64a51d58c4619228e9c55123a3213c43951cf90261dd28e6c1050101472e313826a8f531ea443a51c981e2450c32451c790461fb28dec0d1193d46ce4278550a34f05fc65a519380de02a407950b383d602b48598550a31b014c02a81de8ed71dac3ce51898b26174288bd117033d45a62528caaa2b742cc8e1515781de191c8a1c77f10e944f60e1819ea27700f405f9139803601ea899c5912365446e1ca84a0a2271b4c428510781a203c287cc1230d0e0ada877c011003a052238ec0430e3943ae02190eea1a30d74875506983fe46f2150c1fd05413cb61b4913a91570c3488348a983fe469a453d19d23112296019913c91471d248a148a18b1a43e244cc5412325225e1ff9068912710148ad4891806a3cb2445c1ff2319220e1aa916890fb0d748ab487186ba44ca42ec5df227121462a09112908b0d7c42e483d86d2446a3f2c20121a10a7e0fe829e84d30d54134422f83f608ba118c1fb046108b60fd822c87cb0d841f245518a7e15421c5c35f07150e461af839085d30d4c174426b86aa09aa132c35504c90f861b083e085cb0d4c17242e386a60b8a133c35504cd0a8e0fe82a286eb0d741ba437186ba0dc21bcc35d06f111461b18450871b0d7c1c6438f86be0e3a1c9c35f072511361b1844c88ab0d8c22a444f86c6113a26ec54109b910462a2841089b3150426c47978fca1e5a088c7e502211f563f287d48f8f1f943e347bb8fca1eea3d4c7e50f511dfe3f2877e839b21440e6479390a21e4a407c851101d206642888188fc7214441e477d90a21df2007c7e3001d1f863f187e08ee71f8c3b947718fc61dc23b5c8450ed52096422882490df21c4437481790e2205a3e1c8710f8519d64458674905b222c41648779132225a41dc8991075202e44c880a8fb322643ec47b591321ed23d0c8a30f411dbe451876e9073228c41c4829914620a2409c8a310251f5e45187d68f9b228c3e6486790ce21f2421c867108520d643388348fbf219c3ef484191062102401c883100520ce44988328f3f22443cf475f91221d7a40ec89110391cc6453873090b322ac3984857914a1cc242ac8a90e611e8645087308ceb21dc33a456590ae15923cfc8550ac91e7642c8564839b1e7c0e6479b8f3a07323cbc7a103991e063cd81cc8edf1e5c0e641118f020442007c76f001d1dae3b5800e8ecf1d9c00747638ec6003a3afc75f001d1e3e0f2853f0aa2212444c878f02e2067444b86d50dfe211c45187d7058e0c8a8e2c047216d0c8e1a88322864b0d4419244db8a82136a248c5430921104e2a2841287bf0d841ef43e386c20f8a1eec36107b9114e1b18452a35b08048d650c186ca43028d2c54923490e0e1b28382829715240a5517583fe45d284ac365212945fe100917ea2f70dac8bd51318b7244c28e1c1eb228145662ef9158a2570da4895512d86d244b2886c369221944761b4911ca2030d7c8804385808a0e121c0c3650701436e1b290daa15f14bc85744218a9a108211ec201047909061008240847f080411f44f18a9213c21bec36506f90fce1b483f287db0da41f643eb86d20faa357c2030d5d11761b5845c842f07fc10b421383fe084a10cc1ff0431090e1008242a153080485442b184060ac215ac2030569117e1b5845e842307fc10843ab86ce0eaa251c54b094512862a584a0893f)) (q (ReplayFast.packedGroup 6 0x4c2e20a809509be0fb2984c569260f15e4352530584be030a981c3c70b9d4c0600d80c2a5ff15cc2b585d4a57b00f495e52fd802a008c06050e588ee19b487252fb8526174a97cc5fb22ad4bde1de8376a5eb016403e52f3802a008c978c10301814bbe3e787789143177445052eda17e0f82975c67b22d54ba62bc82448f031f3c3c052e78ae21842972c5990d4a4b8e2bc8610a5c3045c15c52dfa5221ef444152dd8bca447296dc5990e221a9296cc5790d4d4b5e008801d028d4b5600e8218a5a717c404f8244a4e717743cf50a1a14235749398b22a5a3005485b50a1891a428425784b7164d4b3e2b883eea587042c16392c3259b46a445252c38b120b1c96152cb8722157c22852c988a24b1e41187f894f712dc2648a7aa58b29f450284b115091d8e3fa8762a58719bc95752c18b72018c10c52bf8bca443295ec07d2577006c06052b98b460e2a95bc4df22194ad604580b2a567196430b52b18b3a0e0e1e78382a55f1b24241869aa55b167484a52ab879a0df2954c67b0d494a9e2cb837ca54b048c34382b890b3179430847c78c4a099c3e38858a5471ad493d874d24294a860d69092a53f024c11e529d8776168c94dc04f07214a662d683aaa52f165c8e252958cf645ea949c05704214a46312864688b715cc1d4845b094548ae342922a8e031b54380528f8b3a436a946c5c10c8948b6069922ca517062437584f4a513035406b802c864705c436a8322a50f1afc18252858e9614042a8528383e2155a940c1eb148149fe35b815305d11f6e3e787daa4fb13242588db2854f055401682a7060144de31186469e473c8c89b8c3aa4f70c3c0a786b505d13c8e89b8dbd0c02359a78fc4b70986363a5a5cf1f16ba2c5c2598b4a9e3f3c7c7918daca4ef30f460484cb157949a69348b4509722c6a93ad27524ed47562e191d4a4eb131c93a527982ba128a93bd2771a5a13245895277895e12c458d5275898a12b45a7507b82f206ba82bcf1b112e415c202907aa4e71324850411d824204740ef52718bfe17ec621526f958617ec55f526d8bfe2d8a935c4c7097a348a934c4c509762c42933c3cf1971499601f8142a4c705f40ef526182fa0cd292fc09324bb179c120525b82fa45ba92cc67d0d55495e0ec91ad066948e60f18749015610ca2ecc7a12471175e2eb85670bb1445e0f1877d0f26445a92ad0b101dd227e3a881eb113d494e01e80bea4a31e043c6816ca49f1664353524d83820c9290cc1e52431492e3698700a49300fc03e5247902e2132922c15d0941488628991daa42b1f5442c44f386d60da427951e982fa06ca8f1c74903c617f440dc0a922ad1e5e3cb881aa3bb473c07851db8bfa476a3c7c51b0f1d05d60ba8322a37b1dcc3f85169808a430211bc6e9046e0cd278ac03f197b463403d4cb980820dfa3c5c5b50755066e3c5819a996b05fc29681b49963090464fc5690af21aaa64ad2210821321636e824298fb16543554c7b90de1912624c83b10912fbe0f3806f01e1290606880ee913f188c0689156886717ec91143898712227c2198c85086a477465c489f8712227c64a842b193e10c464281f50a8e32f414480f9051e31245f7835501a617142ff864510e621a440c912723c648bc8879229196232d463d822b02ba31f40c481de8f2305c43c8489f9972290444f4b8d8c4a443c3de8646913f325465e889f19712bbe0bc817b0059227e3a8838903e62bbc5c6810305120a3c6248bef0c4a17fc3238873109e154427d84ff113d2bbe3a885190aa221344378289051e31245f786250bfe191a520c1e915dd1e461a19214871329048b487910cca19542178429192a321464f80d105220e245f7877500e602b407643899026449c1458c490c4e48a41c4826a998305fc0da4791948247a48b48f150e8a1e440f88cbd0e92330429885569e2b325465e9169148246f45f780ad0bfe3c540688c9f0846490464252438cf645c2920c5c500e619148a180f29e2b290465e8c95237a2fbc05685ff1e2a45a28ded1bd0506312217bc1df05ee0a0291fc77b0f3548f641d8814a37b32f43128a41019e32543c8916903e21d748de8c850846327c2ab86250a5a14c465a8cc1245e17ec409923990d2191a8f4c1e715dd46f62e28073239145a63c88a41197245a4332865f23d22fbc64a80ad247246f40f580cf01de1dd43bd9127109a1544391874b04d23304114822b18fa48ee0be9166a473145c27f8cc1222a32d2907c249209547a614891699972483c21e843f052e038c31c8c9517de32f48f485ff148202b48e188491016102c1ea8421072a45a4658521f8c4a033c423884d224e1dec4379149243e03ba907c283241d48de39a873b0e31483e6248cb9197a1d4452081eb242e483c8e15235a42e470a919c119028d48c635c8742a45f0f5c916c627082148ae3408742a453189c134522783de459290fc24d0c8d478601c80b2a3af17bc12251a78dd20cd244fd1a703691e465208b8d192a487c3c886650caa10bc2148c85193e227c8dec28b1891227e0f180ab01a203bc3ba8813224e189c44182690713104c208838907ae32c444f8cb499571b7c2958718913f0a445f78207045631ec63e86c122091e465c68c9523c232f49138cc11956487c5208b8d192a02ac0f1828317de03142ff879118fa475c6428423237a) (q (ReplayFast.packedGroup 6 0xefc7e853e780663a7a9f2c4c515614f8e5f885fb17c14f8608b82b4a7bf40a444653dd87760f0482953db825e2db205ac0b51fae0fec7e940b587ee10047f340b1816a000c05853d985a206ba9ebc3cb00b24cca9eac3d1010140a643786409e270c74814427b84f618ea788cf1307ee3c429e9d3d31fa60ffc77753d3880a0fdc77953d187f23c629e7c09301854f36838907f07f23cea9e5c1ed035d4f2620b911ca78f01641d453c585ae05129e1c5db21a14efe00d8240a763026c120471d83fe1c7239cc4770e71464e0f19192a1a3163c868536780724d9a96fc62525bd228e1a088a28f1f0cf43c742a1858e0a829d5c47f277d4e662c793b0a71316a49d54dad9d1636b29acc1eb27314c4e01c9358a4d7162c9c451a9807246a292fc58f262548be264926aa413034c917520182ee4822887c34b240142be1aa910e845b0934116432386860c8a65ac1f11969224e1ae889291230d7444847e584b21f9212ec25d24bd15262a490ae845b02242ee822ca7830efc2408376a77f16441df8376a77b137c1f853bb807e051a922c6c124894ee62d485ab0e854ede33e82d30d553d262d78f48a76b1ad417353b38046005408081ab01814ec61fb8370a75f05fc27a53ad80c20e9a22dc01d02ae116a9d5c5e10b26160a9d4c5b107514e9e39f854b02b612849d2c05d03bd12e625c8d25097a2c7225cc4b9098e2d1a9d1c2d103654e8691582b6a73f07fc1b385b9019123fe47e88ff0b05429e553812f177d36b68538b5d214e12ac6d6539d8be2027c29783f0a73718c42c15399819e49548e153978bfa1d24323441381a2188c209539583ee1d742ab5393813a139c1f853918126090a9c7c4ff23854e360f7835aa717117c2b592d0a7130ecc8dd538785a60ad29a3d34717754e16049826d04794e0e2478d1aa70300041bb537f80ae43c601e90f0a6fb0bac15a801d26714dee16b81ad02894de616890c6a6ef045c9bac043028d4dce0498240995f4dcc6578aeaa6e712bc2648ae6a6e3166c86d515b83d6456a939c1fb0b0e49ca2fbc5f70b914d7e3498da4a37b0de48de80b28fd34d7c3f4536f820a4db601f9177028d4dae2f38242a6d319f416a9314a6cf0fe41de8374a6cb46f41ba444b8ebe112c3cf47978f2e10429b1c117056d4d862f38612a6bf1d942e4535d8cfa045c16a82b6a62f471c98b50df8ec22074228844f0abe0f5c1c547398cda1ce486f4d838992360a3b3c8230ecd3c7e2648f1e8ed31da43f6535b8b3647129acc3f906f1228612688a087e7027c2f883f2a6af19f415b45378dde14da8d4c40306f11ce68d4869c83ab1ce40ea835aa453034c91453558a962cf29a9c4cf26a320cc3f4534f80ae4d3601f90f2995f12dc657534b8bca0faa9a4c7550a624a0a9a3cbc10a022ee29a2c6eb03120cd2962c55906ed43ee3a990fa94f729ec96253338b5a0ea2412c8250082011c744482586f60df4020802f021a209433684771d3a4d143c1881d26654d16167819121bd4d0e36f84f0a683179c30a533f84da497299ec65f0c294cee2f283eea66f2c842648d52a66b1a5c2fd85c8a667114402083c5091e3a82997c241255f15c488f50e58be20fc2412c0411d590dee0228041008e16742cd837b0b2e013423588249e9309b488f498d8a6605fc29e485d8a6614f4422c17f09f120962348f54809b004c997804d1d123b5c7a985691eaa20947a493271e960ffc1e18d00904b19b41dd8d0107fe3d2c1f883ef09aa103c1c787f91046123c22643e18116176c999404d8b0a00bc0098011009a0f847558e7921ca3a721f0c585131a2094336810d0b0a21141f082c7266a21721f0c5690ace4abc40f88210fea200c1f083ff1f460fbc20a840f1f420e3e2d183bb009e0e3a1f0c5671a020eec7d083a9264e103c7d1808b0bb60f82957c45108a6123426a83ab07e23e8499b8fa290bb21fc99d48458cda3eac163884510fe4aba422c10d266920962b38221043e20947de93391f0d209610f82210cda04342b485850ace439499e88451ef60bac88f8fb304c609b41d593271f1612347da81fb049a217422888250f5d4cf62b382171ef5439616790e5032221fc3c290de908b0eec0278d0107fe4cf41f883ef09aa103c22992c710894cf67da82eb1efd4cee33692aea66f0ffc1dd8d00a66b1e14452498d931a3bec99a9336a6730bac10b5337910243947765335931a04343c388a49fc71b8438a498d859e3bb2026c04d1df901a621583a8809b3ffc756802f002a004c008810d0ad615a42b3804d07860ffc7f683f107de4c9c26a840f1fc6123c0278845258e113a026c10d06c634044c683bb1fc60ea41d58415081e12347f6808b0bb60f8440488050f0e003c411804d00d211447c481370ce63eb415d82b505d63efc1648fcea6670ffc1f053318bf63482997c56b0ace00bc00a80111ea2110499883ab091a43749978ffd021a19b422888270f0e04dc15d82c7056a3ea2998cfdf26620ee4754533196224cbe0b38ea8a65b10141ba532b8e761cd4994c6a30e2949e63609278a64f15a42b3841507524c9600d83eea64708d40c2832ea4b30b5492c53218046031a98fc67b263b137c8bd531b8046030a98cc10301894c5e087867308a54c56388924ea6270fdc2ed8604a623002c151530f90ce2192986c40110f9) (ReplayFast.packedGroup 6 0x3e0aa6fc5b303e6537aa7bc5911ff953d67f4821f1efd53ce7c3821f1ff546160868475230953c616f94c505b553be16f82eb05b953b6a768ea91d2a087474d54eda9da088410d8f84a9db3de410f8fba9d9f163c2c58ffa9d8f16cc88f4e93806a44ca23bc4771d1a3a3c2398e9288ef11dc24584751d9d11de76384771d8553ae23a8ff2a9d3010c85e5321802a4c82a73cfd91efa087c74f54e58cda1a72a71ce9d1f96087c7bd54e18b26174aa6cc029040652f60a182dca8e352f468553a7874a4ea4a3894d909c64e9aa6fc27504260c5c8b654dd8b8e17146b654db9f2a087c7ba5071a11241c42349062a113119c23f9088a9b34ea4a38801d08c5535e1698714a45f1a1c91754d58b1e44d2a69cd01161a130c685540d8d46167a696d40d1a59534639e87370e31491e923922ca99f140c6a854cba99635a2a66cc1b09922acaa65cb270986354aa64c11d08bd529e00b8025018d52961159228a93f17043244d2da94a529c69184ab1a5951c639f85b128e2527a7b5cf6b08e63d82a63d2691a6e2c5c5a084bf16b947468e88644a98b045c0a154c385d252cc1334d939b2612c45a254c19582131c60654bf9e3e3a2ca44d4891681508e8c8942322dd52f62648b0ca7cb49dc26493e4a9770ae416e54b98816202c42454218b62508282bc5170aa13c6e2f4841707d5225e78d9057112e101c201905aa96f17ec38054b5872a128aa59c7c30fa152c601e80c0a95f178430854ad8c1e160aa3ac8770df903ae07585508c6318c41ca9474a45f048c23147138a561c4a1c9c2a5245e0cca028c051072501f601e807ca9570e8403250f58bb643d269bd2691a6e132c2618d1e98e312c46384c6f899212dc63754a9802e009406052bb80224aeaa26c5dd21a14f6609e81ae9e571cf439f944c9b630fd42018f2a9b5705f49ec833285c7053c1714b4d9b6236ac5a68b5a9b57132425b8daa969b12bc5a64f6387f23d8aa1bc67d0569429ea1b90a681af035c03254a7898612dc68d54a596222c4c2548b1aa81b503425a84cb0982364aa06d40d168a129c5a754a38bd60912a50d2451695527e2d883a4a93b07d42ab54998ace5262a1bd437293704c45a254518d26512c5a35275a8a22c9a5a5d27516955186a379460a7a3164c9e854998ad218eaa4bc5230a1e3582a4ac5e907dd524e048808f03bd5246008801301c9523e02e83a8a91b17ac120548b8136077aa44c4af167948be0eb83009a6f48bc6cf84c11a6d51b60ae946d0609521e02190bb018d323e28b8501191d52162f5823e927317f42ff8c96926f24e449b8582a8d7081c75952a1822e4a825ecc0cf17b148062b985790c7506762a292010db220ea0ccc19d03320ff4916545d86020bfc0ac911ea7630cc49d88332a847061412047958a421e52615cc2b1582508c61e4c2ba8ba51ac61553df8e9a1a442fd93df0d9d453e0b8833b229d520e2f08612a90305f4a3fc2a5066551f60ff820305fd215e39e87370e2920ee41d8856a8f716a42e853d18b52173a9cdc5e10c29412631a939a85570aac1995047a0924f4482354799eda119c7b15477a8ee303456084c1185d51dea3b84cb0986300aa3bcab1097e2adaa3ad46d24f151ce0218142a8e3127c24d815b075151be1b58367093551b6101836b0d0e160aa35d45d28462ada46ec8db11ba160a4a3c945128e160aa34c1a5018d519e1d68061060930d661a84b3094e30ba61acc27097e30d2a32cfdf076a3f62a31c1671e794f6e9ed8aad156e04c454754618c361282a2fcf471e960fdc7a9545d898612ec55e545b8cf61aaaa2cc17f08c5515e07281dea86b1284a1a849aa8ab025c1204c879a7e34943498c86a8a735c43498c96a8a3341c2658d68a89f480491e9208a89b13e40eb84a296eb04bc0968b74a8971a3c3488ae48f2b1bfc3ca819ca8931a541c447038e8e1a3c38154478de64852a22c36f081947d629791f4a88702ac5b4544180460074072543f854a43a2a1ec15d06092e2ea1f943d171550fe095812d195150f60978bbca7b750f49ed8b66a87b04ac0968be4a8773d447fe9439858e3ea235bc3530d6e485493f54378256429a69dd4371a7613046d154378996130c690543582ae118aa19c3d7081550c60eb8304a85f053c9da542d86de147c206488790ee221aa15c52b09ed50a61eb8c069fa31f3c17443bb87820eec7e85427a19e057aa12c7410e7e0c1419381de8e0714743815423897a13246175421872a18eaa0fc3b720a50e4e2d38392a83b0fdc43e541b83120604231541982ba0c0aa0bc01d00f942c6768906d076a41d2075d0b101d54fce9f993f0a0fb41f479c83f920d9505608e8462a8270efc1dc9052a6531cf439b93288f1f1d2c3c7400180020dd26d8cdbb16c212c46d8541180be085aa07cffb1d560f047ed540d896612fc59e540ba1f20c127f5cfdb1df60fe47f5540980aa128aa03cd550bfa3562a02c5fd0bfe3432a01c7bb10e94fee9fd8b611b4612f46dd40b5816a3fac7ed83f51fed5006031911ea7db017c9f653ff8992280a9fec4011ddd4fee9fd8b5b09762d0a9fdc4c9098636729afc69126bd4fe61828318a4d348bc93453f7957a4fd62578ab8a7e7132425b8c32a7e32b0461e84b118694fbe1fb8870a7db0bc410b53eb87ee3a8a9f4d3e91d3e0ec475053e98772)))) (q (q (ReplayFast.packedGroup 6 0x3baaaf7d22f252a0b6aa7bc58b29ed57b62c995e50c2157aeaf584a909862d42af5cd95096e2d1aaf4c5ff0c023692938d271188218046e04d5fabce57a46af84ab165557a625484c31645579e5908d4f9a9e12dc6ab55e58ae215a42e855e38aee15bc2e855e18afa15bc30855df8af615b430855dd8ae215a42e7554584025512aedd0dd2155576692293f72801575e57781aeaa4b54947ed53d7882a4f5a059c037032202caa3cd479090211ac83155d5812a43b2ae9c48f253957462cd8858ab9f0a2c21d55cd808a0302ae5c1ef036557260bf81f10a5a06ca9bbd25b02fa45949bb81b28c6f18dc3a155c783da02ec0da41878a8a14fc6bb84c31b11060e0c38182ab1300f4ac455c581320fba6fdce491c8a121c6fd55c38b321842ae0d5a90b060f9c27b55bf8b86190aadec307229956ee18b914cab73062472bc6eb066511d673784751cad56de2b785810d4956d62ce837cab67165435253319a4a4cc468055b18906381a0c1c1830059567623d959caa9b55342c155af807e42f2ad6c47f1ca947fe0c491feab5750ac73155a98dc61b9c2c155a7a58e0e32ac6c5912b19569600b8029028542ee00990baab4716ac35c8582ab43151429f8d76ab3f09b49fb40038a8a15040015583ab06562aacec4831c09566e12f8ddcab3300e4abc87ff06e9565e34d883310f5177e2a28541011a177c1f255958a8a15042a1853f1b520e546c255938ae21852ac8c01d02854c16737942b1c110f7e04a80432609000e3fb876110061f9c1ef800306e955e62a285412af114962a0853f0a495636239958cab1f471c1bb558d86ee471cac5c5410a8619b42265589812a00b2292c6f50a49561e3b0838cab0b150c29f816708d6133cab99583903a20c2ac0c8350ff155fe2a285410bb60f72abec167099d4ae62a28543257155ee41a84ceaaf3022c1ef5577807611d41b991c72ae555d60c98526aae715042a1810d089d55c61ef87f3107d55be027838caadb176c1f146038dee1634301553d81a654f2ab4c5fd1f79439604f90e4aacf018cab4531b802a4c6aa32c017004a030aa21c0ad28850eeeab383bb28c955ae56f806f146d55a62dc83a8aacf3aa474f83b31d41559603a807313dd558e35e84a08bab15c42b485d4aac348ac1594c87990e512464086911a45557e0378a96a8931a3ca24555d8d0619fc3a1555b8d721d0c34184a2aab312142458f4eaaaf356464586911aad22560f081e313ed221e443915e8f231d1c36a8791112a1bfaaaacb0d00de292aaa9c6790cee1d0aaa8c6d30a0e1bf240dc1e31035553e09e813f01bd472e06991caa95b1824a5647bd8b861d3406791110f7a42ba97ac3c925e9553601283f0aa9716d43a1554981a65502aa3c59b2171421e2368485210d55160ff8280aa87458c140521ba4360c12a4fc625293d550631286470f7a09aaa4fc74d293d54fe115952caa7b189c916813b04d54c1e2cc93070c2554ee33d845caa73159c2b88612aa6f3e541258fcaaa6b07640d95533808e0dfaa98c5ed07d554be2e585cd0191502e0ae924521ba4fdca05552da45248b409dc8190f8904d609d800502690f2e2d683cb0ba554ae2c985710ba153ee12d9340a9d30f5c31187490bf6142c369864110e61f8c40c84dd0823070c20854d58946186c0eb81dd014152264c693cb0a794f0601993c0a6cf162c9b3427b8bd609eaa17c64f29f550ae0d694e8a83317d4a6a54098dbe50aa9e8c64d27a10c3e187942ea40b189c902445b8d72116a9d5c035275547d636f91f4a8031b04a0c53f78b7250029e4c5e92791112e1b1844a8f2f15143cb47c786aa1f1a5c6c35517194fce02c9408a753106c9d453f1a7e24fcc9fb4d939b5a3c7c6c98d9e9e3f3c7ca4455299dce3f32a93c4e30315251e2c188dd128e12c44a055259dde09347c75515938a274422189b29dcf3b9ca8a55238bd20faa773c24f04963b9aa8ad5151dd951b6a3690dcaa43026c193811f03151ea63d48226a9d70cfc5e54cf1983633c419f8bae8b5316a431d519d872a4912453c8a7233a53aa860c0412181547e02b8ec6908321043f5551b8a1a14646cb5329820a4ca27c8d5051f220924a8bcef508e63bf2a89ceef03223d1aa83cee504923dd2a75d4eb1ea946c62c8803b091646c434f53298caa4ca2a6fd5132939535e0ca819729f13e0e0c88f509d4f3e0c75345b38b66084a994c28f2651474e3a891d30c8d4e9e152919084f716cc13d5329a652541c9d395170206175c14494d729be51dca89d51329e5545ea8b9329a74e537ca76932928f554667de8eab04363e1aa8bd3a72a324e9c39e87372a2e541ca8d951d886230aaa8dc10329e6537ca895507a74e1cf439b95172a0d546613894d6aa2f16a488c8714a9af1cf439b94d6aa2b09341278f8caa27536c12694f8aa1f101486854d78bd65214a6b9422aa0f4e9ca6f949ca9e739e41268e96a93b53cc75553a78e7e543c39b949d273615ac2959507085607d42b393a7286a34b2a88c5b1083618eaa87d507298d5436a4c939aaa17171c2e28da2aa13171c2e28b60aa0f4e6c2138289293154167c782491ddd536600b94d89f331d448e986429f233e647c784731f2146968d2933aaa0707cc8b6550184363e22a7fce7929fb092474b54fb8b364e6aa7ccef9043e3b927c1cff5043e) (ReplayFast.packedGroup 6 0xaac3a685c3039227ec0a98a9d03c60a0c56780cf164202ac901911085570a445a142658dca0aaa12ec6e1229507263a28289168a07241148153153a2b3c1158b05052a4d145a18b3f0e9a189412e82e5168e09941a585fd2496226c2e1902885cb0a545a18625168a1d340e4822903e61d5c9d386e1232245b457b829905a60c1c10386b50e2a170c17285f520521f4212ec29516860724567822b160a2d1411481f302a62a7447a88f915ca0d1430591672322076c2e1916d0dc21d5c18c82af05de1d0c3ea825d0e291f569c48fca8c17054c54e8ae5068a0a545a18247168a2d1c35494510bfa413ca9c91890c151f1ea9c91888e831d24a5b432583e60d6a0e4c74505122b3c14a8b430c4a07245a3874902a62a741a585fd168a170c12941c98512072212ec7411f9507265a2829516860a3c55b81c9159e18943a685c302a62a740f9916d062e2b941a2825d04a7094ca0186428393072414a8b4283932d141928b470e9a2bdc35a875705122b3c31282070b860c34a61826703921f0489387c7111221a436886cf0c861a242fa8714864b0c943a2c28f156d09960a9826515390c9614a8b430bfa054c54e834b15ee0a2456782070c4a099c3df87b504a509962918b20841b084c1088571277d054e0a98b4483ab0d1c7e6415382a62d1c1928ab703aa2c141a08265051227ec1458b43041a45345a091db0a2e2c82106c26505162d0c2e18325156e054c5a385fd03aa2c141a0874703de0d64322886b10ee1c0427d85571642145c5a041d584ca0c9455b8153168e1d14106938d0eb62d0c2fe873329022bdc84f829924c207bc0ea826f24c60c342e1814d0c8a4ed43ea8874841b0834145826487b747448e1420d8e8a0c9455b8b430b86054c5a385fd062e2bdc35a83070e8e07bc132828913f6191443688730f9e222442787db0d9e0834590861707b62d0428b91c287b727ec1928ab7015a054c5a3868b0d1a2d0c2e185fd0c8a21cc40788f711e64e5427d852d215a103459f83db29d21e7c59787e708464eac2eb80811da11d161928ab702a62d1c572834728961aa47e7460b8b864132192c28304cb2c845678153168e07bc1328ab7051e0a444fd8b43019e1d2431285fb171a4a4496f8af710d6081443b8b450b860c941838359062e2b94a2593df0e4e1bf427d85170aae2d02192d14d28023c7a132c153168e180456781ef04ca45341ad8b410e8a1d6c28b8b45168618942e18f99037a3c7c5c695d915ed09960a98b470c02091c56781ef060e182c572831715ee2d1410386b50e8e0c94582817d0fb21f6c3e887c3239642bc1328b2f168608a49a2832f274610a429947dba4fe4d5492647d98d6a081c0e380cf05d227ec3e8829510de2d0c31295be864b0d0436a822b0fb2070c0e383250fb60ba2305c153168e0d1c30082471f9a09ae32f861682a707bc0a98ae504d627ec1478289052a2adc5678b432236189459085ff0c162c149bb84fb0a622d043a891d30c8e06f48f788688c17189419c82530f661ed489387d710d609a40e183250e3e182c321426b82a62b940f7916d0eae039c1ef8b3f04d60a441458ab7159e2c8406780ad167a446c3dc87c504a209a41329229067218741038b2f160a2bdc2a6925b05de43ea59ec0cf0efa2064076920900e657fc597426b83de1d5c07383df167e2d0ca0a8acf04d6189457b8b3d168a2cbc3a685c3164219248909208a82b2c840a98ae505062adc0f780ad0bfe5054582923b26ee08a427d853104aa2d043dc81eb29171d448d954158672095c3da886b0c8a182e2e18b4487bf05fc8fa852f222a06cc1ef81b484d707bc5a180e70eae2b3c14b8207019e18941358b210f8a213c3058b3f02fe14bc88a825f0369182e5a1938f0c15446e114822b24762c1259ed34916822d142578b3d1e171b040ae911b298d06ee071955d2829054e0f7916d060e1d5c18b8af7168a1ad40a9828305120a2c55b89fb1686170c0dd860ba6922d0212ec5ff164106ee3a68b210bfe191443688731112213c367938f0d12466c59f4153968a07bc8b6831715ee2b3c0a9828f052227ec3de8b4282a73c2c567875703de45b412e8b05156e08ac18b8af7040e2d1435a8307037627ec14a8b430e9a170c31294c304ce05340a99127167a21a42a586431b563b9a0ddcacf04ba2c1455b822b040e1ad418380e7019e0a5c13287c10f8a1f3c427877d24fe0b941748b3d053205340dd854b1b56182c27d853116821d3c2a8460ba136182a785cacf0eae07bc8b6825d160a2adc115831715ee081c5a286b5060e028c08189fb019e09943e087c50f9e1df417481bb01dd182e4fd854b156e077c30580a301dd182e0bf817b02f223d447c8ee71e160b7409f81a3005a1c6c38b85e30c161cec36d80c907e2118c1d194d49e170b5c0db8711164202b47854dab847a025ca45425d8dc248ec92d8dab05a6097438a55ff884a2c42926c17d05ca0ba414c814d06660cbc93186e923591f661a0822b0daa09943e087bf0f9e1f6492682e8abfb132428c8b20a417081c06786251106482c07855fb862e50023a0c73d0e821cdc9dc9118aaaf138422e545386220c541c448efaaae5124a2948ed91de23b401655f9a93252baa8fc73f2a3e0c0aafbc5e507e1509ea1381deabeb15f42b78618abe756dc16d55f1849e)) (q (ReplayFast.packedGroup 6 0x1bc905507391f2129e25388ea9e6713cc21784232bbe41cc481836506d60f5c4cf89a5088617ec79983f920c541ce1b2836906d641cc2fd95151e4e101482a507386ce0da41b59072a0ef0d9c1b4836b095612d448f898109e64d244d6842f1322108c4dc89b32bbe267c2fd83d720e741dc2479072ab4f569c4d795bfa49a23e2ad3c4a50956241aabdc4bd11fd414682a848f20a1444e055935893ab12f492649a7897623e24b4c02b0042009c00c88ec92c30f5c88948e586ce0dac93c88e512d2130c4b0492d86ce0dac24e81dd06d251bc39f842103ae1cec27c814d24f200ac0108027003255ec467890311ca243c4788353097612fc48388eb085e4d24218890b11ae23b4457862302e60f5c0f180d10f2d233e1b3836b093a07741b4946f0e7e10840eb873b09f200ac00c84c3097a13044ea89a713ba261c9a48431028624b44cd88cf025a02ac1eb8edeaaf70d9c1b5849d03ae0da4a37873b09f2077493c8961136a23e44d68353249a132c2a089af13024d24218891f118207840b989510f0154e6146807e83b7076c3a1525381fa494a8acc2d7028d1eb6087831d05461eb48ac54d582fa0cba22ac5430a821152a5bc00f10120f9217fc65f0c210b9615282ff05fa1cec17254818cb218529f7c58f27dd51b687b8376a8af1cec38a5443815a03b2a1ec4ff289d505606781eb01dd500e23484da902b48241eb88151016102a9ffc1eb24ab49542a853df8cbe09829e9c62523a548f6295923ca6234c440d751c98e9a034431185c323914ed61798216a74f0d1c3488fcea74707ac8e953778a8a23c2380c5fd0e014d560e7835aa68717f40ea53358f9e49ea993d49d1d4e1beca71531182fa0ae297cc1ef22d94b7e3be80f0a47b0da41b5934290a347cc91e8850a5b302ac47944f38a5a13ca963c0ab22b54abe0eb81d103653e4e7e48f931fed13ce0bf84f28c3b0d9c1b4861d0c4610844cf495186ce0da406780d112a1493626489b4a4630d9c1b5814f02a248c284bc0e3212d48c64b09279135525464cf909712a148760bc813d036547be2fd91d29fd74f4c7f551dd8b3218528edd1db1eaa0b147a051db85860b3c7d651d98e1e1c243a151d1882a4cea8d4c41d29212ee627f85190a222ee22f0c5e10bc61d0a8a9d49328ad446e1cd86c128d943ee5c58aa502622bb2864d4cd182d42b633d8462a13f025c04c85f2a09f3b3c7ed85871fb140a63608318a04f1d5c7f14f619eca11ec7b05025848208f42f78332a0470c7480350219ea20b0c7d44a83a7fe2a0a80ecfbb0d923efa80dc0b92175406618e9311045d3e9638888589f331c44ae14f5ba1f243a21bdc37f06f60df2321c6fd228a190a7acd15302693c7e78f807300ea27aa78fca1f00de2ac2624c6c128792cfeaed91a080ef11ac03b4b3d84c20a5a597c28b0879209ea218a1e89cb17b427283f08ffb0ccc9694771aaba118a3b2d57b0ff117de04c841907d9165e27295308abf139c0d185348723198c2eb404d820a198c21f855523b100362028f9f009a0034a998f40801b0ffc7d1804d1e820f341d7859707fe101c8e080470722409c812858d001a408408c90b70ad62cfa1c8d1c1079a47142c2856b263a3ea41d785971f4a3eb4006c48f0b460d7c36484690cda157c006800907221fe43b087f510ce216c2b285f70d2d165e02683ff0b2e0f147d045978b2e158ca998f588b2f54cc7ad4563a64e105485c801100264b3c1d4455f8cda168c2c6848f0d92114440f881d0eca21e499a407782ce04341b18037009e0ee424785970ac6157c1c887fd0f0e1dc40078133014a01da2cbc167021a00dc027848f08a22cf44134453882a0ea2026c3ff080e013400a8023216e15a42298fa7277a3e8a229c04d002a0dfc59783af216e165c1e28f1f08d63e92026cc4908a601341d78b2f079a0f1478fcfa9006e059c7d08fa5009e123c94e810d0ffa2cf63c38771026602ac03b404d965e019c09385f501464a9c1be95b506fe01347d244539e3e114c1ff8b3c9e3f101c7d34c4988a60ffc203846b1f4a2cfe7d38b3d95ee3e8a229c3ff080e15ac85b801308a6120c2358b3d203619ec80f4b3d8af20fc47d2867b09be409a229c56b216e004c1be85790cce2cbc1ff8407167a0ebc1e683c5204a407480c93bd07de0fc40279023081e1354086848f2b4e114a59ecb2f0ad60df485b80130af2199c1ff84071f4e3e8c1f883c509aa3e8459e93bd1f492cf60868453258e574a597d2671d312c1633d8af789be118a3c0c14f0f020c3a47bc1e30156488a47ac62521924522479c1710686067a3edc56925b11f662cb92aa8fab4ab40d747d1890a46a23a2c043012a06b497846e58a9648c2346d22b0571182e3a492f88bf315ac30844dd89320eb20ded25b06661b9435640f384da4abc3f240ed81da06f407944138d1a17e437e42e583ae0cca155c0d123ba104a0e4c551189213720a9cb45164207244fd82e516860aac55b8153153a182c5a085ff0a32170c1ed460b85ca2d0c0e489fb05562adc0a98a9d0152078c59085ff2482170c588864510e61df407780d108462cba172c1c913f6054c54e82ab156e02a417280c513f610bc588808100e6171c3318e8485cb07244fd8153153a0aac55b80a903c62d04172884d0ef648741458ace85cb1d3cafe85508557) (q (ReplayFast.packedGroup 6 0x248e2de8648923f08042ba481b98f62232146c8df10360a2c141828c917f07fc45ed4f91cf11e660a391da8a47007c00b807a851b0a342be8913004a0fbc2b794650c2a148c3cc88bd2692247c4918915015a22fa491c9130156078c45f893d1286188c06883d71929247e45988b1015e22fe2ff8efa917b15bc00b852b216e225a3ccc57d0ade1854a32802507de232c4d18949015a1604014856f0402005c85b89b1112e5494233852b139e118c4d345238a46232c4a489e50e0302b43008efa8a47248c48f89130406080449688bd11a2188c3a4939710e621ac3f188770a4622c4a6a88bf117214741a087008a471d24291896106961c044638799117124b60568efa923f248c48985810ade15f42bb88b3127a25340688749226e21cc3be8bef11b90a362be8913004a0fbc14682850206247a491c5ff0bf6253248fc57d0ade185400b843121723faa40dc8df0ade15f40ff85770402206c14682850c2a24ec0818431020a174ca6f481b91be244c40d891f28ca0a1c21d491f92fa22ec00f8201002e247ca9c8287127601cca79865f1d55247e489843a903722ec46f89232952247c40d874d1331206e48e88df1226262c31180d1040224b449d8ee7103524b614188de9247244c4c5856f002e4e542968531132a26744c790b7085e265caf0862305061d241009465127617f49cb952510d611fc43b9550923f10bc4cb491381c618e4aa2485187ae2142487c56f0afa4cf2485c42f00fd0a4e3068261052652a2483c6df0e2d1ab62c0856f0d59240e101820129a923fe03d94e291f33adc18e8eb891ef4be4ad248f18cc6174246fc8df12a6130c4a748ed82563d123ccc1890f3118ce319828091d70c5c9c648e98e761cd49aa833291cb18e4a4a48d786660cbc2f79372919f06b404a91fa918b074ca9a48c1843e3e02457c8d100e6262244cc03521a120ee23f846920bd205e23d847908ca41923d6c5090a4214546dc479984060804375833681d7079428c80ab01d518762c883768aff07ac911457b83a20d6a2bad4f31d5515b639e871689e71cec38b44d9a0ce3c841fe9058894f4f34797905d07fe3c920cec3510e9a0672221c6b310762262208c74d11ed0676311819c86d71d6c9c6436990321f8c1eb841123e10d9e1a1919886cb0cbc19881cf0e660d6a013d4751091006630e836706d6009c24e81d1003251bc39a8557120d01363708716804f15fc2b6857b0aea009c3d688fe804f00649ca95a68043522c4394019902e1364ad3804d086a008401380190522030a026c021004e0064978881709b20da446b84a70f324d24aef881709b20da401081a50a8e0d9400c8367136626e44c085fb134225c4a0983b120ea013476543698f32205c26c8021004e006421880c1031a06b4279934920ee108c47c95df06ca0daca3c89a506d2275c2fd89d086d30da41b5844307ae26f42408f668f33205c26c8799031a41dc4b44817804215fc2b6836506d61e640d689932692231435288a7136a261c4c847998f3200823d6c9c9098626aa3ccc02700324bc23cbc6730f590086010861dab7e12f4491460b81b21082015c5c321950086483879906ce0da41b58021135623e44da946f093a239491884cb0e761cfc0eb81dd06a6260421884f9085e108446089ad1366267c4c881e712a218741eb89870f2e05cc48f402180422724487860b119e10bc4c1899a804315fc01580210ada009c2bd857500320d9c1b4836b098612fc47f88eb28de1274472842f0d621cec39f81d703ba0d4c485843109f210843a688af120623c49bb88ed07ae034431191f3102e1cc43698913125a0a644744907935e27742618906934b26a42fd89a4937b0d941b3836906d641424d0c36506ce0dac831848f20a525c61b28367077a507a3ccc799085e25c23ccc79912e341cc46bc4ab096a26023ccc4310846235c0a884ab0a8613ec1b4836b132226cc83b88c1133e078c05580d10c4626844d691ff247a25c44dc835102e21e6496c49a182e60f5c6f4879691af10c4211802b0042009c00c836906d622bc47688f111f226849a4923d11ae240c0558443134f0f5c79349a191f2008400c802b004e23b4485848d06ca0dac48995df1e6617ec0a19478932726844c989a7120d264e2618992934327744ea890e932749344d74987abbe0d9ca37873f06d20dac24e81dd0842075c39d84f90afe15b44d6899f136626e435283d729d217ec364907e9307577c2bf856d06ca0dac26186a513ce57f44f1491fa692235c48f836706d612740eb836928de1cec27c88cf0a7523a61b3946f0e7e0da41b5849d03ba10840eb873b09f223941a986b109f6243c48188f112161d34311819d066623a2491c4bb121d2316217860b130226d426588f88c17182c26184c1130d182e48784bf11d513662bf856d0af615d44d5957b1382182c49184d9085e260c26088fe89b34d244e684f3137a1b4c4c984fb0afe15b42bd83650aea0da41b589c52bbe17ec3a490710d12554444e88ff0fc6576c26c846720b5182eabd89c1135615fc2b6857b0aea23fc2608983085e271421888c51326182c21189a08c17078c055862301a2182c07789cd0eea48f440989bd07ae47caabdc9ab0afe15b42bd85752af557f62fd9070abb712f426089c1130613cc21189bd13260f5c4d0551583ce) (ReplayFast.packedGroup 6 0xcf410188f705b11c8e39189450b0215bc2be8577127e12f446e492983ca4502391c0eb0406080419e9191051a08ac4ba820304020cf48c8828d045624c2075c929051a24bc1488295122a251445980cf12c225a43e282690e4603ac49d496985220a544598961051a033c48a81e525bd25862c0856f0afa15dc03788dc925f24a44b0820304020cf48c8828d04c60a5c4a481f30c4a45b4497894f0f8524be183828d062e236c4a5892f12652586147801f002e01ec1008e9712bb15bc0ff857704021744a6d4951851e2536100897085270804149833c928f080419e860d12e124a61018201067a464449489750406080419e91911263239c2648978925324a4496c33f0f8524a649682470406080419e9191051a0a5449486250f86253ca81831711aa24ac1838919125f081c0a786b5298524b61238025002e02fc48f8951124d248e1008f96923f080419f8f07015202bc45d4911aa52040ca3249038a8615044dd48af83fe0414a7146a78ade15dc21892fa88ef07fc33194e2867b080c100833d052a0a3c23b88af0d4e25343a4890306621b44468490388ee0cf414786a7129a1d244578295126a1b54468c28d040e18941aa81ff2bc6252c46d85c30d6a49ec71892148d4f22bc14681ff040e3dec14688af067a0a3c2b7857d052a184c103820103fe541c07d86a72bc6527412594da915f11dc2b7857d067a0a5414786130406080445794d511a224644b5893306962442457c4770ade15f419e8295051e184c481896b126622bc488c5fd1f99240e19e828f040607fc62489031217236c4a084b71295240e1468201121625ec1158f8d067a0a3c1018902921715bc2be833d052a0a3c3098477040617f47e68903925a0c5caf94477867a0a54147828d040227944a48477040e2594468897704560d047c648d1840607fc1008331065e1ceca184477840607fc100847712ee5354494834b1ef511de14681ff040208ac1a09000867b0a3410181ff067a257423b8291120623444f281eb122201bc258920b139631244b5490388ee0a4419e895d12062784264890892070cf44ae84770a46240c485828d0c4a22b40f491ef1175242e28b88ba92070a34312874b03fe033c0f592172386486494284fb0f32028c91180ef0bea1df4993887312451e6614680cf0c4a080413085f50c8e21cc3be8bef12022354356c1ef198111de1468263052e0cf4146801f03fe005c356847700f61e6449982071d291e6600c8581040615bc2be81ff0aee31244a344778d5a007c00b89610d5a1d6c146801f002e1e64496807b08ee23ac3538207115f25ac1a0895e8d4f07fc74a4477804a005c05f84771cf20d043534799851a080c01281ff0402005ca6a8331065e02fc39d81d72a0e0c143cc820712d51e66146834b040e2462356c20304021ab445988d10f320d2c1a089828f3322cc033828d04060094100801712261f0c32c822b2a5222e4a6a80be8d5b01bc35688af0f322442457c067051a080c0128201002e244c32c9529017e53543e1822b11cd1f0e1008f8c8f330d2c1a088d504060804a6a88e68d5b16042b7857d0aee2372353c91b015222e223bc94d11a2009400b8798867b0a34131833d08ee0a5c4a686a7085e22bc3564799817e24bc0548e788d5b5194afa891e88ef0cf4468856f0afa080400b829113ca184413080a30a4642dc23b806f122111de4db828d019e1604101802903fe005c0768775224e42bc4b58c492b7645ac356814708ed0cf63cc8291067a23fa3ccc33d051a098c14b86a712260a341318663052d1a9e00f801712150cf6146802503fe080400b833d0d4e02fc3cc834b068e541c48b82072b7624623ccc33d0d4e24541a4896912611a9e19e828d06aa080c00f81ff0402005ca6a94652bea24b465a95bb00f61a9c1a088b3128624cc46d894b019e15040bb820700de079c4be87808d4f22e449a88e700de247a19ec9030522578c19e95bb2b6e0a341aa81ff0d4e232c45688cd116e18943a485c3040e1ad493d900d1c62511a353c28d06aa07fc067806f1212243447186250e92170c10386b5215e403471887c30de61cc219ec9030b0215bc353833d00de23841018029002e1e624c3c1e724150cf61018201116a0cf41a48983917253544584903803e005c03d82912bc6260c48188cb130223324c1c909121a26062e18ea892070a44af1801f002e01ec8a68581040600a42b781ff03ce240c18c86a718921e641c48957896e255a481c2912b76240c4b44971a95209824b4d5b729b1240e146820303fe0804481896911f225c44b282071d6225f618e8eae92e30a342e1920b12cd23e6101820111f125a614681ff12ee25e44af85c328d525764ef88c912ba24144b8806f128a0a444b44971840608041a5834112e125a64ed801f002e276403d89052bc625a24b8c97529aa249a4b4c1ff051a080c2e184b71d6626fc1038c4912c52576464895d003e005c4b0c07b1d392576037890491bf08ac7c6428d91be0a2414649538b86192245fc1ff040222fa4a8c8d5099224aa45fc8bf29fe0924a6d494f929e254449a83451235254619c833b1229253e4988955067e245a496c92d126225541a0895c925b24b419e8347126924b64a6833912f5244e0ff94e291ff007c2b781ff0aee005c2e888fe851b237c489828d165d))))) (q (q (q (ReplayFast.packedGroup 6 0x80419e9191053624d4006831d127615f42b780290c7a185405f80eb03da0a342c08577002e0a4c27d852f216e24fcaa68943289e24f4213893706de3c2480883ff201d00360e6829b127615f42b780290c7a18541018201067a464449a80bf01d607b414685810aee005c23b829309f614bc85b893f1286513c49e8427126e0dbc80b800d1e1911de08180ea853700a431e81cd01d60a342b7857d053608ac30a810304023b9c491429b805218f40e680eb0406080419e91910ade15f430a896d0bfe040c49182491df500a60758103039a03ac0148997020a198c45f893a8053073405f80eb03da0cf42c080290ade15f400b8105121e0a4c2978463216e0a6c0e682010aee25244d888bf22323e4214dc29501d50a4e0db81b5213a225c8e0871a839b0a3c07541718a5e571a075c149067a03ac3a980bf051a07fc100829102e222cc1158339116a23ac45b82071ee905c605f833d01d61d4c0f783df25f20a440a4828d03fe08040e6820702e25194a8341719296250c2a08177051a033c1aa801f002e01ec0b888da839b080c0ff81cd129624cc6248941096e236a0e6c339051a08ac00f8201002e01ec0e688eb11c601bc74b41cd840607fc18c838911c231244ab41498406080419e919112f2080c100833d2322239c05f820304020cf48c884c9269225d2075c0eb0291063e05685ff22ad0526146820304020cf48c888b9019e25dc0a4895f215e1f143be8bef11cd05261018201067a46440ff818e81d70cf405f875703de0f7c00f801701d623ac03d95e30526052445b88e3039a259a0a4c28d0c4a0d541038149118e22b446685410db24a8a0a4c28d040e189406788830f8a1df40a48bef12190a4e00f801700f60a341aa88cb139e24244b289e1019e15040bb817183ce1e0418e872281d7080c0ff80eb02e20a4c4b28c491386278425b890882e303ac146820303fe11dc29188b7053605c2291c20303fe312446188cd096e22b223bc0bf067a07bc97c875707be03ac23b95e30632007c00b807b039a080c0ff8c4912061d34146862506aa240447e85c30db21acc865447788ee079c4864477817e0cf43ab81ef07be0a4c14680cf06aa080c0ff89d312ce15040bb8c49138e24340a8923f17dd0a4e14d828d040607fc0b8c2071eed05263de828c81d70a4c45a40e98ea215fa05fc0eb029202fc1018201067a46440748291129d052614a80ebabc6052205fc14901d602fc35388bb017f02fc48a81490ade15f410094a7290254a20a4c149115e05240ff852329c505261018201067a464405f80eb02e2253c0a4891723b60a3c9ca871112e105c61018201067a464405f891b051a15bc2be80e9051e0a5448a94a70c2a3b9c115892281d302fc458820304020cf48c8891b01d60a340ff95bb0a4624643cc88d4817f03ac1018201067a464414681ff01d205c445c80bf1196578c2918913067622d4add88b7119a081c2e19023200505260148017029102fe0b88947017d05c614780bf81d602fc23b829502e210ac49e447781d60cf4a5382030402464414681ff08ee25b40578eed129e541c10395bb12bd11de146822b125905c649d820304020cf48c88935051a15bc2be8615063e250c286944e817f03a41018201067a46441468025002e22cc45c80bf02e103a607380e911920a3413182970a4611da464c0e901ce22ee2bb8291129a148c8c48912863f1d5465541718456247a074c33d040608048c880e9129e0a440b8833b0527256c073801f002e01ec47095e307120736037831e82e30cf41018201232203a40ff817112be063e624897311ce12dc4bc4171867a080c100919112aa0a3401481ff002e081c4b7814902623cf2074c0eb229a0c1c0f1828d019e039c1018201067a46441aa801f03fe005cadd807b02e2257c4bc88e70d6a081c037814f05d237243e9877d039a063c074417181ce007c00b80eb00f656ec0f1828d040607fc0b8833f0526259c4868799840e01bc391831d1d610a4e073801f002e03ac03d95bb052624cc471829100de2594af1831f8b8623e2149c0e7003e005c03d8293063a0c7c391c28d03fe0804103806f1d5d0c7e00f801700f60a342c0856f0afa07fc2bb820111ba0a444ae82071d5d0a4e073801f002e01ec1468581040615bc2be81ff0aee0a4c46e8291040e578c48485c3200d0a4e14680cf06aa080c3c0806f1b9503ae1018201067a4644146835503fe03ac391892f11ee0a3c1498975124e232418f831d03c6081c0678e2713b61e0448242938f321c8c498853f051e0a4c47b892f01d6080c100833d23220a341aa897711960c7c18e80cf13c21e04484479992a21d4414686250e4624c449785f523a61e6445d891d032e488a3ccc72312620a3c14686250bea474c27d825f0ea2146427f879911610a4e149872291ef1c8c47b8291124123de497820304020cf48c88975124e258c19d88f712b12486497820304020cf48c88921125625dc4b2833b12b623de18b88f692571c8c4908931125e080c100833d23220a3c49589670992238a495c203003e07fc00b8c4900f6578c49588b9067653b418b88b492571d441469217238614648504921840607fc48c8c4911aa24ac25b892091770a3c45d495192a21c8a498c1eb03ca0a3c458492f8e46007c00b828f052201ecaf1891291ef) (ReplayFast.packedGroup 6 0x36ae2bc82429b070e6c2dd4d658ad61862660c49503bd247648e84fd0a0229e265ec5811b2532ce08e916a995f3d8c7b44cab9dba3b8c1fb8ede992b18049364c8f9b3e369c28d8bbe98f72f442898bca94f71204241847d20d50ea62d883a88d771afc35d857e927729ec49d44f7830613da607c2430af20ae25d4c5ed0e852cc62bc86c2965f179c2bf4aefa72a10f2540c95b0d5d1e2e030878a93c3278436686cb2099279e85893dd1d8a0ecc76549e59da20edc76549e3815e02b450649e1a05a1b2481549df8bc225c430c49dd8d8625c246bc09311ae08f24edc5b727692766165838893af05ac8c549d592b60be42f0857e81230244a3442a78d8205744b282a6885b10b496e49d3842e20ec0aa81de93a306ac0d281de939f298452c868f14c5273602293ce9397057c0ef49c98e1625824e3c4210879271602280c2938725842bf49c185d64b024dfc2cd1f9d26f64b280c281ff045c01640f581fe03d40ef49bb937626f44f7813113d126f6096812f141526ee4fd8a3b025628424dcc18309e926de050802c936b046c0af49b38b0212724d8d581099926be41a84cc935b0c9c13049ab92b60ad2276c4ed03b526a61968242934f0cb412249a58dbe062a0c2c185030200b23c5c4990f15268e04e83f09343491c90c499fa68a48ba163c2c71e8922b6456946087270a941c943cb8cae164c1e5499d8eaa14ac2ab499b8926138427187430a8e4ea24ccc7470e4e1bcc36740df81be0a024cbc26d11a1265602f805b03bd264e23e8a9c80f3015403c899180a625424c7d40108c1262e2c891ba9313008c0a3446d931211b47b784851ebd11b6236846f1ec926267b58f709307026c0ef497d83de46d24bdc97b18162ffc2fd8c0e92f7501468486011a7925e61e484a091bb23740b581671e85237674d81691d11151e2a388dc92ef151c65e490f8a8e243a2d8c5470b6125d62a3956092e7151c8a945e18a8e17823b8c5470ee125c62a391d892df151ca13496d8a8e36aa346c5470d1918de2a3863692d7151ca6449698a8e556a4b3c547274125962a3949292c7151caae49618a8e554a4afc547277125762a3915492b7151c91549598a8e498a08ec5470239255e2a38f1485ef151c17b49558a8e463213fc54704fd25462a390ea929f151c8b9461b8a8e186a4a6c54721ad252e2a390ce8e87151c3a141df8a8e077a4a4c54711ba0ea24a3c2072a790a8e33982a2928b09b413049438ad617424a0c66d24e524fe2b986aa8a970d8487a45478a8e152c6c9493d8046090a49dca0113fa12bc50249378b2a31f42b988f0926b468c10b4933820a4f52498c5af0ba524be1368259052d24b632c9188925700ec7ac4927891e4402491c69d0ac244fa490c103052d247e0089590923b29c42898a8080571acc3a6802a9237246c28984fd1ac9246e6ac85011aa1140e281851b1ac9246647b8c96922f245c28a94ce922f2ea427e8ba6922b15e42b586149227166c30a48ff80224c02474c04f11fd15361bf837d0022159c1d441bb8c7215340dd457baa0e3dea1c9c31711d20e4c18087330af524460099138921f00f465e490b9216243656784c918d9242e25d84bd15b124269fb9244920b241459c84af166124162588d829207079c93d92ef01dd240608b82d5028d23fe2478167021a133c4188761103a4b2a47ec66f0b1a1bdc2ee869d10f243143e4901890fb164424284010dea1da443e48f9a68a0ae235cc6b902ae127247bcc8f1922142c65948e78e9217ec94848e38ea21922470c3f10841237e28c911291bb01849d248db83121baca3f48d58a2e4502468c09f0be20902466d2bf07e217b438c48cb85e61b0a163cfcf058e3e72464c0e10059231e05e80b90b01230e33d941b22dd22fe2ca867b05ae1aaa35cc49b248a1ae415a442d812a0114061859b0bca10b430a45778aee16bc2d68065005922ee36f871486d3142c311836891731d242fd924a916f145c8f748b5808e48ca2d8c5b12a95006600c94ac91670064ac448b180325702457c0192b5122b600c95a2830700640c148a98032575a41dc01915dd1f4600c954e8f8700649034799803254ba3c0c01920911c8e00c93888e3b006494442a780320a9a35bc0191e6d1a9e00c88a88c630064741461b80321c722c1c0192251032600c80c882ab00640aa45818032186a016c019005915fe00c85828afb142c31185fb0e921b4c1b4889d0df9158e29693948a4732bc1c444dda9b63a5a1b9c03906e510ce3a4843288ef11ec41d443587f2566219ec5b509b90c863419556853716443e841cd812a57320a4c25b267d03ae1e2856281bf0064131828d01bd02fe31a863080ff0aeca2840298a861ada012c51f2a35007e0bc93d8801b080400f800d048e00a432f8910803f00a4012842d001a007c0ff80170cc6109403f94e2804b00a4148833d017e15f401283ef23ea00a40a4828d127624f44a1943d128a07c429884350cbe519414940298292003414681ff04020734014822b040e4002014c1cd01d600a41478149001a0a3410181ff0402081c8009005064223443a6894a839b00a41478149051a080c0ff81cd18920a6c115890a853700343e141cd80520a3c0a4800d051a080446f893281d700a41478149001a0a344a4822b0f8500a647f800d81d6040c00c81cd0406)) (q (ReplayFast.packedGroup 6 0x174aa18cafb0bfa2bfaa13c11b056d507e9a2910ca83346ac29e5413aa263f02a05c68d057215aca5751aba35606daa02cefb03223d4a3d6cee503223cf2289c0fb201513f63d6851309f94f9623c847b1fb94f36afb93cd10b129be53789fb096e29da9f1c46909063d32252c4a5097a2d426d7cdaf09562d7a9eed17927b300fc0d481a312ed00960128bba9f2f2ce48e58ad89dcf3b9c7cb51db826204bc54c512fa25e3f7278ec4691e3944be2348fd4858f476c1634d959b4244bc6ca53d59e8a12047e053cf9f1a3bb41168fcca547075c95153cd8ad623e29dcc5e5272546de0c184f8a01700f448880c29ebb159c8db4de9856e48044b34139807604e26c1d2d50c2d339e1858ce68913360c06444719296051a236cde908da12242384caf8eaa1aa256ec31515b930d661a900a981730342e18c0a995732ac65783ff080a3d729dac5e907d54eb69de857915ed13b6276905aa75350dc08dc11f0236077a641c3890b8e170c64152efa9ba4bba9d2c5e907e1450e8839143226d2ea65888c8102562e6225ac757096917a62f48ba8a23344643ab870512bd4b9e26f845ea0731f6cae1503583da46d213fc63727da09fa817c31102a52b761868adc92d3159c973464b8c9625a2805cc05156212dc6065009a01240d41d89038a0130edc1de902e9e03402480583fd1e014e86aee8f68a59f105496793c6a7130f244e35387a86a364a9bbd5b921c94d569948970a67f14bc0db5337aa563da2990c32725d34ba415c531792225182988c9432b6541de01c9076a60305f48c343f387e64b4a97dd0e52b724b4a0abc4a10936055c58252f18b8630ba1f9d5b907e5250e2b989429c63425c21e4a7b94f655647188f54979f17142e38bcea5df342c2e18d08a5b32eb42e18baea5ab166438585e10c294b2e2b39592a583437491789088bf315e42fc4a5b93ee298425b8a5aa2ef00548bb4fe78b8629827f2d0df0f051fa62c587e89fa73f4c7f28fa30b164c5c1bb47e98fd20dda5f8cbf11fce3f5c1fe8eee9fcf0fd41fc8ef697e33bcc7e984031fcd2d9e5b38bf106862f7a951c1d1035d01e600d807891fb0b1447e48a9801a22a249cc93927c543362da90cc8a07146428148b98a1622e25bac74d16e9440e33e9386809b1d5c026433d8d0a440a030c06106794a2626f856907e2008c2b58462a50b00342bf51d58b6e1d0a88dc361296d41963a48642837b05f40de4f918e9a47527b0d11b2489104e3a684129c4f1b04a05479186861e4253dca7b1ec10bf67c881ff05f911c62388e2720c949ee2b892778036447a939c687283643e23e1d47d0f8540ee1fb903a85530aa4197445b8562116c159526d96fa034c5d952638e3622ec29a51978e8e1a443674ecd8b02127a740cecd1d020fdc7434ecd880a0fe47664ccb98ae081c6655187813609126f4d1871bd2465c236524f842615c42b9941b0489416e08e8770804f1d2c01385509b97372c3a147198ea61b84802871905a6416c8b7524d8ea61c62923c7050e8548fe04e83eca47b265488f52318cf60b72915c5cd0afd1bb60bf86ec89632fe41038bda895b12b4258522392c231f290ad3f729d947ce3709004896b1b7c3a144ad895a47cc25a8c32895b12b455e52079586145c5595199840e466493d51ff827a04fc01646ed83b605f437644ad957212b455851f3896212b42638ab8a3e33a7410d8f7aa3df3ebc7e582211d3947667d78c099ef608747e544b1956230242588c04a3774f94a609276a33352cc8e5518d98924fdc93c518b897a304a484c909189130565598c150962305a8b9c1d7014205528aac83b12dd454ea719139a9fe536c12494f8a2530b74889c461114d440e195811f057143ee19a818113560cc287ac59920fd43ae98882dca163449c85850d795aa081c57c50cf9296050a4e5c955139542c610391ca9773245c6b08d530a122eaa48bcbb9122d41fe4b086a49acb15e46b25051a0a231424b4c9692ac615fa83bc03b1dad3df635e85ba9b071af46c14bc7843a3df227ec4fd178d41ce99b8d56a0c73a5c1258e9ca0bf53d47514f97aa523bec1248f96a0bb159c2b986a4a0b7062429a505985ea057a829cf8b04963eba7bacf7504963dea828c207198d41362f7823ea09357646c95045a48a364a816c5ef0e8540ae1c48ae109923242788d02b1e213e561108ffb1df209347ca502b87fe4112811c535117614f280cc15d0d82077c1968742a02f559c1d293ad250d404662495672489403e7de8eeb049a3e2a806d4e3293a093c45e5007929e084a802c7530e29400e4b0895b05b9400634282da9ff336dc6c48cfb289e31d27c8c6bb06013e0602395469ee313246534f6f89261d0a7b5c09b04853da62c986149ecb257c88c4dbd95aa31bc63a4b758e9e1d1c6de4ac596ea2a440988ac49ec71644a0c8ffe9ebf229c0a94f5b812a10827acc5ad2ac53cde24e86c29e672d6c0958bc88ddb178437646138b321f6c3094f2f92c2493a793c96322d53c562d889489e1b2e2c87d8b429e1346847ad90dc9e0f0e545774ee392c21aac2b386c29dbf26541084edd83da06c2765d2d505693ae635d87429d63016c10b4eafa642424a74ac94f042d3a0e17987428d73440c35c4e31890e122c7fc4e27890e11b26f4c46d0916461a092c1250059372e37286bd0afd) (q (ReplayFast.packedGroup 6 0xb9403f80450f960b7a172c2e500c60a2caec42e5854a052485589d4854b0524a764183a8e2341a0a4c66300c7364ca63818300c60b94309807f29da2374a2782a521d21b04922943f245e47bc0a9814909762d941a08b08854b083485583d30b3a4aa455192a505b1060e172806329da3c2403f406380fe018c16f4149842a12d2031c2e529da254400682e5029201fc8f782db054a3e2c6c99245289e5764031959f042a48bc1398183008604fc4eb94fe830753140c181ef05ed3e2e36586cd1ff92546172895129d93dd624f8d9292a301fc4a882de954745b40e7916692a342ac172895113ab0f4ca634951841a01fc16d80471b2653c4a27938d254a1ccc930420d84da0832490c7430b621b0a3f2c01b003a549c2a346a7a8de0f4a31bc1d122d90b9603f861302924cdc35385950ba216aca3d8ebb2bc65794a8c8637154646b49c882e50fca17f44a882d911ba0ca43a1875712411a9eaf195e5266e052403f86a713aa546416f91a115473dd410d906293ab1a9c99b863702912486a18830d16c91f963f284c9061633923f2cb61061a2bea353c07f266e2a8c2d795e50fca248416f82db0086045c3538103052e27549c681ef0342426417b821693ab01fc99b89d5154757947738f4904da4efa4eacf9705bd18dea8c91f1049e39e410d8ee482932a8c31b814913aa414c7c5900907a63b547dd4f8ba9da47bc7de959f04963e2a829d1ef1f7a092c7c59043820627324eacadd0293410c31b800d029201fc82982d929da531c2cc83d3234641a430b82150b721c2c4ea50538b324d049274637a66e410c2ca814900fe0b6456e867d2bca3aec2e895190b56040c14b90530126090c19486370eae56ca821c14905be01fa76acb190b862c6a497cb290bfa2cb2490c27512410a9e2408f428433263c9524149a30653b48f78149125e3ef20a4d18329da003403f928102923b5402193190342069ca638d93132a0a9c83441498bce0524821888b04da006c2b3839304314a068c194ed0b36410c927d1691da9460e03f95e52bc64cdc56e9183234346b44a8c951027a521a4a8c093008600b4081895102b6364a8c1d337220b414c7de4f97808653c256ecadd1f792a8e46e8aa329da3e5c7de91ef125f2b741258f8b020624ba7cbc07f154653b47cb8f0985aa4704784504384da4d84a8182969f2f01fc7cb82db022e185c97c94729f2f2a8ca76807f05b63b542f3814904da222c00d82a504213b568f78eeb04923e2a57cc11b05712a8e99b8613097a132474d8fbd2306040c56e469fa68a498429a461380fe184c34f8f9720862d6c5ae85c3061a2be41c98b0715463b547fd5043862a05ac1858dbb19c60e4c67d90431b7e17f47554f978c263e5c5ad8b5d0b863eea7cbc8dd0c261a7c7de94ed00fe44147cb91ef05aa092c1278d931dd63e2c874944f012609b492788d6a20b1a7c7de93fb0bfa2cfa7cbc6130d3e3ef4a76871b23de364c127944f28563baa34fc61300fe1a7c7cb88dd16b62d7418686cb0b862be47fe8393160e4c1c551d2f923de0cfc5514f97a20a2d6c5ae830d0d96170c57c8ffd05aa3e5a882c3150616338c1c98cfb208636fc1a091eea0874be4a7591ee8d3f1a7c5ad8b5d0b86184c7dd502f80de079c8e44f97a1d2364a34fc69f11b93c26a638d9307a643a4855469f8d3e185a4d7c7ed0d9226ba34fc61329da01fc9ad94c71b260f4ca278215092612d4af746138c261a7c9884ed596b617f45af469f8c2616542e885ad0b56250c34ccd93286a1b7c3ab895e8c274cdc76a8b5b16ba1a7c34c8b5f0bfa3c243098b409e131b2c7ff4ed5a66e1a7c34c93fb167e17f47de831502d6367c76a847f1d892cfe6d084c31b7d2b76af88fae8d3f4cdcaf2807f05be0b6c08b92f9204e42eca3982431dcd1a661e685d68d2b1c143858dcb1b25184e821847f206d0c2634f855d0d3101fe615807f0d2a0c24145831315ba576429143098c261a541c4830915fa01fc14590488d2b01fc14a8613298e109434a86631f2e53b481786650caa197c80e8fbd22fa02b477592ad07a63ec459f90ab2342124c1fb8f09220a4ed47da517d89762c82817c4bb13f53e5e03f8613052a280459380ad1dd6197c0628fbd0c024be45af4695852a2d745028b2b167202b49408775224e198ca76828b040a3e5a309d4530c261a5403f461380fe0a5430946958986132414a8e9b00de29ca309ce9b22fa12f48c1407f985601fc3098aeb071212ec572461380fe0e2426484c3194d01fe9fd807f0626514c1848afd16ba184c97c869506262a9c1a28a05224a14548175221a3420f4a309c07f28a60c4c5ae830915fa184c34ac2892091184ea29831316ca0d1c5029221205d01fea34861300fe51ac7a1869528ff12ec0a94695a5f22a8c098815280ff184c2e18fbb28d246e403f8fbe8c2751a4309869525f22a9ca4d8f428d2b51ac309cb652ad2184c7df8695168951a6a3488dca8fb0e5421e54758b322454355546f884e0eb2a34d46928d74be40a254698d5251a426184c91f7e1a446d05469a8d212f46d383471f5d51a66df8fbf0d2a367aa32c09328a309c4a464021804219127cacaad00de286a2bacf950ae9513e86e90ab093612742db9410a88f17f4322543dabb208449fb821302b6558aa1bd45315820c4c55645d38b5a) (ReplayFast.packedGroup 6 0x24641d7831705060d641478357057604a412d825f048e0f4c9fb94cf16f646a4a609419084635ec16e8f6f0f2d35ee18b82d11af60074a054d7b862e0b44a05802328dd1e5ea718d7b20be1e5c7c74d7b9fa6417c1eb83f9172635ea7e9cfd311795066a649418a3530f4c4cf82dd023233048d4841d217a10f4a61852d0bf2118aa67c28302520f4c9fb8919062e0d64147835704b64234a6085f92992108cafc8817296d3dbe9a591d1196a42ea40bd17b09c23dbc40b54b7a96e44baa64c43d131a0e641ca841d12dd5306006860f0c121c24a888dcb1b261824a88842326925302a61c3d3269210f41ca8d92a9831824307800d0b62372c00c83ad123e52b2a5ec0ab172552de23f8f88a7cb02842c047979faa1e5c7cf508d85ba267c45349b7887a0e6420e8415136d3dc64af91889e4f3dc45724ae78952130c5734ced99da130c5804cc199821cfc2498f2699831784a888f2709da3302843c00d0c1e032438b50818d0a4982195c1df0656509a244c73d091141be81f843a92334e5448c5061a9ae3a9a40bc96322e111be843846e88ef205c23b446fa0c211bc8375067a11a419c2399080995b32b42808ca49773329c5c285191915009648b802517712c46588806f149d420e39a94aaa0d743746c94b83a68a48bc9f2447788ee41ac23390828a3f147c28885151705147e5c4851f19214f96198832f0d06506a83cc5c30c893cd68338f3507f241e2888c5c322214f365dc85050a3e2f125e6cbcd0a0e2f1269bc2f708792466094800d06ae0d641418919062e34dc9e6860f0e2e1cec36d80c90dbe531c6c9839b270d4f36af686ed279934de147800d02a64f9430787170e761b6c06486df1a6e16b49c34d379a6e0e5e1cb83d2a7cb57b4a6393e51b251bb61098edf042216cc2db833d0ae61bb4008801d297952ce9fb82131dbe16cc2db81d703b213b425148df91be322a1cbc39708794f9678383d2a5c7389c6c94cbba5c648ba48cc319051e531c6c9919d087923de48c88f70a2232ea9e6d3e51d4d4b8e9a290f8867b084c76f833d129d3e267568ffd043e3e2262ecead058a3a62094c1290b3231741ab83590aae4b6c38892e2a6db02ac076533b9ea20b3c7fe4b939dfa1b2477c4129851e45dca54828306b2317412f81292b764db49ca83c90846491422f88a717264cec1c4445f88be3c9c29595f8a677054c25b8ca297272e4c16381531bd2353c4be8a6f176e437e09580ab1dad2ede5db8bbe9de717e49e6853a825352a41d7828306b20a3c1ab8c5d04b6097c12393950792108c9ee8911267645dc18c82bb05ba52b44cf940b21d60ae47af88a70dde284418d916716f6075c24e8a6f01563bb41a78ef31dae3bd477887dd0252123c86f540ba81625f49a2853aa95b48048014fd387f200e47e98fe8a9571cec39f8dca934717944d14c5d98ba52a6147808098bb31741e49044a79b4d1415b4c5d98ba4732889c2f72156425a62ec105079200341ab8c5d007e255c488917903b205fc21e95f708421cfc795d4611b25317608283c9001a0c648bb8911087a31742cc92e50d421e04304869498bb0d5c12d825f05ba267c62e81af03ae334624e8d92933f267c9524c5d84b60a0c62e843d06b2097c6688535268a1a3495284171e56364a668cbf1082e4f34026868c98bb2dec62e88a70a6a4d1495248df988a2e146548ca711be28ea62eca7b16f52e4e88982c696f7317452c8cd11aae1ef46aa4a11977e2ef45c98b7b0f7a284291cccad188a2e146548a3b2472322aa53cfc91e8a064c7765231a45e48c423149d582ba1b044ea9278a93717b488e5493834e26f2a46c1ab034a25ca4d2c213129e1b8410982111dbe253c00d801d134926a604d89a8927b17bc194893d0d1913e645784f8a917289c0558b6ea64b0f9c29a4f2981921c524c1c09713053c8608b8966904f209c79443a5874a0e9c2b8932493c7278c74283bd1cf9278e1df83c31e41209e4f18826a9031304a38c4bf165551be072811aa8d710640ef5469ab7214ca5ecd10717b203c2a29d0631d5550fe2f4910ca07f056c81f5001a00249ea7adc08f1eb545ce0d691faa07f0384a55502da05a4e4281ec1dd22e540ee04c81dea06f49849a295308e730b3c39c5031a06e40c4200903a8b771cec2dd5037a06e40fc1fa903ca863078c50053bf83d607944f45361806a3a6a839cb1f240a2b2a819d073299612f425d8b2a850f40cc0318287287a34b4819866300c60f4c14393f6a067198ca7647c3817a02e43e15031a0660fec818531192ca0302970c96308b94a064b095b2a4f70b6c97082de8e731bdc39c4aeb871212ec2618aeaa49f17146204af7823a258c57b523d885e51da8f8cc19205e30428f7c10320a546868d080af015a28428d0cba7015229628c1c42f018a43a69a48616a1330c345795069929e48f2659c49719652ede25b8bb6a0a706b4062500f82360ad2031d14d00c540263c584209f2f0e740324f098c72425c071954293af170c56049d589da077a031c063185525464af857e8c274d049cd82808aeb4be498c42f78c720a9214fc10b053d0b9614a80c4854b038c14041498616335a031c0631b2501fe136820d072608fc93d823c80c70524031807f054a0bdc32f82e485ef09b4aec820c85cb15d4807407f80c601fc1b5948680ff)))) (q (q (ReplayFast.packedGroup 6 0x1aec75c8ec7060a37a405f8d9288230e245758f2685fb4be400cc01904b6117c17e859b0a3e17e430894af134a502c1ac90fb28320b1c14183890bea237c20849a585fa166c28f94af2ba257b44b4828308be0f3c9e691bf29d9147e17e859b0032096c141845f0eae18244d2916d039e07448b391c5001a2bdc1b2c9c11b250bf61b282fd2bda25a40948019050643bc0a08a9286cb0bf4af685f90252006412d828308be29ec03391770a3e0d9482482b48a3f17e415b82c70a7a147a549d11f29d90bf6094801904b60a0c22f87570c12183c8b681cf03a2459c549800d15ee270453d9177170e0bf4a8f8966970f0ac455149c1a87a270257bc5d11d76250c2d58f5906060acc551c2c70a452a4e0a2801988be00644d285f9062e25a41ac81290b361844a57940b1e6e0b7200cc2df22f2006416f82832bda25a4a76891f223d29ee90a83d28033183c16f91c522da074412d8aa30c1e0b7c14180190e7640041818ebb231e4fdc1e94019a2da07440e7825b1546183c3ab828308be003453d801924f61afc4a7830294f71c5c16d895b240215cc343800d082e13e429a4a3d878e108228fc51f14f62e146538ca914764b1c64549b78a324b1a46fc4bb11bd1a7e00689b707a5117e22f89690eba4534094940b2312096c12f859b0c2252bc2f0869f063243eca0b82f30d820b1c1c490c1117a538c6468a3d096e2e1c549469f8eba45340fb825f04b60a0ca0582dd272a108c6bd463b87a6108c1d6445f801a1d54304860f229a4e54094940b0506097c21187091ee242dc1e283cf002a1a7c35d92450c76117c6af9087176e2bdc53746418e9a190234fc69f2299270632584892842372a4d2c69f0c1204a42cd82831b263d8492289c112111a7e18c940b02520c5c4d2869e942301044128ea4934b1d5c16e859b03ee42dc00a919f0e2e14ac7b8825b133e010414189a504be18240068423295a51ac8b381d719ba22f46af9087142202ac5375087a7c63e2234fd40b0d3e1d5c8438573009a0c5c094859b25a20b7234fc31728161a7c16e825b133d1a7e094859b216e502c16e8709062e1d5c30480150a6a096c141869f11f21a343408d932842126a637d49718dd0b1616294e287370e6c24d546fa3ee04a2a35c015008e52ea050c17b01415066a0b82b29e6f574412d8f36a5a34b4415c4f378bc60f149e681d903ba0cd42f092a51e6d43ee2f190d321f6505e17785e0a8174d6c09453cda79a10fa7b7d0ab212e3dba779c3c52489247600683c51de610f213cc2790421141e48e8506a79b0f144e351c9802a505a766d4f71fba16247ec4c8d8712323425b8ae09b7b2b9c1c444c7a4ea13142638b2a9a4742ec85e8ecc998304746604d219a42170c69148b3801a4bf44594cdd8eaa118c66e4db986523c825dbcbb7153927f625489fc98e31d245c64c6f9ad614346dc4a3f9b7a31bc51f8ad898df36f46378c70a2ab1c147b248f58e9a23d2648c7d1225d323e03791c897731ca48e9451f8a3e2ee263dc1ef1151141e5398a870a0e29fa290cc8f18f614542908dbe971304fc8aa4ad188ba229a51fc4af09922b42208c389188e2e2465b8c91082228fa40bc963102d4c8e16895b8a47306d48b29186a44300d401d8e88a35326241634d4f8fca247a48bc7050e161a846a74025922e4f3401251a580de2b52897c1d903a606ba875c41d07a5407e75a83d29eef4d1499183f0970f02ac4f98343140d28f65c380ab147934f617682ef06570cac0ed81de9a33295458e8d19205e34f240dc74d0b86206c367419d8d6a0672162cf89058a31747bb821f1f51404e7f98fca9197513c4654ff38d923f3a7bec42324413dbe9fb82110b66016c2104ef381ba108242ac62510a9007e00f90ea91932dd43a587511b8118ee31d874281bb03744644eb58bc254443a14eb38f020e7a2b6c7370ad913ce08d868c872f1cd42794159a34a4d2a094c1591c4e4e540ac8599072e1aac4a186a90c1204a41478283139210fca8883d2872f05647139395072d389e38892e4949f4b943889394872f293c0ac8129001a0a3c1ac92e50e0a1a8400c895f072d0e7e1cf8f7c9a9f253c00c4ceda72651aa66ed4ab093d3326897846708fe3fca57bc0ab117916de7d48f77043e3a620acc1590b6e0c6253bc5930ba5056614181590b6e096c57b8d2c949f0a3c21f491984e60bc43f2c1a90346077a0acc283075e16dc48c812904b6097c1238a4f12d246241e98a7727ee10c4211855502b11e5e6248cbb21b905664b485f90fca14b49a58af7075a1174008801d00ba05640a38f5f12b2509c4538d4f058e1e5a57bce27170643723f2c9690a7605149a28e27075a00743f28ef3114e0b1c91c4a778a664d149714a4f8252003430786090e121c3c35d87432a2251ec1e94989802626224c3cc49197649e231dc94f0c7516de48c812904b6097c1ab828f06b20a0c18b8f6f0b6e054c69d86ed099601d46368a77130e3372376cc55149e348c3de8cc88b6f0c5c84682d10b6e175c37684bf0982281456c8afd16c201cc10385c51d651bb62eb88bd29c610ec8d494b7170633b475a86ed0832105c57b4eb59f3e0c74a6d8eb48ddb11fc1fc901f063a404a2dbc2130b661bb42db8970a353175c828955525de3aca7b7c9191ede164c8c4947b1fa757b42d589709edf) (ReplayFast.packedGroup 6 0x39f235cd2450d712ede06281ab13792e4e2c5837097133c041fa84031e052e1e062804329252cbe2178616926b009430b48c19fde230475249179cf6087c77f4695811e039232ec345294d0d9634a83650e224e54012865f052e197418c8599087a4d0496a82f305ed197634a83650e224e54012865f0cba166414b83170d42245c49a89c11a6d245e01292ca8d2b009432f930706c9197688c87c68ca332a48178c988ae714fc2a185451b01140e2338f4c89fb1d1c37e41259076049227cd0dd28cd06e682e92a909f1052e28184fc817f084c2d9915123a9009605f829106b204a432891c10b360a0c12f800d216e4b9400880410e2218248aa81b7272a0094350843d0f021a52012d2e50e224edc35581b90ae619ec88f8ea7004a052c0eb93f88ca30a4400c446f88de419a05fc0bf0cb2006488c95ec817f197c1b280bf25ca182448b914d0b324b943508d93001a15fc759843c86cb197c00c40bf817e1664006865120721824382870b22da0a0c8a68f7103a20d92328c65d0c1a194479740bf8cbe02fa1ccc399093923de85d90bd029657da408c8f710212bde02394f095d713fc28b8d9a91d311ac47448b3a57622ca573c00d1921140e2818c6e922f07fc48b4a93a1aa40da508c09b264105c60bf817091fb0f249674635849623f213cc05b04f10e6e35e839a873f18d41cf48c98a9e23224e9c25f263109f605d9034840717ac13e40ff840603fa4e0c201165d24860ff89d2920f1cd4771402b8a8600aa466c095119913f69a384fd1799237e30f86210f3d20466568ca6901b51444d2404da9320132340c68107110e660eb81dd27c901362b69482805f53f474e4019805e013400c92cb0c2e24549ad8399018a20442f195bb22f2247c8bd82172312241c664880c902300641cc80c5005e4d6c0269179266e10f403183d3062e0e54855893b27e2428405688bc8733003400c8617259600bc3ab804d03de23ac8cd8297054a0e649a4843c87331f4484b839507322e22152d0e505491dfe0558a248473179ca119212805f08e400c8617269207dc02695bb0bc61d5499b89212596245416e922f005e166c1e28913216e4d042f0946b22ce1b0c0eb849c805f0b7406282bb0dde0ebc76688a7102245dc1e482b911be0c9c4bb802f0efe46847778efd06ee1fb443394e506121b24798477f914e03143bf8c1291bf229c06282bb0dde459c0eb849d2bce1dfc8d08eed2a0a3bf45c991b11dad1dfe453877e902303141e99131101a468445e480d818a304c3bfcb6d144a52f461744998932077a11cc04d124200644e083170c2e1d5c9a0859b0bce0b7414c9337060e24542fa829706ae09c4137893d134a13cc46f87170d6208e41938067271213ec9de90ed03be06bc1ea88a7029a30ac81991a10816203440887cf0efe0b9c0768a42941710f484b8296938310f402682dd0032248418b92cb122a0a5c1ab911301c6046c47c82a4937f4c6c062923b0571269649e874292430b7c0264907917a0cae66491a0809b0cac026814491bf0f4c21e841b072a2482195c019122a185c19585e3009a237c0fb914d06320a5c4d183890eaa26942cd86152682178417986c105ee36f448349a5914e108c48349a3a45e11742318c4904e60472483cb8514762b946548c9903c6323a46fc0190c2e0cac2f18755009a03141638305245e0c64a0b86150b363d7c45390dd176e29bc86f8d5e8657006430b891508220b1c182843d06320bb41778757052e0d5c31c80e306551d3e2f3921328aa403ca11469f83d24efa2f1c7550a56241a299c0a917c111b60568a0a84fb09f4a2a43df934640ecafb404d80320f7c02680432636051a026c01907be4c6c48a861725f21d5c8b483192336118c02682c726920e2405185e308da329c6458ca509fe14ca2f1c389014613ec453853382a6329c51d874f216901363ab92f9056e0bb4a0b86e1009a495c4e843df8032185c9a480190c2e1d5c0f783df0bc6245434f90a3072e45ec299843c8d3f185c97c83190eae0a5c48a87091232262434f925b26d634da34fd363282e0bb492b87e48d032ab42648bea8bf30e5484b45e38bf20c642f145f9a54644bc0db8019122a185c2f181ef12fa06bca13829702f64dac90d82f304ea25c22f1c01905fb4be430b401984be0bf4a058019254602fc0db897d03de0c5c16e801f254a17e434085310eae0a0ca568533a96a364a17ed14d05f9147e23994e485fb006497c82fc854b4d2cafb863905490bf617e80bf00324d6c09e813f001a25a42fc938d05061cd4399825b04be4984af6927b0a3e40f418191a3223d147e0f785e5213a25dc34f42a58a3e0a9217ec2df017f006405f82fd0252166c30885e70bc649840f7940b0bf214cc3ae85e11ee2506412f8319216e0bcc36082c720f645ac1c48041117a28445738a6f00de2b92299c019017e0bf40f7940b04be46aa17ec2fd017e17e44b4801904b6097c8a6938d03de0a0c39a87330e6e57b4930936328ba084ca76853327b21ab2299c533213606d44d193888d77265410b451f8036085a17ed14d05f90c16182845f88be26fc7a2445f85960b247aa43059f5e3efc1678f4285fb006405f825f03de46aa05fc0190c1e0bf4094940b216e00443ab825f036e1c2429881ef20f64a8c12d923b0506183c304800d0632)) (q (ReplayFast.packedGroup 6 0x3c5c23791892bca08fc7ac446f9856454c9098d7a81af090400686a70e3a0a3c1ac828903e60a542c185810fca077c0d0817f028e0c5c16b94b301ae3cc481f85d71e3a42d4605854d2256136423746a783e61a9a44bd09b02891a9e07c894a895b09040f98470865b25b4196809b0bd64ec21d5d34902890e9e81b874284830a3c01f80430512004c008889727ee09041d383c721690e9e14493f7051e0a541d3903722a629dc77343a785124fdc1478359052a0eac1d4841b0bae1d0ca7186c11a6909061448897051e0d640098011074e09042f7951d075210ac8dd43a7912e004463783a7078e4a621d3c03f0086225c1478047002600441d384ad1e521a9c60a84270ae20fbc7f543a788620e9a61acc3508624fc2866c3c70bad31be6379025851e5472637c03f00860a2444b93f7051e004c00882950bae31bc18b8796912f225c8668043007e075c1478289002600441c88c6f248a0bc41768c35204a454a866c043007e0a3c144804700260a5421883d3266e57941208f599dce30aa44bc897008600fc213842b051e0a240098011072252846374897851e00fc0218289008e004c14a88971eb2577412090cd27420fbc9f48feb17fd433614a828f27423b9a7acc897051e00fc0218289002600446379245186a3d6485ac8bd29c6454c127925d29393d6614780430512004c0088295265e447c9658ee698df0844a718d3528ed225e01f804707a60a3c021828900260a542189337112e4914af282411dce4fc244bc28f052a4cdc0f980f903be10c40218047002642d47ac84a1093a0c642e8932b18de04fc44b50b58862364a117c5dd045d2abe55a8aaf128e2aaa83ac03926ca4782833d121245941260408062a08f16b41e38452a07b047458249758a5a4a0a37dc74305de25d2302c6fb0c0910e614a84389eeb040c21f498f931e267a152c2a51eea0f341b24f759eea0a94811c65727413dd61528657254e04a279ac60d02510a9615290c11a6f0d940404a4f80a60392309c05924910a965278d37054a16647ba870b0e0a3cd41b2942f216e1d0c00889db0cbe0a5c21e80e30c253dd669b826a9e6b3c94527c2a50cbe293a792c65f087d34de1528d37004a56d2788d349165d0a9632f82a50f170094a3742a58cbe0064152432b85e6084a152c43f0656185c965843b0eaa0c5c0fb9395052e178c384863901c60a943a1842122261e2c0ef8ec905b90cae195825f065645a41b2865f181f0314465d0e9087d0cae32f832b26b60d92195c43f181e4e5432f82970c2e2454965801922c24d6cae786390bc625c48bd88cb28ee0cac6d8c8271179278ea8b8db11e490cae19589e2805f00bc73c4d378cbe04a2607c65f2815279610f9462922f26544ed4539972e034c5bb41f59a6e3cd4754414b862e052c08193cb02fe4a8c89781ed06b207d429c93290e2a416c39d8f748a734f2c4c681b683eb052c08181ed05120d6414a842b1e21052e0a5871b03ea1d5c811424d849a245a0a5c1f5051e0a5416e81f3062e0a244f2842701f20d6408d94ad067a0ae4607814b0a723a9a607d3450dd6062446891fc93cb0c5c0fa828f020635ec8dd41f583ea0c5c3ae80f913ca4ca481384f305b9279618b828f01f2040c3ae8289086210ac0fa829505ba52b408d833d057240f44f290471dce0eec60783291e29411e2189476a07b25eca4e49e5885610c42a689e4a07732b486689a493cb10c44f29476969724245a550398b8a370209dd205027648a2406c80d204940de2f7824088df2ffc6098c1b08de306244bc53d112e40ca81acd5709962c82810c0af02563b6a806c8d702fa4a7a798c39d1e61349637a8d24a0033aa40b38f509eff57a4a034f6385d6403a7b0d2a312da4a8c4ac4dab85da36ac0ef4f4d83d24f4a4f2c29513ca24bc2658c95a4e235c42fe8d6c93cb3d344f2492f852a325414a892e80d310c40344f4d87863cde1dc90749e6b0ee47ef4f318b02035a797c9a702ce32aa794c295084e0f4c96583ac8927124c2da867f0d8516ee42b85ba9e4f250c63e4f1da2f648043b84f17a4b651a2408c8111d4d3c46a56801e9e030a1478049dd922a4b2c4ee47278e4e1b3a1d3c42b074d3c0e3708e818eaa1c526d8d5171e3934d66bd925d22710eae2d883aa9a670efc1de8ea8979b026c0ef49a79d022f32277cd350b8634ca26ccf351b6213620edc09d09de076a04dc09b03b617bc4d34bcf811655b25d0cbcf1746170c5d04f01a30e0982690d50b1a413bfe7b19134870316741c04ee3849e3a72766c09d07dd13be27783f0927f159c49f446f8b8211ba607c09b02360c9c6074ec982360c9c3464e8384ea3a0a6d5c09b064e36aca134ec7a106128a762d3eb1d553b062e18cca9817302c2e3924e9d7340847e544e789ce48fa75ac4931d693ace74f83c31fb13a8678890468ed316443b44e7f8d6a206a34bc5890d2d39f673e8ffb0b1a3ff273ec5890b0e3ffa6decd691f22351a373d28b22c6090c37384f09b37093c77c4d7b9dce08348064d3787860edc7504cdd9efe3e1c1ff8ee48d2f1b2434b4825876e0f0c76488251cfd32b60ef811b142132461a291de991f0784a184a4986720d1c5244c8d948a081c51a4c6f89d60fb25f5d49d09ba092ca7145bb8e2a16ec7944917922e3c5a5f0c3f720bd2f367628ec107fe) (q (ReplayFast.packedGroup 6 0x4d2421f836525f1173e2cd92aa8b27013c3b1929c80fb164c9e88fd30b9d017e03e92bd00a601544e8405ba576016c02f89d096e7453421f4b71a1d610fa487c90f19ce2d92487c315061a2bfa39bc40119e515b68b4836480f745e401f8105010201ec39b80790ad91cde39b8081004a09840d381a1121d1cde36b810512222dc412c9227050609122b6c03f020a24448bb918f0dae15b49138b71048515b69c6836b0e6e15b25b8c5790ad24be435246d7820a4f620bac6d7053a05d25b7c039237918162c7860496db1ae42304b6ba7223dac0d74b69978e3ec224cc4990e85256e3d68f7a912f256c44b4ad18bca244a551c30507112a3e9ab8304830b06148b34a8399c60e4c67d4a7784c6447a195c73b0e6a253c1954065a25e31ec951806493571cd417789aa94130f5c8f291211f2127761038c4c88871b642a08442902b143440a49c991fe5234062449ba106126a4c5c48b1315271e0c8854c933b0a1c2eb4605880218124b7c3c5241910b632f825f13a6185c0229371085a4c6ca179349123925b60948c0e92bf015c87048cb812a4742463c2bb1d5e0b1a420c16709020efc49547c3a1f2312222dd0f924f2116a3bfc41507a50c0e3e190a30605192e00688c7254518269a4903284fb183405d812925f102ee04d935b013647dc01280bb0c12183c00693491cee4a8c38783c50c96364a04dc09b04fa167442045778d6e528a13ec09b04fa167485b95b5002a0f14951933f215a12749a48d9284fb470404dd34922160a1404d91c52a6615ac8bd83c50936364a04dc857050a09f4130875703de0a0c04d81ae84fb483405c80bd050a00349a483c51e5505c60b8825f0aee198c13e8f2705ae4be22bbc66302e202f413e859501720034af285d728f6174446592af07a215dcae542858e6a515a13ec66304fa250c8859349078e1d5c38a873b270d09f60b8866326923dd20b8c1710b26165413e86630bae1dfc8858261050a15ac2b49349078e257c122898926564e1a4afd10b26921b8438a8735270d1dfe0b885930cc6165442b90cd0efd09f60b885690b2609f43318595221609848728857269244bc86689c684fb4f2c13e8f0082e3198c4af81710ba216b4a3d877fa5f2198c13095e526921dfc88590e5087a108481390a882e3198c2e885ad0b56250c9a48171270d257e3ec8f3525f12546386870712be1742465c70d0e0e25844a84841817a42da3bfcf2705ae06dc38687071ec91d3ea1a8ad08e2f3ed41fb8fbc8aef07640bc857680571894015460b82a635546a08d57205e29622b7c5430a82356a2b6c0df052d0de683b837889f321041bc449388620092089c11301e90e6639f856d25aa534206cc52f0dbe1d5c38b40a183ba4022026c0d90b3601341cc8365054a028432f85990ad617d430b843f08761d5c0fb863901c6267444b81bb028a0b1c4538c8b195228ec5c28c8103c602ac920446f8efe304a1ccc399009a41221ceccb303bd0e6632f8599009a0062120c6230c4a319a11ccf8b2039036632f8297009b0414026865f0b2615ac2b381f300c60c5c1448213073a0904215861726521d5c081839901b2234411c903b0c150e668a991ba8483197c026828929320e742b38593020a018c18b821303e602842cd85990ade15ac2b48617086e1d5c9ca85e3020603e438489dd20b60fac120846f07320ea400d90b528ed11be11c82d12076229c9f48d011732300c05788bc873b01341448593020a018c18b81f30cbe166c2b5842707a6185ca4c875701f20e7481d8238873b166c02681050b26018c32f86170206090407c8289084e52641e98567062e084c0f980a10ade11bc384935513ba0184249839d03be13e49dc91b68483090402444f98b260284026810500c6159c18b82890426040c23784310a6911bea7188bd22a63a9c0cb854c809b0414026410788de1d3a026c65f009a185c387870903da0a2418c84f9020e34b227cd2451d6a4372237cdab0471041e2c98599009a197c30b870f03da0c6405080f9020e0bf414487090b3610c480f86c105de2a8a17ec241129901360f69395298e166c2cc856b0b26197c0f9831906b20a2407c81050ace109c1e98617009a4fdc6608397112e13e20f6c10500c5028617e81ed0cbe166c2cc856b0bea040c23784fb0c2e4d2414487570a5e03e408280a1034605f40bc8463114e3d7c4659427058e329c6548f4d1889232e475801e81434be49a493cb0142364a237c2fd0b26159c08280630512489c9ca8359036e1364475821308dd0bf632f859b05fa0d9446542fd8cbe0bf24a5c737271925065418a88912f34f480747e58ad6159c9be464d8e2243d2281c64d0902140a326cfd508d63d1a303c7530b2a1c14303864d139225421b1c36312811a9e0eb81ef0d4e06bc38ec0fb121d1a9e02a81dd03ae07bc4b780d712ad160e24d87430873138482d4437887210da2a6ca8f0a9a2da42608b6c8a9b2a3c2a68583086228222c1ca8f0a9a108c5b58b730b0640bc5b84583951e10bc2a6cb6f097a2db2298c5e523b9136612081f3112e11c206bc1050143090400686a70e3a0a3c1ac828903e6035c05b817b036a077c0ae8edf02ba02dc14a831905a214c4218842709b23c5c24b8f1d09be138405094850e8514c614a85d7298e51dc29886171af5136614a84310736) (ReplayFast.packedGroup 6 0x6640e081e10c4a0a2409b886d10e621a43e78819224e132c455824d163e41cc57984b324520e1c5918229045649e45c18b02849b11841fd8391083600bc0cc81c103c2189409b8869224e21b43e788ab020a040c265887310321d7414782950bfe093430b845107b2116c1668af5167623ac571834720950b3643988190599116e0578a9b059b0ee4902424d88c207042ff8391005e06641fd841b03c2189409b84cb10d2449c439880f10320934057942d02a509369a48a9b245a482491483d5154208ac29591ed15290786081810505120a3c14a824d03c2316c56680751d0a0f64057861726922de2126c29515b2318c03a8e8507b202bc30b934916fd078608182891f2221cc40784cb159617fc0f08a91015e50b456741e1a6922b6ca748cb515a507061479476833300bc2e28460805f09341fd8461005e161414a92ef051e302c29c82890b863b5462b81e1059a0e241a2812b23be1edc3dc87b30f1a1e4c40c91270332472c0e0821f02d90b3614a802f08c20a3c6058103020a106c97785ff0a720fec2c280af0512170c62b881509de09343ae82cd0c2e540c29586df062e178c8038ccb0a6256d45c48f04859b0b34787424d851e04141838062805f1184081810507220fec144828f005e116c67f8bff18a2342c7c8824d10d1116e01485ff07aa30346008bd520ce3e42017c53908c2040c07c839107f60a2414781f30c8a21b443988690f9e2064893802f0b4a30346008ab117aa12dc4559209240a472c6028bf3180e0e1c102815d24f2115cafd8c4903be506c22d45a5815e3be2017ccff005e2ffc6288f39241e48a229cc41b07220a3c14a853925de2e54017934912f63fea29cc46108360fec144828f0b4a4d245cb854d17462ddc54b85390bfe1d3483c8b8d2a8221cc5c88205103212dc904922d240a2e6c5ce83d5070e49e4afd8c4924e650222d2c391051e0a5430b897b0b4a2e847fd45a588c231fc14a828f083625ec30b875d07220fec1448ffb0b0a188c3238873103216942e18c568b4b48244ba84ee8b0b170c68b4461852a1184269cd3b1631118614a84611a762d82230c4cb097e054a228c2950c2e241c79c444380ea3a142218ed104933af428082491d6d110e1278ebc849b449c126441b87f610da126d1cb24520814125824c87f710aca6343d98b8a17fc76842cd862e0e446bd42a1820a0a3c03141f583e646d483d835905120a546f48967083607cc83d91b5056210ac21394a080cb07cc8da907b06320d64144829503ea0bac6f48967083601920fac1f5071231ec1478289225e07cc7b092a306320a849fb928718920b3455684b717cd0b369fb80591dce24b48a942a183ea0a3c1ac828903e60a84032c10500c90a869e5817f225e3d848da81b706320cac1c484fb052a49141508ee70bc21d8a150cbdf17a62fb45f48be517ce0d44312874d088507d6082828903e646d483d831906b20a540fa82c705d637a44b3841b00c907d69e5817f26ae1aa48569349231a364a0a5c2bb028904de3a6895282470a546c385ff051e308208ac71f0e4d044e01480eb1fbd031e94490b7002600549d640c181260964063409b822651ca019c045023242dc2b3856b27da45c45c392450c364aec10b40299fd20fec7fa8fe907ee3f6401492671d5100a67f483ff1df2011408a8fe91ea20ffc77c802912de3f7a014c3ff1df24ab46608ffd0906019c2b58585070e04dc7f780290cde026c7d4402980ce40047fe848303ea0c1c1dc804f070e00cc2ed8361059a1b1c04d94391f5207f408582a1114a1e0c3c287610f3e1d7c43f85a70b4a0f6434e838d0de200a204dd00103ea48347fe80450bea048c230922f1de61ae447c814b01263f2c4e680c10dee026c5a342cd89060b34230848d0d72134c15d9596859b120ca1c8fa90d36042c96641f584722d1209bc3b91ffa120c086866d026e0aeca1d82cd1f760e1c03381f5091e114440f87f5124e1f947c24cc187fe425477c4137821a00cc0b3848f1fca04da647c3b1270531162a9870d0a7924be1d7805e8287010c08ac1ad0286044e08a811325f9241e497829524dd15de39f8906830b00340c24201840215da575c51115d524f6399893c91d30ee447447138eaa1c4a4d5c73f135528461e48c4481431cfc05042a9860e4be20c0c181055107960f28c8e823f047c5084501852a1402659d06129c5329ead28d2289db073c2764b2fa1a63dda49ec73d1279124e2498b2e8e271b7c389473186a61d1c35a873098ff1d343a48d3e8a03096c083c04d29f503561478024805f035404081070cbe4e8430b8bff01aa32cc0178501269236c2280c0d51e4900be083865f17fe0354659829704da00ba083c29101aa292c2fa8d0928de041c12f84fb229a341c63f8b9525f21ab468685011a0931fe8a68d070a2a3402083d14d1a0e1d440f59141109a21bc948828318a1035614781f3052a2ffc30b89152596540c1449337198231fc653925d01aa041a653cca7068a0ce45ca923b19d1330614a82892a060c5c977905104263e12659c247181d00beaaa802e994f091c99b92ef1f9515ee109857a98df09648d64c4da56e137c2bc85f708c64ecc08e4c45882a4f1a216c25f0859305630b843f2692209a601c03d25e92f1eaf292b68ec7013430a442d8cbe185c08189d3085a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d52095c18d02562c848ed8ae0825704ac0968c8a8307131c0c143a5882a0e92363c47f09023d5234ec83b0fa919c6127913e8c8f2acc03a8bfe8c4f195c2eb45a7809a084a2d2c5e50ec5161601782968af73bf47e7824f1ffd0af615e82c91e8111be8d0846f0a99159653c8a750bf62962286c50d10a115461aa88548a7301149884523884614f2290d41f04c10e9e10183a689df00a48364461891e1182259c4ab1b6512b62f28f9888c34b2494d445b8e0e1c344a7424b9ea6092c79f406580ca3f6a228c35712ed02260448b6e88875554039807513ed106e9bb916287f71eac04643d9880a0f62117c42f12850236125831d011a08ba1ecc24f05990c962508d9285fb4c3c18442e183de06ba166c6f70b1a248a13dcfe714bd09a602c90f284a7042c09c424d8ed21872120d55f1419084e2f2933c8123024407a8bb6841b098c109412388fe048a0fac10503e7438c47e41238b1a1a743f7889281f3041448840d785e23b7a069d12f1ec101968618f8e805f0a3c14a80d700ca185c3ab802f05420a5402686150bc240a461a402f805e0a3c1448105020601940698295266e14041e993f722a5034e017828f052a019430b87570512035c2808103020a0f3448980630bc20cac8149153186901960178431020604141478065079a0f1406990451af5034e069828f299a048a069c0d7051e0414017806501a603e20e0c3ff20bd03e603183191de630d2069c10301f2035c1478105005e019403184ad079a048c2138431051207cc14a8ee71af63bcc6d58523147e2d344828eb903c2034c3a885ff043e5502032c0d7005e10c40fa902b005e10c42138289051e07d415081c12192083408180f901ae0d64256810503e60a540248ee703c201946d58eb9043e4b644ad832b04f60bc45e641c1854207d41068103005e109c0828289051e0a548278d7b18322acc6088bd703822fd2106c0d7041907d606b82a103ea083618c80d7051e00bc1e3810301f20d64256842708620a240f98295248a579429185a9112e0b1c8dc8f65186a508c8268ee683eb040c017810505120f4c9fb949d117a1014a734123851e0414031810301f2035c256802f084e10c4144828f03e60a540918ad518be311c5ed81f520422df40db8f61041a3b9c19586172a1a25c2106c10301f2035c256810505120a3c0f982951ec20f620fac34506722df48da8c4e8247040c07c80d7095a0c1c017842708620414144828f052a09046c38b351a8e32740918c210c4a08346c481370e9a170c43688690f4a449c11284b7040a0fec6c0825304d231241a281f524d908360178431051e109c1208c211a8e040c1448cd9040e0bf477388d1041a3372120c10301f2035c256802f084e10c4082828f052a0b8419282cd03e60a546b3824d048254fc8da8cf8859b189c1fd92292a5a1f143df912707aa20643da88691f2236f49cb82cd241236fc8fa8db687f7081411483d9a2a64cdc773432585c20814069862701ae00bc2188289051e0a5461d8abd096230f409b887310d2206489384b7240a09a461983870452261a170c0d7005e10c407c8103051e472ca9e87bf224e1ed4434824d1f2230f4147810301f200bc21880d7049a3e4421382e1064a0b3217ec2950a020bf2192c10301f2035c256802f084e10c414481f3236a06dc27d8ff91b790bf6965857a85c3040c07c80d7095a07cc170817f035d0b8606b802f084e10c4166c3891b7a32445e5424d83e60a5461d8d6707ae36d4120817f095a06ba120c295196e07cc5e482fd1e660d140578eda81af00bc213843105120a5406b8241049a361c6398b5b05420c5c8cc8ce0849b0414147824d01ae1d3412082cd005e109c218828905c22c9c59a8ad521ae17fcaa442e18482035c166802f084e10c414482e1064a17fc62f82e31b790c9606b8289005e10c421382cd04820b8483c88690492130c63442e199a6336462586231f22034c43988691032449c904826919be08a411593451989090606b84c928fe035e166802f084e10c414481f3052a035c5958ad916722d745b085ff01a61d445c68afd07260c5c8b68b0911462d9206bc2cd005e109c218810305120a5406b82e107260c5ca8183d9119207a41fd8551108e2134893886f048231dc6c594a519f909061208325272e35c21eccdbb18ea36fc4518a8281af00bc213843105120a3c14a80d707b23c8c6dd8c7519c636246df80d318e10f6606b82cd005e109c2188289052a540c6b48dbb18ea338c6c483070bfe053c10380d323962e343e087211fa1035e017843102060f641fd950309f600bc21880d72302355c28c8bbe81af00bc2188103036e035c6c943fb89f614843568aeb12350f66166802f084e0a2414a81e907b20c9463b8ce51b16053c185820723961f043e287cf109e0ba4390855087b335b46318d4b19ae450406991e7215d0c962ff824123a50b8e1248868859b4094017424d862e018a124d1270f9a22aa0e0c30b0381078673c8ee31d5507060a780d3040e251c85783610f821f143d287cf1032089411182e905c649fc90285bf0e4219c40fe929d171a1fd42ed856483331364192402f87f6040c08283910836118401781990382078412684430bfe19141248075059a2ce2124ce8504920f62221c103020a110c595424d88c20fec1c8841b005e) (ReplayFast.packedGroup 6 0x381cad8957c8b370f141e38e548a4f036429383c51c29149e71280d91c2e1b241d785450a8614fc95c87f90fee20d440184cd07c2120c234847b0a4e0f3c0828dfd27ba394a293c5bd07a6140670c8e1d018e386a06cce250072140406c43cb84b6246a06cce2508fe036401c83af0112389430e87e70ec2097c2028e751cc20f441da8dd884bf14fc08384231aa5041e2a28d4081b303641d78e250b2210d401c80890a8a15041e3829b0c3a097c3f68e751cce210c2028525082a041c738429b88fe389212fce25007204d2083c4df1a8903661d78e25007256340448e6f12361f9c3b080d91cb60f1c2808e6c81b30ebc95c83b51cda0f446e940899c4a0364044825f07960a6c293865f075e166c1b28de10a8614fc02681070c2a377c23f86cb0bca13346f588310fe6177a2cdc5450a7e10c4213847f1aed149e044825f0a4e16942c4c5450a7e0a5449c8425085e351c0568a688a4f38941e5829b0b22097c1d784351c31140623f81348797166c12f83af0112036471283c5079a140410983ca8a030f341e2859b075e15142a085430a7e149c6f38e5f01161b242c484cd106220cc3f9887b0bbe0f9471b85610a021bbc34b458989064d6c6ff45278b360e0c2a285430a4e4ae4294c38d009e375a293c7f90fee1d8441a880310b6177c29385291c71149e2d185268a53197c08345278b12166c2a1853f0d9213342e484830c7a4d6c9a08df48797150c29f8e671cb21b2495c87f9106a1334241935b1c010a6e12f83af011215142a1804d05360f441e38dcd1c9a013c1c687f71006195c9a09109059738d42ef8e4e853703646f2825f011238942a28e550d920a6c2118f1118462ed40578d4a8537022429f829b187a2a140568d688537097c2a2853f084e362212fc29b23ee036471282cb0796164423f825f1bb913462a1853f0d920ef4266935117250f2e2a0853f1bca394c1fe847b2af220144218527032e3912165c0891c4a03648fb829b07963854165804d0b22134423f83b10a52177c41b8dde8a5315142a188010fe61fd43f39381071913462c8825f086a0ecc31395ac859739341658de6879702242d3804d0a520a6c26891f701b238942e9881707963944234958b1042200c2ef88371c690f2e04485a7009a14a471280d923ee134414d85d3102e277c2da82cb1bda545cac583cb10421bbc4018d650bbe27046ef45d39bfa0b2c6ed45a78cb61c3c30b45298c9e4e6a1e5ce2508fe0364336958b104620743f6887927561a5c6e183cb1bdd0b2e2c8847f04bd0a6e1658e25011203646f591f71c9e1344700829b1cca00e423f81351cce195c03e429b8a8214fc14d8403090a1f9c3f68761103a210cac585271cc606342948e59076a56bc6e84529890a00e402681351cce195c2e944d1a3ee0b2c04480d91c4a14a42d3803709a2393c24581358a8614fc09a44d19c4a036404482cb23ee169c294858909a2385241bc65f26811a6e2a0853f07fa55d22d3c5291bca122c01d85890b4e1fb497b45a78cbe219c24586170dde378c16786c9061114a629490231bdd14a624185292046399a294c5290b22097a294d0231ca91346245825e859702242d3425f87f255e43ff931283e70ecc1e08e5d03e6375212dd0f7257104d61de89af0c390226acd8e25051e009404491f704b600942a1853f1c2a383470985910cbe04a4708847f05961b2c09a8df104be13341df91cd1b8d097e41888330fe6207443d85df2b161a6c70c8e1b0cce4c7209ac5430a7e06440b484d1106e04d2044c02501b238948fb8e1d08f6096c12380891c26065cacd408984be39146f18e330b22100c044425f8a8214fc37c852910861fb46ee829b1c29036612f81030cbe036405185f513a6185c4adc72f0a8206fc0e587250a7e4d248fa8db522ae29fa06cc65f257e185c06c80c492a70ecc95c48a58cbe22923b3d573021a1d9a49cc5450a7e0a542178425004a3082496c0391235248e1e890e69237163c99643b58a8a150c02783b5071924361fb957e920f109c0124905885e02020a4c149062a42620a4c149165523be8258f13202923b649c8bed1926180465f48eb92b2509a455cfb1080a3ef2452c10304be303a060c043035a030222ed38b08b9228e4ed827e912744342b8910d166250fa43fc259260206ba42acd7924123662428c4a707fe101423490548f671ecc3ea484fa6921aa241dd09507a5205641d8815121a10bc634483b98d62b3c41d890b18d120ee40a883b0846319241dc02f145e40bc636481598da31542658ace8fdf151c9994459805a11644dc47e599524d7c6d147b78f6e3baa3eacb691fb11f061488b728f671ecc3db84050f7f3fec10e8f868f6f3be410e8ee48f673ef42028eea8f572acc60d91f114411e7e77c8f831f951e3613794908f0b0f3c0314783834247fc0d385468ed34bfcad9476385321a2409382dc8e4f48044b146519306091230cc3890ca228ea038c1e700e1179e96b80e508e114062f38501004a1862357c91129610e9e168811713560d5c35782ed074e0d643938763128657949b18329064e1d0c0ef841f0b511d8e3298db912b91abe1ac86ae874f0bb46d58983235a09bc1d386612bc91c9e11982711e411abe3578a810ca6250a390c1450e3f0d1447646df8d421a8c2bf44c7831a051409588ef0d52)) (q (ReplayFast.packedGroup 6 0x39ba360c4e707de43548d344a180664c7c2a285430942437468844a180664c7c2a085430a7e105493c8d271a5214b40a24453806642949ae83a50a82150c22984a125161c4c3728d26894312840194453806642949ae890100260b5433e845322e21b043b2870f006642949ae890100260b54229876516da47442b785450a7e351a3b2c033214a19f49ae8453233a45c22b7c0171bba10142018e7288a715042a1853f25161c4c20a84230ec90e961d28033002e0db44808011007e0ebc16a867d24b231f449f859908a6279a1d2c3af0066005c1b683a51bba10142b74765a4f236a2389c5450a82150c86e8d7e8adf00cc9ae90a50ade128625080131201128616a867d214a45c4360815d0e2610542504713886e1c3e1f78caf0bd115be2a28541251615bc6a286e5882a49e21d2c3af05aa19f4852931f218e00fc63e83bb21ba0e9233cc0072b0d0f2e6ee801700720ecc1e543fd9c3a0ff470c4673815629fa327c7110ed1189e6a884c11649169e3888934802f005c70a44e18a8a150c21884231762350c0558a66836314b40bf81f10361005e2e984e10066167431395b50f960f1400980170ce6193c2d386790d37108c29683ec8cf3174c33c4697a612126a33cc98d05c1169e01986ef0e224e749a480bb1dce169a327c5410a8614fc32791f526924a8c24e8da88c9f00cc2a285410a861a94984867909362174422864e8ce700cc3e58017002a167485680c709c614bc0dc4627836e13863138df10ce600cc3e5801500220f341e2853f1c3e385c09a88e908fa386c70e90ad25d631142708ef3043e3a54705468388fa04d2339c0330b3a0e0c6e3464f884635fa313d5b5006518762a285410a7e344c68a852d19fe2e5c055828f1499177e2cc89391f49012e2a2854309a20e346e6804b007e248a2e9ce15238200ca293d2b909a2375a22ac673021e1152292c0330b32197c42c44f9877a162c1bb4441877a162cac79572876f0ecc06c425b87a21da206cc25b24d502262cb85530e8500ce06c8ddd1c4a00cc2ef80330112201c0228e2524ce0dfc1e284f90882375c1db8dce89f3381c1db8dfe8883385c09ac5430a7e059c1dc876509a100ce0818089100e387c044880724ce00cc27c8e25026a110423483c30a4d04d609a808889f338940448dd708d20edc09a8dce89a315142a1956e853750ac72e4135878a54ca019ce1b0112499c4038e252a660f1409a80892a660f144038e1f0442087c70880331c1504d66eb8dcf076e11eca158dd48113389409a8089053611ec729429b8536022626881351c2a00d40448e251c3a13e471144d19c2a389423f81351c3a02247118e250b22100429284d1107e210c3f987ed121a0dc41d88e1f1b8e38649eb8e1689f3164427c45258802149227cc40109f2149209ac1351c290b2e04a80930595169e2a0853f187214bc61f459b84b24c62280cdc51c1238041da83f7000504d62d385011c4a174c09a942b1b8e00d41df958d1c3504d63138e250b4a04d46e8859b1c01169601a803b1b8904d608082951c4a11fc09a86712b1a18743f688350c9e166c2d28bc71c05193e3278dc48ce30ebc1df83b11bae373c20a85ad09ce25222e9ce2508fe169c28086270ba637444678dc5007604d46eb864f075e0ec46e78415208e139c21b85550a8d193e712847f007604d46eb898b2b1a1f9c6e9876109be4adc8968569082a373c0288dc91d221094af245d39c4a00d49d583bf0b361f9cac68761076a174c3278e012616380a327c8cf2b55189e712847f0112371c01a83bf0b3614a4ac693048ba739644678dfe8b4f140407e892f0b4d017e07e805e8b4f140407e8e2508fe169c0d692bd07a20f2470b83b71c3d169e2d38e2508fe022470485d31c0224343ff93988ba7389423f8501001a00f404a88fd189a37fc70189b3076e323c1e88e068b4f389423f850101fa022401d958d026a017c1e88e751cda14a46268e668b37122c2a1853f2756059c1df93528a5324343ff941c8a0303646ee40eb81f622ca06cc0d90b36169c07584050b690f862a285411a0a35141d884151cb503ae1f08e1501d6386422085010b4e166c0448e250a7e1bd42038529108621944508e0d21ca35643898d5281d70f8470c8e1507c2169c2cd80d91c4a03ac3138543254e32e41bd8e6d0ba6374a313c7f91046210cac585290a0116d681a8d0087c3169c712859b07fe15141f088051086149406c85b51ca6150429f8d511aa614ac6ac86f71c8916d61ff87d91972340470f83c31b8d169e06c8e250b4e16d423f959d2a66394a2dac59b01b238942da847f0bbe54cc08c86271c9e137c98e92e71e361a0c3728553298d189e2a285db07fe0f843f988610ce239122efc4831be116d62da847f0bbd16d6a9984830b69177e2348e5080a315142a180508ba74a7472d45b586f6380a2d3c47b1c490ff604585450a820ff4ab8869a876f150c29f83b70d9226c495c459b8112388a294c4070a49149e2a285430a4e1fe42cd85291cbd166e2a1853f0d924ae426695831cb5149e2a1853f104620d4ac584cd0d9239b206cc0891c4603641d78e250a8a150c293859b1c2a0f341e78e5f1bae013c1c687f90fee208c41a880307c2399c2d285a708d211ec8e28e6d251239c22d3c3cd2b1639b4063825f080e39c22d2c5430a7e) (q (ReplayFast.packedGroup 6 0xcdc97240d98a823542053c0071bba005c2a28541009e0fe46a2842309c1013e0ab801709023802003c0a7009e150429f8017000e12b2053c5410a7e013c6cb40078a8214fc003804f178a15146c28ddd084e19cc6b0404f809e14fca65404f809e001c00b8ddd0a7e02ac05382950a4a1094529836f14e5029e6ee804f0156005c202815902ae0db4019853f014e10fc2d384531c12137c23a8a72814f377402780af002e10140ac8157014e10dc0dc80d91c12064472540d98bbe00ca053cddd009e005c20285430a7e109c05381b901b234a20dccddd002e0fe40ab8e010322391a06cc53f130a05640ab801706da00cc26f83e7082a3e647308e0928f2126c06c85951ce9029e6ee8017080a056401980a707ce10547cc81b8814f377400b840507f2001c0198e690e2214f2027c007002e151429f8bab1766013c50984270c21013e6ee80170a7e001c5d584050a8a2ecc4928543178605640ab803906da0d7401980e7014e071421f8453075e169c1ca84df1c1239bc73084750ece03640278e7507a237620e2c017000e14fc2a28bb3084a18420acc007002e377429f8159052a149421281f3086a2eac0e28b9e83e7377400382950a4a109400b853f14ba294c0e2c403038a15bc0f986571ce110d621a8ddd02ae005c1b6853f015637ec6a945258a8a14fc5d98d47015629a20acc53f02b2091c2928d530a7e001c5d5843502ae005c1b68dfa8a4b00cc0e285310add056600380170a7e056429284270b122eac308cb9f06de2eea2c4c1590a4a109c0ab8ddd0a7e10d42c48b271a0e18440c9810500ea3712308c4351c91162600b8ddd08063922292c00702ae005c6ee85450a7e2ecc6a38b352b42100c0968e0482b314940038ddd0a7e10fc2b980250ade05645d54573a916305a292c0071bba005c29f8405175610d429281931c9114960ab8f44886b055c6ee8191032e38120acc1571bba38240c98e72800f055c0db81590066001c38885b50066001c0ac8157066e1c44a44843e866f1c442cc865b0c5a41fa003c1590a7e001c19b927502ae005c1b68ddd0a7e0fe42028e691c12105426f8e6108ea0ec468f4337802e150429f8d611a620dbc6cb41b987623982003c157002e37742a0853f000e35842028e090902365a003c159084a109c1d784fb031a005c6ee80330d121cbc39585430a7e14bc00384531aba359c6b58395037239a4832858b086906e66ee8017007215142a1858f123617f421a87e720ea19e472c40078a5e056421283af09f606340ab8ddd002e00e42a285430a7e105426f81b90b1e101448d8f230fce091c3b09075000e0e346ff95771cb506e60ab801706da00cc344872f0e561c9429f8e091cc211d406c8d9d0c8636820acc157002e0db46ee85450a8214fc6c281591a8e10dc20281b909be14bc6bb833708ea382219bcddd066e00ca0dcc4370a8a14fc6a385411b0a05fc0ab8ddd0ade3b742c4843c82b314fc2a28157002e37746a383f91c0212046bb415782b2055c2b981c50066377400b83f9080a39a4388898d037214922dac427084a24d20dcc7110b3200340dc457382b240ca292c5250a8214fc0ac85451b0a055c213842508a63582292c5410a7e05646cb8017095b34c41b78d60838b005c6ee83f9080639920acc15702b2108c217843108a64e542a285411a8a07140194453802e377401983f9080a100c73485a71cc905660ab80171bba00cc0ac83f9080a100c7348e650e22114c250c3bd077e399c12d8dd088a700cc388826b1bba18742148e2682b305642a08d05006632d4250415982b200cc9ca81c58a5a12820acc5410c4d055e2a0815702b215bc0e28453084612b46a884e1964a130468244ad838a32d40e28033094312840a24453838a114c01984a185ae4532229c145006607149a487db13120fba1f0c4791c8507160ab81590ade40ca0acc0330bca0bfc2cc815702b219ec8b8929509d213ac0068dcb082e18c4a4a939b295e004c13e88f682b300cc2f282ff02ae05640e284250797241c29842ff8b321c2c32d8610838b005c019815702b2105c0e282ff0bca16642928705074b00346e542ff8a8614fc2298d2882b317942cc815905fd0716019801706da10a4215853102521f020abc033263e071420b841502ae108c21483a5095a388a1d2cddd002e10142a980330b6a119c1f08e5b0a560f2c9408e6c82af0714019931f002e37742a085430a7e055c6ae8da91b1e114c20283e71a5210947cc86e482af071420a841700664c7c1d280171bba055c39a873b0c9a003425084052065128620b80170066150429f8e6f09c216542338dcb07ce365a0e2c127074a00cc98f81c5094243542a281570cee4b6c7738261183e308c2618ab4838b12842cb84e70ae615542a981c50bee3c6c24c45738066005c6ee85450a7e10dc6a383c7080a138438883378bca1624ae141c58066139c86a8597066e005c6ee86890e5615140e281bf0e4a15542a9852d0a56151c1d48493208e13842028d41174a33bc6a683430f2913866ee8017007239bc71e8e7508aa119c8e384f88943005c6ee85450a82150c6bf85731ae6350c296836f09c23442229c5430a7e35741b78d8e874b005c6ee80330a8614fc85282d526ba0e94229931f26d2431c00984a10d82105421192791aba363c20286e588ce) (ReplayFast.packedGroup 6 0x39aa000c0051c36005c0018033001219ec07a93150002013c0288e070b1606e2004c003009e014400080090b16381c02f8dd68013000c05380f5009e01442d2800100120e1c1dd85270ec21f9c1bb84811b8a381c0dc8221054a37e207ac04f00a216940008009070e0eec29387610fce03d42c5815906ed03d602780011c0e375c3418e70800700040048387009e00cc33d83d3000e010c8b89233001a50ac85e82d70342000c2c080f50201000e0038001009e00241c383bb0a4e0f4c0288095114a02d400141018232010c0ab802d050e41ba027c0011c3e001470d805112a61fe441a83b1002e013c6f880070a8614fc708942b0d9a387423c84cc809f001c01e80331be204648ac401780a2000424083b71c3d000e3b087e7002e1fdc40185450a82000c2ad83dc802f39a4732858f08f20dc2000c033002e19ec02780010cb2003439194e10ae216ac4b482ff248d029e081800680030004711404f8002013c711405f890204d2027c001000e028c32c805f014e4acc027895b0189013e2a2853f084e013a053c5450a7e0094483804f8862061c59a4017800200147378659009e005c02fc00700660f2c96e404f914a001a000c5bd001200140038001014e39441d883d1009e100402f8e6a814f0004082800707a24af4082803307a2029c8e492ea814f0f4408290e3001a001c01e80330b2a0e1c87688ad02e24c22025c0071c0231347024001809600cc2ca8009000a00047288dcd014e394c954866312a1029e004800709a21fdc40182cb000a39442fa84fb0d0637f4019867b0b2a0e1c003804322e24aa4006923728c10006053804b000a000408081c508f2100412f4101809600042c780a70bea00141c38007006a0ed43b087e710e20ddc20081f303fe04047318e6b278202547019173008610c44d98dac820307cc2d781ff076a1d843f3804b00661654003867b0afe4f040d880330cf607fc0038e651c0a02542f6804322e24a540ab845909d604044ca41f3806a012c1da87610fce0ddc003803303ea4f0410d8c4d03e5086e1da87610fce4f0402580330a0238ac45f821b1c7d07d61da87610fce0014003825b0065029e02585f50b7a00140038033009e01441fb84010b1e07141da80a70ec21f9c0fa825b9cd638b49e0821b1c064dec72041f5800a071401a804b076a1d843f38377014e00cc9e081b903e7381471788bf04360f820e2c0071ba637546268dd0814f00cc2ca80a7076a1d843f38005000e07147318e6b2782233c70141c5876a1d843f38007278206e47328e05012a055a0dcc04b000e06c6626942b0a01055e021811923f6186c06140a7852a24c2028c0091c29013e00380a30e5e15140df81cb0e4a14fc6838cff085210ac6848a4b24061922025c00907620ee46e640018a8a150c2c783f7121a000c3f9838d0fce000200bc0070206028c73788a513a6197c4ad8934801300cc2ce9095000d001600280070066013c232846b0012012c22a91c11ca6005c71d404f800a001c027881f0fea014402581571bfa38a409a80a71b9a4ae401e80fd00ae43fc72a4157809e207c3fa80070066167440390db07060ebc293404b903e1fd400280332382014471480a72572012c72a40a7800e0ebc1dc895f1b99013e00285410a8655cc22a844f0212013a034c21f1be5013e00380330012010c0a382d5238238ea004c00700664ab46fe40058a8a15042a184670762013c227844d000a0022027c5450a86207c41187f50fda0e2c1c685592701005e16a92a0800f001c03480a71bba005c01c85450a82150c23383b1009e113c226800980121574a36838c809f005c03480a70762001c2338ddd007215142a1881f10461fd43f692c50715001e03480a70066013c0d880070aaa03640ab80171c06120409a83b70762374c73683d10b2a06e2034c033009e06c4003855501b2154c0ab80171bba151420a84e70b2e151c2d883a9142201a421785a7038a380c6e98e6f02ce101458f41c58066001c02784150362165c2a9855509ce151c1d4842f0b6201a42d38157002e37742a28467038a38242028d40838b00cc003804f082a06c42cb85530aaa139c2a383a9085e16c403485a7075e284400b8ddd2aee56142028dd8814f00cc02781b1000e155406c81571bba005c01c8dff014e396c24084411cbd036626f85f72079029e00b81571bfe120406c804f000e377401985950372108c2178431014e398420281068373150468e80070362013c01985430a56137c4bf86971a35036602781b1000e155400b8033075e0ef433881f51cbe0364295825a81b3005c0ab804f075e06c40038555077a19c40fa8dff0902397c6ee803301b210143278e6083634e5400340a7804a14c2027c157002e013c0538159890211e470240a79bba013c0ab83fd1be1013e00380a70a5613ec00b8ddd009e0fe4abc87f30fce4d9c0ac848102ae37c20accddd002e0fe4003803900661a24397872b0a8a14a46a08d5920ca10a46aa404f800e029c2958157036213ec00b8ddd00661a243958545037e072c3928e01009e05647348405174e35046ac81910852108c21586ff2662159444e83bf25bd0566003804f014e14ac00b80330a8a124c0ac84a11a1d056600380a70a5600cc21492e4814f005c6ee80330a8a150405380d907f2101473487111aea)))) (q (q (ReplayFast.packedGroup 6 0x134614182450719133e05580ad0a990426a81810883db0ec45d441098212197c0f6950316e507b6388865f03da0062266d349298d11b61de846d0a9913069ed81451e8512b635494491ea9128615683d28937197c22691f6892b24cc031408988460222249c3651dcd07c689581f12b9244b40d7447585760c62235c03b27cd119e4f28e8888cb20f491f83ed2a46427c0ef4461a17e55b222ccb8b028a3d1222bc3f109ca13a43738f2c839b13c49d781cc88ab00a4845412182425162158c2b121020ad2003c2bb000e0c1208dc2df05ba046c17682b888a70b3c7a9444f81aa0f24031444d81aa0f145688435005e282a220c02f085510d6218865f272a10ae2d38018884f5794456405b80b64ce21fec5170a3a2d0205fcedf02fe02fa1fbc0cf01e2473c91642518152094489e87b8871f4bb41c743b59afa2cec2618d8c85d3081c441872d05d10ec61d883b5152d0e5e91b8135072d0f86383870d0e850f761ca80e30c7227521e5d19b026a44521dfc28b11a10ef61de8a99077e2eac2648bae877f2a645d78423174a10bc5d683bf205e283a1dfca99175e13242188baa877b2e5454c84c1174d0ede27d9394876b04b40988ade875b0eb423584811d850ec6096812f17010eb674684671d1d0e3601282608427168c230404d81ce013431e878b021300943e0404d8c7a039c006804d0f8e175c0848018809b18f4073838d009a0a5c10983ad00c645341e48e30875b0d941528913193e00621c6c0e70102170c31e8c0f130201cc60a8ef887170e1c84b43838c0252721b7c3d3066f167441d42fd8dee0bf430142ad852a0a34148828b05590b2e5f094e6855b0f1415683c70cca10bc21283c9066e4fdc14a88ff06ca0dbc1d6857126e60b2a1b7c357052a23fc07293f706ca0dbc4ac929f05fd0dbe9fb829506ca075c030815d101a0bfa19bc2ad27ee0a541e28365085e0f1c1e4809305ff2fac61542cb97d64fc2156c3c507920a1a14dc295051b0a44062427da39e481213bcd331d65097e0298420809f438c02789912491096ea6994812069086e76b8f5307fe3d2a0ffc7171f6100ce5148033144d07d620c8a4e83e722bc27a84571161072e02181170c3653120acc11912ce008c0ac811a838b48bc46141bf9e120a5a0c2c0130036008c4c1818526ad06e61698dab275106c601182ad0489063e84a8260830f0f2424e4179a72a30aa0b5c94f223d0566137823c82af055c2ca86a30b3a056433e82b3056e05e400e8023002a4d749a481ef0eae0d6c17081b3284e0bbc22887070e864c6c13b829116e203920acd2f902b2429491d81570b3a1a8c2ca856926920d5c1768959235a09bc08b93bb028e52441488b7082b31b8491d81570d4615a497c8319229625f41768c6f13a1055e33e86ab05a64be209ac27d0e2204d432f93490a6240cc2168bf0826b45a49ad81b68253098c14686b6823309c4a4241098e0a1c2c3038f70820f228c834400180021542080c0010e6103f600085d881eb000486540a780024942047c0010f3501a6000876e80bf00043d040518d421a8c3c0404f80aa4922025c117135500ce26489ea805b010c0614007912e0b1a001c595138500060198e1f00a2000c01d8481005a0efc2a1853f02ce133c41a87ed06ee163c00080071c460f1c452402d805a371a019c02d000600cc0b38dc68067000c02884810076150c29f83bd26a613e2016c007000a00060008e16800b03f460140038002001c0198003000a37f46ff859d078a436a002c5d30007001c00180050086013c02f804b000e00cc33d9171001a0464021802d25ae017ca1590bd0aae1e0c39a94608097001c019867b22e20004025896480bf07c485e404f800e010c02f804f034e42f202fc007001a04640218001011e037401695a100ba11e414d404f800e010c02781a12179013e019867b22e200040ef804b892a385a002c0070206000c00380051b8a0efc027805f00d2382407a84fb014e012a07ac007009e017c0348e09084605647028401020d01a6012918280bf013c0028dc5000237fc1b680070a8a14fcaca805f1c120d9401288cb1bf203140b591f50b6a2cd202fc0030a8a14fc02f95a108f2012c1fb8d4680bf00046ff85430a7e10541ca8e0107ee3572027d4c7000a37141df804f00be01a40008dff000615142a080f51a26343c0ac85550aa6266a07ac0011bfe0db40038415085238044b68e09014f4fbc3ff890c80d300046ff836d0e5e15140df81cb0e4a150c29f8d291a22294420a84291c0234ac681818f07ee30140948e0880bf381c6e28df902d61b3458d404f8002005c6ff4005800237fc60180068007000400380031bfe029c6018003000237fc0028e07002f0f1c1c84005800637142d28e0308ce0ef4002801702d637e200bc0330a82150c44887e7103a113c22a81091bee440c1758068801316542d69302800b150c29f8467002e133a001c0030002001c01985430a7e387c70b8e1b078e16b423380091b8e00d41df8017099e05ac0028e11232a208c9bd8e230fda4c3470e40178a82150c4188835103a1fb4226855d06ed000e00180098002001c07e8e170792184a001cdc7077a162c2a1853f006a000c1bb87e70fda207441a84cf02d6001600380330a82150c70d8e11089e0b5c08493748007001c23384790286) (ReplayFast.packedGroup 6 0x6840d389170e7602dc02180c30176470421e82f7001a055417781df01c3069c0d0871d001a06b402180dd01c2106409e84f70afd0bfe84b858485ef02dc0d381a1001a06b40219395197a077c17b82ff0632198c866904485ff0034021813d298e03742e6843c85ef010c00680b7035a4e5433190cd084e364a05bc1a712ca0bfc86c80b7012602e40d6866305ee2bba17fc593017202dc0d389650126068438e85990b4a0ab42b6883b0ace4fb417f42f785ee16122d2c0b70b3210f404980950172262418b91130b0916660d693948b2706b49ca94c68b1309cc9fb40018efa00022c0c757222915fe16288108aeb093c4e3455d89aa2f3a13fd22f05b907d648b827e81ef03dc0fa453f8c1a1e2a0adc15b1f2d035e0eb80d688731ccc21c446d83b211b20edc5e903b514ce07d913a89db07642764037a0ee00da280c13502ad13662ce945a89af49840be8685065d131e48e843e895300342dd4493808a20921afc35f0b2509fe13f9068890f1efc7de44398e7a10e2236c1cf1d910e7633f839c843b3d0c7a8821d1e79110657c82dc86a314cc51c428f851e11b2196c4cf145202bc50a428f899e02bc50d4289992a306a121c27104861b743a1422b8e96415a112d5091da90666ab2956a820f255487940918aba012e08383bd0096131c5958107077a0244586804b165a1594594842308622c7c4fb862301a2478c55995bb05062bcc3de8aca820f012c5968b21020e1a3c595410781222c342118b1f0096041c5658283156615945948b2d0e9217f489b886b10ee2c84aa885631649041e0488b0d086227dc0488b0d08461594594862504c62c8459581370f7a21cc579881920e60e1c254924516450246a388b20809b0aa41de404b8aca2ca402585c31655012e595804d00960a3c2b28b290e9a2b8402582831596041c59186b30121041e2b28b2900960a0c5658625020e0c644fb819910d2449c4419149040a08a43cb41998aca2ca40acc74d22210246048888d10de4442048c56516521d3408383070d9e1a4c590404d8aca2ca40838307062e2bcc02682891596092410387a3044901363048565165227dc0268107062e2bcc1de917d164e0c7c5928b2102e614240ac809104b505661de88950aca2ca44fb804d0d6a1d3408383070eae1a24367888f110a1e4c1248acb05062acc06280a9033e0cfc2278b030dc23d92083d14d206502462b28b29165627dc026871b09f61d5c38a86d1204e2c0c1a885c30c120ef43a68b2124c602442118b1f0c4603d2048c8950aca2ca439686b5026e2bcc43995bb0f26453c570404b95c22acc3ab8107012208ac025850102b20ef41a28eed015206644fb415983de4be43ab8ab30aca4d240db9165072e06d426c874302f61b741218493087d012e11581070eae2b8455984fb065a0d5c0ac834506720ef458186e124b646d4025874282b32acc57084fb065a0d5c1158757090e110437087091dce0e640ac91a888832acc3ab84870aca2ca438a93371f9617142208b0c890f159459487110e0e3d94595842d8b8613a2196c7570aca2ca48a6938d2a062c9c1de89f7068a4492115c1070eae2b842b28b290aea0cb4115937b0e0e1d0c7b28b2b0632170c1778eb884570cb4083875715c22acc2168285204e2c0c81683391f1a08ac56582892636414c4b382c6865b0cb4216871a865b0244083875715c22acc26b923704ba0cb4581902d00860ce40328f931e8a121c59044d795c22acc09a83bd068a14fa196c57506ae041c3ab8ae1156648dc12e84b5160640b459288cd06723e347c98fc50456135c5658fc7051248cc06292af13790246083875715c2126c1968575008a0d5c04887cb0e35024602287cb0122077444b8007035a231a196c49b020e1d5c5708ab31dce0cb4813871507322c0c36e80130036008c19c888b21e6259ca719297058d14060db865d07790e663ab9027190a1c52196c75712c2167435541079566041c24d8857255a1f2c773801328a1041e559832d0b123bb4083857f0779041e19685890aca0e6439e873f0eae2acc0f792f90b0214c496b81a328a2041c77385e11ed21404a7145898e7a2b84559834506720ef458181ef24c214c4a28432d8e7a2b84559832d068a0ce41de8b0328ca4982196c5750eae10b442b873d156615942898f6529c609d419690068b031cfc0f78b2115c22acc2b2853112fa514458183391e8a3f04a94848b1b063f3a29fc18d028a14fa2bfc0a9005e27da2b7c2950e3247cc0ab925a8acb096c217855d964e153c819455b808e433a273c415086e139c2cb85550aa63c522acc26323f1155e07d86ae87bf0f7c872826080bf017c4344551a8fa42822a3c5cb2455000e32980028a8b11ec6924543820a45da01bceef006e3d1a2a0c62f0c5618b493b94948a7f04ac7a245318026006c4c488a88a530ebc45245278e4e118a08ed44102390cb69fb937f06b20d5c17882f305d60cb401785850caa198c3a18527137a01141e94527a8a65284214949b137a110c4e4804501690cb6136832d11ad149686a85f119d9140693391d9020a34da27cc3170d8513d64888f2a89e30b7c4f08aa289d7197c3d942bf9e8a3ebc15f8f9c89d33f2c227cd9b1ff5097e02c825e804b116c82e4019804a453427082970032166430a85e5089e425a270c02f0879)) (q (ReplayFast.packedGroup 6 0x50c7a284f1043e4b0c7bd805b1f3912162ce84851f9d173e7e78fcb24ce3a747a284f1043e4b0c7bd91311f39169e0db94a70b4e3d12221c02f0885169e0b389928a53108c0f8448588f610c2226c4830861020e0168082813700b404d4427805e4f72201c1671e8903ee01f80fb009e01e487940f3932a03ca1fcc26d0656024a1faca8f00990ecea218bd8876306445e84351852a2412152c2d705490afe2618090857b02ac52042a981ae2f32147c6a90761065e4c485e6826b145ca5c822a80fb033c0688c52809b0afc15e8f4305863e6a002c02f000a3ea4001804d000a3ea403e80d50bad01f60028fa9009a44240028fa9009a173c7cf8fa31f5a04d403e8fa6826b0fd41d9404d800a19647d440058cbe0a5c0178b73005e001432f8935051e3ba40268135032e0ef2026c2a9000a0a3c774865f005e24d406a82971f360d4402642a9851e3ba432f802f126a001414b8f9b05520ef40cb82c087671214218435185b60d420cbc7111f4e065c7ce4005800a3ba4452828f805e197c14b8f9b01aa24d415480c4800b00bc32f82971f36001406a8935089a3e7c2018fa70b4e0b6c16082a9051d0016002865f052e3e6c7ce83b31f3e100c1fc8fa71f4617947cc8fad05b6109a1d9c29721823e0446e82d9057a2b7a002c5291dd200147cf90c107863a62002c3af08063e9c2de83c107663a642738fa3000a0fe477440279772009a319c1ed1e8918c64d681de8c5b0bb49d4462b8a222a72313c3af09ce0eea30ecac3187e13246214617806a0dda30ac431012204b41de460f8c1e5032010c5ff0041184e97d8ea08c233fdc77b84051fad12966ca84a51b5d18367fb8efb08063f6a305d22d18011826014907c89eb278c42890708547043c1514105a1e60154029801b020a45e46a784f51b26040c39f905b1365024e049825928ca40dc1ac8742867b0bac1ab83590679181e3638f4709063f721d9cfa907663e822f8c03f123e43ca2f7d5011f7d177e01690928ba309c44d244b59d3a3a241678eac85430a0c1ab897283a717c4319409f93fa2812004c8ab1dd5000e2ef80030b2a198c2e8822f22da16aca3d84b5054245340e985ef0bae0354004843d1eb6027c13045ef8cc657942ca947b0012238421e42a1845e0a82255c4ab098629f22efc22f092917660718a3c88df1e64926422f8722165411786a920ba4c242e8842f08dd08be1c88595045e4e542178950845f165411786ab08de11ae33195e4845f0e4433d86a1045e11aa2e9ca07150e1324546446f801a16546c9908300061b7c350846e80070034001446f8b5a1a62235d06b0631116612380c503c1110600680450d39000e2ca905d2612000c2e8424b84963d1221ac46b1e8d0da617c82d8861f18943a68648833f0c5c220415186d221cc89b40a7868e3afa034c0a700d232a421a8da30626177c2ec8297063e4fea053c0691952368c189819f086a2ef46cc8173005e29d40f18b431e1a1764037829706320c3c22c833b19ee409c14181c5102a0d5406780a702a243746c8430f80d217ba0cfc435177a01a46548da5069211645a14069968610d45de802f14ea174c9fd802f08de368c53a8069050620540678207120501a621a8bbd00d236941ce834b005e11bc6d18a7503c64e5427d9193222e1ddc3e99123061e23cc0cf829919ee05bc72b853a88df368c66d8b43062e13248a68d9c80d32d0c2378cdb029e0d4c0178da314ea01bc21a8bbd03c613246ce914d08620a5c9b6831f0eea36640b980691a7603442118d788bdf0e7421a8bbd19520d140a28f0d1e89177e21a87e50d5205147868f54886b2d0c69d8b43005e29d40f384351b3a01bc2ef8c2d0506205406780f10eea204c21885630bdd180e12e829722d917be21188548bc31d2c28b92548bbf091c2f086170bbd17866d193491b3a13245a145df805e29d421880ad1b4a3dfc2ef8f19068233dc4be922727ba2d0c0378e868bbf00bc123900b1efe29d4755806f168517660a28f0d1e85174e05584308a7f01bc076446f968656ec6ce84358992368a1d8c3b106cb321c7aa42a5805a3aba14bc02f0ba614fc1b285d32692197c21a802f27422454152831903ee47dc237814528ea229c14b85e3134511be06280810b9634842378e848ba7197c30b865f28de10d621a83658cbe00bc21f844d06c917360168144895b1bbc25640038cc2000a218c25b01cf02442e680e71aa613246ab40e781ce10c452c40e781ce108c30545cd885e40ca2e5cb1100ea01cc4fd409f812e027c21045bb843e3a222a3c00d0a8d10ae07d803d262d01f6215807c8b6b0d5c44b45a583de0bda2c9cd3909922c72047c0f10ef6023a2bfc0c90eae1c52157c579055e09121b2c02f06c915b62f789a889ef277466142b3a4f60aca213c6cb13b10e7655f8c41098630b217bd165005a47a20e6cf7f03990a269388288839b30b47bf8c310bf6304a08ec11d0a4d05565628814820707bc0bf86ad005a06ca061d0391a7d02de2618814805b040c0618291016e00b2061c1ad272a0bdc05b81a703421c740068043087a10fc06183d321d61e0c23840c3887e0f140618043016e03860068f2a818702dc02180c30176470421e82f7034e068438e800d035a1cd439d873f122e055418c8a81027a47fc070839d098e40fc0e6889282ab) (q (ReplayFast.packedGroup 6 0x24d231ec00d1d8d18ce0178a4e8c5300bc824461b805e29220f2c02f03c9182e0178c8c8a0f00bc28345f5805e26fa2f7c02f2799131e01784c68bd700bc68c40dd801a03722f3c02f0dd9122600684888bbf003484145d7805e1a7a2e7c02f139d172601789bc8b6700bc47f409f805e027a2d3c00d1365168e0178a5a8b2700bc49d4587805e3c1a2b7c02f1375159601791fa8abb00bc78f4553805e573a2a2c02f263514de00687d08a6700bca4844f7805e4aea278c02f12ad138e01791608193003406440e5805e039226ac02f13f513360178a02898300bc51d44b3805e27ba258c02f144912ae0178a2a893700bc50d448f805e27aa242c02f145111f60178a1c88df00bc4f94469805e2862230c02f145911760178a3088b300bc536444d805e288a220c02f14d510fe01789f8887b00bc503443b805e2a121f1c02f14a90f5e01789f4879b00bc50f43b9805e29921d9c02f14850e3e0178a70870300bc52b435f805e298219fc02f14e50cde01789ec864300bc51a4303805e28e2172c02f14010ab601789f0855300bc5024295805e291a146c02f151909e601789e8848300bc522423f805e2a22116c02f1515080e0178a3283ef00bc50b41f5805e28820dcc02f14c5050601789fe824f4e442f5902c823357ac5b284b31b4d03bea7680030bde3ab204fca6f0956027c4fd40d381164ad40c685db0fce1fac3f9886307c6497c26a8536818f1a1c98e407f86ae031a026c26d06560c5c1ab835904f216cc1544025852200940318025024e000c148914d0102197c02692b118563b9c819807f0f65013614a802525f20504488917722da073c145812705224534040865f009a32c48b3404da6ae08f40268ee70d01009614881270cbe0a2c07783570232020477380252b6a1f2c21780130ade08f2012c1270102197c331828b01de0d5c08c82d71dce034c18b807f11a213a414a81b9086215941de812d1e8a009419f821f09ee1164482856e8373197c7f541198cbe020477381190ea6327c8d6823f112e508a08cc6290232080c0dc94228357079c864806f03560ecc6118bdd17f642c43ba41ab83ce01bc26483b317f212c499a877882d750dc260412785220a2c32f9027010240148268ee701df48f461540c582d6084438394ee81030a4404082e4814f14cc0314081810206940d5871d2692198c05394c7055a0dba053c7530cbe44549a49005050a1b6c26682ad270d020604092f9052a4aec878865f052a4aec05380c5055a1c6c19b8081050d031632f82952576020438d928f21c20a1a053c0810cbe1c6c006846f251e43844ce4081852a0a34148802d0cbe1c6c14a93490cc623fc28981ef08821284a63407d85863a62025d4c70852012c68b8b0f0986343a025d4c700fa012c68584c3086101f6a63914d062e01f456f8081052210a4145802f0eb23c7c053821f018a198c7e540c5868e0d1458e93490481029e01789f5015a2b248e5953d0f8a0f5c3be8b1501de078c4ba8240810300bc4fa914d060e198c1488ab1015a03b43bc87750f4a204c111820503e901f6a63914d062e00bc040865f00fa049c1488a37143e029c52a9349018a209c50683451cf5029e30080a6824f453418b8a370cbe0a4478f81f72692295409381d483ef453418b8a3705223c7c390824080fb079ca638429051601f48a6831700de03c43ba91271026198c0fa8205239602dc62b41f583ee4534145802f0102197c148949d0caa00bc04084290cbe08b418181e103e90c0e1ff88bc845b00bc04084290eb223fc98d85df018a1a54ae48897201a418ca1481f4844306d40d9921d0c360c0a109c5931a7d07d63058bd481df01f407741279496287c3008a54823b0514319410f805e10fa086c02f0875031e18b8ede80b7091401190bb297500c657b82de804b3d5c1278ed88023004424d8fcc8023499c74e801107861f647e54011802256d400880251f8e54cc3ec8fcb0b7a3f3c336846924ce3a747a285cf021a084c7e1402580220094a998f44804b004401895b51f9e120c093802512de3f240db94a709e100c6008805b1e8a00c402292111f86499c74e805b1e8a059c0128fc9077200442fa8fcf0e361bd458e405b9f8600947e492671d3a0ee400885f507023f3c38d854480633bb47e180251f92499c74e83b90022049c23e8193036e2e62012c0c71f8a0044a99920d2b6a3d147768fcf07fe1132008c5f524ce3a741e68fcb00b63bb41e28fc3044200bc7d780250f5e004431e822d006204747e34031a4ce3a7477680311f96123c0fa8b3d067a3e7497d81fd021e3f14045835e83eb499ca71411da4ce3a741e68fcb00b63bb41e28fc3004a1ebc11680110c7a08847d78485005e031c7e283ff0116176c1c7840f087a154c2aa81f5023a4a7426a8460845b098c116821f1f1a09b47bd41f5a4ce123422e832109c607d4a714025890a499c1e683c51f86016c7768fcb1d3a1fec3b6929d2ba612347e380c71f8a11741ff855c8023499c1e68fcb00b63bb41e28fc3090a168c2c383af0f5e217c2e494e31fe61f2c0088025223e098c136822d1f19121602d8eed1f92101c24291c524ce3a747e4805b0b4d13c62fa86890dea1c6c5e0405b879a17d4022805b1f921f2c7e790130e3611ec37a8da680b74ab47e7802f1f96499c74e90950ace) (ReplayFast.packedGroup 6 0xdac03cc079075a0f5414883570516039432a80250eb6065481483bf0fb602640ec912b028a001a072caad17a62f8c24d867303ce0fda04cc025032a1cec81483bf0fb61d6c86a83ad008a0cd437d8099084214cc31980e5032e43bc1638b670ce63a72210c1df05ea0c620cbc19705c10efe1f78ecd0133006c011809920b2077a0cac75b075a01149da85e90e860fbc2cb86e30026026407c86ad129a15340ca855d0a8e32ca03cc5410eb60d5c145832b00f217a40ed852e870743541c140779fc201dc7f843ad808a197c7738247077d0e0e02293de854f0aec7ae429b854e05b2109c2dd062e11b2022c04501f20a4487641f1a006067a022c6630089060e346831712cd028603a80730551024e210828081031f0c86e4045808a128424980810cbe060c14583ad03e210a41ab8291263216cc10891bb05360efc049900d014232b420e83bb0706084a0f8c493075a0a2c3ad8183008a128421b8291272a4c642a285b323de14b432a81f104221dc42159103201a197c5f594768857197c45385cb1d8a3a7a1d6c28b0eb6124c02284a1062e012c1dd865505220d5c2d9842b075a196c44b442b8852107444b8b4a875b404480b4183808a12841d6842903050eb602284a1088610dc3ac93950522195498c854523de57243b883ad08610a6e32f829a808b10ac022429b97d646ea022c29b03de124c14880450b920a2c03c90431856197c5f544938522018a215c42f24190d4673c83ff1d450ba604883512316305a134d567291e0a020cdd14d1d3600f413480f921fa4e3439a842b1b2505ce8e68e9a82db3ec49338e9a82932654327412d804a0524819914d09264d24218812d19aa335c8178ccf0846132c663412d877a04b40f3806f029e05b43c491270f9a0ba426183bd025a358c63181730a120a0c054819a822b1d1c2e181150e5a1ca444386ce822b1d1c324886d10d6222443b81148557317474e427d84fa3524667920b18b509f6155910704fa31822a4d39319da14beae281de85430a84304451f8ef21dd43e7912705d1066e0cd816c8a1b17ec285840a81a3034428644e3891e130c242412b82560ef21d0c73d074111768d2845c894700449ea42bd83c60af224cc5910a3d124e14b831e891718e42ec40f7813203da06bc4571fc501e60e880d6809f01e40274005800a3eaa244c25928c9042614b810888cb160422bd349047910d61238d7a87cf154408743a38bca1192128c1e304a10e862f68456872f08f493140418082124a19dc58d0e710cb61238c9485ff3c2c6c942b5891624aa150c3c3134d099632f8642848708f414b914c81530cb41de8c1b01520d7a11ec65f021e006632f8297003108de0088fc08253090c11e412184ca08dc942411b8236077a08ac11522bd04762c990a1094a1c049f84103963a032603783e2818b0c4c2e181370e5a465a05ec5fb117202e68a29078801b00349a492f30a561d5478188570ee2259c90692f32126229c05c82c70712132c57240b9823a2e64640833b19d500360068d2c80bb327c8864051862e0a0c108401d803a4d242ab801d001a01442118d2c80a300749a4800d09ee1d54956822f010204341e9863b0b621c1c9ca401d9b260036062815700a24d2495686a10d4608bc040800d0b0a1d5c0f78129003a040c07181a50e0e043c24c83d2803b020433c400d80a2055c16986a10d460b5c14b864b017a02e412c81210a92003400e82a100ba0e841d189d1225a032494294d10be50a862a4863d09461b7439f83970be6274406e912c824301440ab86a105ae0484ae581570d4201442978463003a048416b864b13a202041179349018a4ab415090eb021d0316028815705a61a8416b8513007a03e432580c502421142062c03d001a4fcc02989d1072d01462ab81570d424bcc14b8051063e118c3aa931909ee4ab416982d7045e0ad438380c518920f9c141808105fe140c2188435084644b416544358bce34843138028818b0314210ce831d290f9e14b8157045e1a849798051063e118c14b944f29390cc6910843485ff140c03442b5a72a01460ab82972632166c27b86a3045e020418b828304220ad4028914b0912043a028c08107c2014427042b5852e020439d873f246e177c29a85f307ce13820abc15705fe1404979867d056a4c6412c9345215a437217fc6e10662496c2cd415788420bfc0ab92f326ae242418c442185060bfa0abc28306320a5c0ab890885ff020498c9349084214bc64f910d09c2138c1ca82fe884319ec081c29729a24c6401688c5269202040818421072a043a081d31906b2040c466467b81024c6433cd34909c119de2008f4e806700a479b8ed0805f00bc0194083805e020a03dc02f00f5065e0178196824b00bc4a0400d801a0492150c02f0541174e01785d2820b00340824673805e3e52338c02f13890666017819888570034215466d805e2cf2332c02f16f5198600686de8aff00342bf4551805e1542196c02f0659134601784d08cbb00bca204019805e00620dfc02f037d013e017804e8cb700bc34a41f3801a07ca280c02f0a01055e0178156871b00bc1c64659805e1f0232bc02f0f5515ce017857280a300340284653805e1e322e5c02f0b95186601786188c9f00348ff464d801a1e0a29cc02f0a7109ee017827a88a300bc2284643805e))))) (q (q (q (ReplayFast.packedGroup 6 0xee033803b03363baa01dc06702da01ec0278f4300323ef41b688ab0146383c0ff8add001700ec1d7858f06ee1fc43b9878700ce2dbc058800b010e0214099816302c2023a0ffcf4303223eba027c07b00ce05b400c83af007e10542c7934f21e6016414d8f791f660dc43f387ed0fd61d844338863124e44040ff8fb7091a490c7df804f1dd60f647d7404f809e091c1668fae83ff0aec9b7400986da00240ff84010e8a3ee220ac0191f790a6e0b6836d0336002203dc06702da0a6c23f847900f6109c820407b80ce01ec14d430b837e0c2c145424185520c2c12043e3a29a364a1dfd2831b2506d61df805d03690efe23287572692115c142871500961b6c20a9386836b115c91b94d108ca1d5c0f788cd03b606d21b5c4c9167d09f621e85fd05f105ce13e8060820703242fe8428818703242e380c281932c7425c8d392b7a03240b98103239a0a5c1f184291a7e0efc1c884b70b8634bc7688d0d050600a462c84152a2a491466641738192040c8e6829706d63aaa064c0c902e50efe1df8d3e84fb043c26180688047008c13e44298046134a092c023024901a60118068839b008c0e6428980460a22061c0230185109601186648843008c293439d80460e721f3c02307cd105e0118f0c865b008c19643f7804623b21f7c0230cad0fb6011861884f7008c13d43eb804616a21f4c02318150f3601185ee8787008c26343bf804617aa1ddc023119108960118224875b008c97743a98046320a1d1c02312850e360118b748707008c2c3436b804625ea1b4c02324e10cae01193fa863f008c5a642fb804634ea17cc02309990ba60118cfc85b3008c56b429180462cda145c02316c10a1e0118b5a84d3008c576423f80462bea116c0231549083e0118c768407008c11f41d9804608b20e9c023040507460118cd4839f008c5aa41c1804636ea0dfc02319c90436011810c8357008c63041a9804635b20cbc023192506560118d66821f008c5b140eb804635ba030c0231b8101760118711023a0174030852b21ca17dc140866d003a4534030c023032e138420a810f0e22065403080eb0e224e7400e826080c3008c0ca806109c2105408e83e1035245ba075c00305064b4c075826083530b4c17786b90aed065e011806109c2106420a805d023a0f840ca835703be0bd418c802305a606fc20d9190832b008c8b681d10e1a4e3427084150a6a137c6684061804601840e781d70a4a1c44270939300ba10640e9816b84c20526011858480c3008c9c981d709c210644e8816a80bb008c3868707129e0174330811d12c21c441f0932b22fe0184280934909c20fa40a482d9003a065a0a4c55f03520522030c70d0e0e253c02e866102d601841f4811d12c21c441f0932b22fe065413084f70aca00741b4821680c3008c2aa852b00ba1c4408e83e126563aec3868707129e198408683ed0746004c17d80610f9645d41e941958e221c34383894f023a258402e83e1265645fc98c8ee70cc205ac211947682d7008c99284e080bb008c386805d079606542708415021e0474911816b01d703ac1b7416b80460654087870d023a327c9c98707129e25841f0871102d60e344a287fd05f23b2a0b5c70d00ba0f2c08e8707129e327c9c983e10e22265c773816b05e60d5c35d405d832a1c4402e90e5032f09847ac4195993e04741f0870d0e0e253c2aa854905f6504208ec023082e3c6c29584e081cb0c6c952409d8dee3f2a015d2e1033e001c1c49087004601a440a8ca306aa00aa04cc0e501320272072c2970b3e1d5438a93490aae4e7c01185e30eaa0a5c38a86dd221a1b6c14288570e364d24a1a8f7d021a3dbc7ad82eb0aca0b74006409d852e4d242ab949d10ae1d549a4831f1d024bcc3b886dd114e44341658430807b00f42ab81a508a102660a1802d052e4f1438d407f804602445af85fb16b5012e01184e08037006c1078244805f00bca4e4045846e3f7437b8fda805f1bdc7c4402589c612c2011c023206610bc12d40238cc6011432f8025085e47340258025085e473414880230aba00ba012c291004a46ec33191cd008a197c025c1e109d20f0c0258434804b00941e7865f004601147f540258046011432f8feb004a0a4433180450cbe10d46154079a93a070445e402585220094022865f1de60472017c0450cbe0d4475540238522008c2128429075a46ea011c04521aa197c1308023085e026403c83ad07aa0c5c145802f03562aba011c3ad07aa008c323809103ea30440f383f70aa62f5a011c09900f20eb41ea807f079a11340118469128e0c5c23e407f875a01fc0728c0080ff10dc3ac91cd0046065c009801b0cc601fc1f595310ad20ea485c83ba80ff008c0cb809d086e473404c8079008a01fc0ca4197886e1d648e68099008a0fbc1f685e90baa0cac0caccb5099e22f2011d1cd21aa18bc01183ef0ae215a413485d506fa0eea011c62f239a4354009802301be198cab3837f077503961d683d500962fcc4a3855317a9026604c80e507061e12072c3ad050e0e0c174828701f20fbc2b88663008a197c14591f90f6502668e680e480f301e404c914d086d026686a80450cbe09841d68079013210bc0ca83cf0a9a198c1ea8045004a0a2c0cb87b709d615cc6088c1d13422f5a0cbc28b075a50f49f8419580f203961c180628133) (ReplayFast.packedGroup 6 0xce03d810d082200343548032822304440898ade822301ec208800d07120514265828e80f7104400686a9071201ec08894a903320ea41c88ed30d1e321c2658af08223104403d8563229a0c64141810d071203442118111205e12dc9608c9a822310442118563021a0e240068af128960244571857d15d101ee208810d07120034088826508460fdc08d8af128960244571851d0afa01ec2968ae882371044006811107ee108c132810d0d520e24068902f1ffe1a3c65041118222104400686a90486044c64381031ffd044e25f838882230e242618aac821b0e24261826882130e242658c8081a312cc1c484c30981026625e8068801f1d440f591c327460f6c05690b31096211c4248853243e1cb439486230c42187c9ff87d710721ed440581c3038e032c066806b081610341b083c10b1602c405584db07ca446c404876d01321e7414e8175001e19d2055c36101560f9488d87f30eda1f9c3ce844906ed02c60fd82548157112c3f38377088e11143b5400f8b160f041b080ab013209540fd831d001e02c41f288050fe6219c3f3849913160442058c4db089621e424c40ab901222041f2849909b502663d8823104a902262e280731f9624cc74e40878792106c84b408580763a6a03cc263029100ce0a284ad006617ec30a4033848651247ff402380460e0409d84608047079c0378022805756ec2188091098610c4048800d1ae2335c1af81a91ac6079c03787490056554414482832416318a015c09106be079c44e877d220e096c2118d4a802710c42e780130d1e335c0d4951518c5004e2618d70801b4d243aa9395001a00ac03c814300660eac85d8087050a1c5404486dd0db6004cadd8085029204a488983ee80274d2400685f100f200cc3aa93950e2a1b6c36e8089050a14ac00985550756021c85d8143005613ecadd8085029204a42a69113004a067405584f50fb247142ad85671d6222f2019c0330019022603c800d272a14ac3aa9349050a42ec9d240879e0601e608493948057091c0158041852e0064314402b801a00ac019c1ff229900ae9ca800d048e47bc773875526923c0c14290bb0251004e8bd92950db61c52006d395001a453401580130a56071402082d323220074117805d052e3fac10d802924ce066c0198351009a087c66e404185a645bc02080778a0610c2020c1d7033612746af4015816210c2009c0152692004c21880410c2a3d12020c2bf19e100568a6802b272a007402e82971fd6004c8a693950056007402e82970a564d242a792670f96066c00a90ad0022086c019857506a23bc44748ef4802700348a6802b272a0074117805d052e14ac130804d002610c402092670f96066c00a90ad043633740148033043e0d42020c2971fd5004e015914d272a007414b805d00263fac9ca8013001a00ac8a6801d052e098402682d30a56140ca9d8c4900ed004e006802b229a4e5400e829704c2013435086a300ba14ac2aa934924ce1f2cada8013002a108c0c582010ca6077c1f082f5008201de04884c3010d0106117829700f100ce75580771df500a60148ffa805700348a68297272a14ac2aa8755269200ac16e8f030e2a215c36e86db008200cc13095212152046a019d14d052e1d549ca85550a560034015803305ba3c0c91787150db61f64933819f029209cc8434041a5e614e4176868c80674e54218802b001a453414b852b0aaa13ec3aa93492b76409c16e871510ae467c27986dd0db6005497990a906fe02147738423033900ae8a68297001a4e5429585550eaa4d2401584312b76054c81382dd0e2a215c8cf84f325e6150c2fb8f2e805700349ca852b04fe229a006d14d00564e5400687d90a561d5411788a700661cfc81492e080674e54295800d0fb200ac11788a7048615543aa87d90e2a215c36d843909da1d3c1e3841d0fdd00ae9ca800d0fb2090c29587552692453411790270056215c1c8842301120342015c22f050900369ca82430a564d240158099025607b4006926706fa0dec1bf95b50ad215ac009801507e2118c0868041006504360f6841704860e1c0b685c102264212006c02b269202640f693950256090c8a6800d021a07b412191cd054104369ca91cd0c4d02669ca824300564534006810d0aaa1d5404c8d2d02aa32ac02e84e7023a1064142858282ab4e54295837d06f60dfc2b4856b002600541f884631ece3b841ff8f6c8133096c015d14d005602442189349077a108c04c80b10e3e0e240cb8c89205e0c0a04cd3950a560c6414192c11abd00ae015824326920a6c0aa84f70aae026449f81570c7505561218cab0c12105c2e1816c805708e41e2842304864d2418c924505360b34141802b04c2086c11484170ade05b40aa85c311e900ae9ca92670a5615543aa934909ee0e1495690950a72196c38a88571e06159c9f686d100550b3612193190436105c0b6842d27b508e61e28319248a357a0cec39d17ee307c6178bfd033a30a2068c7150da2215c034843104724bcc4b382c701a10a6e9ca805d023a0a14044423999563a840348715094e1b4416780d1970a130465280d1193107fe16b83aa83370f14ada416da14e0e22099c611080e4ff2096c1dd0c5902c604884c31835021e096835e810b56ec141816b00b70a0c02d407b8d525124847404f8076117c11c82df0711)) (q (ReplayFast.packedGroup 6 0x9a035c06b0113003c2fd85ff157a0034561406b80f60084267931900d608f477d406b801a01ec01084cf00d62aa40f1811324820ed421180c880d7054c006826b00f6008426793190229008603580210bfe01ec0568089015600340578b0b20f221cc43a87bb0fc6054c05c80332b76158c57f890f16b21ad40bb86d90a0a500c40d40b98672095a057c0210bfe01ac04480ab015e00342b18b590eba4e3413581ef00f602b417b814909f641e4504815310e62cec40781bb21121032057c75d271a05f4006826b03de000c057832f06661ba48d68959016256ec02686a7293902c600686a8815f1d749c682d3109d02ae044800f16be1d5c055925b0a02035a055c00f160e0524007808916be11945a992f9047a01ac01085ff00f602b40c685c320f228244398b350efa18e407180ed00e62c5c0da909709160f3430483951f9613bc01683391d163b3c4958f50811301ac01085ff00f602b400780890ac641e443587b510ee02ac583834107fa1d02055d34504520952044c06b004217fc044850b0da6054c34780b909f90226044806b0e9a00842ff800f16a62ccc89b886d10d6054c2e1888910ee1474347870309fa56f44cc408980d600842ff807b015a003c0448b5320f221cc3be80ed00e6108c58a40898da6142c377826b00d61d3401085ff00f602b40c6800f029202242e19079017a21cc4358341068e1df44078877160e00cc076850d081a1bf4209839300e60f541b682b522262c5c24584550c1203047b94089804217fc04488b9113621bc3228423044902263ae8021029218e4369850b0dde09ac03585ff00f602b41a38423044a0e44a238f3910e621ac2a28599101e21dc3b88f5102a612fc2068413230a4212035c0210bfe003c03d814903de009c377826b16ba1d741ad856316ae01ac1a08347161200cc0be839301122ce407181df08461a9c1128391163601cc76840898e9217fc0a8406b801e2d7403d8089228e2c6c31184231671009e5b2800d16b90086560800f157a003456185fb20f221ac43b87490ac60edc55d86d30dfa1a3c55b400f80f60084056800f1586481c2fd89d707b5003e007802700f60084056854f08ca2b0455d84c514122ac455a93f1036a17e2013c07b004202b400781eb0ea22aac31288b71586119455d84ff246900860a4854f0096009c2ff800f00f607ac0109269072a425c1ea81b5026a01ec055806b238502ae424880b081601ae2888b468043009c05780b116a2008458984c5169d008647d80270bfe01ec44f800f03d61d441d78465169213fc9c7802121664ffc9d188471092070c06580cd00d61ca4310861f1072202c0e484db081a162c05540b18bfe01ec0f5822b109a21bc83c8b4e815f009c2ff800f00f607ac93480af105620bc414880b0ef621bc42380ed0c8a4e3c46a80670b7a02c43bf83d506da1022057c07b004e003c1d780af0a2e144427f80b1036a2d1a058c54f095e2d5c8fa84a4815f17fc44f81eb0ea2470c01090b327fe4e8c42481c701960334035872d0c42187c3da880b01621034205858b01560f541c58490804f01ec0f588d9015e2b0c90385fb045610cc4258849155620b4405840d08160f5493483af018a103c84b8387072a2ae42f08027116e071c06580cd0b221cb4310861f0922456c03580aa818b01ec0f580af158608ac426886f0bf61d4489b8ab4815f003c03d854f0096531c23281b5157613fc9ac8aab212e0e549fa8ac0801f153c00785ff1855003e2a7807b099e531c02580e9001e1534555851912522124405840b07aa425c1ca93f0801f01ec0578519221e44941a2800e815f153ca63804b0c5601ec0748a9111a60ebc20781eb0ea2470c01090b327464ffc42588490e5a188430f81c701960334035882d10161034205858b07aa02ac84b8387072a124454f407b8212003421e810d04f202bc247807b06920444019407b801a10f4154809105f217ec03d8141021a09e48f588b9087e226c211886f251a0f5a057c00d087a09f417c8749021a09e41a5807b0282143c925889b10de41e4154407b818a003421e810d04f2024403d9319091e09f413580af09aa0be415481158d1e3cec00185c31e71031603d848f021a09e417c82e503ca135428a80910042170c154407b85060cdc06282e500f600cc17c82a92b76056417182ac80f7045421e80c505ca043413c834905f20aa418983b700f5031617c8115087a043413c921910962134444886f023600cc06282a882370a0c08a843d05f2043413c85d7023611bc3758189066a08a490c8847224e236c15682f9066e189410382668237486442488772246211c3eb851b0daa0d0c3c7832306ce45743b18032822b0a0c19b810d04f20be400682e503ca024428c9141109a21bc0ac82a8821b042408a800d021a1aa426a8033087a0aa434882f904ca02442fd851d211e14b40a0857d084610fa08ac4d5055212fc1eb410d82120434088c09105f2003421e85fb05f256ec14182a9055a0cdc2e18625049221a4320410d81220be424785ff0212003421e95bb229a0aa415683070d6a206c34784d482130b9426a84bb055103460d685cd206101ee34881148067104403d842300660fb4572407b806604240a9403388220e24068800d021a01ec088842300662e3c64b8ca102270af43be88731f21) (q (ReplayFast.packedGroup 6 0x81c57f412193ca1b245b2411d832a170c6b4411b801a30aa08ac26325f5044e290911d08322be2088c4031d39043e1378daa821b047c09092e882134a9457c81dd093d041e0f3808f86aa033c04740fb9f9a101477640e9899e031203fc329064e1d0c0ef841f04e214cc083402780e601ec03f809101da0a1c3be862510e604dc473802681870c5c305407f80e602642a7823d00f601fc43988690efa449ca0a91490452030a03fc09900f601cc0698751242e470c948807f0f8a1df4a0a8407012101fe04c807b00e61d4494880cf215e038c074809900f601cc0698751242e470c27d854f047a2bf403f825d25c501fe069854f00fe2d92074c31715f9026604c828b01c71324a3f402b877a158c01540e1850601ca06dc3170065035e0e08315050d033612381e1024e514a05bd45302ce092a039c0b700e6083c56c806f03ce242c63a800d18f21d2406685fb2286319c211807118ad02de1908073819a036c039890b08b901ce06d8073016e01bc56480d708462b3206bc0db01ae02dc037811314122a442b18ad2816f02dc03d40db81b6242c05b8ad481b703a4071803301c21a4400685c301f647341c880da81f7038c01980e10d220c4c0068085052e1aa406680f38bf63ffa074c0b705b1038e06680e1102a1a3c8a68317060e130c16c8ac70bf639fa070c00d016e2b6a06fc2f70dae46d206bc1d300de0b62069c1eb03d201ea066c461035602440668c5f18c601c48178c510846316a066c091097a2052061c0a302d502c606786250f8a449c3be886917de0c3c4718b5c8033006423580b104da3d2498081ef132902c600b80430032030c2ca8495027e0e8c9c687350161030e24a88f10b5a16ac0218019027e0e8c00180b1817a02c493d8219229a41aa058c235229a038200cc043027a04fc00c83a3000602f40588261035a406c32681cb0342069c4c785a7077e02f439a87330442498415940b19296018c0a4934f01bd010e00c83a3126e4dbc0318043017a4d8c9f082332bb20f8a021d36f00c6010c130407586160c54186823e805f00bca7140438086431c05e40398fe21dcc01c80d280e301cc1d791cd0162030c03a83af019a01941f485c5044a0a0c8a6820f040656ec18380cf037e053c28f80708187171c1d791cd01630e447544075875e47341c8807300ea171c7544075816201cc1d78075019a003403280d71886030c146828318f2033c5f780e90ef1035e1d791cd1d3a035c2e282fa81af0ebc0068243239a0e4476886f701b502c603983af239a3a7406682430a9e0e441128ed101ae009c37b80b081af0ebc1128073239a00cc066800d0722038c06b810e81c70ebc1c880cd239a01cc03a8225001a01940718ac305062b6c3d4949e81d31e9411340e381ae00ca06dc6a91da5035e34880b181623b4a03ad5bd019901ce039807500f503361d794c68197054c61784b7184d01fe377807f04560242062c42307dd02861ac85b480cb01948e6839104ee019405083910b8e48347e58243089d030600694c6817b0b6c160803281434734060835906ae0e4403282430082091c0a480a11d3a2fac0f08271017a01f40078ea9000e17141748341003a030a060c2470c51024e007897c80cb531c0068103239a090c020839129390106020806504863b9a032c24704da0522020c0c50182000c1238093052e0d641ab814907f20a94007827504e6092c4b080cb26fe514c0328041062e42ac1e98167044a2c04a9b88ee8083024c18c82470182024c152814904e600cc06283f9052e092c02082f1263200844e8812f016a10c2065c2d31ec5024e123800f270a4dfc123914d047a01f412591050126514a032d45300ca0f04a9b940e818b4ab4060c247029201f4007827504e602e6057835906ae001e00381f10065025616e8032812705940104041848e052413982750082265c77380952baa4c642d9807d00c607bc4ed83590126076c27281b28113170c144407da90e00b407d8062801f003c0be9318801f003c031807d03de1c7203ec0a7001f4c640448033017200b42d281ef0e3a0c6405e89d11b560bc40ae82c7045e02c4850807d001d02f61378148811302e40a4826f0172052411d81ef01e616944e8871d005a0224121854520860304adc82dd045e42b428180bc8183151418b85b302be410c244835902920534183824301460a6449e85d105a60e9435884970b3e3d7c45381cd0b7a01a4322886d10e61f3c3be82e70a7e0eca05cc1ef01721c74a6a82d303020c5c93081490e7a1cec26b9345005a169404482430b66118c06081dd01b6127c3389129013e3d7c0e6806f1d5503064e88281289e26d205cc4d7268a169405c8003006600b43ec8545007a118c18c90dd1ebe027c03784b48173169401692610e6605240f7873d29aa225c13980db09ae4d140448243017202c42a2803d0ce2118c45380bd839a527205cc14901c6012a03eceb929c6279403e8e88815f0c14055c2df006502263708757001a08f438a93190a02496a035c39300650086048800f801e0cac03d800f073a02b4006826b021e1804010822d26324892010c00f05160e74006810f0c0201ec0568563039e142c36981530d1e13f444e880f288a10a421194330521003e007806b16ba003c0358ac10112008498c807b099e00341358aa7244a) (ReplayFast.packedGroup 6 0x94163831905e6009c1e9821507c21aa2013c4d90d5200348354025867a09cc13a80a0803b000415d8145272a010400082bb06320bac163801d07a6008e9fb82831855007626c906a80173a2410f8f3c800f00d4200887d0dea158444c40059ff602747fe400186ae0d640028001007e4d3402c85f10dae4e5408240018002001428980010016024c0028033062e1a9c9338543239a0d641ab814915ce0b840bf801d1dce09c45b5856d2006001c2b88743215a061c27c401d85c205fc0db8033003a26340da92311fd601da00ec5291fd60312005c033000200141838149239a499c00580f924a6019c1ac801d1dce09c4011800d0732012c1698086804703e49298ee709d2473403383170046012c01283a1083643943a182d308da14f46c986bd0b3e07ca012c3c9212d008e11493950846435427d8feb077a09ec128940506960224075401d873a15343cf85c3090a02a460d8efb136e0da40068c3c801703e49298067040a0104111839d0a9a1e9c3cf877d0b86121405480ec800b00cc0008317000a0b4416b807d0016009ca4e88bd29ce16dc0178f890cde048a005c317000a01f421a800b003a5274615800d005100760a48537027a0c5c1ab8275008e47142b38569042e504435d909d1a9e4e541e1400b862e001403e843500220d5c00588bd185603a4012400b829209cc2ad4005862e0d641ab800b000a008c026800d281a0f2c2a2801d2462531c6c9839b0afd0136013949d0053008414484c30399009e02090ab07a60042011c14915ce0b8421a804902fe22a400891a302b625ac28180ca80230fa42ae8ea8800b4c6421a8005073a3f2c08889d680170c5c011800b208600741c285f505b9002e011831700160044a4e802120860a2405b90010b860e72008c09306b2052413982750021008e18b800b0126052457382e1086a05ec013811b0045009e0a48275293a18e401088e507de00a44f2835080470d64008d00301721674352400b80224c64002c435073a15343cf85c3158212140378e89032239e2000c033009a01448e68359079e0014307800105ae4d3402c84a880030014019804d062e47341ab83cf0a860d6400086a7079648c4281843100161c740d2801d0e35002e1ef8fea800300cc026805105060d5c00280710aae00340198317239a0f3c0b5800105a6008c3099032800b00cc0268317239a0a0c1ab83cf0a8603e41ac807100161a9c002825901be4b4c12294a323ae15c42bc874309f2009c9a684f100b2097c0bf84210939009e01980f9048a528c1709309042500160c680330a8601cc18b806704c2028c01690f10e3a0694029816f02fe05f49ca802700ae0b4c0468005215a140a002d04f0106022c0478139021600142008fa6811f19dc7a9408d9e8e3f5c0b08163011e141a045c07304f6047408380e3029e335a041cfd91f52094c7a84057a11a001c21893c90169002e019804d00a20a0c1ab854300e2015c12c926500660c5c8e683cf048e000434482d30016008e03992fb1fd60ef43cf87ad040e335c2e181d0801700dc114904f00e60d5411b8fcd1e8a184c7ce8eed1ef64f541ae83790216002c0fe81930412081c3f3875f0f92029414f860b0f220a52000c033062e47341e780370a8603e412382dd0c0e167c08f810d0b4200041e785430046012c1cf89cb01ee3fac85040238452413c2a180f9084643543198feb13960ef4048848d28261eb4011910121ee0de2000c07306aa00cc8e68067202608dc7e68fcb1e8a3f3c7768f7b018646c43f4913301f618fc00586f1019e078c07886690001015e026855704c1014602b8050809b00cc04582d105ae39f40468083009a527445e85b7005e3e24337812329ce0a0c0728097001a0a146c980bb008e329a04bc0730b6e07f41238173012e152c06c40978b7e082c7c2408d8066022c16b82d104c20234a4e94e309ba16dc7c4863508f6050c753408d811600cc130802d123e0142045c2470066023412c804d293a22f404b82d305060d5c18b807101ca022c08480bb017d022e45e80e529c6539c49687f10ee61f84045905f25a60fcc18d877f069a10a43cf8ec10f59022e45e94e32122022c95a80b30f3e16ec3d641098506096405f930910fd03961ff80d9a5f6417a05fc8bd29c60ef4048879f0322119a04bc08d006601347c4802f05ba096445e94e305060d5c1ac831700e6047c0d780bf204e215c38a80b9012e475a05fc121024e3a2436483b0811b00cc18b835906ae0a0c07282d30212413c13b812b04c2091c00e8135031a535405f94e7293a13742db831d0bba04bc1a687dd0fbe4314432808d0c0a417c06c8ea6826b03940198261003a0b4c084904f04ee04ac19884f725e60144a73949d09ba16dc18e812f026a0b2c82f83fb06e904d6a4e8b2f160a4c9c39b8ea6825f539c19882770a060ddc3f387c905462302095c23709463d147ce8111235d04a62fd83ac821303942ce818e81cb04240728e9c821304a401983310c0e09dc16e828306ae0c5c039833d29ce00bc7c4824d0242199c0068285204e04246c941298066004409480e580660b741238eab1d523a247568e970d92120c37b85dd05fa0c242df887911020d8c3f08ea5062e03941a7412985ba0384131833d06b20c5c0178f890242003405d839682430484093cf852002)))) (q (q (ReplayFast.packedGroup 6 0x9400689330042108c018800b003600548178008801700bc2fd8fcd0c8a3ffc755886f0de601bc00980110016188c0804017805201c4019829700024f3c00b80231f8644047bd4029a29a0094032802707a20194013803b008208f4243802d0bfa00a497c802b23b2093c3db402d863e500403a4029921e00b42524005800a00a2019c00500f100c600280c480430014010400f800a003a017c005073900ae00280a6804f00140314025800a30aa00fc0052631006e00284aa8033001461b4015800a310a009c00509090046002847c801700142264009800a3092003c1f5000b001c0028658800f0a5c0008391000b002c1e8800b0006002400380050086002a003c009000a002c00c80bd022e45340708007010e11ac06a801128e60982008c5bd0452004407786cb002609040168592802702c48a440118b5e3d24106806b0035001e0058005048e03543ec83af010a3ec49b080068013001405740079f5e3ef47df80bd01561bdc003800921a23ee42b085db049a3ed423980c71f6d001600583d10022001400580e1045e1f6406a807704c20e9c08a82ab1fd611d4048803700de168a002c0110136004401380db001611ac1ab80e1045e1f6406a83af048e0984002818d02e200f408a8feb0122004c77e8fdd1ffe3fb40158034800b035413080db0022002c1d1846b01c208bc3ec805b204e014429d917b000a11dc03f40118022002c11782c7004a0e8c235835706b203843ec860708ea0bb417784b5002a09640a9804700de027a00ac00b0fb203541308049006601f402e80dd0652014c3a1401180161f64070822f0c0e025406d83a308d60d5c06a8011031a019c00f899f0862044c1988eff28be012c4208ec48023004412c800b0fb208bc303809501b60e8c23580d525e60ae447c90270a4210c429d80b480230354130800b0fb208bc30380db074611ac0a9805b0862409c79780050a464352005c02f002200e401f800b229a4e34879873500aa01641924011805e17c4017814b005e002c0188689002203bc070891f14ee005435f905d0c6e0c02018c0e1001600c4026402f81c2002c01c804f007600bc06a8543010608741648c0881071564153845b04ba020a017c00b007200ec017821d02d2054c24083cf0fa900be070808900d600ba01cc00b29da0384005914d0072364a044c0f90ab24dfc2b884d0810f026406b400b81aa002a025cfdb1faa3f7419d8236803b0aec00e40338576012a012c2bb004900ae015803280870aec021401384c6004a02dc05b0065020e15d83f481030aec0404031806200ca03fc263084901f613181b080ef0aec2e6407387ba01ca033c26310fd0176131865080a7098c1f54051a64600ca026c26314f5011e15d8796807b098c91c403984c650f201bc2631211007e00f8032805f098c949402dabf600ca013c2d10065008e1368072802b098c108401185aa00ca002c1330c19000600591cd00e2002c0608001001600540648023000a002c008828300020aec18c800b0d5200bc0128b4a800b002c064842900020aec4278005190e04a47ff40238206075200ac0150016531a00ac00b00020aec0a2800d057607b400a401d81a23faa00ac6a906c9002e00082bb00164dbc00a835701f2150c00e884f004643c438e805500b205fc8568cd080470aec64f884f12fa06bc2688f6b1eb10076000800b05764dbc00a83cf0a8603e4163802319760ac48359395007a014a00ac00b0aae000415d800b26de0ebc00a801d00460aec18c86a90dde0174814815d12f1008e2a180f906b20d5c15d82c713560c64176807f056e259c13882ae803b3b9c130854d0f3e00dc15d801d02623d4c76b8f471e7e12b401c401da5e20e7200ac3cf00170d5c00e800105760054023884f00a2009c02680010576007400a802d008e213c1b78023001501461e2836e80470104011404d8cfa04b44754047803a0054016800105760b1c012804c802b007400082bb008e0f4c0288015109e5274a7388bd080a0f9a00ac01d00020aec0288c9f008e0f4c1ab85310082468c85585b90b124fdc49082f103be0a0c02486a903460a4c00a4051808e0f4c00e800105760d5c298835900ce013403b937900a60c64176906b05fe01446c990f90ca6509480c40538ac64e5434d922f1fd6014a03bc001003a011c1e982c500cf0aec020802521564fdc1638919050605e2023c01d00020aec1ab853106b2011c64f859d276e06f426886ab12c2019c8e093b70015019e13a8148808f0aec1ab853100ce013496b804701fe0b12033c3570576009416388b5008e513c0a3847104e619742118d9280bb364c006811880af114c7ff4053999210c2028ccbb20d5012e318942680731014a26401d803a052c0004035807224b2013d0eb0095007601a801d075e000415d8319293a002c02680270662539c0288149048e1aa4377805d20be0b2c9e14051a9c652741ab800105760a0c087931917d6137445e854d0bba0d24a87404da9c64cec25a8f89043e0b3c79e403580020aec0a2835906ae007400082bb06324c9c00582ed006a0524026871b29a2452c30181850dba060c97984d0809b0aec9ca84a507061ae201ad32700020aec18c939506ae0a0c0878beb27e2187430180808017538c75c85b70586002a00ec0010576051400e80010576) (ReplayFast.packedGroup 4 0xea007c065000f00240178025001a003c14b80010016000c49983c7002a006c00980070d2203ca00ac297001a11d40108017248a005425b8018802f00bc010803100de17ec755400fa29a0092005c391000100260148307052e0d6406d8001072201c42de87d900060024005800d12660084211800f000a01bc036828d03b20a540dc84590e9a0d4c35a85ff0c46206c7ed80f508fe19ac126400f80520a5c000839106b201c400180090016108c0108933001a1f6477f85bd008a0014037800f096e130c30b87e7218a1d84015801f1dce005c86a834b1fd60ef2015c4230ac60e3c03483b929d2039a007c32d040611047108fcd1ffe1d2431186f308fe3a4c33480fc800b0014755400b8fb216f414b800b001d004681385d2801f0a5c007839107460044011c36b28fe2d7a007c3910746003c008c28511760f1c9c3400f96ca36fc25e8da68017002c007807b0992130c19f400f86561bbc1c6804506ba010477f85fd1c423f347ff8f8706821be4379847f0d8a1a2c0fc83db19ea003c77d80ad06e61f9c46f805f0c81002e377800b087604941dd80d30bfa511c7e68fff10e61be48d9400b808a002c007857b08fe0cac2fe8fcd0df20f6c6cf400b865617f47e68fff06821be41ed8cfa801300a414b8001000616f41c880db005e)) (q (ReplayFast.packedGroup 3 0x11d400280410102164a002c0050026006400b80070486003c00080030012010423a8015204e020418f4019800e090c007800100064e9c0044017802e0016121800f000224cc006802100de001200bc009000e003c12180012686004c001804108ea00548138081297d00560118013800e090c0048013002a0034030832d03a900561958013800e090c0078001000600249a18013001a35c419680ad1f9a3bec03b8056802700840078009000e090c00084752686000c2de8359060e079c03782270f4e1df48838013050a409c49980cc8027090c007800b00660d5c1ac8dbf1b1a01cc93e400f801e002401080270622) (q (ReplayFast.packedGroup 1 0x4c008800d03b206e421185ff1f9a0d1430d805703ee2a4c00e4013800a001c1218009268600641014011800a090c0078001000600440078009000e) (ReplayFast.packedGroup 0 0x9000e090c00783070002002c3ec8003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33334 : (runProg 6 (evenMask 217) (s33334,get4 s33334 0) p33334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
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
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h44 h76 h82 h84 h88 h94 h96 h102 h104 h106 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33334 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R Z7296 u94 94),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4747 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1941,Z5374,Z1941,Z1941⟩,⟨Z2773,Z6139,Z2773,Z2773⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3849,Z7837,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1181 u95 95),Z4897,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u44 Z2151 44),(R Z5544 u106 106),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2953 113),Z6723,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4102 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1390 u95 95),(R Z4992 u76 76),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2351,(R (R Z5754 u102 102) u106 106),Z2351,Z2351⟩,⟨Z3201,Z6922,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R Z4564 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1761 u102 102),Z5105,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2538 113),Z5824,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3410,(R (R Z7182 u18 18) u82 82),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3701,Z7619,(R u65 Z27 65)⟩,⟨(R u20 Z990 20),(R Z4790 u102 102),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2029,Z5393,Z2029,Z2029⟩,⟨(R u63 Z2811 63),(R (R Z6225 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨Z1259,(R Z4916 u76 76),Z1259,Z1259⟩,⟨(R Z2240 u108 108),Z5565,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2998,(R (R Z6755 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z450 65),Z4166,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1465,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1465,Z1465⟩,⟨Z2367,(R Z5771 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3233 63),Z6998,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z702,Z4628,Z702,Z702⟩,⟨Z1809,Z5154,Z1809,Z1809⟩,⟨Z2594,(R Z5849 u106 106),Z2594,Z2594⟩,⟨Z3467,(R (R Z7218 u18 18) u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3745,Z7684,(R u65 Z65 65)⟩,⟨Z1072,(R Z4824 u124 124),Z1072,Z1072⟩,⟨Z2083,(R Z5415 u124 124),Z2083,Z2083⟩,⟨(R Z2880 u40 40),Z6471,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4024 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1292,(R (R Z4950 u76 76) u124 124),Z1292,Z1292⟩,⟨(R u44 Z2257 44),(R Z5586 u124 124),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u127 Z3063 127),Z6840,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4290,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1509,(R (R Z5038 u76 76) u106 106),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5789 u102 102) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z7040 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4680,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1834,(R Z5177 u106 106),Z1834,Z1834⟩,⟨Z2664,(R Z5872 u124 124),Z2664,Z2664⟩,⟨Z3539,(R (R (R Z7238 u18 18) u82 82) u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,Z7756,(R u65 Z129 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4874 u102 102) u124 124),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z2133 u106 106),(R Z5478 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2903 88),Z6595,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4066 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,(R (R Z4970 u76 76) u102 102),Z1341,Z1341⟩,⟨Z2327,Z5647,Z2327,Z2327⟩,⟨(R u127 Z3154 127),Z6895,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4444 u106 106),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5054 u76 76) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),(R Z5807 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,Z7133,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z759 15),(R Z4722 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1894,(R Z5331 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2727 113),Z6055,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3604,(R (R Z7263 u18 18) u82 82),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,Z7354,(R u1 Z9 1)⟩,⟨(R u20 Z923 20),Z4752,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R Z1947 u40 40),Z5378,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2788,Z6163,Z2788,Z2788⟩⟩,⟨⟨(R u1 Z200 1),Z3860,Z7842,(R u1 Z200 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4901 u124 124),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2155,(R Z5551 u102 102),Z2155,Z2155⟩,⟨Z2965,(R (R Z6731 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z406,(R Z4110 u76 76),Z406,Z406⟩,⟨(R u20 Z1396 20),(R (R Z5000 u76 76) u124 124),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2355,(R Z5758 u102 102),Z2355,Z2355⟩,⟨Z3211,Z6936,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z660 79),Z4586,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1770,Z5111,Z1770,Z1770⟩,⟨(R u49 Z2543 49),(R Z5833 u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,(R (R Z7187 u18 18) u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z7630,(R u65 Z31 65)⟩,⟨Z1023,(R Z4797 u124 124),Z1023,Z1023⟩,⟨(R u104 Z2064 104),(R Z5398 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2834 127),Z6255,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z261,Z3885,Z261,Z261⟩,⟨Z1267,(R Z4920 u76 76),Z1267,Z1267⟩,⟨(R u44 Z2245 44),(R Z5569 u106 106),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z6761 u18 18) u82 82),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨Z460,Z4178,Z460,Z460⟩,⟨Z1491,(R (R Z5026 u76 76) u102 102),Z1491,Z1491⟩,⟨Z2371,Z5775,Z2371,Z2371⟩,⟨(R u63 Z3238 63),Z7012,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z710,Z4648,Z710,Z710⟩,⟨Z1814,(R Z5160 u102 102),Z1814,Z1814⟩,⟨(R u113 Z2621 113),Z5853,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3515,(R (R Z7224 u18 18) u82 82),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3759,(R Z7710 u94 94),(R Z87 u82 82)⟩,⟨Z1084,Z4848,Z1084,Z1084⟩,⟨Z2093,(R Z5429 u124 124),Z2093,Z2093⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6519 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z299 u102 102),Z4034,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1300,(R Z4956 u76 76),Z1300,Z1300⟩,⟨(R u44 Z2261 44),(R Z5610 u106 106),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u44 Z3085 44),Z6850,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z510 u106 106),Z4302,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1519,(R Z5042 u76 76),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5793 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7044 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4688 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z1851 104),Z5187,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2668,Z5967,Z2668,Z2668⟩,⟨Z3553,(R (R (R Z7244 u18 18) u82 82) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z150,Z3826,Z7764,Z150⟩,⟨(R Z1153 u24 24),Z4879,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2139 44),(R Z5490 u106 106),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2914 49),Z6623,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4076 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1366,(R Z4974 u76 76),Z1366,Z1366⟩,⟨Z2338,(R Z5663 u102 102),Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R (R Z6904 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4464 u124 124),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5078,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2526 113),(R (R Z5812 u102 102) u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,Z7150,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z765 15),(R Z4733 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1913,Z5335,Z1913,Z1913⟩,⟨(R u113 Z2738 113),Z6069,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,(R (R Z7269 u18 18) u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3679,Z7451,(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z4761 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2001 u40 40),(R Z5382 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2800 u102 102),(R (R Z6187 u18 18) u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z4906 u76 76),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2215,(R Z5555 u102 102),Z2215,Z2215⟩,⟨Z2978,Z6744,Z2978,Z2978⟩⟩,⟨⟨Z429,(R Z4118 u76 76),Z429,Z429⟩,⟨(R u20 Z1408 20),(R (R Z5014 u76 76) u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2359,Z5762,Z2359,Z2359⟩,⟨Z3220,(R Z6982 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z688,(R (R Z4596 u102 102) u106 106),Z688,Z688⟩,⟨Z1789,Z5117,Z1789,Z1789⟩,⟨(R u49 Z2549 49),(R Z5840 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3455,(R (R Z7196 u18 18) u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,Z7644,(R u1 Z36 1)⟩,⟨Z1049,Z4809,Z1049,Z1049⟩,⟨(R u104 Z2074 104),(R Z5402 u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z2846 127),Z6283,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z271,Z3978,Z271,Z271⟩,⟨Z1282,(R Z4942 u76 76),Z1282,Z1282⟩,⟨(R u44 Z2249 44),(R Z5575 u124 124),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3018,Z6766,Z3018,Z3018⟩⟩,⟨⟨Z478,Z4258,Z478,Z478⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5030 u76 76),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2390,Z5779,Z2390,Z2390⟩,⟨(R u63 Z3247 63),Z7024,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z719,(R Z4662 u106 106),Z719,Z719⟩,⟨(R u44 Z1820 44),Z5166,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2632 113),(R Z5860 u124 124),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,(R (R Z7228 u18 18) u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,Z7733,(R u1 Z104 1)⟩,⟨(R (R Z1097 u18 18) u24 24),Z4862,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2107,(R Z5464 u102 102),Z2107,Z2107⟩,⟨(R u88 Z2889 88),Z6547,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z309 15),Z4046,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1317,(R Z4960 u76 76),Z1317,Z1317⟩,⟨(R u44 Z2265 44),(R (R Z5618 u102 102) u106 106),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3124,Z6881,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),(R Z4344 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5046 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2478 u40 40),(R (R Z5797 u102 102) u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3272 63),(R (R Z7050 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4700,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1863 104),(R Z5192 u124 124),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2695 u84 84) u124 124),Z5999,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3577,(R (R Z7248 u18 18) u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z159,Z3830,Z7768,Z159⟩,⟨(R u88 Z1159 88),(R Z4884 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2143,(R Z5497 u124 124),Z2143,Z2143⟩,⟨(R u49 Z2927 49),Z6691,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4092 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1375,(R Z4978 u76 76),Z1375,Z1375⟩,⟨Z2342,(R (R Z5678 u102 102) u124 124),Z2342,Z2342⟩,⟨Z3182,(R (R Z6908 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),(R Z4488 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1733,Z5085,Z1733,Z1733⟩,⟨(R u113 Z2530 113),(R (R Z5816 u102 102) u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,Z7169,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z788 79),(R Z4738 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1922 u102 102),Z5339,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2745 113),(R (R Z6103 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,(R (R Z7281 u18 18) u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,Z7602,(R u65 Z23 65)⟩,⟨Z969,Z4784,Z969,Z969⟩,⟨(R u104 Z2007 104),(R Z5387 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2804 u102 102),(R (R Z6203 u18 18) u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,(R (R Z4912 u76 76) u102 102),Z1235,Z1235⟩,⟨Z2235,(R Z5559 u106 106),Z2235,Z2235⟩,⟨Z2988,(R (R Z6751 u18 18) u82 82),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z441 65),Z4138,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5018 u76 76),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2363,Z5767,Z2363,Z2363⟩,⟨(R Z3227 u94 94),(R Z6990 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z692,(R (R Z4614 u102 102) u124 124),Z692,Z692⟩,⟨Z1798,(R Z5150 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2572 113),(R Z5844 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3462,(R (R Z7201 u18 18) u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z7657,(R u1 Z42 1)⟩,⟨Z1063,(R Z4817 u102 102),Z1063,Z1063⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5408,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z2852 127),Z6339,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z281,Z4002,Z281,Z281⟩,⟨Z1287,(R Z4946 u76 76),Z1287,Z1287⟩,⟨(R u44 Z2253 44),(R Z5582 u124 124),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u127 Z3056 127),Z6815,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z484,Z4276,Z484,Z484⟩,⟨Z1505,(R (R Z5034 u76 76) u124 124),Z1505,Z1505⟩,⟨(R Z2398 u102 102),Z5785,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3251 127),Z7034,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4672 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u44 Z1827 44),(R Z5173 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2636 113),Z5865,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3533,(R (R Z7234 u18 18) u82 82),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,Z7745,(R u65 Z118 65)⟩,⟨(R u88 Z1105 88),(R (R Z4869 u102 102) u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2122,Z5472,Z2122,Z2122⟩,⟨(R u88 Z2898 88),Z6571,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4057 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z4964 u76 76) u124 124),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2316,Z5628,Z2316,Z2316⟩,⟨(R u63 Z3140 63),Z6885,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4406,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5050 u76 76),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2509 49),(R (R Z5801 u102 102) u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),Z7098,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4710,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1875,Z5319,Z1875,Z1875⟩,⟨(R (R Z2699 u84 84) u124 124),Z6023,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3591,(R (R Z7254 u18 18) u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z174,Z3842,Z7812,Z174⟩,⟨Z1167,(R Z4888 u106 106),Z1167,Z1167⟩,⟨(R u44 Z2147 44),(R Z5508 u124 124),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2943 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4096 u76 76) u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1382,(R Z4987 u76 76),Z1382,Z1382⟩,⟨Z2347,Z5702,Z2347,Z2347⟩,⟨Z3196,(R (R Z6914 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),(R Z4506 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1737,Z5094,Z1737,Z1737⟩,⟨(R u113 Z2534 113),(R Z5820 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3394,(R (R Z7176 u18 18) u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4743 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1931,Z5348,Z1931,Z1931⟩,⟨Z2764,Z6123,Z2764,Z2764⟩,⟨Z3647,(R (R Z7289 u18 18) u82 82),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,Z7304,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4748 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1942,(R Z5375 u106 106),Z1942,Z1942⟩,⟨Z2775,Z6147,Z2775,Z2775⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3854,Z7839,(R (R Z193 u76 76) u84 84)⟩,⟨(R u96 (R u88 Z1210 88) 96),Z4898,(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨(R u44 Z2152 44),Z5548,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2955 113),Z6727,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4104 u76 76),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1392 u95 95),(R (R Z4993 u76 76) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2352,(R Z5755 u102 102),Z2352,Z2352⟩,⟨Z3203,Z6924,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),Z4568,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1762 u106 106),(R Z5106 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2540 113),(R Z5826 u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,(R (R Z7184 u18 18) u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3703,Z7620,(R u65 Z28 65)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u24 24),Z4791,(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨(R u104 Z2061 104),(R Z5395 u124 124),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z2814 63),(R (R Z6227 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1260,(R Z4917 u76 76),Z1260,Z1260⟩,⟨Z2241,(R Z5566 u106 106),Z2241,Z2241⟩,⟨Z3009,(R (R Z6756 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z452 65),Z4168,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,(R (R Z5023 u76 76) u102 102),Z1470,Z1470⟩,⟨Z2368,(R (R Z5772 u106 106) u124 124),Z2368,Z2368⟩,⟨(R u63 Z3234 63),Z6999,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z704,Z4638,Z704,Z704⟩,⟨Z1811,(R Z5155 u124 124),Z1811,Z1811⟩,⟨(R u49 Z2597 49),(R (R Z5850 u106 106) u124 124),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3508,(R (R Z7219 u18 18) u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,Z7687,(R u65 Z66 65)⟩,⟨Z1074,(R Z4831 u106 106),Z1074,Z1074⟩,⟨Z2084,(R Z5417 u124 124),Z2084,Z2084⟩,⟨(R Z2881 u24 24),Z6479,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z296 u102 102),Z4026,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1294,(R Z4951 u76 76),Z1294,Z1294⟩,⟨(R u44 Z2258 44),(R Z5589 u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3068 u124 124),Z6842,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4294,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1510,(R (R Z5039 u76 76) u106 106),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5790 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7041 u18 18) u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4682,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 Z1838 44),Z5179,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u20 Z2665 20),Z5955,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3540,(R (R (R Z7239 u18 18) u82 82) u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,Z7757,(R u65 Z130 65)⟩,⟨Z1129,(R Z4875 u102 102),Z1129,Z1129⟩,⟨(R Z2134 u106 106),(R (R Z5479 u102 102) u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6607,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4070 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1362,(R Z4971 u76 76),Z1362,Z1362⟩,⟨Z2328,(R Z5648 u124 124),Z2328,Z2328⟩,⟨(R u127 Z3162 127),Z6899,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u44 Z578 44),Z4454,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5055 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2522 49),(R (R Z5809 u102 102) u124 124),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3319,Z7135,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z760 15),(R Z4724 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1896,Z5332,Z1896,Z1896⟩,⟨(R u113 Z2731 113),(R Z6059 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,(R (R Z7264 u18 18) u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,Z7358,(R u1 Z12 1)⟩,⟨(R u20 Z924 20),Z4754,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1948 u40 40),Z5379,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2790,(R (R Z6171 u18 18) u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z201 1),Z3861,Z7849,(R u1 Z201 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4902,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2156,(R (R Z5552 u102 102) u106 106),Z2156,Z2156⟩,⟨Z2966,(R Z6737 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z414 1),(R Z4112 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1402 20),(R Z5001 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2356,(R (R Z5759 u102 102) u124 124),Z2356,Z2356⟩,⟨Z3214,Z6944,Z3214,Z3214⟩⟩,⟨⟨Z669,(R Z4590 u102 102),Z669,Z669⟩,⟨Z1786,Z5112,Z1786,Z1786⟩,⟨(R u49 Z2544 49),(R Z5835 u124 124),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3433,(R (R Z7190 u18 18) u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R Z7640 u94 94),(R u65 Z32 65)⟩,⟨Z1025,Z4798,Z1025,Z1025⟩,⟨(R u104 Z2065 104),(R Z5399 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2837 127),Z6263,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z262,Z3886,Z262,Z262⟩,⟨Z1268,(R Z4937 u76 76),Z1268,Z1268⟩,⟨(R u44 Z2246 44),(R (R Z5570 u106 106) u124 124),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z6762 u18 18) u82 82),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨Z471,(R Z4182 u124 124),Z471,Z471⟩,⟨Z1492,(R (R (R Z5027 u76 76) u102 102) u124 124),Z1492,Z1492⟩,⟨Z2377,Z5776,Z2377,Z2377⟩,⟨(R u63 Z3239 63),Z7013,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z712,(R Z4652 u106 106),Z712,Z712⟩,⟨Z1815,(R Z5161 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2622 113),Z5857,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R (R Z7225 u18 18) u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R Z7730 u94 94),Z88⟩,⟨Z1085,(R Z4859 u102 102),Z1085,Z1085⟩,⟨Z2102,Z5439,Z2102,Z2102⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6527 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z4038,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1301,(R (R Z4957 u76 76) u102 102),Z1301,Z1301⟩,⟨(R u44 Z2262 44),(R Z5615 u124 124),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u44 Z3087 44),Z6854,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4306 u124 124),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1520,(R Z5043 u76 76),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5794 u102 102) u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R (R Z7045 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4690,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1854,(R Z5188 u124 124),Z1854,Z1854⟩,⟨Z2679,Z5979,Z2679,Z2679⟩,⟨Z3557,(R (R (R Z7245 u18 18) u82 82) u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3827,Z7765,(R u20 Z153 20)⟩,⟨(R Z1154 u24 24),(R Z4881 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2140 44),(R Z5491 u106 106),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u49 Z2917 49),Z6659,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4084 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1369,(R Z4975 u76 76),Z1369,Z1369⟩,⟨Z2339,(R Z5665 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R (R Z6905 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4466,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5080,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2527 113),(R Z5813 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,Z7159,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z767 15),(R Z4735 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1918 u102 102),Z5336,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2739 113),Z6071,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,(R (R Z7270 u18 18) u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,Z7467,(R u65 Z20 65)⟩,⟨(R Z965 u84 84),Z4764,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2002 u40 40),(R (R Z5383 u102 102) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2801,(R (R (R Z6191 u18 18) u82 82) u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1224 88),(R Z4907 u76 76),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2229,(R Z5556 u102 102),Z2229,Z2229⟩,⟨Z2981,Z6747,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z434 65),(R Z4120 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1409 20),(R Z5015 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2360,Z5763,Z2360,Z2360⟩,⟨Z3224,(R Z6984 u94 94),Z3224,Z3224⟩⟩,⟨⟨Z689,(R Z4600 u102 102),Z689,Z689⟩,⟨Z1791,(R Z5120 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2568 113),(R (R Z5841 u106 106) u124 124),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3456,(R (R Z7198 u18 18) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,Z7648,(R u1 Z37 1)⟩,⟨Z1051,Z4810,Z1051,Z1051⟩,⟨(R u104 Z2075 104),Z5404,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z2847 127),(R Z6307 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z272,Z3986,Z272,Z272⟩,⟨Z1283,(R (R Z4943 u76 76) u102 102),Z1283,Z1283⟩,⟨(R u44 Z2250 44),Z5577,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u63 Z3024 63),Z6776,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z481,Z4262,Z481,Z481⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5031 u76 76),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5780,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),Z7025,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4664 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1821,Z5168,Z1821,Z1821⟩,⟨(R u113 Z2633 113),(R Z5862 u124 124),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3527,(R (R Z7229 u18 18) u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,Z7739,(R u65 Z115 65)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4864,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2108,Z5465,Z2108,Z2108⟩,⟨(R u88 Z2892 88),Z6555,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4049 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1318,(R Z4961 u76 76),Z1318,Z1318⟩,⟨(R u44 Z2266 44),(R Z5621 u102 102),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R u63 Z3127 63),Z6882,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4362 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5047 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u104 Z2494 104),(R (R Z5798 u102 102) u106 106),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3292 127),(R (R Z7051 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4702 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1868 u108 108),Z5313,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2696 u84 84),Z6007,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3578,(R (R Z7249 u18 18) u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3831,Z7774,(R u20 Z160 20)⟩,⟨(R u88 Z1161 88),(R Z4885 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2144,Z5503,Z2144,Z2144⟩,⟨(R u49 Z2932 49),Z6695,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4093 u76 76) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1376,(R (R Z4982 u76 76) u102 102),Z1376,Z1376⟩,⟨Z2343,(R Z5679 u102 102),Z2343,Z2343⟩,⟨Z3184,(R (R Z6909 u18 18) u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z622 15),Z4490,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1734,(R Z5086 u124 124),Z1734,Z1734⟩,⟨(R u113 Z2531 113),(R Z5817 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,Z7170,Z3380,Z3380⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4739 u76 76),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1923,Z5342,Z1923,Z1923⟩,⟨Z2750,Z6107,Z2750,Z2750⟩,⟨Z3642,(R (R Z7282 u18 18) u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,Z7606,(R u65 Z24 65)⟩,⟨(R u20 Z978 20),Z4785,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 Z2009 104),(R (R Z5388 u102 102) u124 124),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2805 u102 102),(R (R Z6211 u18 18) u82 82),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3877,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1236,(R Z4913 u76 76),Z1236,Z1236⟩,⟨(R Z2236 u108 108),Z5560,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2989,(R (R Z6752 u18 18) u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z446 65),Z4142,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R (R Z5019 u76 76) u124 124),Z1447,Z1447⟩,⟨Z2364,(R Z5768 u106 106),Z2364,Z2364⟩,⟨(R Z3228 u94 94),Z6993,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z693,(R (R Z4616 u102 102) u124 124),Z693,Z693⟩,⟨Z1799,Z5151,Z1799,Z1799⟩,⟨(R u113 Z2573 113),(R Z5846 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3463,(R (R Z7215 u18 18) u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,Z7663,(R u1 Z44 1)⟩,⟨Z1064,(R Z4819 u106 106),Z1064,Z1064⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5412,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2855,Z6411,Z2855,Z2855⟩⟩,⟨⟨Z287,(R Z4014 u102 102),Z287,Z287⟩,⟨Z1288,(R Z4947 u76 76),Z1288,Z1288⟩,⟨(R u44 Z2254 44),Z5583,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3057 127),(R Z6835 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z485,(R Z4278 u102 102),Z485,Z485⟩,⟨Z1506,(R Z5035 u76 76),Z1506,Z1506⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5786 u124 124),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),Z7036,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4674,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1828,(R Z5174 u106 106),Z1828,Z1828⟩,⟨Z2645,(R Z5869 u124 124),Z2645,Z2645⟩,⟨Z3534,(R (R Z7235 u18 18) u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,Z7746,(R u65 Z126 65)⟩,⟨(R u88 Z1106 88),(R Z4870 u102 102),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2125,(R Z5473 u102 102),Z2125,Z2125⟩,⟨(R u104 Z2899 104),Z6579,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4058 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4965 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2318,(R Z5635 u106 106),Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z6890 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4410,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5051 u76 76),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u49 Z2510 49),(R Z5802 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7099,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4714 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1879,Z5323,Z1879,Z1879⟩,⟨(R u49 Z2706 49),Z6031,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3593,(R (R Z7255 u18 18) u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3843,Z7813,(R (R Z188 u76 76) u84 84)⟩,⟨Z1168,Z4890,Z1168,Z1168⟩,⟨(R u44 Z2148 44),(R Z5519 u124 124),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2946 113),(R Z6720 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4097 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1387,(R Z4988 u76 76),Z1387,Z1387⟩,⟨Z2348,(R Z5703 u124 124),Z2348,Z2348⟩,⟨Z3197,(R (R Z6915 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z646 79),Z4510,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1754,(R Z5095 u106 106),Z1754,Z1754⟩,⟨(R u113 Z2535 113),(R (R Z5821 u106 106) u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R (R (R Z7177 u18 18) u82 82) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4744 u76 76) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1932,(R Z5350 u124 124),Z1932,Z1932⟩,⟨Z2767,(R Z6127 u94 94),Z2767,Z2767⟩,⟨Z3649,(R (R Z7290 u18 18) u82 82),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R Z7321 u94 94),(R u1 Z5 1)⟩,⟨Z917,(R (R Z4749 u76 76) u124 124),Z917,Z917⟩,⟨Z1943,Z5376,Z1943,Z1943⟩,⟨Z2778,Z6155,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z195 1),Z3858,Z7840,(R u1 Z195 1)⟩,⟨(R u88 Z1211 88),(R Z4899 u124 124),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2153,(R Z5549 u124 124),Z2153,Z2153⟩,⟨(R u113 Z2956 113),Z6728,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4106 u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1393 u95 95),(R (R Z4995 u76 76) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2353,(R Z5756 u102 102),Z2353,Z2353⟩,⟨Z3208,Z6928,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z658 79),Z4574,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5108 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2541,Z5828,Z2541,Z2541⟩,⟨Z3418,(R (R Z7185 u18 18) u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3704,Z7627,(R u65 Z29 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R Z4792 u106 106),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R u104 Z2062 104),Z5396,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z2815 63),(R (R Z6231 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z249,Z3882,Z249,Z249⟩,⟨Z1262,(R Z4918 u76 76),Z1262,Z1262⟩,⟨(R u44 Z2243 44),(R Z5567 u106 106),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z6758 u18 18) u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z455,Z4173,Z455,Z455⟩,⟨Z1471,(R (R Z5024 u76 76) u102 102),Z1471,Z1471⟩,⟨Z2369,(R Z5773 u106 106),Z2369,Z2369⟩,⟨(R u63 Z3235 63),Z7000,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z706,Z4640,Z706,Z706⟩,⟨Z1812,(R Z5157 u102 102),Z1812,Z1812⟩,⟨(R u49 Z2606 49),(R Z5851 u106 106),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3510,(R (R Z7221 u18 18) u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R Z7689 u94 94),(R u65 Z68 65)⟩,⟨Z1075,(R Z4836 u124 124),Z1075,Z1075⟩,⟨Z2089,(R Z5424 u106 106),Z2089,Z2089⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6495 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z297 u102 102),Z4028,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1295,(R Z4952 u76 76),Z1295,Z1295⟩,⟨(R u44 Z2259 44),Z5594,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u44 Z3074 44),Z6846,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4298,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1517,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1517,Z1517⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5791 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R (R (R Z7042 u18 18) u82 82) u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z734 15),Z4684,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 Z1845 104),Z5183,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u20 Z2666 20),Z5959,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3542,(R (R (R Z7240 u18 18) u82 82) u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3814,Z7758,Z139⟩,⟨(R Z1150 u24 24),(R Z4876 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 Z2137 44),(R Z5481 u106 106),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6615,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z349,(R Z4072 u76 76),Z349,Z349⟩,⟨Z1363,(R (R Z4972 u76 76) u106 106),Z1363,Z1363⟩,⟨Z2329,(R Z5650 u124 124),Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R (R Z6901 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,Z4458,Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5056 u76 76) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R Z5810 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,Z7136,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),Z4726,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,(R Z5333 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2732 113),Z6063,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,(R (R Z7266 u18 18) u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3674,Z7396,(R u1 Z15 1)⟩,⟨(R u20 Z926 20),Z4758,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1950 u40 40),(R Z5380 u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2794,(R (R Z6175 u18 18) u82 82),Z2794,Z2794⟩⟩,⟨⟨(R u1 Z213 1),Z3862,Z7850,(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),(R Z4903 u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2189,(R Z5553 u102 102),Z2189,Z2189⟩,⟨Z2976,Z6738,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4114 u76 76) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1403 20),(R (R Z5012 u76 76) u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2357,(R Z5760 u102 102),Z2357,Z2357⟩,⟨Z3215,Z6961,Z3215,Z3215⟩⟩,⟨⟨Z671,(R (R Z4593 u102 102) u106 106),Z671,Z671⟩,⟨Z1787,(R Z5113 u124 124),Z1787,Z1787⟩,⟨(R u49 Z2546 49),(R Z5837 u124 124),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,(R (R (R Z7191 u18 18) u82 82) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R Z7642 u94 94),(R u65 Z34 65)⟩,⟨Z1046,(R Z4804 u102 102),Z1046,Z1046⟩,⟨(R u104 Z2066 104),(R Z5400 u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2840 127),Z6271,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z263,(R Z3974 u76 76),Z263,Z263⟩,⟨Z1273,(R Z4938 u76 76),Z1273,Z1273⟩,⟨(R u44 Z2247 44),(R Z5571 u106 106),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3016 u106 106),(R (R Z6763 u18 18) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z472,(R Z4184 u124 124),Z472,Z472⟩,⟨Z1493,(R (R Z5028 u76 76) u102 102),Z1493,Z1493⟩,⟨Z2378,(R Z5777 u124 124),Z2378,Z2378⟩,⟨(R u63 Z3241 63),Z7014,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z715,(R Z4656 u106 106),Z715,Z715⟩,⟨Z1817,(R Z5162 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2623 113),(R Z5858 u124 124),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3521,(R (R Z7226 u18 18) u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R Z7731 u94 94),(R u1 Z91 1)⟩,⟨Z1086,Z4860,Z1086,Z1086⟩,⟨Z2104,(R Z5445 u102 102),Z2104,Z2104⟩,⟨Z2886,Z6535,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z305 15),(R Z4042 u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1304,(R Z4958 u76 76),Z1304,Z1304⟩,⟨(R u44 Z2263 44),Z5616,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u44 Z3091 44),Z6861,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z512,Z4310,Z512,Z512⟩,⟨(R Z1521 u32 32),(R Z5044 u76 76),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5795 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7047 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4692,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1856 104),Z5189,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2685,Z5991,Z2685,Z2685⟩,⟨Z3572,(R (R (R Z7246 u18 18) u82 82) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3828,Z7766,(R u20 Z155 20)⟩,⟨(R u88 Z1156 88),Z4882,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2141,(R (R Z5492 u106 106) u124 124),Z2141,Z2141⟩,⟨(R u49 Z2920 49),Z6663,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4086 u76 76) u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1370,(R Z4976 u76 76),Z1370,Z1370⟩,⟨Z2340,(R Z5670 u124 124),Z2340,Z2340⟩,⟨Z3175,(R (R (R Z6906 u18 18) u82 82) u94 94),Z3175,Z3175⟩⟩,⟨⟨Z586,(R Z4478 u102 102),Z586,Z586⟩,⟨Z1712,(R Z5081 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2528 113),(R (R Z5814 u102 102) u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,Z7161,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z786 79),(R Z4736 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1919 u102 102),Z5337,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2743 113),Z6079,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,(R (R Z7271 u18 18) u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,Z7486,(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z4766 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2004 104),(R Z5384 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2802 u102 102),(R (R Z6195 u18 18) u82 82),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4909 u76 76),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2230,(R (R Z5557 u102 102) u124 124),Z2230,Z2230⟩,⟨Z2984,(R (R Z6748 u18 18) u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z437 65),Z4126,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1414 20),(R Z5016 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2361,Z5764,Z2361,Z2361⟩,⟨(R Z3225 u94 94),(R Z6988 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z690,(R Z4602 u102 102),Z690,Z690⟩,⟨Z1796,(R Z5148 u102 102),Z1796,Z1796⟩,⟨(R u113 Z2569 113),(R Z5842 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,(R (R Z7199 u18 18) u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,Z7649,(R u1 Z39 1)⟩,⟨Z1057,(R Z4811 u124 124),Z1057,Z1057⟩,⟨(R u104 Z2076 104),(R Z5406 u124 124),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2849 127),Z6311,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z273,Z3994,Z273,Z273⟩,⟨Z1285,(R Z4944 u76 76),Z1285,Z1285⟩,⟨(R u44 Z2251 44),(R Z5579 u124 124),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u63 Z3025 63),Z6783,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z482,Z4266,Z482,Z482⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5032 u76 76),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5781 u124 124),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),Z7031,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4668 u106 106) u124 124),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1822,(R Z5170 u124 124),Z1822,Z1822⟩,⟨(R u113 Z2634 113),Z5863,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,(R (R Z7230 u18 18) u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,Z7742,(R u65 Z116 65)⟩,⟨(R (R Z1099 u18 18) u24 24),Z4867,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2109,(R Z5466 u106 106),Z2109,Z2109⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6559,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4050 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1324,(R Z4962 u76 76),Z1324,Z1324⟩,⟨Z2295,(R Z5622 u102 102),Z2295,Z2295⟩,⟨(R u63 Z3128 63),Z6883,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4374,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5048 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u104 Z2495 104),(R (R Z5799 u102 102) u106 106),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3293 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4704 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z5317,Z1871,Z1871⟩,⟨(R (R Z2697 u84 84) u124 124),Z6015,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3579,(R (R Z7251 u18 18) u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3832,Z7794,(R u20 Z161 20)⟩,⟨(R u88 Z1162 88),(R Z4886 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2145,(R Z5504 u124 124),Z2145,Z2145⟩,⟨Z2935,Z6703,Z2935,Z2935⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4094 u76 76) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1377,(R Z4983 u76 76),Z1377,Z1377⟩,⟨Z2344,(R Z5689 u106 106),Z2344,Z2344⟩,⟨Z3194,(R (R Z6911 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z630 15),Z4498,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1735,Z5088,Z1735,Z1735⟩,⟨(R u113 Z2532 113),(R Z5818 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,(R (R Z7173 u18 18) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z793 79),(R Z4741 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1929,(R Z5343 u102 102),Z1929,Z1929⟩,⟨Z2753,Z6111,Z2753,Z2753⟩,⟨Z3644,(R (R Z7287 u18 18) u82 82),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,Z7609,(R u65 Z25 65)⟩,⟨(R u20 Z979 20),Z4786,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z2010 104),(R Z5389 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2806,(R (R Z6219 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1254,(R (R Z4914 u76 76) u106 106),Z1254,Z1254⟩,⟨(R Z2237 u108 108),Z5562,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2990,(R (R (R Z6753 u18 18) u82 82) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z447 65),(R Z4154 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,(R Z5020 u76 76),Z1452,Z1452⟩,⟨Z2365,(R Z5769 u106 106),Z2365,Z2365⟩,⟨(R Z3229 u94 94),Z6995,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z694,(R Z4618 u102 102),Z694,Z694⟩,⟨Z1800,Z5152,Z1800,Z1800⟩,⟨(R u113 Z2575 113),(R Z5847 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3464,(R (R (R Z7216 u18 18) u82 82) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,Z7665,(R u65 Z62 65)⟩,⟨Z1070,Z4820,Z1070,Z1070⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5413 u124 124),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2859,Z6443,Z2859,Z2859⟩⟩,⟨⟨Z290,Z4018,Z290,Z290⟩,⟨Z1289,(R Z4948 u76 76),Z1289,Z1289⟩,⟨(R u44 Z2255 44),(R Z5584 u124 124),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3061 127),(R Z6836 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z491,Z4282,Z491,Z491⟩,⟨Z1507,(R (R Z5036 u76 76) u106 106),Z1507,Z1507⟩,⟨(R (R Z2400 u102 102) u106 106),Z5787,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4676,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 Z1832 44),(R Z5175 u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2647,Z5870,Z2647,Z2647⟩,⟨Z3536,(R (R Z7236 u18 18) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,Z7747,(R u65 Z127 65)⟩,⟨Z1112,(R Z4872 u102 102),Z1112,Z1112⟩,⟨(R Z2130 u106 106),(R (R Z5474 u102 102) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u88 Z2900 88),Z6587,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4060 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4966 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2319,(R (R Z5636 u106 106) u124 124),Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z6891,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4418,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5052 u76 76) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2511 49),(R Z5803 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7129,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4716 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1892,(R Z5325 u124 124),Z1892,Z1892⟩,⟨(R u49 Z2707 49),(R (R Z6035 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3598,(R (R Z7256 u18 18) u82 82),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3847,Z7815,(R Z189 u76 76)⟩,⟨Z1171,(R Z4892 u124 124),Z1171,Z1171⟩,⟨(R u44 Z2149 44),(R Z5530 u124 124),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2947 113),Z6721,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4098 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1388 u95 95),(R (R Z4989 u76 76) u124 124),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2349,(R Z5705 u124 124),Z2349,Z2349⟩,⟨Z3198,(R (R Z6916 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z647 79),(R Z4554 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5098,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2536 113),(R Z5822 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R (R Z7178 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4745 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1933,(R Z5356 u106 106),Z1933,Z1933⟩,⟨Z2768,Z6131,Z2768,Z2768⟩,⟨Z3651,(R (R Z7291 u18 18) u82 82),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3668,Z7329,(R u1 Z8 1)⟩,⟨(R u20 Z922 20),(R Z4750 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1944,Z5377,Z1944,Z1944⟩,⟨Z2781,Z6159,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z199 1),Z3859,Z7841,(R u1 Z199 1)⟩,⟨(R u88 Z1212 88),Z4900,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2154,Z5550,Z2154,Z2154⟩,⟨(R u113 Z2958 113),Z6729,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4108 u76 76),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1394,(R Z4998 u76 76),Z1394,Z1394⟩,⟨Z2354,(R Z5757 u102 102),Z2354,Z2354⟩,⟨Z3209,(R Z6935 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),(R Z4584 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,Z5109,Z1765,Z1765⟩,⟨(R u49 Z2542 49),Z5832,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R (R Z7186 u18 18) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,Z7629,(R u65 Z30 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z4795,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R u104 Z2063 104),(R Z5397 u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z2826 63),Z6243,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z251,Z3884,Z251,Z251⟩,⟨Z1264,(R (R Z4919 u76 76) u124 124),Z1264,Z1264⟩,⟨(R u44 Z2244 44),(R Z5568 u106 106),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3013 u124 124),(R (R Z6760 u18 18) u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z459,Z4174,Z459,Z459⟩,⟨Z1490,(R (R Z5025 u76 76) u102 102),Z1490,Z1490⟩,⟨Z2370,Z5774,Z2370,Z2370⟩,⟨(R u63 Z3237 63),Z7010,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z708,(R Z4644 u124 124),Z708,Z708⟩,⟨Z1813,(R (R Z5158 u102 102) u106 106),Z1813,Z1813⟩,⟨(R u49 Z2610 49),(R (R Z5852 u106 106) u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3514,(R (R Z7223 u18 18) u82 82),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R Z7695 u94 94),(R u65 Z70 65)⟩,⟨Z1076,Z4837,Z1076,Z1076⟩,⟨Z2090,Z5427,Z2090,Z2090⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6503 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z298 u102 102),Z4030,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1298,(R Z4953 u76 76),Z1298,Z1298⟩,⟨(R u44 Z2260 44),(R Z5608 u102 102),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u44 Z3083 44),Z6847,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4300,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1518,(R (R Z5041 u76 76) u106 106),Z1518,Z1518⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5792 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z7043 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4686 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1850 104),Z5186,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u20 Z2667 20),(R (R Z5963 u18 18) u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3543,(R (R (R Z7242 u18 18) u82 82) u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z7763,Z141⟩,⟨(R Z1151 u24 24),Z4877,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 Z2138 44),(R Z5486 u124 124),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2912,Z6619,Z2912,Z2912⟩⟩,⟨⟨Z353,(R Z4074 u76 76),Z353,Z353⟩,⟨Z1364,(R Z4973 u76 76),Z1364,Z1364⟩,⟨Z2330,(R Z5652 u124 124),Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R (R Z6902 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4462 u124 124),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5074,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2525 113),(R Z5811 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3323,Z7146,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z763 15),(R Z4732 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,Z5334,Z1911,Z1911⟩,⟨(R u113 Z2733 113),Z6067,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,(R (R Z7268 u18 18) u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,Z7445,(R u1 Z18 1)⟩,⟨Z960,(R Z4759 u102 102),Z960,Z960⟩,⟨Z1977,Z5381,Z1977,Z1977⟩,⟨Z2797,(R (R Z6185 u18 18) u82 82),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z221 65),Z3863,Z7851,(R u65 Z221 65)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z4905 u76 76),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R u44 Z2191 44),(R Z5554 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2977,Z6742,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4116 u76 76) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,(R Z5013 u76 76),Z1404,Z1404⟩,⟨Z2358,(R Z5761 u106 106),Z2358,Z2358⟩,⟨Z3217,Z6980,Z3217,Z3217⟩⟩,⟨⟨Z679,(R (R Z4594 u102 102) u106 106),Z679,Z679⟩,⟨Z1788,Z5114,Z1788,Z1788⟩,⟨(R u49 Z2547 49),(R Z5839 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R (R Z7192 u18 18) u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3721,Z7643,Z35⟩,⟨Z1048,(R Z4806 u106 106),Z1048,Z1048⟩,⟨(R u104 Z2073 104),(R (R Z5401 u106 106) u124 124),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z2841 127),Z6279,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z267,(R Z3976 u76 76),Z267,Z267⟩,⟨Z1274,(R Z4939 u76 76),Z1274,Z1274⟩,⟨(R u44 Z2248 44),Z5573,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3017 u106 106) u124 124),Z6764,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z475,Z4186,Z475,Z475⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5029 u76 76) u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2384,Z5778,Z2384,Z2384⟩,⟨(R u63 Z3244 63),Z7015,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4660 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1818,(R (R Z5163 u102 102) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2624 113),Z5859,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,(R (R (R Z7227 u18 18) u82 82) u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R Z7732 u94 94),(R u1 Z92 1)⟩,⟨Z1096,(R Z4861 u106 106),Z1096,Z1096⟩,⟨Z2105,Z5450,Z2105,Z2105⟩,⟨(R u104 Z2888 104),Z6539,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4044 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1307,(R (R Z4959 u76 76) u106 106),Z1307,Z1307⟩,⟨(R u44 Z2264 44),(R Z5617 u102 102),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3093,Z6873,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z518 15),(R Z4342 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1522 u32 32),(R (R Z5045 u76 76) u124 124),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2454,(R (R Z5796 u102 102) u106 106),Z2454,Z2454⟩,⟨(R u63 Z3270 63),(R (R Z7049 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4698,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1857 104),(R Z5190 u124 124),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2694 u124 124),Z5995,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3575,(R (R (R Z7247 u18 18) u82 82) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3829,Z7767,(R u20 Z158 20)⟩,⟨(R u88 Z1158 88),(R Z4883 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2142,Z5495,Z2142,Z2142⟩,⟨(R u49 Z2921 49),Z6667,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4088 u76 76) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1371,(R (R Z4977 u76 76) u124 124),Z1371,Z1371⟩,⟨Z2341,(R Z5672 u102 102),Z2341,Z2341⟩,⟨Z3177,(R (R Z6907 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z618,(R Z4486 u106 106),Z618,Z618⟩,⟨Z1723,Z5084,Z1723,Z1723⟩,⟨(R u113 Z2529 113),(R Z5815 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,Z7162,Z3327,Z3327⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4737 u76 76),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1920 u102 102),(R Z5338 u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2744 113),Z6091,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,(R (R Z7280 u18 18) u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,Z7595,(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z4767,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2006 104),(R Z5386 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2803 u102 102),(R (R Z6199 u18 18) u82 82),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z4911 u76 76),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2231,(R Z5558 u102 102),Z2231,Z2231⟩,⟨Z2986,(R (R Z6749 u18 18) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z440 65),Z4134,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1421 96),(R Z5017 u76 76),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2362,(R Z5766 u124 124),Z2362,Z2362⟩,⟨(R Z3226 u94 94),(R Z6989 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z691,(R Z4610 u102 102),Z691,Z691⟩,⟨Z1797,Z5149,Z1797,Z1797⟩,⟨(R u113 Z2570 113),(R Z5843 u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,(R (R Z7200 u18 18) u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,Z7650,(R u1 Z40 1)⟩,⟨Z1058,Z4816,Z1058,Z1058⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5407,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u127 Z2850 127),Z6315,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z275,Z3998,Z275,Z275⟩,⟨Z1286,(R (R Z4945 u76 76) u106 106),Z1286,Z1286⟩,⟨(R u44 Z2252 44),Z5581,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3037 63),Z6790,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z483,Z4274,Z483,Z483⟩,⟨(R Z1499 u95 95),(R Z5033 u76 76),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2397 u106 106),(R Z5784 u124 124),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3250 127),Z7032,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4670 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u44 Z1826 44),(R Z5172 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2635 113),(R Z5864 u124 124),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3530,(R (R Z7232 u18 18) u82 82),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,Z7744,(R u65 Z117 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4868 u102 102),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2121,(R Z5471 u124 124),Z2121,Z2121⟩,⟨(R u104 Z2897 104),Z6563,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4052 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1330,(R Z4963 u76 76),Z1330,Z1330⟩,⟨Z2300,(R (R Z5623 u102 102) u124 124),Z2300,Z2300⟩,⟨(R u63 Z3137 63),(R (R Z6884 u18 18) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4398,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5049 u76 76) u124 124),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R Z2503 u108 108),(R (R (R Z5800 u102 102) u106 106) u124 124),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7066,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4708,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1873,(R Z5318 u102 102),Z1873,Z1873⟩,⟨(R (R Z2698 u84 84) u124 124),Z6019,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3589,(R (R Z7253 u18 18) u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z163,Z3837,Z7806,Z163⟩,⟨(R u88 Z1165 88),(R (R Z4887 u106 106) u124 124),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2146,(R Z5506 u124 124),Z2146,Z2146⟩,⟨(R u113 Z2940 113),Z6713,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4095 u76 76) u106 106),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1381,(R (R Z4984 u76 76) u106 106),Z1381,Z1381⟩,⟨Z2345,(R Z5690 u106 106),Z2345,Z2345⟩,⟨Z3195,(R (R Z6913 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),Z4502,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1736,Z5092,Z1736,Z1736⟩,⟨(R u113 Z2533 113),(R Z5819 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,(R (R Z7175 u18 18) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4742 u76 76) u102 102),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1930,(R Z5345 u106 106),Z1930,Z1930⟩,⟨Z2755,Z6119,Z2755,Z2755⟩,⟨Z3645,(R (R Z7288 u18 18) u82 82),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3699,Z7611,(R u65 Z26 65)⟩,⟨(R u20 Z980 20),Z4789,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z2013 104),(R Z5390 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2808 63),(R (R Z6223 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1256,(R Z4915 u76 76),Z1256,Z1256⟩,⟨(R Z2238 u108 108),(R Z5564 u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2991,(R (R Z6754 u18 18) u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z449 65),(R Z4164 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1455,(R (R Z5021 u76 76) u102 102),Z1455,Z1455⟩,⟨Z2366,(R Z5770 u106 106),Z2366,Z2366⟩,⟨(R u63 Z3232 63),Z6997,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z695,(R Z4624 u106 106),Z695,Z695⟩,⟨Z1808,Z5153,Z1808,Z1808⟩,⟨(R Z2593 u82 82),(R (R Z5848 u106 106) u124 124),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3465,(R (R Z7217 u18 18) u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,Z7683,(R u65 Z63 65)⟩,⟨Z1071,Z4822,Z1071,Z1071⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5414,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2870,Z6463,Z2870,Z2870⟩⟩,⟨⟨Z294,(R Z4022 u106 106),Z294,Z294⟩,⟨Z1291,(R Z4949 u76 76),Z1291,Z1291⟩,⟨(R u44 Z2256 44),Z5585,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u127 Z3062 127),(R Z6837 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z502,(R Z4286 u106 106),Z502,Z502⟩,⟨Z1508,(R (R Z5037 u76 76) u106 106),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5788 u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z7038 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4678,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z1833 44),(R (R Z5176 u106 106) u124 124),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u20 Z2654 20),(R Z5871 u124 124),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3538,(R (R Z7237 u18 18) u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,Z7755,(R u65 Z128 65)⟩,⟨(R u88 Z1118 88),(R Z4873 u102 102),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R Z2131 u106 106),(R Z5477 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6591,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4062 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4969 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2326,Z5643,Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z6893,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4422,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5053 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),(R (R Z5805 u102 102) u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,Z7131,Z3317,Z3317⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4718,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1893,Z5328,Z1893,Z1893⟩,⟨(R u49 Z2719 49),Z6043,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3602,(R (R Z7262 u18 18) u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3848,Z7817,(R Z190 u84 84)⟩,⟨Z1174,Z4894,Z1174,Z1174⟩,⟨(R u44 Z2150 44),(R Z5542 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2952 113),Z6722,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4100 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1389 u95 95),(R Z4990 u76 76),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2350,(R Z5753 u102 102),Z2350,Z2350⟩,⟨Z3200,(R Z6921 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R Z4562 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5100 u124 124),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2537 113),Z5823,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R (R Z7180 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4746 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1934,(R Z5373 u102 102),Z1934,Z1934⟩,⟨Z2769,Z6135,Z2769,Z2769⟩,⟨Z3661,(R (R Z7292 u18 18) u82 82),Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33334 ok33334)
