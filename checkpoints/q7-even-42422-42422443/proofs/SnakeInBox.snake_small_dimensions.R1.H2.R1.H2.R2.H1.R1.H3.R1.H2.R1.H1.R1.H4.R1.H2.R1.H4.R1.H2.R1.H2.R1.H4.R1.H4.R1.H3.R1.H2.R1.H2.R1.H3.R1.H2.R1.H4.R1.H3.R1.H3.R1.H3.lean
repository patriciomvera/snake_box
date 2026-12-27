import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s24040 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1080977169930895376) (lf 90119) (lf 90119)) (node (lf 133603213631667) (lf 936842187357421610) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 8117504218126684389388) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1958079)) (node (node (lf 1155085) (lf 1008908581582143546) (lf 1155085) (lf 1155085)) (node (lf 138001260109995) (lf 891820491177246788) (lf 138001260109995) (lf 138001260109995)) (node (lf 2007269) (lf 93465736511530) (lf 2007269) (lf 2007269)) (lf 3178821)) (node (node (lf 10537361555) (lf 1080969475899523126) (lf 10537361555) (lf 10537361555)) (node (lf 14027382981) (lf 1044957723861254236) (lf 14027382981) (lf 14027382981)) (node (lf 132507192074449) (lf 990902974870536240) (lf 132507192074449) (lf 132507192074449)) (lf 3506557)) (node (node (lf 96218610196615) (lf 1044940126038065160) (lf 96218610196615) (lf 96218610196615)) (node (lf 184724396580880) (lf 7305757404690416893960) (lf 184724396580880) (lf 184724396580880)) (node (lf 136905775554745) (lf 7748542341442337062972) (lf 136905775554745) (lf 136905775554745)) (lf 1008919579315667022))) (node (node (node (lf 1613957) (lf 783718704340123688) (lf 1613957) (lf 1613957)) (node (lf 1387172460931514418) (lf 114355585286192) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 16980353181) (lf 846767993437683750) (lf 16980353181) (lf 16980353181)) (lf 17248952545)) (node (node (lf 5301739535) (lf 131955757908054) (lf 5301739535) (lf 5301739535)) (node (lf 139100906021021) (lf 1098986069003329604) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196222757368004648) (lf 8560226092389193351210) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3178833)) (node (node (lf 990895282853224602) (lf 1135039060378615872) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1908945) (lf 7305541231908302716936) (lf 1908945) (lf 1908945)) (node (lf 16577880275) (lf 134148204101680) (lf 16577880275) (lf 16577880275)) (lf 1135014318145765392)) (node (node (lf 57727112241161) (lf 891817738975625228) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953375891) (lf 8560235080896750436360) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332443) (lf 7674755369545411149892) (lf 8255332443) (lf 8255332443)) (lf 1135043458626453624))) (node (node (node (lf 1188972292932182022) (lf 963875883574804544) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1515577) (lf 1004406082942500914) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450596896) (lf 8560118003799113007142) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326217)) (node (node (lf 44532435656713) (lf 9297942731852075089960) (lf 44532435656713) (lf 44532435656713)) (node (lf 96718788228421268288241696) (lf 1099000917913403462) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175145129) (lf 882806686598234160) (lf 16175145129) (lf 16175145129)) (lf 3440993)) (node (node (lf 1237135) (lf 9150593984532266614870) (lf 1237135) (lf 1237135)) (node (lf 14832771275) (lf 765686706665242632) (lf 14832771275) (lf 14832771275)) (node (lf 958565) (lf 7231970454783723536440) (lf 958565) (lf 958565)) (lf 117660831678550)) (node (node (lf 10994736874783047434250) (lf 1098983321835044876) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 958533) (lf 828739301008605196) (lf 958533) (lf 958533)) (node (lf 68727329235005) (lf 9002956972751445442630) (lf 68727329235005) (lf 68727329235005)) (lf 981870490338148368))) (node (node (node (lf 6198790635083801870468) (lf 1117015863091724384) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 136902151184553) (lf 891813887665029176) (lf 136902151184553) (lf 136902151184553)) (node (lf 1892547) (lf 8560226090190170095654) (lf 1892547) (lf 1892547)) (lf 3211569)) (node (node (lf 10268893331) (lf 9150593959243499175976) (lf 10268893331) (lf 10268893331)) (node (lf 1663171) (lf 1004423677142073424) (lf 1663171) (lf 1663171)) (node (lf 200118431989860) (lf 103361341259824) (lf 200118431989860) (lf 200118431989860)) (lf 3309933)) (node (node (lf 15100813457) (lf 860288693024784392) (lf 15100813457) (lf 15100813457)) (node (lf 44535523139655) (lf 1098953083654111240) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130743) (lf 9002947957855609290808) (lf 16712130743) (lf 16712130743)) (lf 1135014320695902262)) (node (node (lf 96218744414351) (lf 1004418176765280294) (lf 96218744414351) (lf 96218744414351)) (node (lf 2039961) (lf 8117396131735627300876) (lf 2039961) (lf 2039961)) (node (lf 1056887) (lf 1098993765584830546) (lf 1056887) (lf 1056887)) (lf 1080959577744588816)))) (node (node (node (node (lf 1204357) (lf 1080987065535692816) (lf 1204357) (lf 1204357)) (node (lf 133053390700723) (lf 1098971775352168490) (lf 133053390700723) (lf 133053390700723)) (node (lf 68725987057755) (lf 8117513225325939146764) (lf 68725987057755) (lf 68725987057755)) (lf 8658067553)) (node (node (lf 17985306637) (lf 927847086824210496) (lf 17985306637) (lf 17985306637)) (node (lf 9224227824150619963546) (lf 909834883244310596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274535) (lf 7231952432688632627242) (lf 7047274535) (lf 7047274535)) (lf 3342661)) (node (node (lf 12550627475) (lf 1117024661198012470) (lf 12550627475) (lf 12550627475)) (node (lf 1712327) (lf 127556167499880) (lf 1712327) (lf 1712327)) (node (lf 132507124957392) (lf 990906273405468720) (lf 132507124957392) (lf 132507124957392)) (lf 13087506467)) (node (node (lf 100617059360903) (lf 74774039224328) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027448465) (lf 8117414143935113560072) (lf 14027448465) (lf 14027448465)) (node (lf 17249018101) (lf 8560226102284798001212) (lf 17249018101) (lf 17249018101)) (lf 981902379597906006))) (node (node (node (lf 4765048839) (lf 1116985076766146600) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407855638) (lf 120959097602096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 936839987327270950) (lf 778331) (lf 778331)) (lf 3162371)) (node (node (lf 13892722831) (lf 131956428996704) (lf 13892722831) (lf 13892722831)) (node (lf 16980091037) (lf 936857586962661446) (lf 16980091037) (lf 16980091037)) (node (lf 1621361843598295080) (lf 1098971775352274986) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3342673)) (node (node (lf 270359) (lf 9298122896727891165262) (lf 270359) (lf 270359)) (node (lf 1044949476048404616) (lf 630578721870413832) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16309182643) (lf 7674692309255023198258) (lf 16309182643) (lf 16309182643)) (lf 107215269855296)) (node (node (lf 57728185999369) (lf 909804096918732812) (lf 57728185999369) (lf 57728185999369)) (node (lf 981902380672499858) (lf 9003001974662858768392) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599003) (lf 936856481880997956) (lf 16980599003) (lf 16980599003)) (lf 837753103238774800))) (node (node (node (lf 145138219352073) (lf 1116998270905679936) (lf 145138219352073) (lf 145138219352073)) (node (lf 66524816023607) (lf 1004413779524010034) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 7674692302657953431590) (lf 876645) (lf 876645)) (lf 3293453)) (node (node (lf 936828446616682632) (lf 7084387486198430908456) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 869299194305118368) (lf 1004423676739420234) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315742795) (lf 945857082320945200) (lf 7315742795) (lf 7315742795)) (lf 3539297)) (node (node (lf 1826959) (lf 1135039062123446362) (lf 1826959) (lf 1826959)) (node (lf 14832722061) (lf 765686710691774472) (lf 14832722061) (lf 14832722061)) (node (lf 1135043461982863588) (lf 9002857885863061717048) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 136352529350776)) (node (node (lf 15772016811) (lf 860285396503117862) (lf 15772016811) (lf 15772016811)) (node (lf 47834326425623) (lf 909804095509233676) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067245789) (lf 1044946171472969802) (lf 139105067245789) (lf 139105067245789)) (lf 1134992877669023760))) (node (node (node (lf 5033385995) (lf 783718704608559144) (lf 5033385995) (lf 5033385995)) (node (lf 1116998273120780456) (lf 105015709368376) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1089999768121016514) (lf 9002956955159259398182) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3359031)) (node (node (lf 12282159251) (lf 6863008546213539004462) (lf 12282159251) (lf 12282159251)) (node (lf 1876165) (lf 114362027966544) (lf 1876165) (lf 1876165)) (node (lf 1957999) (lf 936856480001851440) (lf 1957999) (lf 1957999)) (lf 3375481)) (node (node (lf 352291) (lf 882780300131205128) (lf 352291) (lf 352291)) (node (lf 131405532717199) (lf 9002812823478508863496) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577781943) (lf 990893080339775544) (lf 16577781943) (lf 16577781943)) (lf 981891933633462330)) (node (node (lf 1071961176664260774) (lf 105014501408806) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104575551798932480008470554) (lf 7674692288364302270476) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 2105591) (lf 1080963975791165456)))) (node (node (node (node (lf 1597575) (lf 1135039057157390352) (lf 1597575) (lf 1597575)) (node (lf 466995) (lf 105015708942384) (lf 466995) (lf 466995)) (node (lf 15101305051) (lf 1044912086612508684) (lf 15101305051) (lf 15101305051)) (lf 8657838145)) (node (node (lf 1155211) (lf 1116998271174115392) (lf 1155211) (lf 1155211)) (node (lf 68723839311931) (lf 1004423676336767044) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 8560136020396645777450) (lf 15638257863) (lf 15638257863)) (lf 3293511)) (node (node (lf 14698373275) (lf 1080987068354265146) (lf 14698373275) (lf 14698373275)) (node (lf 1630345) (lf 1099005867393450088) (lf 1630345) (lf 1630345)) (node (lf 1990771) (lf 990907372917112880) (lf 1990771) (lf 1990771)) (lf 878304191582781456)) (node (node (lf 1035927981128999046) (lf 1099000913752653832) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1712273) (lf 7674728314962298044424) (lf 1712273) (lf 1712273)) (node (lf 16712114361) (lf 990895279363031100) (lf 16712114361) (lf 16712114361)) (lf 1008926176385433690))) (node (node (node (lf 13355786375) (lf 927841588997636150) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669479) (lf 12818677808) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 1098969576328527910) (lf 1827035) (lf 1827035)) (lf 3227907)) (node (node (lf 13892706439) (lf 138554572505212) (lf 13892706439) (lf 13892706439)) (node (lf 516151) (lf 990900776048754758) (lf 516151) (lf 516151)) (node (lf 136904835915945) (lf 909824986230177840) (lf 136904835915945) (lf 136904835915945)) (lf 3490135)) (node (node (lf 1319063) (lf 9150593980134220103758) (lf 1319063) (lf 1319063)) (node (lf 12175328513094792527882) (lf 6789149491433807593480) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121131123) (lf 9002893911361545863218) (lf 8121131123) (lf 8121131123)) (lf 16107724952)) (node (node (lf 101716168335497) (lf 990868890211549196) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241804357) (lf 6789149493632830849036) (lf 6241804357) (lf 6241804357)) (node (lf 16846250203) (lf 945863681135755332) (lf 16846250203) (lf 16846250203)) (lf 131951597060112))) (node (node (node (lf 11342520455) (lf 1117005967487074382) (lf 11342520455) (lf 11342520455)) (node (lf 8120639529) (lf 1044957721042681906) (lf 8120639529) (lf 8120639529)) (node (lf 876611) (lf 7674728331454972461094) (lf 876611) (lf 876611)) (lf 3211559)) (node (node (lf 12013723795) (lf 1080969474959999016) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231119008) (lf 111057922941002) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 1098979471933243440) (lf 16040943819) (lf 16040943819)) (lf 3178857)) (node (node (lf 6510092321) (lf 1135043461646352504) (lf 6510092321) (lf 6510092321)) (node (lf 14832672909) (lf 882780298319101960) (lf 14832672909) (lf 14832672909)) (node (lf 138555110105316) (lf 8117450199120411656248) (lf 138555110105316) (lf 138555110105316)) (lf 1135014319756378152)) (node (node (lf 1053944579064422538) (lf 860290894061338662) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16577650899) (lf 76973062094860) (lf 16577650899) (lf 16577650899)) (node (lf 141304224719037) (lf 9002956978249003581520) (lf 141304224719037) (lf 141304224719037)) (lf 7084306408210998558736))) (node (node (node (lf 11476770955) (lf 1008898685977493544) (lf 11476770955) (lf 11476770955)) (node (lf 1531963) (lf 891816086688284732) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 801734195516145706) (lf 7047258181) (lf 7047258181)) (lf 3359035)) (node (node (lf 14429905047) (lf 8265006131814288850990) (lf 14429905047) (lf 14429905047)) (node (lf 12027736546106338197510) (lf 1099000918584492112) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194319) (lf 107759387836464) (lf 16175194319) (lf 16175194319)) (lf 3506553)) (node (node (lf 15302197380) (lf 909832137216704520) (lf 15302197380) (lf 15302197380)) (node (lf 8781650092566125297806) (lf 7453313342881852227592) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306077753) (lf 1098979471933669432) (lf 66528306077753) (lf 66528306077753)) (lf 927848738507571264)) (node (node (lf 26941189333009) (lf 860285396771553322) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003542139091) (lf 7748515293456293724172) (lf 138003542139091) (lf 138003542139091)) (lf 2056439) (lf 7896071233846752313360)))) (node (node (node (node (lf 873778601320824964) (lf 119857237655642) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 499769) (lf 108864469516336) (lf 499769) (lf 499769)) (node (lf 139103053766813) (lf 7674611237864660615206) (lf 139103053766813) (lf 139103053766813)) (lf 17249050817)) (node (node (lf 1187981) (lf 131955221037134) (lf 1187981) (lf 1187981)) (node (lf 106115557187741) (lf 107764958199876) (lf 106115557187741) (lf 106115557187741)) (node (lf 15503777959) (lf 7674728333653995716650) (lf 15503777959) (lf 15503777959)) (lf 3244363)) (node (node (lf 121506840682637) (lf 1080983770221985856) (lf 121506840682637) (lf 121506840682637)) (node (lf 14027366537) (lf 630578717843881992) (lf 14027366537) (lf 14027366537)) (node (lf 16577896691) (lf 120953527566384) (lf 16577896691) (lf 16577896691)) (lf 963877532305375248)) (node (node (lf 26940786663433) (lf 105012756086796) (lf 26940786663433) (lf 26940786663433)) (node (lf 16174948497) (lf 9002893888271801679880) (lf 16174948497) (lf 16174948497)) (node (lf 9445854497302812360888) (lf 1098981670956924988) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1117015865977405536))) (node (node (node (lf 13356032135) (lf 864793393237590074) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925158) (lf 134155384815664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695248) (lf 6936804525309719674918) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3178761)) (node (node (lf 44531361898505) (lf 7600842277067709333544) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564855) (lf 1044957722384859206) (lf 1564855) (lf 1564855)) (node (lf 16712016101) (lf 1044932977064558640) (lf 16712016101) (lf 16712016101)) (lf 3178845)) (node (node (lf 1269911) (lf 1080983771698380886) (lf 1269911) (lf 1269911)) (node (lf 13893197963) (lf 7748380183268449107976) (lf 13893197963) (lf 13893197963)) (node (lf 8389599349) (lf 9002956961756329164850) (lf 8389599349) (lf 8389599349)) (lf 107214598799414)) (node (node (lf 15637749897) (lf 1044957718492545036) (lf 15637749897) (lf 15637749897)) (node (lf 958547) (lf 747674511205515276) (lf 958547) (lf 958547)) (node (lf 2072701) (lf 1044942872938086468) (lf 2072701) (lf 2072701)) (lf 783712106733486096))) (node (node (node (lf 11342520453) (lf 1008926173499752538) (lf 11342520453) (lf 11342520453)) (node (lf 136902151184567) (lf 860290895269298232) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990885) (lf 9002893904764476096550) (lf 1990885) (lf 1990885)) (lf 3195179)) (node (node (lf 14161436819) (lf 9150512894450206359592) (lf 14161436819) (lf 14161436819)) (node (lf 614467) (lf 1099000918181838922) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 936852081955274800) (lf 15772246187) (lf 15772246187)) (lf 3342697)) (node (node (lf 15100813469) (lf 1004393985495842824) (lf 15100813469) (lf 15100813469)) (node (lf 120960239353996) (lf 945830694041813000) (lf 120960239353996) (lf 120960239353996)) (node (lf 8121147447) (lf 8117459206319666413624) (lf 8121147447) (lf 8121147447)) (lf 878304194132918326)) (node (node (lf 1548429) (lf 1004413778718703654) (lf 1548429) (lf 1548429)) (node (lf 2040023) (lf 9002812825677532119052) (lf 2040023) (lf 2040023)) (node (lf 1153060609606975676) (lf 9003056057440805912656) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 9297915697060171284496))) (node (node (node (lf 11476885643) (lf 864786796436258862) (lf 11476885643) (lf 11476885643)) (node (lf 103916399648939) (lf 1004423675799896124) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443580645) (lf 909820588183650346) (lf 16443580645) (lf 16443580645)) (lf 3440961)) (node (node (lf 12416458905) (lf 1080981569990737966) (lf 12416458905) (lf 12416458905)) (node (lf 13893165191) (lf 122609640243282) (lf 13893165191) (lf 13893165191)) (node (lf 16040911055) (lf 990900775847247920) (lf 16040911055) (lf 16040911055)) (lf 3375485)) (node (node (lf 88859811120685952419553314) (lf 1004417075240370184) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 53331750412305) (lf 8560117987306438590472) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872528070710259417144) (lf 8560172059089269456956) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1116999922857476160)) (node (node (lf 1369121227842846736) (lf 882810541734133802) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 120410684874907) (lf 8560181039900245147660) (lf 120410684874907) (lf 120410684874907)) (lf 2023663) (lf 9150449830861283524624))))) (node (node (node (node (node (lf 1161964990027087878) (lf 8265105194513416765456) (lf 1161964990027087878) (lf 1161964990027087878)) (node (lf 133602945163411) (lf 945849386612178986) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956382669815962) (lf 8560226075896518934540) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1827007)) (node (node (lf 147335631970314) (lf 131953878859834) (lf 147335631970314) (lf 147335631970314)) (node (lf 7010609527555859234970) (lf 891820484734795844) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876165) (lf 1098971775351783466) (lf 1876165) (lf 1876165)) (lf 3195205)) (node (node (lf 10537361547) (lf 9150449851752004452406) (lf 10537361547) (lf 10537361547)) (node (lf 1630405) (lf 120953527591004) (lf 1630405) (lf 1630405)) (node (lf 141303419314385) (lf 111057922768944) (lf 141303419314385) (lf 141303419314385)) (lf 3359103)) (node (node (lf 127005338443943) (lf 1044909887320743944) (lf 127005338443943) (lf 127005338443943)) (node (lf 1712335) (lf 7453331357280361742344) (lf 1712335) (lf 1712335)) (node (lf 136905775456441) (lf 8560199080687033729084) (lf 136905775456441) (lf 136905775456441)) (lf 131955221356622))) (node (node (node (lf 1105927) (lf 819747501359153192) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 122609505796144) (lf 1499191) (lf 1499191)) (node (lf 1135030266232520860) (lf 882796790993518630) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17248952513)) (node (node (lf 9731956875) (lf 1008926173768187994) (lf 9731956875) (lf 9731956875)) (node (lf 12953559197) (lf 1099000917779185732) (lf 12953559197) (lf 12953559197)) (node (lf 1621353597059760168) (lf 936842188229836842) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3211601)) (node (node (lf 8117414157133615939724) (lf 8265105228598277226574) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1712265) (lf 7674476113383164837896) (lf 1712265) (lf 1712265)) (node (lf 16577880243) (lf 6936804531906789441586) (lf 16577880243) (lf 16577880243)) (lf 13087506584)) (node (node (lf 31339370061833) (lf 891789698409218060) (lf 31339370061833) (lf 31339370061833)) (node (lf 133605092909203) (lf 945830695786921992) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255135803) (lf 9002920942854914785348) (lf 8255135803) (lf 8255135803)) (lf 85772108693520))) (node (node (node (lf 145136608681990) (lf 981890282084319296) (lf 145136608681990) (lf 145136608681990)) (node (lf 4362543159) (lf 882810542271004722) (lf 4362543159) (lf 4362543159)) (node (lf 15101305041) (lf 828753598149492774) (lf 15101305041) (lf 15101305041)) (lf 3178765)) (node (node (lf 44533509398537) (lf 7084369471799921393704) (lf 44533509398537) (lf 44533509398537)) (node (lf 96718788228421268288176160) (lf 936859785985917002) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16712016041) (lf 891813885987192880) (lf 16712016041) (lf 16712016041)) (lf 3473761)) (node (node (lf 1564823) (lf 9298167937122211463254) (lf 1564823) (lf 1564823)) (node (lf 14027415693) (lf 6789167505832317108232) (lf 14027415693) (lf 14027415693)) (node (lf 139104933028083) (lf 7674692312553558081592) (lf 139104933028083) (lf 139104933028083)) (lf 119859854934106)) (node (node (lf 10994736881380117200906) (lf 1098955282677751820) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1531287651155066948) (lf 846753699786522636) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 68726792364093) (lf 1098987168515063878) (lf 68726792364093) (lf 68726792364093)) (lf 1008892088102420496))) (node (node (node (lf 1138699) (lf 1135030261601239136) (lf 1138699) (lf 1138699)) (node (lf 136902151184537) (lf 1004411580903374904) (lf 136902151184537) (lf 136902151184537)) (node (lf 1990891) (lf 936839989206581286) (lf 1990891) (lf 1990891)) (lf 3244337)) (node (node (lf 10268893319) (lf 1117024660258488360) (lf 10268893319) (lf 10268893319)) (node (lf 1728707) (lf 1044949475577888848) (lf 1728707) (lf 1728707)) (node (lf 200119438647402) (lf 1098981670956531760) (lf 200119438647402) (lf 200119438647402)) (lf 3342701)) (node (node (lf 15101075617) (lf 1004403881100640264) (lf 15101075617) (lf 15101075617)) (node (lf 61028331806795) (lf 6789203534629336137736) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880279) (lf 8117513249515194957880) (lf 16577880279) (lf 16577880279)) (lf 878307492936286266)) (node (node (lf 131403384971431) (lf 1004423674323501094) (lf 131403384971431) (lf 131403384971431)) (node (lf 136354475983000) (lf 8560117989505461846028) (lf 136354475983000) (lf 136354475983000)) (node (lf 1007735) (lf 9003056064037875679324) (lf 1007735) (lf 1007735)) (lf 9150368766067990708240)))) (node (node (node (node (lf 1597573) (lf 9150593946049359642640) (lf 1597573) (lf 1597573)) (node (lf 133053122240658) (lf 1099000916034355242) (lf 133053122240658) (lf 133053122240658)) (node (lf 8389369947) (lf 9002956940865608237068) (lf 8389369947) (lf 8389369947)) (lf 8658067521)) (node (node (lf 86321394720907) (lf 963875883843240000) (lf 86321394720907) (lf 86321394720907)) (node (lf 9224227823600260169882) (lf 936856481008582724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 8560118005998136262698) (lf 6912794663) (lf 6912794663)) (lf 3162439)) (node (node (lf 14698111123) (lf 1080969476167958586) (lf 14698111123) (lf 14698111123)) (node (lf 15638077639) (lf 127550597431391) (lf 15638077639) (lf 15638077639)) (node (lf 140753663541456) (lf 1044949469739221040) (lf 140753663541456) (lf 140753663541456)) (lf 107212585435152)) (node (node (lf 819750800968704134) (lf 122604674187272) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16174948559) (lf 8560136001704948105224) (lf 16174948559) (lf 16174948559)) (node (lf 141303956283577) (lf 9002947960054632546364) (lf 141303956283577) (lf 141303956283577)) (lf 1008923977362178134))) (node (node (node (lf 9597689991) (lf 864786796167823406) (lf 9597689991) (lf 9597689991)) (node (lf 101717107957927) (lf 122610311200816) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 945847186716229670) (lf 778327) (lf 778327)) (lf 3187075)) (node (node (lf 11745222795) (lf 1117015863360159840) (lf 11745222795) (lf 11745222795)) (node (lf 1135012671898730652) (lf 936857580520210502) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 136905372803303) (lf 828760191729549360) (lf 136905372803303) (lf 136905372803303)) (lf 3424597)) (node (node (lf 221207) (lf 8265123242996786741326) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 9002641686692668473352) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 9002857882564526833714) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 113262785134670)) (node (node (lf 12416524455) (lf 936853735249412108) (lf 12416524455) (lf 12416524455)) (node (lf 1089988771729391762) (lf 1044909887589253128) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980598971) (lf 9002947964452679057476) (lf 16980598971) (lf 16980598971)) (lf 864774701003046928))) (node (node (node (lf 9731907719) (lf 1135012669415194688) (lf 9731907719) (lf 9731907719)) (node (lf 66524279136297) (lf 1004417078058942514) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 8560136018197622521894) (lf 876647) (lf 876647)) (lf 3326221)) (node (node (lf 936836693155233932) (lf 1080966176425066536) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1153027620231151800) (lf 1044946177043005514) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742763) (lf 990893079265738800) (lf 7315742763) (lf 7315742763)) (lf 3162467)) (node (node (lf 8191210140627507527822) (lf 1117024664016584800) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832771269) (lf 9002776794681489833992) (lf 14832771269) (lf 14832771269)) (node (lf 138555110105330) (lf 7305793459875714990136) (lf 138555110105330) (lf 138555110105330)) (lf 138551552606332)) (node (node (lf 12550758539) (lf 1004400584578973734) (lf 12550758539) (lf 12550758539)) (node (lf 12618104422856248672326) (lf 936825693676109836) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139105067245757) (lf 1098989367538319434) (lf 139105067245757) (lf 139105067245757)) (lf 6420223621556246741008))) (node (node (node (lf 5033517067) (lf 819747501627588648) (lf 5033517067) (lf 5033517067)) (node (lf 1116998273120780440) (lf 1099000916973879352) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1876069) (lf 1044926380263669798) (lf 1876069) (lf 1876069)) (lf 3408183)) (node (node (lf 14429642899) (lf 1080963977804431406) (lf 14429642899) (lf 14429642899)) (node (lf 1613957) (lf 114356457824336) (lf 1613957) (lf 1613957)) (node (lf 7449731119) (lf 945863679390810160) (lf 7449731119) (lf 7449731119)) (lf 3408249)) (node (node (lf 417827) (lf 1004410478170505224) (lf 417827) (lf 417827)) (node (lf 131405532684431) (lf 6936804508817045258248) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577650871) (lf 9003002001051137835064) (lf 16577650871) (lf 16577650871)) (lf 1008913531397734458)) (node (node (lf 1071961176664260750) (lf 1098983323579875366) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357961242) (lf 8560136003903971360780) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105583) (lf 9150404794865009737744)))) (node (node (node (node (lf 1204363) (lf 92369446961192) (lf 1204363) (lf 1204363)) (node (lf 7852204083) (lf 105015977410608) (lf 7852204083) (lf 7852204083)) (node (lf 139103322218715) (lf 9003056020057410568204) (lf 139103322218715) (lf 139103322218715)) (lf 17249050873)) (node (node (lf 9731940485) (lf 1135012669683630144) (lf 9731940485) (lf 9731940485)) (node (lf 8389107771) (lf 1044942878508122180) (lf 8389107771) (lf 8389107771)) (node (lf 15638257831) (lf 846770195682263082) (lf 15638257831) (lf 15638257831)) (lf 3342663)) (node (node (lf 8043618171440365453450) (lf 1080977173152120896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15637995657) (lf 134148204101727) (lf 15637995657) (lf 15637995657)) (node (lf 7852679251) (lf 1044950569250865200) (lf 7852679251) (lf 7852679251)) (lf 878307490117713936)) (node (node (lf 1035927981531652230) (lf 860278797688422412) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16175079633) (lf 7748515291257270468616) (lf 16175079633) (lf 16175079633)) (node (lf 141303956185273) (lf 9003002003250161090620) (lf 141303956185273) (lf 141303956185273)) (lf 131956026663002))) (node (node (node (lf 11208351879) (lf 1008906382290452534) (lf 11208351879) (lf 11208351879)) (node (lf 100617327796375) (lf 7248535600) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 6789203551122010554406) (lf 1827031) (lf 1827031)) (lf 3293443)) (node (node (lf 13892968591) (lf 1135043456009207928) (lf 13892968591) (lf 13892968591)) (node (lf 516143) (lf 1004423676470984774) (lf 516143) (lf 516143)) (node (lf 15638257833) (lf 936846584397054000) (lf 15638257833) (lf 15638257833)) (lf 3359067)) (node (node (lf 1319055) (lf 1117024662808625230) (lf 1319055) (lf 1319055)) (node (lf 12175328519691862294538) (lf 6936723444023752441864) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121131123) (lf 9002902918560800620594) (lf 8121131123) (lf 8121131123)) (lf 136352529318008)) (node (node (lf 128105521160359) (lf 1004423672578670604) (lf 128105521160359) (lf 128105521160359)) (node (lf 761939) (lf 6936723446222775697420) (lf 761939) (lf 761939)) (node (lf 16846250171) (lf 9002956971651933814852) (lf 16846250171) (lf 16846250171)) (lf 1116976280136253456))) (node (node (node (lf 9731907717) (lf 981902376712224854) (lf 9731907717) (lf 9731907717)) (node (lf 66524816023593) (lf 105015306715186) (lf 66524816023593) (lf 66524816023593)) (node (lf 106994141370981130044981282) (lf 7748515307749944885286) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227943)) (node (node (lf 14161207443) (lf 9150449844055423057960) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 122609103372362) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 882808885621522480) (lf 16040943787) (lf 16040943787)) (lf 3211625)) (node (node (lf 10805813401) (lf 127558314950719) (lf 10805813401) (lf 10805813401)) (node (lf 120960239354052) (lf 891787497708060680) (lf 120960239354052) (lf 120960239354052)) (node (lf 2023543) (lf 8560172056890246201400) (lf 2023543) (lf 2023543)) (lf 981891932828155950)) (node (node (lf 1548459) (lf 882796792805621798) (lf 1548459) (lf 1548459)) (node (lf 14430134423) (lf 1098955282677366796) (lf 14430134423) (lf 14430134423)) (node (lf 141304224522429) (lf 990906274479308880) (lf 141304224522429) (lf 141304224522429)) (lf 8264898028930557345808))) (node (node (node (lf 13624254603) (lf 131952670900264) (lf 13624254603) (lf 13624254603)) (node (lf 33539064487979) (lf 1004411581171810364) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852630117) (lf 828755793683021866) (lf 7852630117) (lf 7852630117)) (lf 3391803)) (node (node (lf 10268893321) (lf 1080969475362652206) (lf 10268893321) (lf 10268893321)) (node (lf 12027736550504384708614) (lf 1004423677276291154) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194287) (lf 1098986069003108400) (lf 16175194287) (lf 16175194287)) (lf 3539321)) (node (node (lf 1368103) (lf 1004413776705437704) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 7674674271766769500168) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13872528070710259515496) (lf 7674728343549600366652) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 981891934036115520)) (node (node (lf 35737416622097) (lf 1004400584847409194) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510733439131) (lf 882782500026875916) (lf 121510733439131) (lf 121510733439131)) (lf 2056431) (lf 8043645186436697161744)))) (node (node (node (node (lf 9463472261) (lf 123155772538976) (lf 9463472261) (lf 9463472261)) (node (lf 7852236857) (lf 111063492804656) (lf 7852236857) (lf 7852236857)) (node (lf 16980386013) (lf 8560054953404329705510) (lf 16980386013) (lf 16980386013)) (lf 17249018097)) (node (node (lf 10537246853) (lf 1135020366265024590) (lf 10537246853) (lf 10537246853)) (node (lf 139101174472891) (lf 107759388057668) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076870068535266164902) (lf 7748515309948968140842) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293515)) (node (node (lf 121508719730829) (lf 1080987068756918336) (lf 121508719730829) (lf 121508719730829)) (node (lf 1908933) (lf 6789032397843495747592) (lf 1908933) (lf 1908933)) (node (lf 16846332147) (lf 1098999263142838320) (lf 16846332147) (lf 16846332147)) (lf 981891930814890000)) (node (node (lf 57727649128487) (lf 1004400582834143244) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 8117504215927661133832) (lf 1728595) (lf 1728595)) (node (lf 8389615731) (lf 7674737355146901635140) (lf 8389615731) (lf 8389615731)) (lf 1135030264486920288))) (node (node (node (lf 7305658333200028598407) (lf 1008908581313708090) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651925142) (lf 860288695843356722) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12986944728738600452128) (lf 7231952430489609371686) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3211529)) (node (node (lf 26939175837705) (lf 8264925063722461151272) (lf 26939175837705) (lf 26939175837705)) (node (lf 1564847) (lf 108864469827654) (lf 1564847) (lf 1564847)) (node (lf 136904835899561) (lf 97863783039024) (lf 136904835899561) (lf 136904835899561)) (lf 3318163)) (node (node (lf 1269903) (lf 9150566962934502342742) (lf 1269903) (lf 1269903)) (node (lf 15772377291) (lf 8560036922513145774088) (lf 15772377291) (lf 15772377291)) (node (lf 8389599349) (lf 9003001997752602951730) (lf 8389599349) (lf 8389599349)) (lf 107214867234874)) (node (node (lf 1044936279962468488) (lf 105012756578316) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7852499013) (lf 9002758782482003574796) (lf 7852499013) (lf 7852499013)) (node (lf 68727732019261) (lf 9003056050843736145988) (lf 68727732019261) (lf 68727732019261)) (lf 837755302262030352))) (node (node (node (lf 10268844169) (lf 131956026310746) (lf 10268844169) (lf 10268844169)) (node (lf 101717107875993) (lf 1004406083345154104) (lf 101717107875993) (lf 101717107875993)) (node (lf 1876163) (lf 7674737338654227218470) (lf 1876163) (lf 1876163)) (lf 3244331)) (node (node (lf 945853788618670227) (lf 1080981569588084776) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 680003) (lf 945870277333106768) (lf 680003) (lf 680003)) (node (lf 1126030764498567338) (lf 945859281344233520) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3178861)) (node (node (lf 12953329817) (lf 105012487651336) (lf 12953329817) (lf 12953329817)) (node (lf 120959836651660) (lf 990866690986606600) (lf 120959836651660) (lf 120959836651660)) (node (lf 7986667575) (lf 9002902921859335503928) (lf 7986667575) (lf 7986667575)) (lf 927848737836482614)) (node (node (lf 12617859212) (lf 936839988334166054) (lf 12617859212) (lf 12617859212)) (node (lf 1761433) (lf 7231952416195958210572) (lf 1761433) (lf 1761433)) (node (lf 1153060609606779068) (lf 1098992666073202768) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 6862972500923845558288))) (node (node (node (lf 13624369291) (lf 131953073553454) (lf 13624369291) (lf 13624369291)) (node (lf 103916399648923) (lf 1044940129527726140) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638241477) (lf 936842186350526506) (lf 15638241477) (lf 15638241477)) (lf 3506497)) (node (node (lf 12416393353) (lf 1080987067548958766) (lf 12416393353) (lf 12416393353)) (node (lf 15503909063) (lf 1098993770618060882) (lf 15503909063) (lf 15503909063)) (node (lf 16040911023) (lf 108858899480624) (lf 16040911023) (lf 16040911023)) (lf 3391869)) (node (node (lf 88859811084653856798556166) (lf 945830694914506760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 184724396580942) (lf 828737105475076104) (lf 184724396580942) (lf 184724396580942)) (node (lf 13872528070710125199416) (lf 882808888305942588) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 1135014321366990912)) (node (node (lf 1466419) (lf 882798991828877354) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 7674755338759085572108) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2023647) (lf 9298023783451228373008))))) (node (node (node (node (node (lf 1106053) (lf 1080981567977472016) (lf 1106053) (lf 1106053)) (node (lf 133603213598867) (lf 1004423674591936554) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810525) (lf 936825695555420172) (lf 1810525) (lf 1810525)) (lf 9445859000902036996286)) (node (node (lf 147335631970314) (lf 1116994972639232058) (lf 147335631970314) (lf 147335631970314)) (node (lf 9224227824150620029098) (lf 1004411581708681284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 7674647268860702900266) (lf 1892455) (lf 1892455)) (lf 3227973)) (node (node (lf 12550643867) (lf 1080981570527608886) (lf 12550643867) (lf 12550643867)) (node (lf 15637995717) (lf 122610311331932) (lf 15637995717) (lf 15637995717)) (node (lf 1153054011731804368) (lf 1098989367538040880) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3383707)) (node (node (lf 100616656707719) (lf 1044957718224109576) (lf 100616656707719) (lf 100616656707719)) (node (lf 15101206735) (lf 7674692286165279014920) (lf 15101206735) (lf 15101206735)) (node (lf 16712130745) (lf 909830486070214716) (lf 16712130745) (lf 16712130745)) (lf 1117005970372755534))) (node (node (node (lf 2617319431) (lf 864783497632940072) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 115461539381296) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 891803990382477350) (lf 1826911) (lf 1826911)) (lf 17248821441)) (node (node (lf 9731956871) (lf 131956026343514) (lf 9731956871) (lf 9731956871)) (node (lf 16980123837) (lf 909835989198389318) (lf 16980123837) (lf 16980123837)) (node (lf 13282196222757368004648) (lf 9002947950159027896362) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3244369)) (node (node (lf 990895282651873420) (lf 1080981572138221646) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15638077577) (lf 8117197971152999383048) (lf 15638077577) (lf 15638077577)) (node (lf 16846315731) (lf 9002839868166017318962) (lf 16846315731) (lf 16846315731)) (lf 107214598766646)) (node (node (lf 57728186064937) (lf 1004411577950584844) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605361344659) (lf 9002956938666584981512) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599027) (lf 7748569367438147846212) (lf 16980599027) (lf 16980599027)) (lf 756688309945958416))) (node (node (node (lf 1188972292932182022) (lf 1008911879848591424) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 3825655849) (lf 1004410480989077554) (lf 3825655849) (lf 3825655849)) (node (lf 9445746397716005126304) (lf 9002839861568947552294) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195149)) (node (node (lf 720655664502898824) (lf 1080963977401778216) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 96718788228421268019740704) (lf 936859779543466058) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9150666052579048063144) (lf 909828284765110320) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490145)) (node (node (lf 1826967) (lf 1117024663345496150) (lf 1826967) (lf 1826967)) (node (lf 14832722117) (lf 6936741458422261956616) (lf 14832722117) (lf 14832722117)) (node (lf 139104933028069) (lf 8560136028093227171896) (lf 139104933028069) (lf 139104933028069)) (lf 123158389817440)) (node (node (lf 12550791339) (lf 1099000914021089292) (lf 12550791339) (lf 12550791339)) (node (lf 1761367) (lf 882782497342357516) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 936859780415881290) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 131951865495568))) (node (node (node (lf 2885787659) (lf 136355549216888) (lf 2885787659) (lf 2885787659)) (node (lf 136901614182553) (lf 936849883938816056) (lf 136901614182553) (lf 136901614182553)) (node (lf 1925315) (lf 9002947947960004640806) (lf 1925315) (lf 1925315)) (lf 3326257)) (node (node (lf 12282175639) (lf 1135039058768003112) (lf 12282175639) (lf 12282175639)) (node (lf 1613893) (lf 1044949469739343952) (lf 1613893) (lf 1613893)) (node (lf 1639378441399517284) (lf 891820483057057840) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3482023)) (node (node (lf 8265006124671490523280) (lf 1004406080123928584) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 61028197556295) (lf 6936777487219280986120) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880247) (lf 9002956965054864048184) (lf 16577880247) (lf 16577880247)) (lf 927848738104918074)) (node (node (lf 131403384938639) (lf 1044940128051331110) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794139) (lf 828739304498331660) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 1098999263142969436) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 9297942718657935556624)))) (node (node (node (node (lf 1138823) (lf 9298167898639304491024) (lf 1138823) (lf 1138823)) (node (lf 133053390676114) (lf 105015306240048) (lf 133053390676114) (lf 133053390676114)) (node (lf 8389402717) (lf 8560280119092047478796) (lf 8389402717) (lf 8389402717)) (lf 8658034785)) (node (node (lf 9731940491) (lf 1008911880117026880) (lf 9731940491) (lf 9731940491)) (node (lf 1548349) (lf 1004418178778546244) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 9002839863767970807850) (lf 16040927463) (lf 16040927463)) (lf 3211591)) (node (node (lf 12550627467) (lf 1080981570796044346) (lf 12550627467) (lf 12550627467)) (node (lf 14027382921) (lf 127558314983528) (lf 14027382921) (lf 14027382921)) (node (lf 1153054011731804368) (lf 114356457701424) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 107212853870608)) (node (node (lf 1035927981531660455) (lf 1098983321566609416) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1843409) (lf 846751503984590856) (lf 1843409) (lf 1843409)) (node (lf 16712114409) (lf 9002956967253887303740) (lf 16712114409) (lf 16712114409)) (lf 131955758227542))) (node (node (node (lf 10134560903) (lf 131953073520686) (lf 10134560903) (lf 10134560903)) (node (lf 135802102669491) (lf 127556167467056) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 1044926379994775590) (lf 778319) (lf 778319)) (lf 3195139)) (node (node (lf 13892706443) (lf 1135030261869674592) (lf 13892706443) (lf 13892706443)) (node (lf 532543) (lf 1004417079401119814) (lf 532543) (lf 532543)) (node (lf 16175145191) (lf 846774590507466800) (lf 16175145191) (lf 16175145191)) (lf 3408215)) (node (node (lf 86441664369572614215221262) (lf 1080983771161509966) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519692063694914) (lf 747672308155727880) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2007157) (lf 7674728338052042227762) (lf 2007157) (lf 2007157)) (lf 117660831645782)) (node (node (lf 11342766217) (lf 936825694683004940) (lf 11342766217) (lf 11342766217)) (node (lf 1089990970752647314) (lf 9003056017858387312648) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315739) (lf 8117513256112264724548) (lf 16846315739) (lf 16846315739)) (lf 927825095786348560))) (node (node (node (lf 92919001325703) (lf 963883580156198990) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362543145) (lf 1004418177570586674) (lf 4362543145) (lf 4362543145)) (node (lf 843811) (lf 846767996659007526) (lf 843811) (lf 843811)) (lf 3440927)) (node (node (lf 936836693155233928) (lf 9150422822457658785832) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9445602264933595545760) (lf 1044946171204460618) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8255266891) (lf 1044936275599491120) (lf 8255266891) (lf 8255266891)) (lf 3195235)) (node (node (lf 4362346513) (lf 1135039062526099552) (lf 4362346513) (lf 4362346513)) (node (lf 14027366541) (lf 828737101985349640) (lf 14027366541) (lf 14027366541)) (node (lf 136355885498596) (lf 7674728341350577111096) (lf 136355885498596) (lf 136355885498596)) (lf 927848736896958504)) (node (node (lf 15772115115) (lf 860288695038050342) (lf 15772115115) (lf 15772115115)) (node (lf 12618104422856248672278) (lf 990868890009862156) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067049149) (lf 8117513262709334491216) (lf 139105067049149) (lf 139105067049149)) (lf 6715371526736136437776))) (node (node (node (lf 9597722763) (lf 837761900137103400) (lf 9597722763) (lf 9597722763)) (node (lf 1116994424628641944) (lf 882810542942093372) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 7315726437) (lf 9003056034351061729318) (lf 7315726437) (lf 7315726437)) (lf 3424567)) (node (node (lf 12282159239) (lf 1080966176827719726) (lf 12282159239) (lf 12282159239)) (node (lf 12027736550504854511682) (lf 122609506025552) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194347) (lf 990899676335603760) (lf 16175194347) (lf 16175194347)) (lf 3424633)) (node (node (lf 1384581) (lf 891817738707189768) (lf 1384581) (lf 1384581)) (node (lf 8781650092566125297862) (lf 7231952413996934955016) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150697582724241866934) (lf 1044936275868319800) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 131954483085370)) (node (node (lf 1071961176664227982) (lf 1099000915765919782) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357895706) (lf 9002857861673805905932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105567) (lf 7084387473004291375120)))) (node (node (node (node (lf 1597579) (lf 95667981844526) (lf 1597579) (lf 1597579)) (node (lf 499763) (lf 107764957872176) (lf 499763) (lf 499763)) (node (lf 16980353243) (lf 1098955282677858316) (lf 16980353243) (lf 16980353243)) (lf 17249050865)) (node (node (lf 10537279629) (lf 981897978934149198) (lf 10537279629) (lf 10537279629)) (node (lf 8389140541) (lf 1044942872669577284) (lf 8389140541) (lf 8389140541)) (node (lf 16040911015) (lf 9002857878166480322602) (lf 16040911015) (lf 16040911015)) (lf 3162443)) (node (node (lf 121506572230797) (lf 9150512907644345892928) (lf 121506572230797) (lf 121506572230797)) (node (lf 1712325) (lf 134155384815724) (lf 1712325) (lf 1712325)) (node (lf 7852679219) (lf 115455969345584) (lf 7852679219) (lf 7852679219)) (lf 927820693310300176)) (node (node (lf 1384489) (lf 1004393985764278284) (lf 1384489) (lf 1384489)) (node (lf 15101206673) (lf 8560172030501967134728) (lf 15101206673) (lf 15101206673)) (node (lf 17249018041) (lf 1044938474891575356) (lf 17249018041) (lf 17249018041)) (lf 1135026965952036954))) (node (node (node (lf 13355835527) (lf 131953610391606) (lf 13355835527) (lf 13355835527)) (node (lf 135801968320663) (lf 134153237332016) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827023) (lf 7231925408891845099558) (lf 1827023) (lf 1827023)) (lf 3318163)) (node (node (lf 7600842263877932630150) (lf 6715398561528040243240) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1581247) (lf 1044943978019749958) (lf 1581247) (lf 1581247)) (node (lf 136905372803301) (lf 945853783786012720) (lf 136905372803301) (lf 136905372803301)) (lf 3391835)) (node (node (lf 1564833) (lf 1135039061318139982) (lf 1564833) (lf 1564833)) (node (lf 14698537163) (lf 7231871349203642138632) (lf 14698537163) (lf 14698537163)) (node (lf 8389566579) (lf 9002920932959310135346) (lf 8389566579) (lf 8389566579)) (lf 138551552573564)) (node (node (lf 12416524425) (lf 1044940126306500620) (lf 12416524425) (lf 12416524425)) (node (lf 7852417093) (lf 7674593209172499939340) (lf 7852417093) (lf 7852417093)) (node (lf 16846119099) (lf 8560280149878373056580) (lf 16846119099) (lf 16846119099)) (lf 1134990678645768208))) (node (node (node (lf 92919001325701) (lf 1008923974476496982) (lf 92919001325701) (lf 92919001325701)) (node (lf 106115288719529) (lf 122607492759602) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892581) (lf 8560172046994641551398) (lf 1892581) (lf 1892581)) (lf 3309863)) (node (node (lf 12013756563) (lf 9298023796645367906344) (lf 12013756563) (lf 12013756563)) (node (lf 565315) (lf 1098989372571549770) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 891816085010481200) (lf 16846250187) (lf 16846250187)) (lf 3228009)) (node (node (lf 10805813393) (lf 630578720997998600) (lf 10805813393) (lf 10805813393)) (node (lf 990906280788394124) (lf 909801896485978120) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8121147507) (lf 882806689282687032) (lf 8121147507) (lf 8121147507)) (lf 1008913530592428078)) (node (node (lf 1400973) (lf 1004410480183771174) (lf 1400973) (lf 1400973)) (node (lf 9076798001593970114710) (lf 6936777489418304241676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664395965) (lf 9003002014245277368400) (lf 139104664395965) (lf 139104664395965)) (lf 1080956279209656336))) (node (node (node (lf 11476787339) (lf 1116985077034582056) (lf 11476787339) (lf 11476787339)) (node (lf 94905178124558541550665754) (lf 936852082962071612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 846770192460939306) (lf 7315693637) (lf 7315693637)) (lf 3506491)) (node (node (lf 12416393367) (lf 9150449847353957941294) (lf 12416393367) (lf 12416393367)) (node (lf 14430101703) (lf 1044950569250971730) (lf 14430101703) (lf 14430101703)) (node (lf 16040943823) (lf 936857579513495600) (lf 16040943823) (lf 16040943823)) (lf 3187075)) (node (node (lf 56628540203047) (lf 936853734980976648) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092016033906830) (lf 7748461248061741924360) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259515448) (lf 7748515319844572790844) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1008913531800387648)) (node (node (lf 35737416572945) (lf 860288695306485802) (lf 35737416572945) (lf 35737416572945)) (node (lf 138003542139083) (lf 9002893890470824935436) (lf 138003542139083) (lf 138003542139083)) (lf 2056415) (lf 8265006115321614434320)))) (node (node (node (node (lf 1122437) (lf 16107405464) (lf 1122437) (lf 1122437)) (node (lf 958521) (lf 114354578513968) (lf 958521) (lf 958521)) (node (lf 15101304989) (lf 765703203366191142) (lf 15101304989) (lf 15101304989)) (lf 17249018081)) (node (node (lf 1155205) (lf 981902376980660310) (lf 1155205) (lf 1155205)) (node (lf 12685107357) (lf 122608700719172) (lf 12685107357) (lf 12685107357)) (node (lf 1908841) (lf 882798992701292586) (lf 1908841) (lf 1908841)) (lf 3342667)) (node (node (lf 846764701413228684) (lf 9150593972437638709312) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1613961) (lf 6936606350433440595976) (lf 1613961) (lf 1613961)) (node (lf 16443662547) (lf 127550597431344) (lf 16443662547) (lf 16443662547)) (lf 131954482741264)) (node (node (lf 31338833174537) (lf 882810539720867852) (lf 31338833174537) (lf 31338833174537)) (node (lf 6107619411) (lf 9002947931467330224136) (lf 6107619411) (lf 6107619411)) (node (lf 8389615707) (lf 891820485607211076) (lf 8389615707) (lf 8389615707)) (lf 136355549569144))) (node (node (node (lf 1122313) (lf 1135009370880311354) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651826838) (lf 1004403883919212594) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695200) (lf 7453313359374526644262) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227913)) (node (node (lf 44531361882121) (lf 1080959579355201576) (lf 44531361882121) (lf 44531361882121)) (node (lf 1581121) (lf 108858899685446) (lf 1581121) (lf 1581121)) (node (lf 15638241449) (lf 1098976173398310960) (lf 15638241449) (lf 15638241449)) (lf 3375457)) (node (node (lf 1564827) (lf 9298140915524447191126) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 747672312182259720) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 991349) (lf 9003056040948131495986) (lf 991349) (lf 991349)) (lf 107215269888064)) (node (node (lf 1400875) (lf 76973062479884) (lf 1400875) (lf 1400875)) (node (lf 761925) (lf 8560054939110678544396) (lf 761925) (lf 761925)) (node (lf 68727329366109) (lf 1098986069003436100) (lf 68727329366109) (lf 68727329366109)) (lf 864776900026302480))) (node (node (node (lf 11342585993) (lf 1135026963066355802) (lf 11342585993) (lf 11342585993)) (node (lf 136901614297257) (lf 882810542673657912) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925351) (lf 891803992932794406) (lf 1925351) (lf 1925351)) (lf 3309867)) (node (node (lf 1237015) (lf 1080983768611373096) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 1004418179583852624) (lf 1614019) (lf 1614019)) (node (lf 1639378441399517284) (lf 990895278289027120) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195245)) (node (node (lf 15100813465) (lf 860285394489851912) (lf 15100813465) (lf 15100813465)) (node (lf 120960239304844) (lf 1044909887320358920) (lf 120960239304844) (lf 120960239304844)) (node (lf 16712130803) (lf 7748569360841078079544) (lf 16712130803) (lf 16712130803)) (lf 1008913531129298998)) (node (node (lf 1433647) (lf 1004417077253636134) (lf 1433647) (lf 1433647)) (node (lf 2040033) (lf 7674674273965792755724) (lf 2040033) (lf 2040033)) (node (lf 1139548161054572732) (lf 9003002015344788996178) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 7084333429808762830864))) (node (node (node (lf 13624500363) (lf 131953610424374) (lf 13624500363) (lf 13624500363)) (node (lf 138001394393259) (lf 122608163848252) (lf 138001394393259) (lf 138001394393259)) (node (lf 1908965) (lf 990885382684278826) (lf 1908965) (lf 1908965)) (lf 3522881)) (node (node (lf 828750302635278472) (lf 1117024660661141550) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14430036103) (lf 1099000918718709842) (lf 14430036103) (lf 14430036103)) (node (lf 16040714415) (lf 1098987168514752560) (lf 16040714415) (lf 16040714415)) (lf 3416479)) (node (node (lf 88859811120682653817520134) (lf 1004418174752014344) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1513262256791076880) (lf 9002839845076273135624) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 136905775554793) (lf 9002893916859104002108) (lf 136905775554793) (lf 136905775554793)) (lf 963883583041880142)) (node (node (lf 3959873587) (lf 891817740988891178) (lf 3959873587) (lf 3959873587)) (node (lf 8191345281055680184474) (lf 8560199054298754662412) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2023615) (lf 7896134284241535614992))))) (node (node (node (node (node (lf 1138821) (lf 1080983767000760336) (lf 1138821) (lf 1138821)) (node (lf 102266796662930) (lf 1044940128319766570) (lf 102266796662930) (lf 102266796662930)) (node (lf 6510321755) (lf 9002947933666353479692) (lf 6510321755) (lf 6510321755)) (lf 8658067577)) (node (node (lf 17985282058) (lf 1135009371148746810) (lf 17985282058) (lf 17985282058)) (node (lf 9224227824150620029082) (lf 909834889686761540) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274567) (lf 9002812842170206535722) (lf 7047274567) (lf 7047274567)) (lf 3293509)) (node (node (lf 14698127515) (lf 1080987068085829686) (lf 14698127515) (lf 14698127515)) (node (lf 13356277897) (lf 1099000919389798492) (lf 13356277897) (lf 13356277897)) (node (lf 140753663541480) (lf 945870276460675120) (lf 140753663541480) (lf 140753663541480)) (lf 3506559)) (node (node (lf 127005875314855) (lf 105012488142856) (lf 127005875314855) (lf 127005875314855)) (node (lf 16174948559) (lf 7748479262460251439112) (lf 16174948559) (lf 16174948559)) (node (lf 141303956283625) (lf 9002920938456868274236) (lf 141303956283625) (lf 141303956283625)) (lf 1135020368882270286))) (node (node (node (lf 4764803079) (lf 131952670867496) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855654) (lf 115455096930352) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794719) (lf 909818389160394790) (lf 794719) (lf 794719)) (lf 9482761497348356702400)) (node (node (lf 11745239183) (lf 1135026963334791258) (lf 11745239183) (lf 11745239183)) (node (lf 139101174472861) (lf 909835982755938374) (lf 139101174472861) (lf 139101174472861)) (node (lf 1621361843598311464) (lf 1044928579286925354) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3293521)) (node (node (lf 990895282853224588) (lf 9150548944137946316878) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1908873) (lf 8559919828922833928200) (lf 1908873) (lf 1908873)) (node (lf 16846315699) (lf 7231970451485188653106) (lf 16846315699) (lf 16846315699)) (lf 107214867202106)) (node (node (lf 57727649128457) (lf 909832137485139980) (lf 57727649128457) (lf 57727649128457)) (node (lf 1089990970954113218) (lf 990866692060708872) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599019) (lf 8560226106682844512324) (lf 16980599019) (lf 16980599019)) (lf 819738704729260048))) (node (node (node (lf 145138219294726) (lf 131954281480256) (lf 145138219294726) (lf 145138219294726)) (node (lf 8120639543) (lf 1004411580500721714) (lf 8120639543) (lf 8120639543)) (node (lf 843877) (lf 7231970444888118886438) (lf 843877) (lf 843877)) (lf 3244301)) (node (node (lf 7674566190327676371080) (lf 9150404808059149271080) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 106115557171361) (lf 1004418179181199434) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925227) (lf 936849882931986480) (lf 1925227) (lf 1925227)) (lf 3514795)) (node (node (lf 1564815) (lf 9150593986731289870426) (lf 1564815) (lf 1564815)) (node (lf 13624713357) (lf 7674611221371986198536) (lf 13624713357) (lf 13624713357)) (node (lf 1135043461982863588) (lf 846777892263657528) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 16107724956)) (node (node (lf 11745452171) (lf 860280998456541222) (lf 11745452171) (lf 11745452171)) (node (lf 65426781003847) (lf 891789696731316236) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658288700) (lf 9002956974950468698186) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1116978479159509008))) (node (node (node (lf 5033271307) (lf 138554572472444) (lf 5033271307) (lf 5033271307)) (node (lf 864792845495894168) (lf 1004418177973239864) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990851) (lf 8560235097389424853030) (lf 1990851) (lf 1990851)) (lf 3375413)) (node (node (lf 14429659287) (lf 9298275998224501112872) (lf 14429659287) (lf 14429659287)) (node (lf 178127595151426) (lf 1044957723055947856) (lf 178127595151426) (lf 178127595151426)) (node (lf 200119438647396) (lf 909834881834975280) (lf 200119438647396) (lf 200119438647396)) (lf 3252619)) (node (node (lf 319523) (lf 882810539452432392) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465358) (lf 7231925392399170682888) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781975) (lf 8560280143281303289912) (lf 16577781975) (lf 16577781975)) (lf 963877535123947578)) (node (node (lf 855780147877691534) (lf 1044957720237375526) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133398278219) (lf 9002839847275296391180) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 1099005860212736104) (lf 2105595) (lf 2105595)) (lf 7084369458605781860368)))) (node (node (node (node (lf 1204359) (lf 1117024658647875600) (lf 1204359) (lf 1204359)) (node (lf 1089973376620322962) (lf 122607492284464) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1567320846489067610) (lf 9003001976861882023948) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 8658034753)) (node (node (lf 10537246859) (lf 131954281513024) (lf 10537246859) (lf 10537246859)) (node (lf 4362575931) (lf 990899676537126980) (lf 4362575931) (lf 4362575931)) (node (lf 16577798375) (lf 7453331375972059414570) (lf 16577798375) (lf 16577798375)) (lf 3227975)) (node (node (lf 14698111115) (lf 1080983769819332666) (lf 14698111115) (lf 14698111115)) (node (lf 1908935) (lf 1099005860212703327) (lf 1908935) (lf 1908935)) (node (lf 140753663492304) (lf 1098992666072973360) (lf 140753663492304) (lf 140753663492304)) (lf 878301992559493136)) (node (node (lf 1035923583082487942) (lf 1098953083654496264) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1974481) (lf 9002857859474782650376) (lf 1974481) (lf 1974481)) (node (lf 136905641238713) (lf 8560280145480326545468) (lf 136905641238713) (lf 136905641238713)) (lf 1135024766928781398))) (node (node (node (lf 11208302727) (lf 864791194214334518) (lf 11208302727) (lf 11208302727)) (node (lf 101717107859607) (lf 127558314950704) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 91266713255974) (lf 1843423) (lf 1843423)) (lf 3219847)) (node (node (lf 11745222791) (lf 136355549249656) (lf 11745222791) (lf 11745222791)) (node (lf 516155) (lf 1004418178912763974) (lf 516155) (lf 516155)) (node (lf 16712016103) (lf 882803388063301680) (lf 16712016103) (lf 16712016103)) (lf 3424599)) (node (node (lf 1319067) (lf 1080987069696442446) (lf 1319067) (lf 1319067)) (node (lf 12175256455500754599946) (lf 6567788562548890320904) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727597867123) (lf 882803390747803698) (lf 68727597867123) (lf 68727597867123)) (lf 123158389784672)) (node (node (lf 15637749927) (lf 1004418175020449804) (lf 15637749927) (lf 15637749927)) (node (lf 8929206034056095482002) (lf 1098953083654602760) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315707) (lf 8560235113882099269700) (lf 16846315707) (lf 16846315707)) (lf 1008889889079164944))) (node (node (node (lf 10268778631) (lf 131955221004366) (lf 10268778631) (lf 10268778631)) (node (lf 8120705081) (lf 1044940128856637490) (lf 8120705081) (lf 8120705081)) (node (lf 942187) (lf 9002857875967457067046) (lf 942187) (lf 942187)) (lf 3162407)) (node (node (lf 936836693155217544) (lf 8265006128515753967656) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1153027620231151776) (lf 1044957722653294666) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 101162317971504) (lf 7181262891) (lf 7181262891)) (lf 3309923)) (node (node (lf 6509830161) (lf 9298276029010826690656) (lf 6509830161) (lf 6509830161)) (node (lf 14832771213) (lf 846751500763267080) (lf 14832771213) (lf 14832771213)) (node (lf 138554908754148) (lf 7748515317645549535288) (lf 138554908754148) (lf 138554908754148)) (lf 981891932425502760)) (node (node (lf 102816082649227) (lf 1004403883113906214) (lf 102816082649227) (lf 102816082649227)) (node (lf 14430134471) (lf 1044912086343614476) (lf 14430134471) (lf 14430134471)) (node (lf 141304224719069) (lf 945870278205522000) (lf 141304224719069) (lf 141304224719069)) (lf 6862945479326081286160))) (node (node (node (lf 10403029131) (lf 864783497901375528) (lf 10403029131) (lf 10403029131)) (node (lf 1116998273120665752) (lf 1004410481660166204) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 7852597349) (lf 1098969576329019430) (lf 7852597349) (lf 7852597349)) (lf 3506487)) (node (node (lf 14429642887) (lf 7896071250339426730030) (lf 14429642887) (lf 14429642887)) (node (lf 12027664488512300269574) (lf 1098992666073096272) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194343) (lf 1044942872669356080) (lf 16175194343) (lf 16175194343)) (lf 3449251)) (node (node (lf 1876137) (lf 1004411577682149384) (lf 1876137) (lf 1876137)) (node (lf 8191291231262545068174) (lf 7305739390291907379208) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2039929) (lf 9003056044246666379320) (lf 2039929) (lf 2039929)) (lf 1135014320964337722)) (node (node (lf 35737416622121) (lf 105014769352746) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510733439179) (lf 7674728317161321299980) (lf 121510733439179) (lf 121510733439179)) (lf 2105535) (lf 1080966174814453776)))) (node (node (node (node (lf 1597587) (lf 105563586494528) (lf 1597587) (lf 1597587)) (node (lf 958515) (lf 107758515421232) (lf 958515) (lf 958515)) (node (lf 14832853149) (lf 6789167522324991524902) (lf 14832853149) (lf 14832853149)) (lf 17249050849)) (node (node (lf 10537279629) (lf 1008919576698421326) (lf 10537279629) (lf 10537279629)) (node (lf 12953559227) (lf 1044957722250641476) (lf 12953559227) (lf 12953559227)) (node (lf 16577781927) (lf 7453367404769078444074) (lf 16577781927) (lf 16577781927)) (lf 3195211)) (node (node (lf 121508719730843) (lf 1080981571198697536) (lf 121508719730843) (lf 121508719730843)) (node (lf 15638077637) (lf 6124949611188743929864) (lf 15638077637) (lf 15638077637)) (node (lf 7718199347) (lf 1098993765584617520) (lf 7718199347) (lf 7718199347)) (lf 927848735286345744)) (node (node (lf 31339370061863) (lf 860280996711710732) (lf 31339370061863) (lf 31339370061863)) (node (lf 16174948497) (lf 882780301003620360) (lf 16174948497) (lf 16174948497)) (node (lf 16712016057) (lf 9003056046445689634876) (lf 16712016057) (lf 16712016057)) (lf 131956429316192))) (node (node (node (lf 11208417415) (lf 1116992773347541046) (lf 11208417415) (lf 11208417415)) (node (lf 7010591510958326464662) (lf 134148203995184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 9002812839971183280166) (lf 1843297) (lf 1843297)) (lf 3326211)) (node (node (lf 1187857) (lf 6862972514117985091624) (lf 1187857) (lf 1187857)) (node (lf 1564859) (lf 1044943972181205062) (lf 1564859) (lf 1564859)) (node (lf 16175145189) (lf 990889780730806320) (lf 16175145189) (lf 16175145189)) (lf 3490139)) (node (node (lf 1826977) (lf 8265123247394833252438) (lf 1826977) (lf 1826977)) (node (lf 15772278987) (lf 7305658325498614562824) (lf 15772278987) (lf 15772278987)) (node (lf 958579) (lf 9002947954557074407474) (lf 958579) (lf 958579)) (lf 107213659275304)) (node (node (lf 15637881001) (lf 1044912086343999500) (lf 15637881001) (lf 15637881001)) (node (lf 680005) (lf 8560036924712169029644) (lf 680005) (lf 680005)) (node (lf 9298289549712696230074) (lf 9003002007648207601732) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 756690508969213968))) (node (node (node (lf 10268778629) (lf 131955757875286) (lf 10268778629) (lf 10268778629)) (node (lf 106115288719513) (lf 1099000916571226162) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925349) (lf 882796793678037030) (lf 1925349) (lf 1925349)) (lf 3162411)) (node (node (lf 14161240211) (lf 1080977171541508136) (lf 14161240211) (lf 14161240211)) (node (lf 581699) (lf 1098989367538212938) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 909830483788398640) (lf 16846250155) (lf 16846250155)) (lf 3309929)) (node (node (lf 12953329821) (lf 1004379691844468744) (lf 12953329821) (lf 12953329821)) (node (lf 114362766885004) (lf 936823494652854280) (lf 114362766885004) (lf 114362766885004)) (node (lf 8121147479) (lf 9002893914660080746552) (lf 8121147479) (lf 8121147479)) (lf 131954482987054)) (node (node (lf 12684976269) (lf 1004411579695415334) (lf 12684976269) (lf 12684976269)) (node (lf 1843415) (lf 8560090967907697573900) (lf 1843415) (lf 1843415)) (node (lf 1153060609606975708) (lf 1044949470007853136) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 9150341744470226436112))) (node (node (node (lf 13624270987) (lf 1134999475544096808) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124558541550600218) (lf 1004418178241675324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 882798990016774186) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 10805780617) (lf 9298023799943902789678) (lf 10805780617) (lf 10805780617)) (node (lf 15503843527) (lf 1044957723190165586) (lf 15503843527) (lf 15503843527)) (node (lf 16040943791) (lf 945864778902454320) (lf 16040943791) (lf 16040943791)) (lf 3219847)) (node (node (lf 88858040197222780681601030) (lf 936823495659749384) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712209) (lf 8117396129536604045320) (lf 1712209) (lf 1712209)) (node (lf 13872496543863466164280) (lf 8117450201319434911804) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 131954483134528)) (node (node (lf 1369129474381430824) (lf 1004406082405629994) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 121510733373595) (lf 7674737324360576057356) (lf 121510733373595) (lf 121510733373595)) (lf 2056383) (lf 1080969473349386256)))) (node (node (node (node (lf 1155205) (lf 136349912072312) (lf 1155205) (lf 1155205)) (node (lf 958525) (lf 114362027737136) (lf 958525) (lf 958525)) (node (lf 139103322218653) (lf 828753594659766310) (lf 139103322218653) (lf 139103322218653)) (lf 17249018049)) (node (node (lf 1286285) (lf 1008923974744932438) (lf 1286285) (lf 1286285)) (node (lf 16980091067) (lf 1098986074036666436) (lf 16980091067) (lf 16980091067)) (node (lf 1621361843598311524) (lf 9002893906963499352106) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3457359)) (node (node (lf 990879889489084556) (lf 1117024661869101120) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15637979273) (lf 7231754255613330292744) (lf 15637979273) (lf 15637979273)) (node (lf 16443662515) (lf 1099005860212703280) (lf 16443662515) (lf 16443662515)) (lf 1116999919636250640)) (node (node (lf 57728185999399) (lf 882782499154460684) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605361377491) (lf 8117513223126915891208) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615675) (lf 9002902928456405270596) (lf 8389615675) (lf 8389615675)) (lf 138554572824700))) (node (node (node (lf 22541129293831) (lf 927847086555775040) (lf 22541129293831) (lf 22541129293831)) (node (lf 9076653868811560468630) (lf 860290894866645042) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095471648) (lf 7674674288259443916838) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3293449)) (node (node (lf 44533509398541) (lf 9150368779262130241576) (lf 44533509398541) (lf 44533509398541)) (node (lf 35738222010417) (lf 1098987168514957382) (lf 35738222010417) (lf 35738222010417)) (node (lf 16712081641) (lf 846777889042399280) (lf 16712081641) (lf 16712081641)) (lf 3408225)) (node (node (lf 1826971) (lf 1080987070233313366) (lf 1826971) (lf 1826971)) (node (lf 14027415749) (lf 9002758780282980319240) (lf 14027415749) (lf 14027415749)) (node (lf 1024117) (lf 1098976173398786098) (lf 1024117) (lf 1024117)) (lf 113262785167438)) (node (node (lf 10994520702000933650442) (lf 122604942622732) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 958557) (lf 765688909715030028) (lf 958557) (lf 958557)) (node (lf 68727329366077) (lf 936857581392625734) (lf 68727329366077) (lf 68727329366077)) (lf 963856091828633616))) (node (node (node (lf 11342651529) (lf 131956428963936) (lf 11342651529) (lf 11342651529)) (node (lf 106115288604825) (lf 1004410481391730744) (lf 106115288604825) (lf 106115288604825)) (node (lf 1990887) (lf 9002920926362240368678) (lf 1990887) (lf 1990887)) (lf 3178801)) (node (node (lf 5838921751) (lf 1080987067146305576) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 990906273606893648) (lf 1630403) (lf 1630403)) (node (lf 1639378441399517284) (lf 1044938474622779440) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3244397)) (node (node (lf 12953329809) (lf 1004400582565707784) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 74774038839304) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 8560226100085774745656) (lf 16712130791) (lf 16712130791)) (lf 131954483052598)) (node (node (lf 26941189349415) (lf 945847187588923430) (lf 26941189349415) (lf 26941189349415)) (node (lf 1843353) (lf 7748461250260765179916) (lf 1843353) (lf 1843353)) (node (lf 1153060609204125884) (lf 9003056058540317540434) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 8264925050528321617936))) (node (node (node (lf 7453250302387237781643) (lf 864793393506025530) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816351084699) (lf 1099000917242314812) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547845) (lf 1044928579018031146) (lf 16443547845) (lf 16443547845)) (lf 3547567)) (node (node (lf 6107389979) (lf 1135039059170656302) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489704943750) (lf 1044956066809110620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 936859778536783920) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3441021)) (node (node (lf 100617059377319) (lf 1004423672310235144) (lf 100617059377319) (lf 100617059377319)) (node (lf 184723389923344) (lf 7231970428395444469768) (lf 184723389923344) (lf 184723389923344)) (node (lf 16712130805) (lf 8560181066288524214332) (lf 16712130805) (lf 16712130805)) (lf 981897981551394894)) (node (node (lf 102816619585683) (lf 909832139498405930) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 909804097791148044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1958111) (lf 8043708236831480463376))))))
set_option maxRecDepth 524288 in
private def p24040 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb5417342ef85ae0bba178c2d705e10fa621483e887db10a41f64367885a0d9a33ec67f0cf919de36386b6800719dc00146658cee1992325c6770c95190633b86408c671aec31946a78d761a9a324c6bb0c911a7e372869e8d571bbc35546af8dde1aba366c6fd0df51ad637e86b48ce71bf433946cb8e0a1b2a359c7050d6519c638286708cd31c1433446a58dce1a9234cc6e70d31198e37386628c8f1b9c32346a38dee1a8a330c6f70cc1193637a864c8c531bd431445e58e0e1792365c7030bc9114e36684528c9b1b2c22946378d9e114a096c64d0259000e31b80028c6718cc00146318c62000a316c62d000518a6314800284eb0abc13a4277855e09da1f5c42907d50f2e21583ca879b10ac1e6432f85b20cba199c2d906650cb616c832c9da3109c21e4439884e10e221dc42708753ade0a88eb69d570adc755450f8862143a74ac1ad1d290b460b182d09d070adc7414e378c2238da731c4cf1cc5395e0af8e56875f14a41d74e2f85ae38ba706c2bb1c1907a615d81e886eb10d41ba43fb88620fea19ec2e106790dbe21a836e86db10d41b64373886a0dca11cc2b9047108f615c823c847f0ae411f43a785c60e9a145c2b705150a1615b828485070adc14143a985c60ea21eac43307a908de15c823684770ae411d4551856e154217fc2df05fd0eb617183ac85970ad416542cd856a0b32164c2b50591100e218840287ff10c41ff43fd88620ff2200c4310801111621784449d770b7c75d4e8985c63a22153c157054d386615c8e189d9f11e42a44ecd87220322765c1e7015e029c0304ec988f21314763c45f0a9119be33786b18d8e1ac2336c6ef0cd93b1627985069d8707141414ec1820a0472634c18b031a001422a817098a7314c6344ebf82ae0b3a75ec15b059d079630281e502953aee01c849905fd3ae605780ab00313ade213861108790eae17183aa98a70ee41e08c529d6b00140c84eb3877236b2758c3c1077236ba757c60d08563ab41ce86b30d6a1c1437e86bd0d5a10f409483cc858705441614ead81fe168c1ce83ea9d5716ac1424441884e1102277c4ef09da11a2754c6c10ddb1bbc3764ea789261312752cdb7076e37721d5c52907553a8e081808f02393a8630a85d898d331a41db8c589d3f2bf41db8aa29d3b36341db8d7c9d3733cc1db8d16875703641d542c3884e184421e8e3b05853a6617084d908d10a1e15b82869d2f04bc09c80fc9d2b007401780609d2704dc0a280fc9d23002c00880609d1f003c0304e8d886610bc1f14e8b805e0642744c43108660e9a24bc497092a1812743c1c505093a160a980fc9d0716ac1434e358c2a38d2740c2e3075539fe2438027094a39f60238e7b8dae18fe35d863e9b3f367c6d183611b5539e6249818c85130adc1444e77856e16ac1444e758c0e14ec2e3409582aa025406541ed857607b2739c2b502ae0b22738c471094906fe0b48065037d39be0f48e6d89f613dc23441c382d201940e142d18c4a0b42735ce070c8539a67348b4d017a2f02734c0bf01862c6a733cc23034233ba700c2d9099e38047314e65856e146c28f82849cc705a403581c28d0f1aec3434e61890600840b84e5f8902152272ec5d50a952e7e5cf83bf07662e925cfcb9f07722ea22dbc45d08be16da481c4991205396e30c85da9cb318940b182ce9caf029c06542a7854e395630c82ce8c17182c1604e5385aa11d41734e5180ca38a2701c4731c05393e72386130c09164e16f843508660bfa2c1c5830b261812067c06b03810326067813301910ebe06c83ae84530ac41144e4d85ce010c725c63b0d0538de1568e36806b0b7c01a80b305fd392600c8df5040608ea723c5a70b4a11a2722c4d109fd390e15a861f04b20b42720c2b505a138fe23c858f098938f60af80ce9c7719ec362c6c70d8938e615285d89c6f05441624e3589da1812719c431056e16d43024e318a52036410541278a3211a42af854c824b049409781269c47114c71184e49c5f122c01482f28c771bdc31d4e2d89e6142a715c5bd09c938a605e80849c4f18ac3404e2588a6388e36d86f50d95388626484e09c3f132c2704e1d8b7e138a70dc2e709ca1a1436fc6e70dbd38662b580f104751a5634a86f50d01385e34a86f50c8538562be85870c09384e1c38e1189e2142a707c133026207b42fc823c9c1b13cc0f6450f8b520ffa0d9c493036608bc273c0370321138e273844909c5142628485eb0a1d382e26484e49c1311a427f851b0c091a6e252864f9c12193a0f5c2bb03d5177e21a84fd06e917762ee85e70bbd0dc621a83708d23195435d86908caf1a6c32b468b8dea1a52315c62b0d15382637a86d09c0f1bd432b4e058d1a1a5a701c5bf09c9325e26584c9192d1b4e24382f08c5f18bc369468d8c5e1a32700c3310c6b18d432e4dff89ca37f634a869b8dea1b6a328c6f70ca1079e15d81e68c6b18d434d4dfb8ca21bdc32c4df98dea193a32dc6e70cb537de07580ef003137d607680e9003137ce07180e100310b3e15a82ce920700e40c845518532055c16742c3855a0b0a2a5c55108b2152a463c903049e090c12688c6920737cc481824511a537ce1238251118537c66f88df3048e20ba6f9c8491be3093c12188369bdf147c1054ded8bde179c08282869bd717bc2f68033006e052a6f4c1510581) (q (ReplayFast.packedGroup 6 0x2ec02286410db20ae415a84a70fee09243f4496192c227aa4fec487134311b4251496193263dcc0ca8f7d0dc21b7431f86490c5e26844b089fd14323e8c4ad49fd88da3f044c98f7d12da27f405d8f99010a019c55249a188da3f044d049618dba18bc37086490db6381c2368993032a3df403281c1010a3f1423681ab1ee6065415c82b503e602ec4808f9b12c2091c2504fbd9f7a1b827dfc46d090e3c0e2518f0309c13ef63248f9c9c0b38141584fbb93260aec15c8c689f53264c7b982e51f72264c7d48fbb13023e6c17386830c5e3ef42514fbb93260ae415d8fbb1f7d3f167e08a189f7f3efc1728fb91f520b9c341862f0d1219044c982b90576128c24281930046011a7e1c0bb01093f0624384a29f7f0b947dc8fa905ce1a1436f8faf140e387c5844fbd85720aec7ddc19518d13ee64c982b9057606bc73c4fb78a3a3a027dac06500ce2a1e4fc8f99150d3ece15b82b90fde07f43f44fb19efa2a0424381951f52128a7d7cf9915962c247d6c4c91f570b9c34286df09c13ea67d48a9308ea2c227d4c46d08e22a627b9c1ad1ee53e9e1f783a69f4b02ec314864301053e8e01380469f430adc15c82bb0412081c22f800f03253e7e15b82b9153e3e2c5214f9d80ca02127cdcf7d05720aec2428487032600bc4b64f99856e0aec7cbc4d900fa07427cac4cb0c993e4e05d80bd143d3e463d382490f553e3e315843e9f1b0d844004f7d85720aec24c8039032527a624382ec93cb01ac267833293a3019c04349cd823a0d4409049c98a3a151a107c2b705720364294820e9327264c4e849c781761f124c9c9e91efa074c0ec89c71326132c7c4864b0dc627244e681b713ca27ae23684e093930adc15c8211043a27224e8c9d1056e0ae410f8215139327ac4e48f8b8a3e08227c4c065010d3e1e2e184e28387132c0e14f858a3a3c9a7c1c68705cd3e062438f7f804e0bca738c4871ce13df67bb89c91efa085c4f54f7d9eee272415c82b5042227342c882689ef700747bcc48102e13dde15b82b90412081c7bac459001205c27b9c2b9057600bc0c5460b852a182a7acc2af0b3e1b2a33ac13302763d621d1c3a307a9149e3118ef88a47149c29142278ab207f4123822686cf006475c867480ef17a42fc850680db01dc03683568143053c050836708813dc60ad82c89edf04442da83fe9eab18247aa40a58146029400c4f6d82ba3b9630b8ee49e97058c7a54f6b85460b3a6f5c5eb1bd607b27b4c2610c3e3902094c12907993d9e07883d481af155c2ba40d381ae034c0a54f65856e04140a54f63820e0cec200491586f22452161c40d058524ce4a5880f06f224ca7b0c4fd01660dca76ec0ad1db93d3606f8f4c9e6b3cd41734f5f8842176a7aec1051d051fae12187ea9eb7147c2a64f4f838a0a22361c02502f91a7e27e8f4e86cf0d9c34f86c29eb3027c08e4f5799c62fb405d8b8e9eab3b44743ce870b8d06260f68181031209b27a9ceb903d93d4617182e107f93d3e05981ec9e9b156c1144f49866a3d227a5c62508893d262f385eb08023d1e09d83709e8b095472085e90bd63cfa7a1c025091218da33ac1c703d50fb613b83ed0cee19d27a0c13b08013cf60bf81e903ce17e479e4f3f82fe07b479ec14104793c7614b8f1c9d8702cc7614f3b85ce021479cc64b0d113cde34482e68c6718cc32e46318d3218c279ac4a51e6718bc3414f3183a607aa797c5f70bb53cb60e682889e570bd41b64f299c560182793c4790a993b862d48ee09e4b0be41b74f2388ae118c2a64f218d6a1afa20fc617083d3c7e30a8e2c9e3b3c240e282cf025e04cc7834f1b8be63bca78cc133059d040e0c481ff00310406080810300313c5e23f854c9e2b192c3714f138ac61812291c5230c093c4631182ce9e1f17ac0f6467b8cf61b1422045b38b660a22786c5a90826176a785c6191d793c260e285e70bd60a2409d8ef29e0f3bcc2f982889c9318847244efb871e3bea70dc617071a107a0acc41d02b2189470d4f05820e3b82781c62f0db93b5e30b841b1dad3b7e20d86171dbd3c060a080fc9dff37d411e4efd8b6a100a77dc4c10a193be60ad825f1c813bde072823a9deb16bc084820505153bce0e281ea9de313042844eef867a0d5a776c05d01913bae072823c9dd300bc0c74ee78926063a20fc159083e1112772c41b088939260ac8e489dc716741f64ee1866a100276fc1631c353b7619c807e9db7056420e8e1a9db300740b843319c760cc276bc161072a111276ac01d1c793b4e27981ea9d8713f40f54eaf852e0832756c59d07d53a1e36686be9cdf0e3c28442d1856a0b42726c097023d392620e84449c7b11f40b84e3582ae3902715c02b005a052a70dc38d088918de31986369c1f056c7204e01801a01826f4c4f10a091c1e1c88e3c8e0b13cc0f4470381b214a410641e58576079237ec2b91c911bee16a8e1a8def155c75746f5857639ba377c2d51c9910f6306843c8dcf11cc71546e5856e3b0a369c4291d59169e2d38e348d9f01ac70046c785763a1a305c2ad0c15033e26780ce8d77188c28546b7826a383a21fc2d70da50b1615682c4838305a40e04331884e10fa176c2d705d90bce16b82f282fb059c0be417982ce05e20bdc16702f505de0b3817685630b6419842278562089a33fc2ad1bd10b0615682c085cf) (ReplayFast.packedGroup 6 0xedc3fe8fbb15593f5e1c785049397291c75d89ca955b10cc21a89e11d762aba4d2c1ad1d151eb62438fbb155e12244b785ff029217b409b849d076e0ecc42e87ad062a0d4455689a5018e14144b9496f886610d44b78ebb12b1298e2cc83e2939f10cc21a8a631d76273a7eacdf90c713f4e0b481df019d1a4e32086929fa308ac1044f9583b2176279bc16908da3e52799c92111fe07cc4084973817a25ca588c1df0cc52c360ca8e6096031a243258f9c95ef2a3418e897c92e710cc218897295cf0c741ab4acf86c20f1a55cc0bb1e752a1632586e309c1294603386890c96021a212c4250d0526e61b086db130b1a2c7b34979891200940d0817a92e7201c1ce880492a711b4217843312e625f44bc80670992388436d86e10d1619247b383331efa0de41ce893e925b3ccc173462d8c5a1a347b9485d886610d424484870fff275475d8a848ffb10cc21a89ed1d762b023d6c433086a1224243867393c63aec559466b810e164e3258f36889b0e4406344258c5e127a1e4c1b51db104b605e836102590f1e014848b05e1089e219843107523a24007845f0b2504b62198431086a1ff41ce87fe818306d419440b99d5215e2034c0310b25000e339800315ee089c1ce8a51159e17fc2f68431086a0c0c18a8ab915ce14141b0892c800710c4219800316220b7442e40038cd614b45288acf05b21eb411389530bfe17b42178425086a0c744c28e930482164418a830315ce141455c83c9078e0d8401389b90d3a1a5c320868d00860bc405b80c10172113449980030aee01a4376812c93730c545738a51159e0c0c55c8361161a13241968f6707ce26e41a88b0090bb0ebc42e4a51886610c45288af7086a3f4419e801307513f465288af708c63a2237dc4750df53f3e21884351f9701f426c833c952f147c1064a51876e2a5c1a283b3160120662dc84228f5b20643d68ace9033089c5288af7103217fc2f684310682141442dc39d10b51eb61138a5115ee1eb454b8fcb13722c34033847509920b9c340868b073a0cca3d6cfcb137220640a48137086a0d141a5831d06062b3c5738985018e2ae405e83610f593f2e5288af710320d441db8a9694a33a24219851d16220eac42ec21714a1206640c8b01081a2c0421784310816216240ccb01085e10c440c885d080e218a40ccfcb160210bc09b813f0862076408f88189f9b10cc2188fb89f9717d42f685da945f147c2a748199036101c40c4945826e04fc49cc11f03b20482486c23d0411089e113890d160224e474983bd063a2a5a49cc42f086610c4429840710a9243648686738ce62a5a492c3e10a9524362ff85ed086610d41a5835115ce141442b8fd1124a3f3c1bc880490af10cc42b42279142089a482c5ff0bda143246dc5130c6d22862ff85ed0a0d19ce1e083b7162219ae7dd8af684ef191c31e42279f9610bc219893f145e3f3457388a1122e089c1c88804844f10cc21889390bfe05240f981f511f2236c0f581ed1de605fc13281bd02e624344828945044e03fc2d1828f0cd619cc13b48a1886617b409b8f6b11413f3e0a4813706ee3f3a7e6c435086624940a4813706ee0de47e680cb10093f462178433127d3f3e02d80c69f9b2b9c7e68b0106a20d245868a97159e11d42198435124a0de41b088051572016c75d898513ce00943774fcd880e10cc21889389f9710cc2ff85ed0a0e215a7e4c1df02f53f1e7c186d69f8b0f041db89c5135e3eee28e8e889f730b8c1d74fb18b6a04441444e49872639227d4c15b04c639027d0c38b06e53e7e213840d0a7210f475485749e673ccc2514f9b834e128a7ccc02902f53e3e05e80889efb019c04240f581f203d40a54f6780ce3d9a7b9c487004e0bc27b3c4c9056125b6243896c9e0708ac0c84afb8b561762361c4890d852ba624384a495c719443164acb8456082a561c56b1ecd2aee0e5810d0505198e0bd81f90cc6194a55ac60f05821bcc2ba4aa98b223972552c4790a3a16342a64a8780c60742534c4cb09c928662c8854c932f16442a546f38cfa1bca4c3c20f1326265c4c383b715f5265e1e0899d03b2087c5364993856e0ae47c5498783f63e7a0fbc1df03ed260603383e7066525b6013896c92e3011473d84a292db0d84178496189963c0a400cfa91f7625844008a311532264c7b98fb90c02051c2f78135069a141457480cd130e030c552480192c23eec0ca8fa91f72264c7be88011ee628b450c8a1512b60d341a3802713fa287c50d86d106c23e3a400c9611f763ea44c98147026a3dcc40083910199200630085ef1f72141c4c98f73100225b455284cb09922a1c1a683471586030c4b848019f722a4c4008347159525b64c98f730c0217bc7dc8507032a3df42368aa509c21b743178fb1069a27f455480c312d9200630089931efa051c19583750bde3ee42838a93156a26041a68ae306c2030c40049619f763ea47dc89930c02051c2f781351ee603142838961130228b44da80bb154925d604286458c8a18ec02249618c0217bc7dc89930a0e051c09a8f73018a06ac0ca8a6912c2132c264899712ea27bc7cc8a1a932f265c7cc89a692eb264c7b98aa5017602fc4b38975067e25c2552c1ab05720ad43fb87e91f423ecc1218a3a94d318042f78fb90a0e051c09a80c513263df45188abb130e29a44dd8487004e))) (q (ReplayFast.packedGroup 6 0xea691c2151a49262e6a482171a451bf64c586fc910f0a3c14a8886a07b0264064503b83b60a1c0e8503988ae13fa81bc4751ed540d61478882a0670a54458503185160aaa72fc51f1cbd40be002800701693d360fe8f4ca05b0e941ff501f841a08fa333c131203d08863338220a05717cc2f585d8a0530e7c2955027829e0de42205013881a404a812c6f31f35408e260900ea043117c23184fe81db08ec11c80ed031d407e0a080caa03b04bc167501b82aa02a404b8389019540667548576891b1234262495789f2255a06fc0df0cf13d160c0803a8d6f05fc12e81ba8cdb0b8c29484688bc309547a2817f0d6d037e2ad80df0be617e4357866d079a3d341cd81fb0a5515ee28e854c8aef15ec2f08576a02f0e347725015820e047a809c2951c754046083841708011bae3758574a01f0e4c284500d8026003c05a500b81e208fa804c0df0799401e12c8598a00b300c2b88c06a00700c41b74ed18c121034768500188020fec0858e809d770f5c75d43318c220cc433f46eb8d9a1baa7ffc41308013ff619483d91d753fee0138f8d9f1a3f027fcc0d502953fde088810907593fd631f80449fe71b446fc8f989fe3077c6314fef81e208f27ccc48b1f3109ee06a827a872b05841ca80ca806b3aec01a81e69fdb091c3f3424b849624027f5c8d1049223127f4c91f048e24027f3c40506b93f96432824710693f8e7f18b7903362cc27f1c1a7033231027f0c4150bad3f7e01c818e9fbb16441374e4b9c9601227ecc0251ed53f1624489790c9e128a7d4c3dd07be09aa489c91306f2246a7d0c55918b509ee13d820c9f3f18e40224f9b8c0e14ec2ba4eb7805e00b411f40cd869a033233dc1510cf52f5e609821717ad38ee75b8e3b0cfd19ee308867b0cfd3e3673d80449eeb057c72040b9817211027b5c0451ec7392c1734f499d5211025d6cc6d03322eb279acfd500893c8622589ea9e0b15bc2a54ee18912128a76ac21f175d3a4e5c783c116fd2176115885d1e053a2637485749c1713f44ca4deb88e23cd20c4c0af03111bf623386fc8877101c21d4c5b8c0e3e7a57bc46d1f3502861bc80a095e311d47054aed88da388256cc0af1bd510f6213843c95a7188c720498b81da262a361c1a10d852ab62788fa08747158c1d14a9d882e3d8a537c4151dc1298e20b8f04819f05a4067467f8c2219fa4a9c38512a5279e09689e694a304bc09d80ca9497121c2448c5a944711c417349e380ca132c0e049e1867202b41b749dd891a123c30249d982ae3daa114c5590451275e14e89d5838a3ec24e7c10707fd272e2fc85f30a5613ba4d2c5ad134926fe09c8131023d2696083839f082e0ffa4cac4d10679262e0c2823c92e712240bd496f83723b524b5c5230419256621a80a9029519be06f855b048607f41e6866f1e991cb639684689283109c215894092af13d4234495388220cd47a48445025e04cc20085f306e124162f585f30bad228630f8fa890c3055c166443b8da63c8421d485b8492218242bc60d01ad1ffe364867d1c6d1ff656c8fcf141518b628f85488a230f842a643af89020eba282c481003e0ebe0d58170825b04b424e862d0a0a10cc21883af0ffa0f0474f851113d91ff6219843113aa2a34288c1ab07523dd474443af828a10cc2fd84310a2227541d78a8c8a23051421985fb08620f0474f89ed075f0b8c1d78e890a2208ec22f89a48a0b18b409681931f762a344f084710ffa29cc533897d1d2614123fecfbb090210c421a81ab0e2a05c42318007003e0cf47e28ac70f5b2944173462d825a064c1db83b3077227545518a9114e618b42c887151cba147c5378215148918b6316846d15391c562408a188c5b25ac7498a5f0a0b3a340d4856f1cfd04b618e849d032614144508fbb029204dc18a812d12b227844ee83b313c60d440638973132904b621784331fb63a4c1f1856f062a127409688a11f761eb417284851cc2065425286d70c7e18b41d9871506a20d147d1895312ad1c567d1897e8c5b3e8c57b450583261eb424e87ff10ae0ee428289e31fb61442282c49d06a20d141a585111fb6052409b80c712b2265428289d88a2317b421784330bf61ff2282c06705ba064c28280bb017a288a282c0270bfe17b424e850505ae10d42888aed06c21c54316451185ae12142198431086a13247c68add075e3a24525851102d618da42bc5ff029217b409b8435093a26445838351068a0d2c4e280c715b2141457880bd1f191ffe2f6842f086617ec1df89ed1fb61ff67498a628f5b11b42378b15025b052409b8fbb0f5a2c141a88345069626fc4c58af915a62bb4063812c8f5b3eec1d98af8844f004c19e4193893a064c11387fd1fb21eb23fec9d70bda10bc21985fb08620c544828fdb1d260f8c42b85991f76216c5564227844e2ab41db83030f5b10cc21a87fe83270c444eb819308aa06b476c419380d2064a242c4850912121c3d6896f00d2122424387ad12de12140c9c9d7035a3b6453984590ffa087410f8217139e064c4e54a73835a3dea42ec00f0415064e2ff814913ae29cc115820b0412003c13c81eb03251eb624384891fba1ff43d683c110b9272e219843513953f7624384890f5a21747dd83b715591eb601e848709120c0c7ee89cf043a1eb43fe4fdd8606121c24489d71fb706ac7304fd98782) (q (ReplayFast.packedGroup 6 0x10a421586dd0a7a24ea36ec3d70d4228241bb892912a610b421586dc9253185c20990731fbd16c62d685b108d11a863508335085624a42168427124621361ef884c925324a43508335085a109c1eb83d91261214e1df8a8e8d431a8442949298a7a2822493c0a906e5214e215842906ee2824493893b0852109c21589370a7224f47b68852924f10a4213842b07ba24da36ec9270a7224a2351c303061e2a541da8af48d432824214842707ae0df61ec853d128d0dee51986a114120df41e0846f085a109c1bd86a30d4e1b7436b831112d2262457b8a1694670c0c350c37d14662824216842706f61a84351862b0dba27a43528ab0946728241be83c121ee43cc5418345154d262622584e08d4b16f4271437d94120df41e08a9a86fb10b4213831d13120c0c55e89e90d1e1a94519837ca1f71a9434750f98d1a27a2197c32f0d2a0b9a6ffc4c91bfe43b287bc42d084e43b41bd90ab8d461a5a4a0c42d0856109c491894109e242aa879d0f313d143be17490ef08fa2a54216842715360dec350862b13d22a0c35386d70d461b7450b89eb08962bdc1888968a1eb18ac34082e6a1e710b4213868f0d4a0dea197c42d08520cba519c0c3146543c61f78acd05ce1a0434590ed161543be1e08a08a1db10b421484c9065927a6216842b13d13e0618f8b0e865f019c1974a0994122a84216842b084e0c6c587831d06060dec4c78abf0d4218ac7c050a7804e0bba504d0ed138610b421381d514122c4c265847509c2429c1bd50ed946e02fc216842706fa1a8c3418e53162543ae30c82caa1d3132419950e79db21154774433182a20cc2872c5430a8a255a871c2b90ac21812870c5230411437e29f853d0f4143760f580af0321436e29285210c0943662c78f26a1af1a9434250d58a36146430242c58b1e397206bc14d0c1e035c16250d38902153a2e2c59d081617127ebc4bf1fad3a1e30d8e2c8c131824206853f0b3e3a1c21c455d8abe15742344e179efa385c7b350d1895e12e472350cf85ea3d82866c4e31e2a02221d2c3a5080522f645e87d503e62342863c53d218d432e1238900a193006475c802f03d9431e29f88e6a18b01347a250c388160e746ee50c181ca03f285fc51d074d427e67483bd1a11377e6ef8dba99db427c67683c11a3542f61de8ceaa17733b41db8d10a17317cc2f38506a16f12b425b8e46a16b027c09250b3835609ba858c5f30bce142a25ac4b50956391a857c0e504dd42b60968002a157186c2864f8d804e11b40d38f8ca1530a444584fff83c6423a452c40711493fbe0cb81a5189531860cb81a518c11bde20386f69fbf16a47ff4f5d8ad63fba1d1c4991fbd03ae07583a2953b16c454e42a185423d72853c6a30db92c0658082e6a14b32ec10b8d20a1471e341ce8792a11f00bc84750a187722fc26efc3b71bbd427e1df83bd19e5427632586e309c5426e24a818ca1332b0c1f15097969a33340d08c1ea12b11f4246509393c6320a735ce511cd6278a31bc0290c6d423e24a818ea11b0f046904d65a11a0f041db8d64a11b355c1dc8d4ea0ff41fc1e083b7174941fe5cc83b917253a6e74d83b9078233aa418c249106131e62648c789c97392c173507d804e009462e506f804e00946124f918a523e42836c4d309fd415630085ff209f034c1d4485b90b620ca394c7290e6540fe19a836e903740fc40d4fed81320d5a7afc1c5020a0a74144439581320e52331c48b0cc53d2629d8ef98c1a3d2442b4e7580be06ea402d08120de0f7c82a85eb20de3be483288051fda413c7af8e74a09f17ac77c9067029e41fc83e890b052641b213ac6010bfe134c0e8904f00ea052a114c229025609d283ec14f03e60a54476906d8b3e42227f6cfed20de423473ac5eb20de3be48368805a0aa423c40288111ebe41f2402d0550bd641bc77c87ef20ce4194149859f1cea1fbc306842709d23d642ab83db100939d637c840d1ce942462cf829302a24222847d05520de3fb43e2908d82a6422e082829d0239422629c840d1ea941be840906ea10f2f7405d8b72a10b1c0c5615083805205f2840c4c11cdd3d7e15485f30bd63d7a379c6f30f79240648087e891270a4c44946f385221eea06bc6f301ad41fe49081f311fd41e61848ac2888305442204feda0f23fb283ed0550f893fb68378fed013e17ac77c906c9fdb41547f64f958be617ac7ca506f8bd641bc83dc9d9103941be82a9062920341bc48050799cde06dc83c85eb03b20b2a83cd055013e130483840b98c1a155c05c4fed813e1f127c8c0d907591fae3f58fed0ff11fae12787ea8f673e443d95077854a396a83ac2950f9141ce0978444a0e341b43e2506f83e623aa836c87b03e6223a835c5f30bd638e2834d0691009419e8338808a0d323e40f98916a0cf246c0f988faa0cb203c48f81f311f9418e42387b103e620b2830c4c91c45417e17c803aa0bb390482dc131047941666b0821f1a851ca639482490e49415e1cb8356a0ab017482446638052198a7fcc6010bfe03447fc5053836a06b411e5051847606c411f504f80f240e2826c3cf0651412e2f985eb0e2a1762824c391207940ce819888ea08f02a41b75035a06a223a822c60d0c1e246a820d041108d410e2438af6a083093c432503f82a2205a81cc4d303a1352622a9038830b003400281851bea) (ReplayFast.packedGroup 6 0xa34884834f0ec5442616e82e1220f027c1ab5105871e0d5a881c621072638b23b1c29303b607143b15101871a0d4a87fc15d202d24f617082e30b5224f287ec4171ea143de27e82df05c202cc1ba50f3871e0ca2878c09f06b543be278836c9ea3041c7a850d7871a0d522efc0b30bbd37b66f68ebe8a1f2a5c38180d50a1d42a612c82ca9c8709642b0823b0262390a255c45508be12ac339508f8a4a0e9a842c9030d3d3d960a98f64a0e7056c311903f84ae390280ac1532029402e86b837ea003436c1d6486b90da21dc4bf886a9fbf0edc6e84fb580f60cf213ec4d704fa07427d6ce3b0fa53e3640881f512413df62f48e409e273c4c4134f6d8bce14aa045c10102aa052c065808b1be93d1e1f784229e83223c854888291af235c1bc88de9e5704cc2f581ea8caf387c32b80ce9e271ec40fa88469e17150c2a284689e0b0a8c739416182c2032a425c84b052620e277ec8350486211a72dc94b120e25344bf89109c6f238c40781f5123d364e15d80ab00f6052a6bbc42306b92bee30c8afa9a73077c26589730002070261fcfd319312c1e26589ea960b06d47bd4af3854a3c2a571c94708452b860cd8c648cc3118c3304ac9959207c40f787f695931f840fa88f2957b11c4244892c9567066c61f4a9f83ba0e8a042c065010a190c3258e070d12070422482e695330de442744e781ca139a549c56b20152a461f78f908cc3072437a465987ee044a250c6590cc207e20bcc19b091211b444381df0cb21944317866102f2128412481f6951f07744f14a8588fe153a540cd93078235da53cc25f1ee129be27286571cc50b3630f82cc94db421470c489388ae118c2a7488783be278a43fc887112621fa531c09f0245297628e854e9487077c4bc4a338baa434a515c463075928560ad80fb1c81282615282ce924710cc7894395854a3c42053c0a707291dc60ab892285430a8414385af0a9d1d363b8874d04a61e12502c623059527e62d58e5a939f0a9487549b392de14224cec45508be153a4bfc2930441259e0fa82531c6d0fc61f883a692a73e4456149438bf2423c11e4941896212ec234493188ea11c423b8de68b27164c04448e988ba115c262484d82020472339c4ef0a0d14d6571817a8627200415b82b90576285433989f90a6a0c4c4ce8987148624c4426896703320764536827311d222dc11281b714b924c61898987148628543398535056e18042f782b90576141c47681fd11d521364268313130e290c4ce8a150ce614d44fc82b7057607640dc8a6d04e622da426ca151002066c4264313942a2004498867313f22a6450a853513c6196432888011f322a0433989f91532285429a89e31c0e1b6c26589eb15260c4c33989f91532285429a89e30cba19247da8fc312cd19ce0e98a6d0ce6085452149318332066c4b3884d92de2a4a3d7c4c9150a3df2339c993043e2a7a29ac80103be27e2286c14d0f5d137636f853509b90c06180884d0bfe17b41bb850d0bea04dc09f867303aa076453c8289059e048481a467386020ddc339897f063a0d72339c84d0ce6000c24283011456069c06180450c821b6457b8b04909b28ac1808941136602fc49886890c962132498c31b15220b9c23b893092832c1418d8a9108ea250434286df03aa387c50249418636394c548430195c20c0454883c112630edc4988b06927705a40328628927311d47d649319f762bca180c301062e000a180c301063225fa31bc1670c6d0c064988301156524c61a689b3160a28ac494c0bb1f1921360428f9d00ce28147e78ac88ce710cc21a8025004e19ca338c3c1076e34e2114c10b01b5088612381fd0b3e14ec11086690ce208a235ac40b0da51ab60988e4089f71ad4356437b857613ec302436986f60da4216842b07ae2132209c4130a1d0dee213842d06d20dec44b46a3882a152a087c10f0d45248e1518f1086f70da42168429084e24ac20b837b06d210b42148427125610ac491892908320f642a6492989020dea36ec61b0c2a151a20fc5cf0a950ff60af82c886d70cd417a898886d30ddc1b483fd06d6107c36e436b86f63c141b546dd885210ac4a9889c8833146c28e89ce87fb0dac2b7837b0a9610a4213842b06d224dc1bd8377082a10a4213842b126e16a419a90010a3a0ff21b5c3690856109c1b58419113d044608885b5050d0b36131815b059910661b4836b084e10ac42a837b085224dc0a984190dba153c28d842708560dac1b4842914c624da20cc107083224e236ec37b0856109c1bb8479128224fa1b5c369085210ac1ee895312750da636e836906ee0cd4795436987b217e4494814106d60f541d0837b0a3a0b8c1bb8369016202b409d8a6f0a8e006423f847906ae006c194492986ee1b7417a903e8dbb10a421383d707b62162351c10b00310df619a837086f72824214842b084e1b741bd837d126d1a861b6836f0bf205041ea437b8d420dec5048377126224a4351836d06de17cc09d8402925324c4350837712860db41bb86a11262250c4c484151251250e1bd8a09061e0c0c54a8477077643c457f492992621b748778a090856109c494853f128524a6171892893130db41b785f31e810ff61fd83fd0be63d1a4a3c1111df924c636e8a090856109c216892307b214f4498493d882a0fea494c39f12ad1b761ee83d71412)))) (q (q (ReplayFast.packedGroup 6 0xe341ef809706aa14e439a4355855e119c22d854705ba0b8c15fcfdf1b550abe1b183b7070e0d5415f82af06ee119c22d854701ce0b7c17082e31b820d841ca8423128e1d94389876c872b0afc1ef8722870f0afc1ca809686ab0d8c233845b0a8e0b7417183c106aa0ec4752435585c60ef46ee42bf86aa437c20e8363055e0ddc233845b0a8e0b7c17082e3070e37041b082bf07c61a8439542bf85c60ddc16e82e10aa62e9407d8d6506ae0b8c08d8d8d057e345a2a9c2df05c637040138de108ea1bbc0618d16870f0edc1b1c3630aa6105c86f846708b6151c16e82e31b660b841bb82df1b3e19dc1ce85e1070e1ad22f0c5e10d6b1df41ed872a8bc30ddc16f82e105c6178233bc37705be0b84171877f070e178635090a28aa70d8c1aac37705ba0b841aa4363855e0ddc233845b0a8e025c1b18553072a0b741718db71b660f9c3a1455388ce116c2a380e7012e0b7416f82e105c6251c4c4876f0eca14e46cf436388ce116c2a3809705ba0b8c1b18db3072b14e43a5436386ee119c22d854701ce0b7416f82e105c60ee46cf83630846251c3b283870ed90d8e16e846708b6151c1dc82e106ee0b7c6cf841106c61d041c4c39d0e850d8e16f82e105c61a8439f42af88ce116c2a382dd05c20abc86f8da2855f0f04233845b0a8e0b8417183b71b8d0a9e306843881cf039c2f0878d012e14e4233845b072a151c138801705ba0b8c1068293054e3a7415782aa81cf1e341ca8271012e119c00b80e70e8a4244390820d054e0abe388872281cf1e340738f51055e1e4420586b4855f039c04b878d08ce116c1ca854705ba0b8c29c840d1d49039e20284170712025c3c682df05c61ad4157855307aa039c39242afa122002c20b8405055e0d8c3a984eb0efe0e1c3c942af884e181c2cf82af05ba0b842f286c508720ddc8834363a1221c840058539080a181c2cf82df05c20b8c27483630cee1a841ba8377028210e41ea86c10d7e17a437686cd1f36171c120828d10c119de38f878286c703fc848872102ae10142cf838706c60a3478843638c4614e430390890b8e053c37f87010dda1b1433b8f9b08723b8c12083631eea1c5a35ac78d012e1c1c80e43898e0e1e3404b83890f1615443c8875d0e6613ec35a470785be0b8c5618789012e1e34303859f08ce116c1ca8547055e0b8429c87070f1615443c886b5073a19dc6e38dc10bca0d943c083870f2d1c1e16f82e315860e261c4878d0b3e025c1f1809f052642240a781510e321c8402d870687131e243c6809705261bdc2ab85390c0e167c84485c7029e054437c871b00163d641c4875309d61dfa3c6c3950e961e343cd8e490f3d1e361ca80970f321e5437b878d0f1d1e661ca90fd0e950d5604f83548f1b0f6c39a47578f0e0e1c3cf4395927a0e523a4c2dd05c243c21cac3950e921d3e16e82e108360d4a3a4c38d072b1d243ab838f0ee61e4404b82df05c61d3c3908395207e1aec09883e30bf20f523a7c60d0e361c4c3bf90270d9219f484089670e9d1dce16e82e10132415a3abc749071e1d5c16e82e11ed20d4a3abc2dd05c21d5c21087728eaf025c37b874107b61c8a3a4c0970f2e1e4c37b878d07b61cc2399c39d20111c7e2758756812f1e7404b8733082e1d2204bc733012e10843a440978ffe119c22d85470f42108c38f82dd05c2025a3c2c2dd05c636941e08dd08e3f0b8c3ff8799070e1e1438f8379208e14fc1c78dd0a08f0e1c3c282dd05be0b841dc83b7071e367a3ffc79d1c921d22220c7ff088140fe0ad83949fdb18647ba485784ae215a757c295049e19fa42bc467002e215a504c2e105c61b2c7ac859d1ef9215e3888eaf1ee11c96233845b08ca118416f82e30aae15643968ac30e49154616f82e30aae15642a84789885610a43c4475b85be0b8c3ad8ac30ef91cde30682df05c615d442b85590e6d0ace30c8a08855b0ab4159800b0ea93df63c889470ed53da621087449ec70a5439042bf851a0afc7b887209e9302ec03384751e753afe30f82ca9bdb06bc0c84ba988ea3eaa3bbcf63008d0b3615182cc8ebf122c84147478b321cf62f885d88e6f1d84561878e87130b7c17083888e670b741708772870f0e1c38947218e7a027c3bb82dd05c2441204bc09720ad1c4e16f82e121dd178616e82e1083a027c86b43898712411a153c73b0e9625fc39c427984ae1c4413c82c88017002c110c2dd05c20e447f6400b8e26002c11085e11e3a0a9c4ec861f0f3e1e744bf876c8e3b0a646f645e18e8e088611087710e6e149c3914221832a2ea2005c71304421c740058f050546055c87b82cf0c3e05643b88721029e3f5c2f0875e8e431d7412b872e8bc30904233845b08ca118416f82e31586095c39687351e921cca005c45b0016178439c471d8c320a9c391873902b640fa388c15b04ae03947be823a8e1f091c2ac8f9a8e1717e40f445518eba2b0c3c542218e1a1c2c387871f0e3a188c15385511d7e0884390470f82ae3da45d4470b8e3a41cc38545e18bc205c2110c28d0e1e0884388501d92fe1d727ebc3790f052ea622d800b02e11dee2f382ce8ef3186414d901d1d051dd66078ba90176346a389c71309e61dda389c77705ba0b843898773871e0d4a389c73d0eee1c4c3b1c61b1fad1c4e210877b22061dd4389814f082e1dcc2ce87792112) (q (ReplayFast.packedGroup 6 0x3ba2398caf714711cbe05e8f3a8e5b10cc2188a491f722b1a395c433086229547dc8af88e531f243e084090f851c8e2598468885f07641ac40c787661cac7dd80c7077a2a32063c72b0e461ca47dd831d062a25f456e80c7135e0d1c563836106062aba063c149085e04dc2188081017a031c3e184070f811cae39584050bea17b42eb472b8e4610bc3958407081622b2395c431085e229c20688a28e5310bc2188435112e101c44a4727828a04dc2c68e8d064e03f2392c04f00311c8e2028944811705442ab808a8e43295410b8b148327009401381928e3f2a347e68a448e371854285455b8ab64022148c2911c751c660f981f5117518b623c858f0c591c5e857823e8e2716a47f0470f952609aa386ca691bfa2792384c38d06b11bf620b81070df91c1e23c854e8e0312e425784688dff040408f46fd82aa393237cc1531d2e047224bc173092e124c856460b81620062254c14f2111128625089e2889b17e42f58598811b023422644a78a3e120454b8209001205fc0b844478952111c25343559bf225cc31481dd150d04a62ab8407073a04a421e40dd86aa0372045c24f204a182a005c00b01151bd60058f0a8957002c25546e580163d4a330c00b0cc11b4e00589408b63002c2d84673801619ca087c00b021d1b36005884c8d93002c86441018016040235fc00b21a112d600584b48abb002c2ae46bd80163bfa35ac00b21c91ace00590b6830b002c0c246af8016255a356c00b13950d9e0058366814b002c05246ab801639b2081c00b020513be00584ee8cfb002c37a46778016393a093c00b024d18de0058e468bcb002c70445e1801637d22e2c00b1be516ee0058df68033002c00c4469801611a21c8c3910ccd0b8e30d82e287870f0c1ab427982b609e2057c0af2189168630f90a887e314941f845798c4638b2286c1510a190e960d690e68217042c1d2436986d228822b9c3691515157e1b489768aa70da4572455186d22b7a2a3c36913b513ee1b48a64899b0da4500446786d226b2232c36915d511861b48ac488b70da456d444186d22bba1f5c36915550fa60058eb8879b159437e43cb8162417a01acec300690f0e1ae841706790ec607d806082bb057422243998c2e3c321cac36914e90e261308ebe870f10447a543658bd63c621b1c1e70bd604cc720435589f61b4a171c4bf1bd10b8611c82370bd21ab216fc283025e1dec142426384c6152a16ec57f0b121812169c47112590afe1de83b71ac50abe099813b068a0d1c08f42ad8abe126a153c1a118a50926245863684432b2445e412b898605c204bc261139d005e779813b0dc9005630884408017005c04b801500160b7c16e87731d2212fc87940e78732142206ec55b0e65025e00583e1012e1cc400582df05ba130c87940978016130c19185090e61005e00583e10e6100561f0800a802337ec731400b8442002c00884210e910046005893d002200543a284070e8500560088097002a1d1421e814f0e19005600a8017001624f41c44015802e039c36086ed0256025c00880150c1a002c233845b08ca118416f82e301b9039e005893d01ce1da4393839d07b61d9a00bc0e70e761b0437680110016025c233845b08ca118416f82e3002e0054306824901bb1cb43928ac301ba15d41208729053643aa124c01702570f6c3a04015802a1cba00bc011002e1d1206ec53d012d005e005893d0e86005c36086af012e155c1e6812b0d7a1acc1f483c10a5a025c30686af0aae0f3406e83cb078a1bb400882dd05be0b8417183e304921e141b082a70af236bc120832701fa04cc0ad836f0e2e3f5c840874c854f14b416e82df05c612742b8832901f63592124c2e305ba36b41908323069e36bc5c98db117e224a46754017812e155c36086ed0c1a1abc1e58573090e1af435983cd02560fac2d083e9099a1aac16983c308e20b9c34087090c990046005838d0e9d002e00b800b06aa1e6a005c3550016025c29c8607002e0924216846708b6151c07382df05c20b8c3b582ad0aa2251c3c885c51b861be450483651b95002e00b80e705c20b8c005840b1efa0b8416e800b080a4402005c01106aa025c29c8607002e092421680e705c20b8c3b582ad0aa2251c3c8859d0b8e1bfc37c86ed14123e6c2758755049e002a008c0170b7600441aa875d0e5e3d8c00b82e305c2039c3b589470f22025c2a882ad0c0e092421682bd00161d5427585e50d621ccc00ac3db0f1500461aa82df05c62b0c04b8539002e09241af82af08ce116c2a380e700220054170876b0f160f8c4a380e50f22430c1ce842315fa37447b28391016a0a540054017812e0abc15f840d054e1b2433e86c10dda039c23380171d5e1c841b1820b0e1e1d6438e873886c710dc16f82e315860f8c04b82af057e103415386c90cfa3abc42b8720857f437c21b82af08ce116c2a380e7012e0b7c17082e30ede251c3ca8407054e1b043768737048e093c12887610e421d4439a8ac314f21e3c14c839d08463772124c097057e092429c83830f0d09261248383057d09261aa82af01ce025c17082e30f0e1d943c08607128e1034153877f0d821af435f859d0d5e1bb435986cd0b8e0a34124875b0aae0e741e6812b1d5909262ac8f9b048209243c18a050e410afe157846708b6151c16e82e3057e025c29c875686ab) (ReplayFast.packedGroup 6 0xd5c1ae833b08450dc619c83708c5f04d40a380c48ba7187c317456d8b06153422a856c8b9b17342e9484d806606423ffc42306a51ff6071803a8fe30f0475247a781b600623d0c9230ace11a23cfc2fb0935178e0a784a90bc6316a3cecfd5008d1e6e05d80488f3316c4814479787de3f2a3cacfcb082a0d723c9c3b70782302a3c8c0d31d01174e2e983068f1f3a641a9478d9e8e0d5a3c5c78b077a0efc6ab478b9aa20f046b547898ad2159423447878b62100608784008b17135418345818b02162c1834093812600623c2c0db07d11e0e2c28595060d1e060d382d28eff01d405a477d82a604723bdc55d0b311dce8028bdc8edf0b2416581331e1d1db601280c3206d1dae3b58be88d67185435985d88ed702fc05d8b848ed3184c2ec41198be2179c2cc4115823204540a54767a1f60dfa3b2d00b14451d863118ebc840b0814234475d890e0b4a3adc58308d11d6600487348197057c06540f7804a12244b840f381e603dc0a547578c2a152a3aac63f00910406080814a8ea716f42e18ce28ea300ac801474f88fe29723a6cff11a191d2e2d887308e930cf408783fe8e8b04d40a380ca8e8716c41fd47418bd217e4285473f8226052a39dc7df03de1fd239cc2d705b633da39bcf9d1276190a39ac52104151cc626a833c8e5b132c537472b8196294406d80a4821b0434393c10900311c860998f008e3f3a641ab41cf839e0434783424b9fd6094c12546ef806e00cc0a5468383523e8a33bc0b3155918be2b090068c0b055c08282990239000e0018f2885bb000c16e45ff800643822fdc0031b2517d600190008017000c00540f5800603d21bdc00306f517b6001904e8bcb000c4b545a78006436a2c1c00321a914d600190e28a47000c4ee45218006148a069c00301a5145e0018e2a83cb000c0f244858006169a21ac0030b0510ce00186768863000c70a435580061792183c0030c09052e001814a860307bc0f887f085ff117c290823f20a23ba2158c44b056107ee2c6854a832702f4377414988b2131209fc463067904b62898f3682573a9c11f40c788be1532034c1b71cc1000e0958069018e0c0409f830306360d147ed8003063a279c242812d02ce0ee4237853f0a6e1cac39682d920c104b6001812d162a28e44c881fb12522b0209fc12d00d210cc218813f14ae3ee474f413f80d20ee41e0871e826f147c869412d825a031c1808aa9025504b6034812d026e3eec7e68a56826f04b40958069018e0c042fa85ed026e04fc0a48a57149a29041438b050902257c0c983b7148a27341a58509059e40d20c9c12b00d20b6c0db8e6102e22914002801f05fe266c5238027032627cc7e78a4914aa3d2450741939276190c7c441498bea04fc0c98289025a031c180814906a2076a0fdc0c706020d444e241499d3e04ac28f84810291064e09681fb0006064c28f87150255064e0ea81bd02561ff44e28193132206d4183419380ce2bf416d812b03260c1c0d589ed1472059c7d243079cc23a7a0fdc1d5037a04b4095896f036e39840fd87fd138a26445518b151e9228e20fdc12b0a3e43620a4ca97041200240b8814584ba3d6a096c431086605147dc812c828b01a410f8a40825b087c1dc8a76825704ac218843300d228f47dc8a67025a0ee4535412d825601a451e851f0bf6051439390ad02e608f410580090412000c2408171025a17fc2fa813f0bf60a240a48fcf03aa11a40dd849b060e0c341ab41498bea04fc7964069842a07ec0b5812b0bea04fc10b806914b60a1c53f8fbb14ee145c0a48003215a2c144b28025034212147dd8a7705b61c542318a7d008e18e479b835513ed05262408431086a06dc7308171000e007c38a832108c63bba034c217025601a453581490e4e000a0a4c12b042e29ac096c12d0256031c1808fbb14ce39742b78149063a0edc52f414982e6121424e812b12c606846f58a5f03763982034c7350006121410b816b0bfe052431781b5160a074c7308ed903b207ac5058aa308aa271451c83a500ca0b5403489ed1582077c0cd80290a6918be06383011552085c0fd89910c5e06540d589ed147207644e280bb03a6282c39081df094118be39a8003090a085c0fd8e6115461c8451186830c5e1cc239ac21703f625bc0db81d303b2398439b873513891cde0638aa906011cd63908a0b14722a8c4c882ad88ea019455c412b8bda04dc1208e410e6a0ab44b781450bf603f4095823b0b1a37c2301c7a704861eaa095c735055a11f430185ff0bea05242f6812b092e06bc0b880050012063c7798a9682571cd428f8137055a25bc0a2824101fa17b4720847d0bf608f46f8820b001204aa39ac2410bf6051439a8173047a0ab44b785ed026e03f439b821d1322067441182431c82209239bc137028a0ab44b7824101fa17ec39a8173047a17b472084c31be11cd610e82ad08fa17fc0a489ed035e124c0b88219000a29fc798818e855b000c0968003043a0ab410c8a7f03b2074c4e28a0b147205e458a42ad84220864240800302e6090439b82ad14821cd40e989f3141e05e452a42ad818e0c0424085fb028a08f42ff85f5027e147c869820b04121754004828902e2073437a81bb06220ab239bc0c7060239742a6851f14811cd652081d913350bfe219843505fd12462498dec85ff124417f473388ba))) (q (q (ReplayFast.packedGroup 6 0x120400e81d31d9635946a48f4707a2173204ac09501460f0a2c5cd63158110960018635062210941af815f0b16007476c8061090200ac22683728b171e7c2c2ccc1199a330c23882e70d0218ac1e38e95183d109631a8f130622000c31a85850ade0f7446b83f50849161618880030f3e3304666847105ce1a1436f8ed9084a333c24084e30a76334226ac1491e4d0fd6126884684cf1864507415f86223d84110400b88d6153a001cae70016099c72b80030c3e057c06580a3056a199c52889590c6a161418e831109aa3b646a483f489a30a5c7cb446ba042160a21fc4d10b15099e005800307ba187c5738311063a099c4ec8335003a3b64030835d08b200ac2118373054a412a133c00315ce002c15a84d5063a16442cb83dd04ce2aac54382590c3e18d446b833d07423a544ec835d07de314c0cd8bd7017e1e8a1d0c2b50e6a081c6b5820a84cf002c001861f0ade2b9c133835f0b2e164418e8311066a007476c806113b20d74235802308460a9421f4267950e002c00182b515ce164418e84d504ce0cf20b1c3e301e22822029ca2b0679000e0058053000602a605480ca8007002c57383a11e963964312816300050e865558053062209b4573833507c603c42b58a0880a70c74136800b056a2b9c1d08f4b0c4a058c1eb85950cce014c06580a30822257c398899508c60c1c1d3822d0e5516560058f4b1cb2058c3128ae700072aac54382b5003a000c4ec82970cb10e865738595001609b41f180cb0146395c0298667062215ac1ea80a50742036419e873315251656188831d04da2b9c5438ed906ba115c577833c85ff036474d42679b1a33b2025c203047d002e730826f07ba0bfc029804b0c6a099c15c85950152002c40e459584de0f7417f8053009618d413382b904822b9c2ca80a300fa002c0ed835d051a10144548e3b111d1656573826f04ce165431a8b930dfa207217fcae704de099c15c84d505fe0c4431a8a8704423d8400e806107860fdc28bc1650a2d2e4e39889950a6928267b08a0907a90bfe730826704de2b9c1ec8b930cce16441ae8e9b05720fbc1f88fa713221e0c17f80131c15135626884d50f0536361f78e9a972709bc1ec859115ce2aac1ae89911d3510fe5c98d8d090e10fc31586d1093d363667e821f19a926461f783a88f3f1e7c4c84d758c3e27626b5cf1d204109d61b7836d1ec204cc0a082748cc3187c2b086609ac70f041de8de28d9317e43644cf7a10a3d825f8cbf1124f087468f43f58e8a0d741ab8927060e0fd419e4425999e33046668cc308ea109238fc45d08ae1c7a65cc3e3195b38645488ac298eb170c8664bf1833e0874618416186ba0584051895e97d30ea41f78356974b085c65d4a55820a295257ccaf91f2d2b16562888e814b02940654b939a3e087c66f4b1586e617e42f9852b0d5d2bf667183c119a52be60888fca8493019426582488f2f0d5c3cb835c95ef257c1ae414988be0522577c3ef21312bae66883c119812b9666083b719911b265438aab0d92088255cc01d1572088256ecadd11c52b7e40881f111fd226644c87c506f222a256ec8fd03e2203a46bc8d70fa92b6e3578372958f08f41918666958b21cc0f7887a958336ec1df8db495733a547654ab395260f8a557c7890d79094e129893292fb25f46564aab80123a3a551c3a3093200d24f2cd1f042e32e231ac38f1365033e067863513c901de03b86bc8cc3096482e45ad81ca407a17fc52905fd0236051808c839f115c33040ab8156073a057c0e3015d042e2d6810a892f05cc24b4a8d89962ea2150c1050541195e23a86568c130a4c3044a8b83423f12543c0071c0129fe00c820582120812522c6231c1d1c7e231871e87ef0fdc1ab48ef8a3e291205cc8ef017223d253ec5e1047529de1d983bd1b6529d60e9903090b7216c4224a6f908a090c4194205840a0a22535c0d502950e5e65f8b6b033230e2073c39712de039a3acc75902e1299e6a28cbf034e2daa532c02509122c4252fcfe3212d29767f78c21033e337a52dcc39197e066c6a24a579abe2acc6634881911a0a3c4404205839a0814143493d89de24f252ac07903a11fc675287f11d650e5e1cb903c8cc7077c3314a4d897e14223d0c7a1060d12ae30d84aa94933fe41034a478c2a176a522c51d01b52906279909a947b1bbc0c74a39896e11a221ecea9087928862c18f26941f16a41834a0b8be6176a504cf9105fe0eb2500cfbd1c3d27de1e083b91ae927ce1cc90be93db05cc0c684979002125a4f3ca9307462b0a4eec46f01ed133e63a8cd9184233542678cd693b70bec17e8786939b39241f1407f827201fc2f0484988e23f1c24f479f849a0944424456788d2159c3cf49cb856e052a453c407114d10961738487084903de0d080f6938b115476343f7867a0fdc1ae49af80f6043c19e4767959e0d843b344cf899e01ac1b08e05159d26b6033824985ae09224cdc3611ece42ac1bf4991904a093c414464f8c9e1d7a4bec21719c525de238846d19e125ce10e82111a6d25c63c4823a92d71e2477b4967864e1c824b2c141036607b24b1c78d06b9257e2088eee92af0d5c1ae894788223f2a4a2c789047d25060ab8ad2927b136c234492d826a050c07e49238a4638fa45ec19918a5152623c85830a9122562d7828a90c317c426d878890af) (ReplayFast.packedGroup 6 0xe4e3a08eea81371e24775408f8136023c2e28e8480770e4c807803a8727225401d83932046188428584ed1c222bdc0038e3c912b1304395483789de142a01dce6f097e00ea414c6fd0e0e07640e984750b6620dc5008828873f338c67085bd19b9057e59e81df169100ee0af839f007606ec3cf415f89820e7c0af88619eba0f8a148c7d30fa21f6414887ce906f2c6c0cc8bb08ea3077c545439f9cde0c84260839f051a00ec07387510b660d7420287ff0dfa1c1c0e98475104a20a470f8f830dc120a65a18199182d20965468c728fff3eb43e8475183b20e7e190839f0b66076c01d830f0ea2039c1ae835700fa20943ff89cd0fe11d461cb8750904b185438d84151c2226523ffc35709b201f41ae87ff219e2ab419a81d10266422c21147ff8f2e152c6b2439f86420e7a3f8d0750f790e7e18784b7095a0f8c04e80910e8242c42dd83d5073e0d2452389c90f150e7e04f90b106a60e7c0ea893c873f14741cf8ea1084500ee7378a0509820a5c152862306421d0482e84b70a1613bc720813102660c3c01d81570fe2152c71e800912c6081c35647f18122027400c80eb07c501fe0a0807e89a317c424d415f82be13423d2c139027600ea3cace7d09451cfe39f87a48edb169c1d34287912a075c14347519a8630e45b58cbf1a821db46a347458e8a065c0d18b348e8b2d440ce8c228e7f20940f988208e67234c0f988be8e57007c71e470796f6310c0cc8cce8dfb33045b681991875044e00781128d9311f42624667892e28f232cc2fd007518761f380ce8b9b0dcc0588ee68b6739a48438cc68b2b1e2411e45938b6611a2089c00d02261bba11cc7890471161e6798217195d16160768e7889af1c04269c4d309ae10c228bc4891bd513464148247104510ce25c85870afa10cc2c18706899f035414443b581a208320afc25102bd058e357836c8223103445340b783921e22051c4551d1500b63ca8356803704442114003800600b400d8e3c80632a643d8402d806200b419189b30146187c83d40a3864600b41ec831d1556133c7bd8ed908b2028a016ce61005901862fc8860805b00b4018c099000500b619183b50006006c0308163005a09b47828635139e0b44015802f00620764165876f0bd62b741b988271ef602da1dac3230006006c016826d02c618d478282d100c200ac01883b5059617ac1b98fe51132331a0b1c1630646133e001801b00c200bc01589b3044207540f341638646058a11bc2151955058e3cf802d04da000c00d8061005e33040ec8cbf199a11c460f80311986331c17386810d0a18ac36f8acf198a0d246658f87199d00b60018099046e000c00d8a8700c200bc01683b5099e0c8c0b144cf8d7a0ff62f482ca82c7000c11b83111556006c030802d076a2a1c04f86351cb200ac0178ed9160a075422b845903ce2b741fe822d041a3ec457d81630ffd02de56f853b113202da1fec02b06223adc2f485f10bf217641b9882715be14ec44c8d37042a362a13fc95307c500b6137802c846f000c04c82b90006006c5438aab00c21784017827f07fa08dc35e85e90bf20b2c14b85e487fb0c8c76c845908ae000c0ea8b05003601845438aab04fe0ed404f86350062396401783fd045a08347d881630ea2133c44c83f4884b20444a683791269058e0b1833c87fb00bc72c8ab287eb087c68743b583b2000a13fc00304de1e7c6668cc108e2076465f82e7199e1a1436f8f7b03aa334463984cb1c0503460688a6a80ef0d4c1b98fb4805b000c00d8061005e00b4543823d00ee1b2213dc7f1077e29da122c61d0c2e152a001c323000508a613d820d04fe076a0b0cdef0a3e035406889cb0411057e122883682ab334410b8caa812b0ad416382970e7d000e73080950005032e0e9876e80070c4454380030c6a007476c806108ae00ac0b083730bd641ea05bcae11bb102a63448e528007000c04aced908ae18d404a901b1039025604a881c80073b6422b801d00062b9c31a8a870442057c55c806105760f0c1fb835d128e145a052c6130b31000e00e8e3d0006342c4bb80a5016e2f2c2c98ce8814b000c67480a50f3e2aac76c845909020f647408d0f076a341a052c003198e09bc5558ed9160a11641ec80a39d023a6a001ce61064e000c573815505a202943338e5707fa3dd47f680cb0152028a052c229014a0c44001815505a218d400e8ed91d2a01844e78f05090200ac2128f6106e611341fa8adc884b235c4b1819718a50fd612888268453000c0aa82d11db2273c782848112c63592052c00302aa18d405280a906223d84114801d1db20184240802d00560dcc4a183d1889a3f92114c0a906be1612052c00302aa0b4457383d107ea199c72b83fd1eea3fb406580a38bd2028c00e8ed9074a0294782829708ae1164563833d12c6082411443f580060b4457386351556235c128893307b20d744c88f7b1d350f460aa800315ce33045e08ccd08e20b9c344864b07a202dc72b83fd09a23e7463943d180063304666847105ce1a1436f8ae70c6a2a1c6678e1f18e613640b0c3c31039055631a84250e8a2944333816112b2055440e4161884a1d1431a8ed908ae058404a83d107ea21ca1e8c31106ba3b64240845900062b9c1e883d91f4e35921e8c35d1db2120422a8ae70c6a0f8c6568e8b07a2076c3cb8d6487a3)) (q (ReplayFast.packedGroup 6 0x2ab45b48781197920961468aad16d234fc5ec899b1a6211d417386890c9620924cdcaad16d234ac5ec8d3f06060c546998d37017a266c63a8d35068a34ea412c82501111e06236878108963eaa4b0c46d12c12eb614a886e941328245d64d238bd2188c38b427fa16609fa5cec06715e229b678a80868e7b087c69147079eba0e8c53645ed8bda054c1f144bb843e2e72258c613096212ec38340b5813e02d2369c5430da50aa62f4873c816b0aa405a4d8d972e066462b4d39836e34e23adc0c709021d6a6b5c5dd0bb6031c240863687a70f4c0a54d638232175a6aec5911eb521767c48f1514d10b6e22c845510b904b616d812c9aa3152c2e5856c9a9f016c7768d4980060322505c5eb1415351e1c782209a8714e480c8ed09a7306bc0dc803a816b1084092402b805602d2615c13b1855346e8468cf095bf17a47b649478c2640ac4a387688f230d442ee45df8bbe2b7a3a9d04d07c50f4e1e987908b8317043a98d208b7f34642df8d1a9a533f2c1414d27842e31c2386c3e70e193446239846d1a3d05f6244817c98f3132c63c44d1a0561342680c58d09a9016e02d904899c712bc836843498c324d40d3907e94af295c6308d0b033e30a265fc06721d132b666d83b719a5319e63383b718a932ae6a683b71ab9254e4a98e18991f0fcc1a9463b8c761a5a2b6c56d060d314e15f8d50818f115406345f18be20f52498c93118a636ec2398db898a711b42378dbc987317bc7974909843e36f2066c243049e2422062c0cd018930ae0a080db0159308605e8b5e908b35f410b8d268fe7007c0b847358342347a286c50d0e6a2112204c7f30fea10243fd44d18bb213443834c1f993a01945f94a4584be0b3c52283e29227244c3fb4735829e1eaa1c9c3930e6922b6769884d03d1226e5a880bd17891f2644d88ad06f21f22607c0fb00050a9e83f82a7126920fe0d08c2a906320c441f4c098766353a592c539084923d60f888f495f7163c7644acf973a301c05d8d0e8deb1bd42ae837a9577004c10281d0846f08dc65f449b8bd2126a393c28315761c9a45ac1f3116928065008949964a2b3a3bfc1e10efd101e203840d129129960cc8a649557066c69c4a5d8b1a3c9a143c5af050d02c60588f2484cf0ad41334a5b85362bea3acc05d209115b62f4856c88173ddc3ac437194ba296a088c11108150be61c1837105f22aaa5fac2cb1e560b225ebc30306d92f3660783b91811133e10584cf04112c9606180bf164914966608bc118e62d346688525198d159612d90c081db117c2b280ec97871aac0f5472580ae1c922f8c5e90be1182e305887697373a9c0a4867c963f14e471b4aef829e1ef24c5cb1f15dd1ffe3ff898a966f0a1481a4b1f843a08646714aef997e087c6684ac781a2081a379c6f30f910bde17b84f906d91b3e63e86cf1a01177e1df8ac686eb240c2ef837495cf343c1df8d0895c33e344724adf958e0ee46e64acf96b602f45e64acb9a220ee468d4ac79ba20ecc6ea4a0f8302283a425c84b04d12b060048ab99596117c7814ab382760dcc4d74aad81f62a62555c0ad06e50e4e15b8206821f043c1c94a9d838e0fa21b8c019015a0dc254cc1b50005017602e805b00052a1e56f88e494ff1f343e7897f0fb129de33e8ef507d129ae72c83df04dd294609984448dfb030c05f8b1e86cb079c1b281e8872f1bf41cb4a4582620f5213acf9704e9254629f853d12a128f67cb807d14fd22f60028e3c84ff09ac13f870e90d721ac43a48719d3622f483f486d90da21dc3048870945719f407583e987d2079a507c1e306cd22ce0ab86cc9087210c6c582171a5122164598293110928260cd81a7167d28066848c0101762e6a4eac87b03e221ca4e5c60d0ae926960f888fa92bf41fc05d87928a2f2d3c66f8c210342145a4accf391445253685d83b3217921660008f3a90ab0f64137484b8f121c5a421c215043e34da420c87f050a09ea41ec3bd1af91c3e38783e290770cd42db451799be334c28b8c2087eb0fd466c478583ce04ec0a087848e1704ec099811c80971c2c025483987d207aa025c67d03ce050402583e8851f212c1478295107920be0338f3a8bc30f2c2f043758746062c84d803306e9182e149886c8a4b11dc29244ff89fe0c1a056c0ad0c15126e2f5849a8e2f1c5c13444ff892e13fa2f0cedd003108fe2f0823e8b5316a4847452580ca1cba095c78902550a167d88f91050a0a0c2928ff681bb20bc41c884301ba2102419c83310b220ec06e8854881722b420588a2928f16ac2ff49439f223ec438147a19f22275438146918d221d7a2f8c5f10bf217f43d046f981ca3a12047c08f0df124d67588dde880707cc43443938b62100a01dc39307c200ea496cfc10946122459b48bfa1723a823c9c79321422fd23cac02509121e521c9c3931cdd229e26584c9191d20a654e89a508d1209605d8cbc8fff08741088d2a87270c841c9476b98461d7c67247078c6e17621c9c4c107251bf63b580bf01862c721cbcbc319b202f45a7439380760e5c5228393118d0e5e01d872b072616cc52280e71c7a001c0048e970e4224b4706839702a6047c37c8405051a074c37e8e490ffd1bf637e88250e0d0e5e2d980e70f6e42c43a085b30076291437e8707072e074c412c82910490e5e07383970fe212147508def2075) (ReplayFast.packedGroup 6 0x2aec18a8e8305f23ed41ac415f802201ac0e9815f1cc205844cb8125037e36441df8d98837f087c60a8d211bca06fc05d839b0fe23dbc72c8728837f305469080bb0fe2095410a82ad1c6237820b0c06b03a6120c1e48b8d174e0ecc5d1874f1da9057e24183c900223b32035c01109060f24766801103b60a747ed8021090629dc1e4808300d600447ed848304e20f240b08b4916be057c59481bf045b019432e8649010d058600881db053e05845df8fdb183a320405d80f708de265c654416180223f6c010848314ee09c47308195010605845e88c2f00ca009418a8d0d017a25d20b0ce61032a05845dc80bb045a0c0c83e422d80ca25d20b0c1df1486194c32d81bf1cc62ffc19f85090a921f82035cbab1a3a31ac6538c110176077c3dc401189060f247ed808303aa00445d58d1d18d6329c0128167068e372416c806b0c663f4a008c0831fb6120c1e4809f03aa0764730802101320d1c69d801104aa0b7c72c8e3101220d441a6814511320bdc0588019021a3bd42c94145994637143a68dd30c3a373a008c271068e34ec0088b5f190230bc6818169004a0b6403586331cc500461a38271002240cc73b8eab025e04ec3c8814502c100465c68c93189a36140088a42838300741d840859ef2002454b408392de06dc6998e610e5600140048085172e2fcc11681d319e2327460f80bb0106190c6fc81c11a5e2ae462b8a4915dd07060db8e61010a070410b8dbc838306dc730872b010a2fcc4b78b97045a33c405d8d3303a6307c64e8313000a163c16281c115f614041ae41c18b1e0c4c5cb85d10b96248c0e08ee709e62882116c1b71cc21cac04283131a66002423e8d7b0c5a0a6c678822d050118b64848d7a853706dc39581da85030854697408592de021423e82810b1e2c7a140c96f010a0f045d7422d845a2a5c3168125038a0a0414d8a4715892c7e1db854d0a3a2e8a042c47d0b2e2c7c7ad8d33000a06dc187872b1cc225bc0428bc3078236625e1c1b70e5634cc0028009163e2ae4187821f20fa30546908c6f01760664322c64501112c7e2cb8d33000a06dc23e8bcd163e3b9c75384f306421c6c35d892504dd2c7e5e681b70e56302c5e18bd1017a2c7a605c597036e1cac1908d011a7a348c3a0871713b2149c3d14bcd861e06dc69980050e5639844b78bcd010b074c1e08084979b0f0415682151b312f0e1908548810b2ebc60a8dbd1b8632a469080bb004e021463781991e6a292258fc3211a19152605d80c31809021677381dd0109140628185010a9108b6116851f0c5a173c2e4830709de248a0e0cc571b1a00940ef80410c72381c6fc81c108963f22577c30f1b3929b6073805b104d2926013848b03323f224fcc345170527de05e87ae93ab0c0c1f549638992019c5368e028f8306ac48147bf959e02f40618bd28f7742747c746f78f761f043e387c30dee1efa49ec9f71d3923de0cc90368ff723dc46a81f10ff5100e0fa840290b3069c42c4317862e142a021c0bd0c82192c02180011c5109ce139872c9083001c57b41b181f606c2158c0270561206e2f98349205a26522d1cb1f15c105de6fd817681ff168c07f477f88ea3882116c5f904590b8e1c582e285370a6c4fc476180661dfa046c05d01191cbe0c8845f08aa2f0c0c5415182a210dc40d805b15dd08a6146884080ef04ec03b40958546025206ac0d504511a460ca89d48ac7117c2b143c78d220f1a391c41b0bb91ab6234833b1279149e2938e6e8327064c000872e8a4f2bcc1c786230a16384471685270ec241cc0ad80e707be12dc0ec81711cc240bc14b8771149224944b186ac897b12f43914bad979a0efc1d98c0a90ef2eb443b4d3f96ba02f46854d3d80b6352250cc45f08aa2862610cbd11842343224cc69f09323d82695c1a11579216605d847110b10ac603380bd05623e7a692c03d2091216642c8f6a997b3c5470f4a259d7e418a40bc8170f4607cc40a49dd817a3f623ccc0bd13b9158e2b1879885e30edc512411f827604cc08f42b18d1618ac013836105620bc22e0c141047621322ddc5bb0be116fe773803a873f0e7c2e085be990f06ac7394c7d88da1d421fec25507fa29f2529ccdd196e09cc63e495d88ea1dda1f6c80102e60c6c0dd41fd90020adc15c82bb056a24041f681df13e207f448581f31f650fb615c82b50576240440083ed03fa25745298a4f186f11b454543ed856e0aec47640ff81fe0fb234dc1a10d361b0a5ecc1c703c617e40b686bc96d3027c1e14205853a0812547c34517ad0e4e2658e251c3d08b62f4822d07251b1e78d86c68dc7299c0d281a3171508f625f826e80ff432c832406180fe018411e41b18362000a156cd2b03b2074c69f8bd9197a321c26582ad16d202ec7ce86430c96381c371888713c627ac61b81dd1a6a34f2156cd2b1a7e074c64384cb03b22f6465e82ad1a4a25bc69e817913d630dc36d83a51c0e2a3a695cd2b055a08646924d3b869a142269bc649011134d60d788bd917a3b9a698c0bd133719147284825817a03da156caad16d234fc4128d2b03b22f644cd8d3d036e074c7308c87197a0ab4698499b997a34fc23688251a5607645ec8aad16d202ec3c08d3101ee3f6c61b4825955a2da469f8825003e34cc69e846d133634c47ed8cbd186e07543a88c869a6706dc71e499b9a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x30ec5d484cb03aa305a03cc2b1054202040ca819d0006016c1418f71009e0adc7378078856f054c36642b592fe22ba158c01d03390a860cd81a50506310c15081d3182d0a862658b0d175230ea141c19d032a303a13fc2690a4e09b20cec27f033a0a0c0d181a70332297c17283c118ce0a6c504428384fe06741418b3b032e297c1e083b714120a6c5d0428384fe06740d2819b14be0f041db8a0905362ce213fc19d032a09fc0d381991cc2315213fc19d032a09fc0cd8e61166909fe0ca8e611729067614181951cc2399c141819d14be0f041db827f05360a820cec1a9033a30b2150c83f1a250a0e0ca8b2d16ba067c52f8e6116a20a0c5b083b716b20a6e28e87148507065473083c116a109fe5b08735186108b60d582db02e1083e2788f610b99072e36881bd9c0e37e455541a188d207442d78aba82eb009447b4147835e3a9a0a2c1c514ed050e0e2828302761b1a084c4890d3502ae0e280ab051204240b68019027b06041f44135998e087468741299a16121c67a4123843a3482062c83110a1029609181a1100205cc0528143018a0514094831b1ce904a62f78135048209940a384450576016c15a90670572240483285590bee0adc09e853d13960f6c37886e920d21b1435886690252156c7a6839b07fe243a0a3c315034105160a186010bde3bea062c20f0342048c0a38135037a072c06282b50576418a0a1c123034218042f782bb056a050c11083170395050e02d8099000618ba052c4050342048c73080a50eb2051418e8142828b42042c8824105720ad415d89010a5a09ac2a5906507be02d4822855920ce15d40a8843c828706841f68e60814b0684730819502460aec15a875906a20d141a59081028602940fe898c814b0aec15a81a11cc242042fe853d0a7e419479984c3016a0294132881682870ae409182b50576240440081670286269c4e089bb13560b64264853f0a8214dc0618e2302ea1f820a1c801004a048c2fb85ef05760ad47c980450c7a191c7e18f9d00ce27fc56a81d30a7e176479941238342050c5088145155a28b44ad822d146a11bc518812306a20d141a58999143627dc50f4123845a17dc15b85ef056a175c091887f0556284a091c22d146a050c5088a31145216f40a28a2d08de04d409e809f024626640e9885d13dd08b613f822d14260adc09a813d056a30e4531887e84ff06840a18a11028a2ab44ad8a2d06a20d144cc834b1462286c50f846d13ed08b60a18a11028a07644cc8a2d146211b40e989ef132e16e442e4143828628b40dec31b0341050e15b82b9028628347c581bc82872004112820f1002067c24e82410285083e18e81a0828705cc0a18135057206ec07e8822834308b40d08a11041e28d44c982111419083e189822d034228441098a0d041e0bc20dec21d14690686556822d100206f4189847112b600940d0877684ef15644e5422d862620040de819b157907f602f9062839718042f78506837b0c4c0e581bd03fa08b45038b0908ea3eba116c22d03aa0aec15b8f9706420d5a116c1db0102261c04c827683fb072c5168a13028a08b20dec1bd039609fc0a28a7b03fa02044c38215149d09fe0de81cb03fa02044c3827f14b2084451f427f8432085451d422d843228420fec1db039720040b981cb045a11f40a281d903fa09fc69c8ed9007509de0a289f104ee27d213fc145028604d415d82b5044206e407e906284ef200415c82bb056a065c11289011a72230c45a87cc845b072c1168993146a08740a28a10845b28340a28211142105160db814482ef05dc4f141fd80ba18ba03fc07f00b637c20e5c1cb145a20040e98b09140e08b444341cb83b226d20b0cdf100b61faa0a2c2b9056a165c1344079911e07d43e2407589261612035c3cf1f6d004638a89970a86058428d90770a3e118c7ed8483002209ac4a28131202e1c3a008c1451cc21c544cb90810eb2150c28e851b0a3e0584008848307923f6c010808304b60f6c03a81d30ba21e14035856d100a34641d98d1480eb30e450581db039601e403a80f48397118c2e281d10dca07b409d88ee828b398438a899721021d640b0851b016a14747ed81d903aa0d1c1a685db141605141228bd7113106fe1c4854a82c31c543ac8e612102120c1a2834b06a200440ca83c90a3214744cb8aa90b220c0c05a85cf08361054522827f07b60a840b085490ded058681a8b8c82bf1e6c13b8fc280d707f4518401180d6057c0088e610042420424183450696073409381c503a60adc4cb8a19060616ac2e78abb06aa006e056836e802306fc0b0815f00d607140e581cd03a6004415b8e61032a120c1e4802101061d6400d845f0b5e2aec00c834b068a0c0c28480b120421e0c14d82a196be2f446868cfb0562340a14dd06320ca0f7c29e88991bb5006e0418fdb09060f24008806b03a607340e2815f02c206fc73087590696142423483030936134400d87a320c6308200dc34504b60f7c00d8ae285032f4405e8d0c837f02d403581d3090606fc542851f054106fe008806b03a604143be8e6121021d640e2816120c6338410f8d2082c30044302848302be01ac0e98e610712058452d8e5904aa006c1a28ae2803738c400d41618a963d6c3bc415f80d600440af848303a617742d582b7141616042bd8f6f038a07340108a191aba) (q (ReplayFast.packedGroup 6 0x27a2197c3190ae6157c222862b0d020b9c23a84648633043c1978319063e154c1aa89e8865f043c197855f088a0d561a3868f08ca0eec230432f869a043a186c9e9061a11141d483210abd0c3619183270aa5043e1978427061a10b4207810e865f0e34087430d8706043e087841108ca0cbc2a9830d07d60bb41fd845b021e147417283cf1f4e0d5a186c30d021d0cbe17683fb08b60cbc087846508ea147423c858d139216e42e485cf06aa11a442e8b9d099a13642304411877a15421fdc3b7021f043c1c183fb021e10b4213840f871e24ba1fdc38d021f15cc1fd810f05da11fc21684290856109c175840f112e228c44f833513b62622207c55105da11fc1ee802313920ecc22d410f885a109c2078897068a0bb423f810f05ea0db4350851d0d5d043e1a280b105ee0bac176847f085210ac2138937021e14743578a8e881f10a4215841107ae22721fdc4130aa20c742af83fb0d7218ac22289d487f70bb42148427081e16e41d983fa88270bb41a2841708420c0c3a7841d085a10a4215842712561a8449b43fb8e9e116a1d4c9e9088a260a1b4c51d21a50cbe2338369065e26c41d489a307f60ef44cf43fb88ce10b418c8955067e3dcc4de89a90d1e0eee34c90ec87530c24233432f88ce0cbc1a5899e865f119c1978369864226da197c46708e20d044de83a913510bb61768315065d0bbe8768a8885db0bb4177885307820bba176c32f05da0bbc1a783c1133d0cbe177832f078215ca197c2ed08ce0d442a8846505de16f423982ed08ce0eec2b983471bfe1182176c2ef05da11941978551077615cc18d8303063a154c1f5855f12520da2197c2ed05de119421683c10ae60d14181846106360fac7b3855321f21a5a176c2ed062a2a6c190841316150bb618a832105de11cc216842b08822a541848e53065e2adc3408685159a18ac36f82ed08961b9c1fd444188261104191896888830c245418929142d0c361868e5288270c241778477065e104c56883bb06822c0a209c477065e394c340862b13d22a9c1a083bb15610fee1a08afe864b0fcc16f430d9c4e27a2185c719119e07c447842ef962628dc177844106160c344c7430b88820bbc1928ad7067e2a843c0830a864b11042648a37064a2a841a689c321da019c34e868b0c961b6c7e189eb1f02263a192d0ed1bfa1dfa177c2ef157d01e6236807909450bbe177898f064a18ac34084410632394c5504325888227a41928b0e85df10b4215802705de18ac3408e530826270c1fd8440882710b4215802705de18ac340868f0d3211047b38ad71ca6104a185c30b161d1116216842b214d104e19f8aa087f70d3455043a985ce1a54876438588f2163426240a7814e152a082c1050532048208ed055201a0ea202aca550239013602a804d02010ba6187831b041e0c9c01d4185893a00aa0aec34707f5029e26a861509a1008e18d83dd071a106c1c2861705d215341b88a0b088a04c4097815d11de04cc76f831d201e0bac1818e6103b2074c0ca80a7100a10f44f085e100323f6c01181851be231cc5e08b4d1a62331a1c2ce1b21fe3b5c20d86170e460e3438985d703b2169418e83d7074e2e7c2ef8bad017a1e8a1bdc38514a22b6a093cacb07660efc68b40a79dbe029c05a81271cc20e341ef83dd202e04cc18e81e702fe3f6c6f885b30f45049e23f841b0c2e07240e384990b96049c37a837b0af6104c23f81c70932072430b85cb024e0bc427e841b132a1c2224cc41b0c2e0e642ee85db08fe18dc1c684990e620d62209c4130e8604bc19f8ee4814b02943ad4523814a3542290c0a50bd9146605289468a03029467144ff814a2b1a26bc0a509fd134e052876c89a302945104115814a0452242c0a50ccd10ce0528432876b02941da4113814a044a235c0a509a5034605280d0887f029421f443d814a11aa079c0a501e510d605286ee85bb029416e4431814a17fa1f6c0a50be903d605280f487a702942f243b1814a169a1b8c0a50b050d560528522862f029429040d3814a034a189c0a509090c1e052843485ff029421842f1814a0c1a0a5c0a502950b7e05283d285b738f473080050b7d0aee05284d685630844156428396f60664621419d800e06720a2c1ab02de05b40a24101814a054c080419d80262a7206ac1d30dc5002e052800a805706540ce8c0f032a0674001802b0bf23bac7bd844d0bd6398403c83db142a0ac446383ab15c900ae0ca819d1ef600ac00181e903da07540e981c502760dc47b8877d10fe22fc81a402b832a39840ce8323014a0b6c0ec82bb0506067400e8079032a000c01582b102e2116406a80f305fe02b2015c28305b6076415d819d003a065400182b102e2116406a80a500b603cc036802a85b70a0c15d807913150aee0ce82b9832a3dea158c07917e2055210dc3db075501e60ca819d000603ec03c419b844638c203cc1951cc201e40cd8d6d032e31aa0cdc195033a3dec498819b00f20ac40cb8c55176e31b417386810d12381c325821b03a6306c4f181f11f39086e10d8c4a856306540ce8f7b1262066c03c8d5318822f8c6b782e70d021a1470386df110e322c0e98e1d06e1066e0ce8079032a066c0cb81d906e23dec150c21f1add066e03c8c5518d62ea426581d5183501e60ca819d000603ec0ce8079033606945d88c43063a) (ReplayFast.packedGroup 6 0xecc6748d0906a201a21d8c3b116ad0dd65568cc707420fb468783751ef501ae24e832919d20f041db8d0f1a0e0a6c0358cc701b20e82213c0b51249104e57380699796104c213835d132e01a42dc8d0b03a63434236885d18f5109e2408cd91aba08546594413890235745548cb3042a3362205cd0f078233a21f6c21d198d0ec67d18cf4874308446594375836a0dd409a84811eb50dd62b781ad185206e46858489032a0c746f58ce8857f017474a41018cea040204cc0991a9d08d60a8888c846711b4412410f88da1b4436d8ae909ca15542cd852f0c0e043c74441b380ce11b40b382d71e8500c6018885e81d3003c24840a798a60afc6044037835e124c01b8191046608d407480f11dce06cc0a08375014e13cc680437588fa3984395873d0ffe074c0f585f30d560c842958be906b9029e2498433014d0c1e4df8e848577134c1d8856684eb3d8413a4283807e24ea089c113032109f625f861b1d89065e450800282eb24a46b84105817605d206ace051ee5005e0ab81048017065c0ca800b0ba6390c2d082970109002e0058195032e00ac1ba80d5002e0a9430f8497052e20ea00bc00b032e00ac0ca890301aa13e430f82cf02660dcc75f849708aa0dd41a08335081631a400b85b71432177206ac195032e00ac00583750c3e22840018191031a001400784fd1d8633dc06a833f06820cd41d783ed04f50356165828d01a9065e30f85971c8204cc1688e35032e002c0ca89cf04fa0dcc1be83050e5635da13ec3830015065e00584f10c3e2764450881c8017065445080030c3e002c25f8e3d0012104c45e8661074209f40418283032e068c59e427d832a22f4730830704fa1d145b38b6d0b1e085c5cc427d832a22f471e80070e560f04213827d167e163c1088b3084fb12fc0cb82bb16fa2cac72986811c0e221c10a8b4b171e09f428042bb897e10f42be858f05761c045a1843f03be195c5b84427855a2cbc2c7819716c50c1e0ca88bd1c7a001c25f84af097206640d184271c8a1d2c18382ff1866085c6224427834606640ca88bd0e56398421384750852163c2154429976210a461e442b88ea06641e08c5f177610a605d882e884f068c0cc8c3b186a163c10b8c588827002c30f84130b2e0fe672082cb02660fe2209c19500163c7445080031c7a0014730849104b2390c38184a720fe068c6b2400b832a398445080030056104c00584270ba60f64215845508b206440078428885700ac0ca85d3114239840018171000a00240c8845f08533a046304427890205c478e8005094e390c0c88591139e2672005c61f18d2174c72185a10902082400544138c3e12ac2838ec5031e426c0028f790ba510461e08cee881f34842b88d1c818b0de406243fb897e09044a084c10f3d046e08d879286170c6c01d42f18b92173c17842df871613c435d420786161cec3e941ff93722bb20b9c3ab1eba38c207ec2d908de12240b38173093a01e426486d10daa137432640d19a1606a45ab40b39d9e11e430a883680af081c02b80a301fa0c8c67b40578006056c720861903fe081c0688057016603f2103c00302b639042f48207074a3baa13cc8c515ba2a1c4bf88ca840f000c7b88f05052e0b7a07ec0030a4e016c16888d700063dc414b80fd000507fe492800281a3000c0ad8e410bd23bac1d280d100af000c0ad8e410bd23bdc2f581ff04f2015c41c40d18006149c450815b1c8217a47758ef7074a016c168870301fa02cc18e83fa8167000c0ad8e410bd23bdc05980d1040d0fee49982511ac90b7e0ad8e410c32228443580a392de3b64051802a81fb056c72086191ee22284168852707f63a5c39080fd2182038c782886d09fe152c73081d30e5e00ac190814912e60b7c65543fb9e0a056c720861905a20fec4368323064e295c0518ed887f7056c72086191142152c2f482d11dee21b43818323063a0c9c09a83fb043a32aa1fdcd61034a3762103c15b1c8217ac2f4820d040e117c7758ee9005e015c1b343f983a6079a1f5c599023215844f643bb839e2aba140c54905010e5664f83b919350d6e1fc8c8e86ab1ccc0fa88f484130e54240851f053e083400985d50a1e08242a6835503b20d6a1d4c64f13f90e560ec85d50a3e11fc14f820d0412143c009854d062a0d541ac4337866e058a1b8c497031d0d562e885cb0a6a1ad45c9410f821e1b2a1a1c5d10b960bc2094c12916ae33d47bf86931f4507960f28484865f10d40c8432d81ca040218cc3bf107903b627980ed213600ea186c48718490bbe2e081eb00e9033e0ef80ce85db11e41b88468821f0bb418782ef021e0fac1a68a83077a0c32176c2ed021e076418c84fb04320e5218cc2ed021e0764177830914e2086453042ed85da2c1418c829b068625ec1db896886330c6408782ed03aa007c1d7829b065a0edc4ef432d865a0edc57a432d876e289c1968a028633043c17681d5003e0ebc18c832f0686285c4fd8c7d15350d0e08782ef069a2752197c10f13a60d342a3432d88e21d4218cc10f152a0d342a9430d869e2ac2177c319065e0c341968969088a1a3c34c810f06860bbc54d432d861a0cbc18c810f06862a6c54490ed0d2e1a344f4832715290c36197830d0d1e18ac34c8681085a10a4173844908ea0cb4087834315a10cbe18c8573065e0c9c2a9847121ea))) (q (ReplayFast.packedGroup 6 0x1dc143423d83ae08f457c42c586420f7c7a58fdc83f7163405cc2c50399024e190847909de1b7428540738b1a11e4190830f03f6024c1ef8edf0c2e106c1a9835d00e602e41c2848d029223a42478343059d02e619083270e820c4c03d850b0a3e3f7407640938642024c24787410709024e05a805b0b1a0c84193852d093a340430a831300f6384c716851d0a3e0b34120809304fe0a3455489e7129a0f8c293820702a20bfc17780b906db21bc0f887bc85ff19fc33c84030dda15dc3e342ef8f7a0de444442cf8732185c1bd833c859b117c01d80ed0e820bba046c32109661e3a02dc1fb1dae0c3c02d858d08f2153479183e30a3a03ac2f88131011908f601d870503ae08f2161c4930982139c1fd8036831712d417f410f9b4230fc62840e18c2612c43a3403399ee00ca06dc0e101b500ce0c58033021d0a6620d89c8832f01a40cb822082430d1c1a6836c820f209c1ef88df020e237453687d50242234416788e50b3a0f841048295095104861538872820f21cc0838299082e048214cc87307be237c53680b511ca10343ea814f051a0a6446882c30442275c465859f0a7e3d5214cc28d10e60f7c46f8a6d0faa0a64465859f09520b3410442c390e60f7c46f80b505862392167c0b510e50ac647681f30fdd09f631b86191c7102de79f80b71e7909e65ec8f3c840312fc26082e91c22188c13741cd898229ac07384c11a6611f469a872b000e00241c781db097e13043a082790a4e09a438b820100f607342d6420188c608040e84279a162076c137826d0c460b3c35d812f09da40e427782012075039e1c7823d04fa024c26080e70af20c9c7168f091a6639840e1800703b60724187867716d209bc07c826910fe0e5c7f387b715021e341fb814b10e108f6049827d0a95024e35984c10e56076c1c780928167130411e40a39f0a2532049cd33000e001430a84c108f2163c3a090b10e363c7c059831306e240e428f87791095015e00e805d00ae07640ea809300063b640cb8af3009e3dc475e845508b2095c2f385eb099e028c0c881e9055a1c9c13c83c28127015c0ec81b5059204c416585e920a606b402f819512de0c742248c451ade2af46ab405792de0074049831d06460c4402b81b500a2017c0d6816f077611140e98297072211241e884310561112630f8fe4888b1dbc16581db0bce126c51e8356877725bc02b81b505a206b402f85d310c1015e00180fb00ad0e466ab8a8d191903be79e81c70775024e04982bf18de0c741938dbd1bce00ac55e409380be024c7308dbc8127024c6b882b107b60eac1db8de08127013c02e81c0811b03bc1c8808d012511062418e61032a2f3c2208be31fb60f245db8b27004a0c0c18a8bf918060324778848b018630445888bbd0ece074c5fe8beb068a30342e18811016a1f12220c441090639842228315180511165e7837701863bc401e80c904861fa4120821d18261ec4124c2490a21090e12382430f62203c45087f688830c74593422d845a0014560443587da1ffa219c43d146504860a98120885b132c4f581bd0db510ae5e983c1178910462088d1e825723a409544299de23982213c021090610862608170854f109c15343c3842a25f2153c2a71e0a097c730825702a60a8c16683df216a19d420b809f06823b0427f83db0a420c844988421043e108410b83c317a91086156821517da0f0e42283b70cd6019c6c042a79e0a097c730825702a60a8c7518f11059a0f7c02d90b50cea105c04f84211d8213fc07d83db0a420f0c194890308521e4c83f82a7017a29fc10444298546210a1e1c8e908fa0c3c58a83c28827087c156433986720e0c1ab440b8d0639ec7e043f59f6a34a2124c4590491083e260820e87e303bc32c413d800a04f20e0c1b503810fb610c873c828f11f40a343b188b2158a1c9c16907250e862388faa86eb184c6b1437389e622b21b7c6fd113503163d980c510b50926231851f12d508be098814107690826471820911c2392443a420990ea238c104822f071e01a2117c38f0ee2039c3eb8355041202d447390b11ebe1824466420986ee08bc3eb837911c6236410482e90a1108be07388e284131dc405a88e70482404c46941c38e561422066c0cd1fd1052e11781e1029506ce39781e680f712b451c406d80da01ec0a5416387b6215209acced07e23a6a094c6070dd6171a087c3a321360dca06ac16306de147428f8c2a80d711fc2bd874f0e0611ac104828480d301a409a837500d6331c1d083ab079e33d41e28195076218e4094862b035e38bc614406b826a0dd40db8d0b00d604d40d58c2900d20a6c68781b71a160904124819506ea2d5c50e830306a20d1467a8d0d179633fc03384c9186e258c06a84eb19b206cc0e98515021e31ec6598e07038609c4381424980d2092414d841303b20fd2124d09f00d20c6c1818135032a0dd4663812904920e821cec47f0af504d61ce831b19d201a41e08134873b0dd46858e6100d509261e283aa826b2a9468740d189021fca034c06901a20c6c20540d180d2343c68383751a1604d4035846f1fb60c0c6148cf51a1a03445e581d9043e3362068c513043e33640e9824918f501a6683837516ae01a466383b7076633a4684831b06a20d1406883031796343467f812919ea019c1ce8fa30c7643a2034cd07076e) (q (ReplayFast.packedGroup 6 0x2d1a0fec10f038325bc26082da821f3a1c27981dd00b6028c0878005004201040e081fd010607345d48e5303a6132c34081e9194a05ec11e41fd9e3e13cc2bc896f00b600ec4b3849103d63bcc37c81d310fe07de82c821d1b1507061ab835d1c5a1884743857912de024c01d830f19721242087c4c11c79028e0878b230382300c05180690f023012052cf230149043e1888069014607041728051021e017c0da8bdd035a070477890411fca21944e782e11cbe1dca087c0690382300c08781a5034e00ac5ee81b1164507060e0805b180d07061e080a282f706ac11640fd9de22192051cbef01fa0c0c5fb831d1646016c6018c0501462f7434186410db2410c03440a381fa016c6018c0508da2fbc010831d1646028c1d78795176903f60518bef063a2c8c603831b06062fdc07e8c07180611bc3b98e7e81fb30146018bef1fb601a45da83bf01fa30041a28bfa812f41fc05e879280a30ca41ee805d07c2000c0288ef103820afc0bd809720c61a7c018409782de3c1430f82cb012e0fe40ec835706ba108c19a833b08661dea0bdc3e106520afc02e800300a207047788195013205ec0fe81f71abd07f600181950ade111c36b86871ca505ee2b78dbf1bae07f463184870da200a46fc8fc902f6328c0ee81d3144907f66df8e711bad02661f081fd0132330454c832881330ca40018ef1065201741ee809900620ca4001805d1ec2418c1308f05103907f6194805d07c2000c12081fd19ca33bc19483e1048a000c7788003032a20746ba8cf11dfa088c1d4424587c20ca412282bf1845091619483e1000606d415f824484a720746ba8efd02fe418a122c05d000630ec0fecef103ef000c40e8d751dfa03bc83140ff8fde03fc4034199939e0a9472a81db026607ac00f83af1f2903be0b6816f02fe03ba09cc93d042a19c409c419788be124c486417992b202220bbc325075903de1af8af881472c34020c041061e0266284817717de02646d380a31b4e11b46d440a381ee06540ee8069014635340cb81d31b5232642508179017631440d68b90832f0ac46a641779b4e026407b82cd1b5211b40ee80a281ef01040348311020e069c5c840a3836a06ac5c88a8b18a102660348da902ee06546d3809901ee0af4051825f036a06ac5c88c51032e32640ea8bef01761ec20cbc1f7037a197a051c0691a9a065c0518b9101760b145f740a39a9a0e9413a8a7907120b2c16480a31fc9065e78280990f8903de0bb80691b4e026407b8d7303b2074c5f78c99032e353413a8b9101761fdc127906307c241920cbc1b503562e441298c5081ef05dc0348da71b5211b410c8d4d036a06ac62880f703aa32640de84cb03be1b6c479829509bd03de5c88da71b5211b45f780bb01ed05de02083a300e700ac083404180d201040fe80731b4e142408381a7030a0e945c8407383fa05dc0cc8099008201a456e819700b636ac5c882210a762a1c03989ce833301a404c804103fa05dc110800b80162284413419780d2010404c81fd02ee0884001819715e62b747648a870a7636aa0bbc24503fa165c13f8d9b048a0c9c5c880270b2e36a40fe804100d2088c0e68d350386074c6288bef193206640ef8176848b0c9c01d81fd00823b9c0028e3d03fb3bc41438069008202640fe8244850f091414381b51a990a1e122804104ea0a1c120824507120b2c1648fe50bd204c4829428780be091213ac069074a06e40ec81d318a236a46d38bef02f23262122c329036e353402d821d1b5501060ee80411b5209140db81b50356369c5c88c3718a109160208245181e2e42122c069048a369c2848274848b0104039c05b1b561cac5f78da9042e087c6968d73045a074c1228c988083010414383291a9a08740398daa850f010400e82871c7a043a143c01d1a9a0a1c03442cd9a9a0b160ec82b1843235ca143c1a51c7a369a087c509020d01067b081dd1b3601a40ca816d02de0a1c0d781b918a206745c880251f321954329863f0cb601040ea83e903ce19f40f4810f0276206a020c06917de02ec02042879b3607746d38487032a01a419481ad18a23e646fc86d100f236a213ac1a7020d094e05d8a64848b31440128069017606644438ff50cb908f670389e3042e321211cc91304a6235a0aac21d02a907ee158890a83af002471e4139908a03b610a841281cf312410f8c6481730d8c0f440a38bd2416a049c1b704dd02361828b8080e3419c8328ef920d1016e2c6854b0b1a016c0398aa506420c9c038830f13c211e404681af036e05b404984630b76147c11c80b5139e0f8c6f887a3048a106c2d981d91ad5024e2e283cb00323a5c477408d866e12f2038c08d013a0244038832706422a9418d807309820c3c2c681af14ba118c28d851f01261e1421e841f06a60cf43d283fe8127118c28d851f0f0a10f420f874906a502360388321063616341ae8e5d03b501de72e80a280e30c8418d807103aa0d5a038c0710b1a1a8c7e54071864e0c84552831b00e60c3c23c808d06ba0d4c231851b0a3e01c40eb8af9067a0ffc04e813902763d144d740739a0212b418d83270b1a024c231851f00e603b43ab82ec80e7163405c830f064201dc10780930a3e0c6c039835306ba0b140eb80e715f101de04984630a3e0c3c190831b00e60c9c0fd835306ba08f419a827509e2) (ReplayFast.packedGroup 6 0x3a401b83d7061e12dc037874106e60f54062882900a60d4c08a8796818b06344268165065e0d6c7798112813b0c6c193803b07ae0c3c25b84ad00de38644a98ac30cda14a42d884ed0a16188c19d86ad10520d4c22181650649025618d832700760f5c18783db096e12b426083d900de025470c8ac30cda13b428586230f3d0256082818d0af20312037c5091de20ba403783db1de20b8c04a820f1546074c0e640958852016c12089b301d6118c25b806f07b60b7c77883df05c613c4425809507560be404e81cd0d3e0d7414684051d36081c71d887112be0e42075c4b700f60c3c19b409584d2080c425406f84021422036c4b7095a0794260859704de188c1e8850b09da19b42778e1121621d04163857904fe016c18d830f023a2a4c07883b101d61214036813b00de025208ec3e3070e04721e8c597039907962cb831b061e130413f8ac307c6130413786230a1613b4708810f108234ca036c357087e01b43a583f703c905360a6828683f707ec21983cb12fe0f4215ac87d11620ad444142538eb2094a23bc7590c050db63ac836c83f71d640fd40718eb201c2062c7590189081e3ac8206823b1d6408e446f8eb21fea235c7590b45119e3ac907088cb1d6457044618eb2351a22fc7591649116e3ac850c88131d6420444498eb21f22148c759052111163ac891288871d643b0443d8eb229fa219c7591e6510963ac8a8680631d6401844218eb21cfa20fc7590de5100e3ac842487ff1d6444c43fb8eb22b721fcc75911ad0c063ac830087eb1d6456443e78eb23c4a110c75904410f463ac8900879b1d6483143cb8eb241921ddc759126505963ac8164875b1d643d843a98eb21f6a1cec7590f950e663ac87b687231d643e843858eb21fba1bfc7590fd90dee3ac87ce86e31d643d443638eb21ee21a1c7590fc90cce3ac87dc860b1d643ef42ff8eb21ed2177c75910150bb63ac880285c31d6440442db8eb21fda167c7590fc50b363ac87d8858b1d643f342b18eb21f1214ac7590f450a1e3ac87c284eb1d64407424f8eb21fa2122c759102108963ac87e084271d643d541df8eb21fd20dec7590ff105f63ac880c82ef01740d4806a81ef23a4753859481a71e2c6b280d302ed033e30d86728153308c6728ce7192e26b2035cb8d0152017423680f716fe033c58e806b067e2e0c71086e10c92274207bc17d048a01ac22180cf163a0d045c18067171a03dc729417d8152017423880cf163a01ac09283410f5a2e0a07bc4c90d021a1434586df06662bc41f28818819f01ac1a7834d17120ef45bf40a9864201aa040c5291d0101ae040806b16ca016c054408180ba033c5c68081169e11b40d58b33032a01ac5c28ee10da21b5c36c86d5037a1a9c33286df168a2bb40ea8b83072e07e41bf81dd01ed033e040805d02fa2dfc0678b8c82fb2e340358b6516d605f41098b8e82fb0174236802116d602040ca8303170227f436a86df0a12387c2718aed168a16e45c1854b21a6249403e8389079a3bf2014c225005205f2040ce6101022d3c28481de81032e345bf805d0742112c26582d3168a075458e835d010200aa064c68507421b7c22584e30a722122035c06b00ba2e340648b7f019e2d3c28481070dc605ec01540cf9ca61a1436f81951e420b4a064ce611de20654035805d171a0c0c0648b81171e0efc7df8b89099227e2064c51f1e2e04dc046c3e1016a2072035c05b1d2601ac5c68b8506a22c741cb83451706385c1b0808c80d72e241228b7f00422d3c0358b8701920d1c5c183e70e5606bc59981d5019e2d12064c47d024a03241cb84210f8901ae294824516fe01ac1ac812501920e5c3e281db09b201ea035c0211a662dac035821d171d01ae068839d0e9e01ac3694245877a2e22121c24d049e08220d8c5390aae2ad207fc34516e10206040805d03621e040bd8b6501fe0edc14d8b8681ff01743c080a9842e2e3a040c08102f629cc4be408180ba288c0bd86850dbe101404080a90656090c1a080690a120e5c0648b0707421d9407f84c706be0fd2121c3ef076e336a054c05d14461a2466b864b13a1017612282431af23654054864b04ea2fac02e83411b06019c66f8fc306462e2a13ac05d069e09166c78243077a35e2121c31500b908e6033863113010176284805c83bf1b8c083405d80ba36240ef831d1716091466f80c30f62023c3e241df9b2a09d41228d451b12017466f850903be000c18883e11ee208841ef8f610471077e66f8d7904ea06b462582431922076c0ef86571b060d241de8d8e8487337c2848275035a05bc00e82451a8a362402e81d517d60d5c38f80bf00fa2abc12187e884eb36246bc8475048a2e2c66f86e30186392a122cd95048a2fac13a8d7903aa2a346484275848a2fac6c4831d1cc23f6c5c5819519be075462580c31922198c1818d7e848b36541228d97160a2e2c13a8d7908ea0b9c34480431b1109d66c482451b2e2c145c580bd010201747308429032a337c13a83451b06019c0af4275824a1f12122cd950102017412283c11af20c742148b8b19be0e5c3d78d83068a04944e3424588e6365202ec05d1a4a2e2a11ec6150e2508b61ef9023000507f61e08fde821f007c6994105820a3bc40e141058a12043c4b780a3097e07f469a8083085201045d484cb00d207340e98c19020a)))) (q (q (ReplayFast.packedGroup 6 0x68c04e4075871e0544037803b064e1c840368ed30f2e016c6b2406d871e1d0402d80c500764204029807504363a6a01dc38f00da00ec1c78579038100ee25f908104de109c01d838f097e058c1c7815100de4204881822d12ae014c02d8524807712fc840879e801b42047308771007639bc059800c807739bc0068527022d00361c78509071e18d401d8187001a0b0c74289cc830f01bc25f8ffc805b04742248d43081a38ec01641658a7a08541564163801a0f8a0a8c8951cdd0406244830c81e7132c46d4079997a3942016c91d122a06f200ec0ff010e05446aa8cc1003a322401681ad037230ec6a9848902c500b66608041003a3224001800b00a60c447618d4b05ae25bc6a98509090e0f7c1dd846d085a30ec1c9853114e6355a00ec04103aa03cc6608d5517b602fc61d801d03a6350401681b91aa6122403c8d370dad00b61ab807d0006014c02785c502023dc434f81c5005a107a079c1d5003a00bc0d682bf1ffe330402983570e3e0c440f08ab301e5058e0e5807882a30c8c04340ff863a021a06cc5f3120a10040884087810e2db406c831516e5036607f81d301b103fe5a1808716da03fc5b881510dc219247c48347163505465bd815116fa016c5838b7881ff036407f8377065610ba0a8cb7b01fe1a945bb40d982c6054407f837706b203640ea8b4281b32dec07f8b7700d605445b8805b16f211b42e182730e5a1c345b1827116ea036454b415180d603fc5bb808716da2dec1bb834702a22c6a0b1c06b043e2df207fc08716da03fc0438b6d02c60d4458d8b7b00b62de4236837702c9058e0b1808716da2dec5be847306ee2c6c1a28b7102cb16cc3d74163810e0d445b6408796f60b9404382e502c62df410f81d900d5058e5b68163077a2dda0b1c05b06922dc42648b7907422db2043cb1b16da11d41e083b7077a2df45ba8b7700b614745bc82e70d021a24315868b0c96058c1e283cf16de121c17980018002021a0b1c3a71f4e0f9465f8b7082a316cc63a413589ea136a055c29f0b5602aa070c08d0c26175c35f8374819f02d404680e10ed2033c130825d1f5216ac28c902b04ca1d8c0d58135108600c434f8467206a25f209ac0cf01c2023412e85190ed20f642d4831502710386067808d01c1033e005808d07b21da47308134811b150c2a2808d09de062c067414d82ee299a014c19f005104f61c1836a8237115c08d400f801e04f20a5c80500a5004e00981a080f3127403c413f801611aa095c03d0f7d046e2318336820b0e3c082411787c200dc0a683df02a60f6c0db826900a60394190831b061e3d840958105039a38b404f829d06ba0d5c2fd81171f4e0fbc09f4117822e101402981dd016a016c120895f052221c4115814b15be020c03d84c720fe046c5d48e6b072904ae13480b50c4e23a40a8872b08fa425484583d3025505460098b68829b016c0db8e611c7a020c00483db19da3a6c10d8991029a24e42c3414d9a0a085c658413b84ba03ba094c60f0c22252a08ec151029a08d208ac3191501044e2b48009002605c40c386bc81e30c441918f6081d3146c08c409d80a602740e28703001603a4083857910ee0aac72f8e61127903a604e8053038a072400580e901e213cc281831700f503c60a481d7041903a67378106813b014c00581071da61c1404e817b071e04cc5698509064e259c3cf85b30731027608381c3071e041a02acf1d06ca3f445fa405380aa39bc029810703e20ac40748055020e00ac00580f104da08ac04e8003012a014c0f88221016a1c742128293070903c6083822101d2095c02a8c6900550156078810701e2015402981f1056103c6074809d0016073202ac0e9013a002c0e680e9013a002c11088e902ae043c02a81da81d3014c07481f1020e39bc075c05301d207c40e0810681d303ac08980e903820882075c0eb07ea070407440eb813a03c2074c0e901d60e44089cf05073103ae04e80eb01e3281478282b081d739bc1fa40e9857a39bc11040c5864e0c2a029c053018a0704005809d00a60734062ce6f00a7014c04e82211cb203144d28304818b20b41128221013a2bcc2128f7104ae090400583fb029e3e84475405380a6041c293882080a703a445d839d0442031402940e987be2082062c37900de22e204ec00b018a03a40758771016a0a7407881ef03e211bc1bf81bd12fe0b1404e81630e0d027606280f103de03a407587710602027406280f103de03a40758771001607c40de8557016a11bc14e837f04a2167c29d828d07be027c0948405202a1022078c0eb016a03a43b880c5051a002c724820701e207d41aa846f04a2178a078c0e901d61dc414e8e49040e02d4005833306860ea484882ce81d7031407581f103ea03a443c8527102903ae07480c506c607bc1b68527052903a6062822105461a4415840c5820e002c10480eb0a4e03c405a829d07be03a40628207022642441c8411381d6149c07880b501d20a74062859f001608241ef8207051a12a2078c86910de07cc1cc40eb88421dc4409406f871601ba074c8d5118207cc16640c5919222dc0f9837a800f001c699400b818a002c1f083e7018b0e3c526409d842607c4415409580d6069c02e405384421184082403788fa0f22006c31b064e00ec26084ad07b6025404e8191001a06342bc8a41109a) (q (ReplayFast.packedGroup 6 0x7641088bd30002334472986811c0e00445b081d300022f4c729868105aa320c1418b00809300b40158d1f003e33cc0bd898b19a207640d48bd300022d8472983a50d02074c0ee8e07212500b6000801f08fa25bc01687f317a62d846798e530d12192c1908f8f00d100b64b78b61003e33cc0ca81af186200944ae8000803f007c18f8b61004239846998195035e00344c58cd118622f4c0e98211004a320c156802d067e01a4095899a805b11ec18f8b610002320c2658c31004a059c5e980611a0a38c416c8d1704721cdc3ba834b0255007e68f831d1cc22d840ca800d062a04ac0008d111ff60c0c67e401182f60e940e981dd13c6349c641400f92fa0f0c209400d813e001c00680110902075400f81d90122015c06780670a9a147428f800f075e1e14016400f800e43ac233881d001e1714024406781a2004202bc011003e3de40038011026e0764048800d03aa007c869854b0a3a0e24233881d001e1714132804980be3a5c3d3402d8296119c30c80a4801b0764008806d019e12042a6851d0a3e00341a88067042a32b2006c01f0022120403681d9019e153428e851b00de147c7bc81d5001a02d4024802d00ae33741d98cda80af001c44088a500ad01be20a815d129901b6024801103aa007c0ec806d00de027c2118fb110fe06fc7bc406f802201b41a8806f000207540ec8cd3114e016c1d0805c80db01bc00881370092000424081d5003e0764036831d013e0d340398cdd114e0ecc66d805b05360c0c02e814d1f7e3352039c00700d2015c2e1811108060bdc058878680df00441a3834900db0da44a64067995e0edc65a4057842a32da006c0cf09020032024c011090207641ee83d7009227cc4e44049809200444a680230a95012600883df06a2076472c848107ba012402a8ae50836265a02ac007208101261ee82988023015c1ef8007013e015c00881d5003e07640338049073e33b40938347069a0c0c10d806908060d7c09080b101b20152024c1d903aa004404f80670092015c00f835108463a6c1f980071d362bf44a1887f14f23dc43888e3d02e203d422a884d00e5019e00381d90022015c04f81d515e61e4457e8b371d35015e04f803680ab294c3674049850a3a6c1a88126808f0594442403f80821d4c0fe4011800e027c40e801100a6027c0ea81d90fe6115422c803b06ca015475e87110bd6437201dc029000e223c0fa82b08053001c0834011800e0f8404f81d5003e076453c80111a6606ac01c81e91f2a40cc02e8029005f001c4a840299b3232542168c4e8023001c02f81d914f2027c74b872108ce027c01481d503b207ac2f98f95051221fc0fb834d069e0042014c09f000e076401d8e59005e0e240ea802902963b0c1ff4029800e076401d8e59005e05bc1bb81d5003e00fc1ff804700520c0c0904029805200ba023c42306920df417b80ad0b62042c09a8468807f076401d802f02de007c2ee82a921d609f452d861906a2099c69981ab04aa117421882bb027100ee0ea809f0072001c761881d07be0ffa01cc00708cd00be04f800703b2075401d8053007e011c09f81dd003e02440178f411b32325473081151afa0d2432b8d86805f00ec1428e61000e014c0a1800b005e07a40bd8103019a3592017c0070016014c1bb85f3212a3d3c49a810d020e061401c802f0651011e0ec8722807f001c0ea80531d860fe422281f5013e0ac201dc00700a63b0c0058e5906ca2fd40cc83f90776117c0a3817b00ae0ab410a8094806f001c40e401183b2004408a402d8712152c30c8d6a8053001c0ea801f03b20ddc13d8115128600a400883891e960f8c1e7809107fa3f943c58d33018100460ec85dd03aa0042014c1150bba29e4008d0b504510036732854c8003003400080831a3900060088d1b002225dc0148cf105ce1a0401682d5001a2d7c0008195030a00fc068817b17a20a0465d83bd02d6346431480670682340a000c011005233c45af80011a5630ba000c00d002225dc0148cf105ce1a24325864116be14145e88001008d00b6006802d02f632ec01b8bd103b208546704037802205e4678402d802225dc014849d19e22d7c617802b1fb1004600680111a4200b41dc8d14805b00a45af830319f600340418d1d1cc206547ed8c2f1f4618e46fc86c3044600446908e31174900360148b5f199e00340d48d1d00b6048a006c02916be333c016800d0d1219047d1804919f60c2414081d904323382016c02d06363472016c02916be0c0c67d8fa30c7218f43158647062a01a44b68d03068e2f441408088805300b418e8028805b017c01b80fb064e0f846678209005a103a01bc03b006e00ac582817b214900ee6678123005b017c7bd40298006065467883271a3a06d40d68ccf185e0c4467d80290caa1a1c006402980521d7c65d82231c620edc68a400d99e20f04690805b1a3a25dc1734007871e14248408e61000e01ec1c78741062600ec1ef800d02a2215a003c32700b6001c11e800d00760f7c0368527023a016c12084bf093a04141c7806f02a20f4418d83db051a0d743c6907f0f2600b405e81df02fa0bb40d882ee800f118c036806f00ea001c19e4075871e05448408e6106ad01b618d803b071e0c9c390805b02a20d5c25684b7001a01bc840806d1c5a3b4c30a87971d322b7c03a8e9b20fe) (ReplayFast.packedGroup 6 0x2c5a04bc04500da02cc0ca838d07ba000c0ee8023086e025c2a580b1070207e433286a8812f0e34006809681e3000c022838d0652003475d81cf033a2bda022c00307ae00341c6806d00b60c6c1878f61008a025e1ef80f1052901161b78097077a2524022835681f70b4407d85b280db02cc1c6800d07ba0f7c0018023020e03f403685390a962b3a07dcdf102fe06ea078c41d06b902ce1c6800d07be39841ae841d006d02c60218056813f11f40a8407384860192037c417013d019603983e100ca0f6c0394065817a02d4059806f0aae02f407880b1018a053c032807318b6054c120811100064302078c3df00e502b65458ee11fe62c82052c0a500de10ec05640a98a7a14fc4a740a1823a22344488ef9111500fe08c84db0ef5005e089810d006e00fc09e8f910e06028420b80168143046c2b7853d086e00fc08381150d821bb407880a9027a3e4438185b50ad6043c71984e90c1a404419580a101f5046e17a811b02a904f629e81070ade152c1568165042204f20aac53d020e045436086ed01e202a401f856f0a963e444a98165048204f62f1806c8237105c09e403f8ade152c30684370a7a00fc054824704ee1bc4362811505fe0a54206897f1f4210e41b8845b06ee00c400b860505ea0d243504115829e3b44036403f958641e400182f506060c3c018803e822715bc21b83e2821b02d401b40f1848e09da065c0030375027e04f90148193071402c40b9852e29e204cc3890015021e001808680fb0a94067407992f200943ce4059801a076a011c38d004501060e98c728047008c20d804080a314f4048404f821a0a2a01eca75021a0aaa019c0cb017100760aa801080070c8c18e8003001a0d5a001c033003a065400183db064e2ab418e82b900790106006835c807b00f40228ced0f1606942c5403d9aca3a6c0d28934806700740ca8003009e0c9c0158aad06220c8c4f080f100661c940c7845502250076006802900b2017c556831106460c74193803d0082014400e81ad02de026402a81151e0a0b440bc89e102362aba028c041063a0c8c1ab835d0052016402f8aad06220c9c0d6807d035a03245f18bcf17f22edc028805500f20452064c18b00022f940288055022a0b4465c407d80fa2af43ae818b18b901f60b78357019200046668a8d175231fc26381d300fa2abc09a83890229032605f810680f33c141688223078e0d7c0bc4041863a0c8c1ab802900b2017c5568311064e01040348051035a05bc03c8dd71abe2a345d481151942131c03e8aae80f3292c16940678ba2148a022c3ef1f4e26442318226808701a40008043008a11b40338b51001a3f6c1818b19005624b40808b5312c21b540ff8b410dbe2d540e984e3068a01ac2e18b5a80cf0004034804508da010c03381950056398419483a3001a2f141b7807918ee074c0e28cd3020a0a4c3dd4067801a00040348029035603240348001005206ac181810113421b5436f86d70c7e41bc2368e2109c2138c22784510b720e4c4cb818d068a019c1cf85bd03a6320a0c6cd0517921e6461340c9984608cc5e24045808601a45ae8cef001a3f6c220802b185a34fc01280450c7a191c7c740438086000423a8069001a00a40d580c903172ea422582d281932d745e789dd1859010e064800100d2394c34286df0d12138c2dc818b132e010c5b0418b801a265c5e940c98a5a00ac0bd89e5000203247294007800e0ad20c3c00703f504a60038128830b001c364417d800e094a0bcc00707fd01c6003807082e7001c8194171800e396a0b5c007127d033600380cc828f001c0a34163800e119203fc00700fd0576003844482a3001c5cd4149800e101a018c0070061050e00384d6827f001c0a44135800e3bf2096c00711d104ae0039094824f001c1e64123800e40d2090c007079504560038fe48223001c125410f800e189a083c0070759041600383848207001c47940ff800e20b207dc007109d03de003886481eb001c45440f3800e241a06cc00710bd034e00388f881a3001c17040c5800e0b6a060c007056102f6003888e8167001c48f40b1800e246a056c007121502a60038834814b001c48c409d800e23f2048c00704e90226003824e8107001c1224081800e244203dc00711f501d6003887a80e7001c423406f800e245a036c00710cd0196003892080c3001c47f401b80ca03ca009c01b02363d8417b801280af015c0008d11063a01845b08cd103520c0c2058cfc80cf28040224061862a01a402b80011a220c0c18e83bf00c2330c67c8b530ae206a41a88447178e1b5c05e875480c30c74000848700c203fc5ad8571068a0d4424f8b5516321b441b0898480c30c7400080610352332c0068345178227dc662406188163fec73483511995015e4938ccc8093087c008402d805a012402b81af02e63a6a02bc02d0092262c71e800900ae3a6c1ec808080af001c71e800908fa05240a386c90416083424780f71dd60a5c09881410f3e034a024c02d021e020c0bd8049002211cc676830f1d3610ac1e08537152202a2024c011043e074c57e402d8022003c2c3815503a6020c10b8a8d18e1007e2448df9025a1b0c0cd8cea8023007c01680110092262c007817b1862347c55e8cf28093074c641801f19e62a340004011803e33cc0168d1f08e200ac024800f055a))) (q (q (ReplayFast.packedGroup 6 0x1640268037024a0d1400980310146039c25d80250176191202acfdb0042120c006825d04820a340e98037053a049c08a8191027a047c157810b00a31014056404d872e041a025c3e1002900be3e08084802b005402a802f002a0904039805f0e42012c03f804d0071012e00a8073048205bc02082490199010610e8010805f0054120807301de033200ac041002a049c0258015008200dc05a800d00060114017404b802a09bc0b6816f216609ac020804b00b2049c08180ff019601140c583e315860bf417d8019040611a2025c1d3024e012a020c05100023334236801500ba330417386850dbe2bac2a584810a9a16e428f8a69008208da02ec057021a152a028c051016a005401b4051802a09bc8598003032a09ac11180670002152c68880110092010c18480350782000c66981d300a100d602e81d3006901b629e881e80cf000c031c315008501460808b5119ca308c3b58c7705ae059c0848651099614cc229403599de2a3463f401580ea02d4037808f002a39d40b6816f00063a5c02885110a3e147406d803500b200e40c6403580a2000c047816f002a144428f8e970a3a036c063824907b601d40378e75010e05b40ca800d03a63974033814b022200d400c806d00c60ecc0af8bde80a30054001806f001a014405c8075001a023c05a806f000600e4055801501de01441ed872100460a340e9808101e901d6001806f002a00341ef802f805e01c62d9808301920312017c54b010e0c24017809680a3021c18a83030b66014404b406f802a00345e08ccf199a11b4047816f00ea249428885b90a3e08dc0e9885d18e50056047816d02de096c0d583db002a01c403780b500f20a6c6ae807b007202d4059407b83a6019c0a5819680f301bc05a8071002a000c047800d00720514054808f035601bc05a801500720f7c1ed825b02de0a340e98113027a2414202811d017a04a471d82c102d6037c079406f80e2005407c808f0356096c0b6800d00f2422c0c381810306066403782b7015e0c0c5b4406f811e06ac00a825b001a03e41ef807100f2422c0c3818107b60a340e98115023e1014037817100f638ec0ae4079801a000c0b98039028a0aac0504071802a0f7c1ed808f035605b40b78003032a00341bb8315014a02d408e8071028a030414d8d5d032e074c03c40c187be023c0d5800307b60ddc00a80a5016a04740388145062a096c0ca800d00f20ddc05a811d00e20034001828d03a6044c040c905080a030405e895f1c760e6c0b580f30cde0202052c31506120ddc00a80f907be0f6c047825b02da0034068908b030e02bc36686ff051a1014037807b82e201ec0a78331014903460d58195001a000c0b98039028a0aac0354015811e06ac001819500860c2418a8015016a249406840158006010c1bb83df07b6034c296801481a7000c02183150612023c0d5819501a300442088e9b0a7a040410d8deb0b0d02ce0068003028a02a609180a1872e030203cc12300d701ac02e807917662164623408f801a000c05080a91d0a054c04783072116050407180e509fe074c72e819b00a60072054c0a1001a0f7c730803b010e333c6668bc101a63304236819300d10286032800301420f7c05a8925015202cc0b180c9a0260342054c043009200441bb867b0151028600180a10076010a050c3df0076034a048c34118f101c6090853d00e1005600a8091014101860648060813f027c0304045808a018205bc0b700c100ce0198060833706cc03040ab81560182029c1dd00a503ae0ee80ea830f07740c3413b82760182077c0ef00c101c60ee8070828b05140304199833a018201cc1dd007101fe0ee807e82a3054403041978f0a01820c8c3e900c1063e5158060831b283c030414383ba050a0c5c7a100c1012e0258060831325940304183839e0182057c0af00c1060634f8060829707740a5412783ba049a090c1dd024105fe35b8060806b00d4030417986ce01820bac18900c1059656c806082ab0774634413d8cfa018208dc1ed00c104560f38060822707a4030411183020182082c18300c1040e0e4806081ff071c03040f783c6018207ac1eb00c103660ee81d081af05fc0304015802a0282069c06506ee005407a40b9886a086c6b2409d8a9a033c2a74091850e22ac06b889e811703ec09f4085805600a203ecf1d00c100fe226803e800b065403e861f052e390401581310266074c04281eb092a13dc22684811ef2001409b89710321021630f8c6907d602147214089832a005a03ac05715d5005e00b802902b60acc05c88a1054e01d203dc0910112020c4bf810480eb017c003815b0ac9005e03a80171aea00da00bc0d9002e03da03ac62507be3b6c01b406180ea01ec05a806080f703fc1f085b901160f7c03d408b80c2027407f8111011501360a980e5009a4302045c10301160f6c069411180ea0a9c07f410f8b66041a07ec24d00c903ee26180f18016037602d802d863600b205bc279016d032e3c4823e8187123c1178196817f1c843fe40b383ea00a2058c02b019600a2056c0dd1c7620ca04bcd5b1ade05d45f3406d9ab2359c5f089291ad10116036800d0006025c0598045071a0f7c1ee80fb01e206ac34f406d801a000c04b806d016601141c683df07ba03ec02180bf01862ca4593846d032a077418180ad1fb6) (ReplayFast.packedGroup 5 0x1c000898b005205340058087034e0a82000c00700260a3414b800f00a62a7c0008011003a015c01a8d11008200340e98703010e2f046618c7319921ce4013848702d2006a007c013000e00dc0ad8e970e424304720816503a61cba005c21902ed001e0098007054e056405a8d75054601642a5800b001e014c001800d190e05b4385802f1165003e15181571d46003c00686050e16036423183b48017004c0038d75016a152c4ec85eb02ae0a8c15381750016000c006870b0d9a046c0b6817b003e00a2005c00f001a05ec385811a800f004c0058007006e004c12b801702aa00aa003c013002a001c005807d006e0264006800304ae2bcc13180190412431c3058f5708790066001802b012a05ec0234007802a004c03e82a5000e002e12f8036800f00dc12b800b000d0056009801504be09541308003035605bc0b68199004a008c1528e55004204bc0988133013a23bc00c802f87e20f8a012c0150026097c130854b00da004200ac0010026000c7308025002a00a4194802b0b2205ec0088ced001e161c29f83410df6074c63c40258026009457982a50c3200a413680591ad600ac115823101ee0bc400740259cc2000c000854b0022431c015817b001e161c0e98ced0a7e1bec0488042804318641528a5b20d610c4007401f81da025200ac26104b200ba009c0210096049c00a8025011a0084005804b003e02c4009811101ae05b4869813701d214741ee83d905ba03dc02c804f051a00f4018813500a2029a018c4170831009600a80210016007c001816d002605bc1ee8119089a0f6402580b1024e0444082817f02f204d46b2878b006e38c42028417040a0fb405640218096007c0098015004202340068481112628bc2a7855d01d214742c48ae5004a05b409a80b10026005409d8a7d0672050a012c0fd0051008600f801300822baa00fc015003e002c12e801300960f641ee810d0356003400181950482049c0a28021051e01aa010c127001a0a340e982ab022a047c20284170159007e00a85910006012c00a801100920f74021830906ee007c0868020803f00040098049006a00444988003002a15bc01585170202074c2528deb0da22d446118c77003e161a010c2410356019433d853f10c5004e02580150026000c1ee8315001a0084067804d043201c2010c0150026012c0108483062a0f7400181d3004a184c070808d068a00fa012c00d016201c40be800a80430034181831507ba000c02b8069011a11fc2bf8a2f05d601c401889e101aa29f41a2833514de11dc0a489488027012c00a8e61032a000c006848300423f6c1ec859100c60f7418a830300aa)) (q (ReplayFast.packedGroup 3 0x14003831b00b602e2004cdf1024e02da003c00703a600240b6800101f6051c23e800b061e049c022818f07c5002e00381d3001205b4000800501f6051c390830f022a02fc01c80b5053a0cb40c340098002001407d80eb013d001e00080fb063601dc0164005800203ec002800100b60c6c0db847d1c7a04ac0a380dd025a04fc02981510012062403e81d3041a251413683db1d0204e2002c001000a045c0db80f10125001600081b7000200ec06e40018026001c7828003000e02c40008089002500060038013139e00040028ebf05920b2c4e281310bd204dc11d8eb51ef100160038013139e00a4002854a8003) (ReplayFast.packedGroup 2 0xc02d80008007000c04480050002000c07d802d01d6051c01940038006000402d8001000a03ec23e800d000e002c0168435001e0024190810e801f000400280fb0116061407580610185002e0008005000e003423e80fb028e016400580fb06360c8410c83970e3e026c0b0400b8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24040 : (runProg 6 (evenMask 217) (s24040,get4 s24040 0) p24040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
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
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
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
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h26 h42 h56 h82 h86 h88 h90 h100 h102 h106 h108 h118
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u9 := (R u42 (R u26 (R u10 Z469 10) 26) 42)
  have u12 := (R u42 (R u26 (R u10 Z475 10) 26) 42)
  have u14 := (R u42 (R u26 (R u10 Z478 10) 26) 42)
  have u2 := (R u42 (R u26 (R u10 Z479 10) 26) 42)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s24040 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4880 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1274,Z6323,Z1274,Z1274⟩,⟨Z2345,Z7018,Z2345,Z2345⟩,(R u127 Z3261 127)⟩,⟨⟨Z247,(R Z5134 u14 14),Z247,Z247⟩,⟨Z1491,Z6534,Z1491,Z1491⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7409 u88 88) u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3632⟩,⟨⟨(R u79 Z645 79),(R Z5605 u56 56),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1845 100),Z6692,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2891,(R Z7542 u88 88),Z2891,Z2891⟩,Z3878⟩,⟨⟨Z949,Z6018,Z949,Z949⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),Z6830,(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨Z3101,Z7706,Z3101,Z3101⟩,Z4636⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4922 u12 12),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u26 (R Z1310 u18 18) 26),(R Z6375 u88 88),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R u102 Z2394 102),(R Z7309 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5180 u14 14) u56 56),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1536,Z6567,Z1536,Z1536⟩,⟨(R Z2669 u56 56),Z7471,(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3689⟩,⟨⟨(R Z720 u74 74),(R Z5751 u56 56),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6722,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u113 Z2952 113),(R (R Z7566 u88 88) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4048⟩,⟨⟨Z980,Z6066,Z980,Z980⟩,⟨Z2122,Z6871,Z2122,Z2122⟩,⟨(R u63 Z3136 63),Z7741,(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4732⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),(R Z5006 u12 12),(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,⟨Z1394,Z6408,Z1394,Z1394⟩,⟨(R Z2479 u44 44),Z7340,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3359⟩,⟨⟨Z371,Z5221,Z371,Z371⟩,⟨Z1629,Z6600,Z1629,Z1629⟩,⟨(R u100 Z2692 100),(R Z7502 u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3760⟩,⟨⟨(R u79 Z751 79),Z5858,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1952 102),(R Z6779 u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u42 (R u26 Z2985 26) 42),Z7633,(R u42 (R u26 Z2985 26) 42),(R u42 (R u26 Z2985 26) 42)⟩,(R Z4168 u14 14)⟩,⟨⟨(R Z1046 u22 22),Z6098,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 (R u10 Z2156 10) 42),(R Z6947 u88 88),(R u42 (R u10 Z2156 10) 42),(R u42 (R u10 Z2156 10) 42)⟩,⟨Z3196,Z7786,Z3196,Z3196⟩,(R Z4763 u14 14)⟩⟩,⟨⟨⟨Z188,(R Z5052 u12 12),Z188,Z188⟩,⟨Z1438,Z6459,Z1438,Z1438⟩,⟨(R u113 Z2532 113),Z7380,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3546⟩,⟨⟨(R u79 Z539 79),Z5308,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6640,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z7520 u88 88) u118 118),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3816⟩,⟨⟨(R u79 Z793 79),Z5982,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1978,(R Z6805 u88 88),Z1978,Z1978⟩,⟨(R u127 Z3051 127),Z7672,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4468⟩,⟨⟨Z1167,Z6272,Z1167,Z1167⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6978,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3233 63),(R Z7842 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4810 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4898 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6347,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2351,Z7023,Z2351,Z2351⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R (R (R Z273 u2 2) u14 14) u22 22) u38 38),(R Z5140 u14 14),(R (R (R (R Z273 u2 2) u14 14) u22 22) u38 38),(R (R (R (R Z273 u2 2) u14 14) u22 22) u38 38)⟩,⟨Z1497,Z6539,Z1497,Z1497⟩,⟨(R u49 Z2598 49),Z7424,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3641⟩,⟨⟨(R u79 Z656 79),(R Z5650 u56 56),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6702 u118 118),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7548 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,(R Z3902 u14 14)⟩,⟨⟨Z960,(R Z6023 u118 118),Z960,Z960⟩,⟨(R u102 Z2060 102),Z6835,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u108 Z3109 108),Z7715,(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4676⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4935 u12 12),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1364,(R Z6386 u88 88),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7313 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3317⟩,⟨⟨(R u79 Z335 79),(R (R Z5187 u14 14) u56 56),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u86 Z1546 86),Z6574,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z7488 u118 118),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3696⟩,⟨⟨(R u15 Z727 15),Z5827,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1867 100),(R Z6729 u118 118),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2958 113),Z7581,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4080 u12 12)⟩,⟨⟨Z990,Z6071,Z990,Z990⟩,⟨(R Z2131 u106 106),Z6880,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3153 127),(R Z7752 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4739 u12 12)⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u12 12) u36 36),(R Z5010 u12 12),(R (R (R Z167 u2 2) u12 12) u36 36),(R (R (R Z167 u2 2) u12 12) u36 36)⟩,⟨Z1401,Z6420,Z1401,Z1401⟩,⟨(R u49 Z2510 49),Z7346,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3378⟩,⟨⟨(R Z402 u88 88),Z5247,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1653 u88 88),Z6616,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2706 49),(R Z7506 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3764⟩,⟨⟨(R u79 Z755 79),(R Z5867 u56 56),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1959 102),(R Z6791 u118 118),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z3013 u90 90),Z7642,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4184 u14 14)⟩,⟨⟨(R u86 Z1053 86),Z6242,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2204,(R Z6951 u88 88),Z2204,Z2204⟩,⟨Z3209,(R Z7815 u118 118),Z3209,Z3209⟩,(R Z4767 u14 14)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5058 u14 14),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1442 u90 90),(R Z6486 u118 118),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7387,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3572⟩,⟨⟨(R u79 Z550 79),Z5431,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z6646 u118 118),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2806,(R Z7524 u88 88),Z2806,Z2806⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5991,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2019,Z6817,Z2019,Z2019⟩,⟨(R u127 Z3062 127),(R Z7683 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4496⟩,⟨⟨(R Z1177 u88 88),(R Z6286 u118 118),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2317,Z6985,Z2317,Z2317⟩,(R u127 Z3249 127),(R Z4835 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4902 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 (R u10 Z1291 10) 26),(R Z6354 u88 88),(R u26 (R u10 Z1291 10) 26),(R u26 (R u10 Z1291 10) 26)⟩,⟨(R u102 Z2376 102),(R Z7034 u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z5146 u14 14),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1504,Z6556,Z1504,Z1504⟩,⟨(R u113 Z2623 113),Z7441,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3649⟩,⟨⟨(R u79 Z660 79),(R Z5702 u56 56),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6708,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2912,(R Z7553 u88 88),Z2912,Z2912⟩,Z4004⟩,⟨⟨(R Z967 u81 81),Z6028,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6841,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u108 Z3113 108),(R Z7728 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩,Z4696⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4983 u12 12),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1376,(R (R Z6394 u88 88) u118 118),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7319 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3321⟩,⟨⟨(R u79 Z344 79),(R (R Z5191 u14 14) u56 56),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6587,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2682,(R Z7493 u88 88),Z2682,Z2682⟩,Z3722⟩,⟨⟨(R u79 Z743 79),Z5833,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),Z6767,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u42 Z2968 42),Z7596,(R u42 Z2968 42),(R u42 Z2968 42)⟩,(R (R Z4112 u12 12) u56 56)⟩,⟨⟨Z1004,Z6087,Z1004,Z1004⟩,⟨(R u42 Z2141 42),Z6920,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3164 127),(R Z7757 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4748 u12 12) u56 56)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z5034 u12 12),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u26 Z1409 26),Z6440,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2519 49),Z7355,(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3500⟩,⟨⟨(R u65 Z446 65),(R Z5265 u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1657 u88 88),(R Z6623 u118 118),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2738 113),(R Z7511 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3793⟩,⟨⟨(R u15 Z768 15),(R Z5872 u56 56),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1968 102),(R Z6796 u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7648,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z4252⟩,⟨⟨(R Z1075 u81 81),Z6250,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2218 108),(R (R Z6957 u88 88) u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3216,Z7822,Z3216,Z3216⟩,Z4773⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5069 u14 14),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1447,Z6499,Z1447,Z1447⟩,⟨(R u49 Z2544 49),(R Z7398 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3589⟩,⟨⟨(R u79 Z557 79),Z5460,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1788 u36 36),Z6652,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2840 127),(R (R Z7529 u88 88) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3863⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5998,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2027,Z6821,Z2027,Z2027⟩,⟨Z3086,(R Z7687 u118 118),Z3086,Z3086⟩,Z4524⟩,⟨⟨Z1188,Z6298,Z1188,Z1188⟩,⟨Z2327,Z6995,Z2327,Z2327⟩,(R u127 Z3253 127),Z4853⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4916 u12 12) u14 14),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u26 (R u10 Z1300 10) 26),(R Z6366 u88 88),(R u26 (R u10 Z1300 10) 26),(R u26 (R u10 Z1300 10) 26)⟩,⟨Z2384,Z7300,Z2384,Z2384⟩,(R u127 Z3294 127)⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z5169 u14 14) u56 56),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1529,(R Z6562 u118 118),Z1529,Z1529⟩,⟨(R u113 Z2636 113),Z7446,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3665⟩,⟨⟨Z712,(R Z5744 u56 56),Z712,Z712⟩,⟨(R u100 Z1857 100),(R Z6717 u88 88),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2940 113),(R (R Z7562 u88 88) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4028⟩,⟨⟨Z976,(R Z6046 u88 88),Z976,Z976⟩,⟨(R u100 Z2075 100),Z6847,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3119,(R Z7732 u118 118),Z3119,Z3119⟩,Z4716⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4991 u12 12),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1389,(R Z6400 u88 88),Z1389,Z1389⟩,⟨(R Z2475 u44 44),Z7332,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3351⟩,⟨⟨Z360,Z5214,Z360,Z360⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6592,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2687 100),(R Z7498 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3742⟩,⟨⟨(R u79 Z747 79),(R Z5854 u56 56),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1901 102),Z6773,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u42 Z2977 42),Z7622,(R u42 Z2977 42),(R u42 Z2977 42)⟩,(R Z4140 u14 14)⟩,⟨⟨(R u82 Z1012 82),Z6092,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u42 (R u10 Z2146 10) 42),(R Z6930 u118 118),(R u42 (R u10 Z2146 10) 42),(R u42 (R u10 Z2146 10) 42)⟩,⟨Z3177,(R Z7766 u118 118),Z3177,Z3177⟩,(R Z4753 u14 14)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5047 u12 12),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1427,Z6450,Z1427,Z1427⟩,⟨(R u113 Z2527 113),Z7361,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3519⟩,⟨⟨(R u65 Z452 65),Z5290,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6628,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),(R Z7515 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3800⟩,⟨⟨(R u79 Z788 79),Z5968,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z6800 u88 88),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u63 Z3025 63),Z7656,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4424⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),Z6264,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6970,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3225 u118 118),Z7831,(R Z3225 u118 118),(R Z3225 u118 118)⟩,Z4783⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5091 u14 14),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1478,Z6520,Z1478,Z1478⟩,⟨(R u113 Z2569 113),(R Z7403 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3616⟩,⟨⟨(R u108 Z610 108),(R Z5496 u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u100 Z1798 100),(R Z6668 u118 118),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2849 127),(R Z7535 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3873⟩,⟨⟨Z939,Z6004,Z939,Z939⟩,⟨Z2039,Z6826,Z2039,Z2039⟩,⟨(R Z3096 u44 44),Z7694,(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4548⟩,⟨⟨(R (R Z1205 u22 22) u56 56),Z6310,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2339,Z7006,Z2339,Z2339⟩,(R u127 Z3257 127),Z4857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4890,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨Z1277,Z6327,Z1277,Z1277⟩,⟨Z2347,Z7019,Z2347,Z2347⟩,(R u127 Z3262 127)⟩,⟨⟨(R (R (R Z268 u2 2) u14 14) u22 22),(R (R Z5135 u14 14) u56 56),(R (R (R Z268 u2 2) u14 14) u22 22),(R (R (R Z268 u2 2) u14 14) u22 22)⟩,⟨Z1494,Z6535,Z1494,Z1494⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7410 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3633⟩,⟨⟨(R u79 Z646 79),Z5606,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6695 u118 118),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2902,(R (R Z7544 u88 88) u118 118),Z2902,Z2902⟩,Z3880⟩,⟨⟨Z950,Z6019,Z950,Z950⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6831,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨Z3106,Z7709,Z3106,Z3106⟩,(R Z4640 u56 56)⟩⟩,⟨⟨⟨Z88,(R Z4924 u12 12),Z88,Z88⟩,⟨Z1341,(R Z6376 u88 88),Z1341,Z1341⟩,⟨(R Z2397 u106 106),(R Z7310 u88 88),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z328 79),(R Z5183 u14 14),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u86 Z1540 86),Z6568,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z7472 u118 118),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3690⟩,⟨⟨Z721,Z5824,Z721,Z721⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6724,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u113 Z2953 113),Z7567,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4052 u12 12) u14 14)⟩,⟨⟨Z987,Z6067,Z987,Z987⟩,⟨Z2125,(R Z6872 u118 118),Z2125,Z2125⟩,⟨(R u63 Z3140 63),Z7747,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4733 u12 12) u14 14)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u12 12) u36 36),(R Z5007 u12 12),(R (R (R Z163 u2 2) u12 12) u36 36),(R (R (R Z163 u2 2) u12 12) u36 36)⟩,⟨(R u26 Z1395 26),Z6410,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u108 Z2491 108),(R Z7341 u118 118),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3372⟩,⟨⟨Z372,Z5236,Z372,Z372⟩,⟨Z1630,Z6602,Z1630,Z1630⟩,⟨(R u100 Z2693 100),(R Z7503 u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3761⟩,⟨⟨(R u79 Z752 79),Z5859,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1954 102),Z6781,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2992,Z7636,Z2992,Z2992⟩,(R Z4172 u14 14)⟩,⟨⟨(R Z1048 u22 22),Z6099,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u42 Z2157 42) u44 44),(R Z6948 u88 88),(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨Z3197,(R Z7796 u118 118),Z3197,Z3197⟩,(R Z4764 u14 14)⟩⟩,⟨⟨⟨Z194,(R Z5053 u12 12),Z194,Z194⟩,⟨Z1439,Z6460,Z1439,Z1439⟩,⟨(R u113 Z2534 113),(R Z7381 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3547⟩,⟨⟨(R u79 Z543 79),(R Z5310 u56 56),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6642,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7521 u88 88),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3817⟩,⟨⟨(R u79 Z794 79),Z5984,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1980,Z6806,Z1980,Z1980⟩,⟨(R u127 Z3056 127),Z7674,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4472⟩,⟨⟨Z1168,Z6280,Z1168,Z1168⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6979,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u63 Z3237 63),Z7850,(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4899,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6348,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u42 Z2354 42),Z7026,(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u63 Z3268 63)⟩,⟨⟨Z275,(R Z5142 u14 14),Z275,Z275⟩,⟨Z1499,Z6543,Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z7431,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3642⟩,⟨⟨(R u79 Z657 79),(R Z5660 u56 56),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1850 100),(R Z6703 u118 118),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7549 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R Z3976 u12 12)⟩,⟨⟨(R Z964 u81 81),(R Z6024 u118 118),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u100 Z2062 100),Z6836,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3110,Z7717,Z3110,Z3110⟩,Z4680⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4955 u12 12),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1369,(R Z6388 u88 88),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7314 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3318⟩,⟨⟨(R u79 Z340 79),(R Z5188 u14 14),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1549 u90 90),Z6575,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2678,(R Z7489 u88 88),Z2678,Z2678⟩,Z3710⟩,⟨⟨(R u15 Z731 15),Z5828,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,Z6730,Z1871,Z1871⟩,⟨Z2961,Z7587,Z2961,Z2961⟩,(R Z4092 u12 12)⟩,⟨⟨(R u82 Z998 82),Z6074,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2133 u106 106),(R Z6881 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3154 127),Z7753,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4740 u12 12)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z5011 u12 12),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1403,Z6424,Z1403,Z1403⟩,⟨(R u49 Z2514 49),Z7350,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3380⟩,⟨⟨(R Z403 u88 88),(R Z5255 u56 56),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1654 u88 88),Z6618,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2707 49),(R Z7508 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3765⟩,⟨⟨(R u79 Z757 79),(R Z5869 u56 56),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1961 102),Z6792,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7643,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R Z4188 u14 14)⟩,⟨⟨(R u86 Z1057 86),Z6244,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2210 u44 44),(R Z6952 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3210,(R Z7817 u118 118),Z3210,Z3210⟩,Z4769⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5060 u14 14),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1443 u90 90),Z6492,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2541,(R Z7395 u118 118),Z2541,Z2541⟩,Z3574⟩,⟨⟨(R u79 Z551 79),(R Z5440 u56 56),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6647 u118 118),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u63 Z2826 63),(R Z7525 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3859⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5992,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2022,Z6818,Z2022,Z2022⟩,⟨(R u127 Z3063 127),Z7684,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4500⟩,⟨⟨(R Z1179 u88 88),Z6290,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2318,Z6989,Z2318,Z2318⟩,(R u127 Z3250 127),Z4836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4904 u12 12) u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1292 26),(R Z6358 u88 88),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2377,Z7035,Z2377,Z2377⟩,(R u127 Z3291 127)⟩,⟨⟨(R u102 Z286 102),(R Z5147 u14 14),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1507 26),Z6558,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2624 113),(R Z7442 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3651⟩,⟨⟨Z669,(R Z5729 u56 56),Z669,Z669⟩,⟨(R u100 Z1854 100),(R Z6711 u118 118),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2920 49),(R Z7554 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4008⟩,⟨⟨(R Z969 u81 81),Z6038,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z2070 102),Z6842,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3115,Z7729,Z3115,Z3115⟩,(R Z4700 u56 56)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4987 u12 12),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1381,(R (R Z6395 u88 88) u118 118),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7320,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3325⟩,⟨⟨(R u79 Z346 79),(R Z5192 u14 14),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6588,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2683 100),(R Z7494 u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3733⟩,⟨⟨(R u79 Z744 79),(R Z5835 u56 56),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),Z6768,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u26 Z2969 26),Z7604,(R u26 Z2969 26),(R u26 Z2969 26)⟩,(R Z4116 u12 12)⟩,⟨⟨Z1005,Z6088,Z1005,Z1005⟩,⟨(R u42 (R u10 Z2143 10) 42),Z6921,(R u42 (R u10 Z2143 10) 42),(R u42 (R u10 Z2143 10) 42)⟩,⟨(R u127 Z3165 127),Z7758,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4749 u12 12)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z5042 u12 12),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1412,(R Z6442 u118 118),Z1412,Z1412⟩,⟨(R u49 Z2524 49),Z7356,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩,⟨⟨(R u65 Z447 65),Z5266,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1659,(R Z6624 u118 118),Z1659,Z1659⟩,⟨(R u113 Z2739 113),(R Z7512 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3794⟩,⟨⟨(R u79 Z785 79),Z5942,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6797 u88 88),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z3018,Z7649,Z3018,Z3018⟩,Z4352⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),Z6255,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u108 Z2219 108),(R Z6958 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3219,(R Z7828 u118 118),Z3219,Z3219⟩,Z4780⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5070 u14 14) u56 56),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1452,Z6500,Z1452,Z1452⟩,⟨(R u49 Z2546 49),(R Z7399 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3591⟩,⟨⟨(R u108 Z600 108),(R Z5461 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1789 u36 36),Z6660,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2841 127),(R Z7530 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3864⟩,⟨⟨Z917,Z6000,Z917,Z917⟩,⟨Z2028,Z6822,Z2028,Z2028⟩,⟨(R Z3092 u44 44),Z7690,(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4536⟩,⟨⟨Z1190,Z6300,Z1190,Z1190⟩,⟨Z2328,(R Z6999 u118 118),Z2328,Z2328⟩,(R u127 Z3254 127),Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4917 u12 12) u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1301 26),(R Z6370 u88 88),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u102 Z2388 102),Z7304,(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u86 Z290 86),(R Z5171 u14 14),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1530,(R Z6563 u118 118),Z1530,Z1530⟩,⟨Z2645,Z7447,Z2645,Z2645⟩,Z3668⟩,⟨⟨Z717,(R Z5747 u56 56),Z717,Z717⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6719,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2943 113),(R Z7563 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4032⟩,⟨⟨Z977,Z6052,Z977,Z977⟩,⟨Z2083,Z6865,Z2083,Z2083⟩,⟨(R u63 Z3125 63),Z7734,(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4720⟩⟩,⟨⟨⟨Z139,(R Z4998 u12 12),Z139,Z139⟩,⟨Z1390,Z6402,Z1390,Z1390⟩,⟨(R Z2476 u44 44),Z7333,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3352⟩,⟨⟨Z365,Z5218,Z365,Z365⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6594 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2688,(R (R Z7499 u88 88) u118 118),Z2688,Z2688⟩,Z3756⟩,⟨⟨(R u79 Z748 79),Z5855,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1905 102),Z6776,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u26 Z2978 26),Z7629,(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z4144 u14 14)⟩,⟨⟨(R Z1021 u88 88),(R Z6094 u118 118),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u42 Z2153 42),Z6931,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3186,Z7767,Z3186,Z3186⟩,(R Z4756 u14 14)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z5048 u12 12) u56 56),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1428,Z6452,Z1428,Z1428⟩,⟨(R u113 Z2528 113),Z7363,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3521⟩,⟨⟨(R Z455 u74 74),(R Z5300 u56 56),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6631,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2750 u118 118),(R Z7516 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3810⟩,⟨⟨(R u79 Z790 79),(R Z5974 u88 88),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6802 u88 88),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 Z3037 63),Z7659,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4440⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z6267,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6972,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R Z3227 u118 118),(R Z7832 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩,Z4801⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5099 u14 14) u56 56),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1479,Z6522,Z1479,Z1479⟩,⟨(R u113 Z2570 113),(R Z7404 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3618⟩,⟨⟨(R u108 Z611 108),(R Z5503 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u100 Z1799 100),Z6670,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2850 127),(R (R Z7537 u88 88) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3874⟩,⟨⟨Z940,Z6007,Z940,Z940⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),(R Z6827 u118 118),(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨(R Z3097 u44 44),(R Z7695 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4552⟩,⟨⟨Z1235,Z6311,Z1235,Z1235⟩,⟨Z2342,Z7009,Z2342,Z2342⟩,(R u127 Z3258 127),Z4858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4891 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1280,Z6336,Z1280,Z1280⟩,⟨Z2348,(R Z7020 u118 118),Z2348,Z2348⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R (R Z270 u2 2) u22 22) u38 38),(R Z5136 u14 14),(R (R (R Z270 u2 2) u22 22) u38 38),(R (R (R Z270 u2 2) u22 22) u38 38)⟩,⟨Z1495,Z6536,Z1495,Z1495⟩,⟨Z2594,Z7416,Z2594,Z2594⟩,Z3635⟩,⟨⟨(R u79 Z647 79),(R Z5640 u56 56),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1847 100),(R Z6696 u118 118),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2906 u118 118),(R Z7545 u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3881⟩,⟨⟨Z951,Z6020,Z951,Z951⟩,⟨(R u102 Z2058 102),Z6832,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u108 Z3107 108),(R Z7710 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4644⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4926 u12 12),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1343,(R Z6378 u88 88),Z1343,Z1343⟩,⟨Z2401,(R Z7311 u88 88),Z2401,Z2401⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z5184 u14 14) u56 56),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u86 Z1541 86),Z6570,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2671 u36 36),Z7473,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3691⟩,⟨⟨(R Z722 u74 74),(R Z5825 u56 56),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u100 Z1863 100),Z6727,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2955 113),Z7577,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4072 u12 12)⟩,⟨⟨Z988,Z6068,Z988,Z988⟩,⟨Z2128,Z6873,Z2128,Z2128⟩,⟨(R u127 Z3151 127),Z7748,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4734 u12 12)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u36 36),(R Z5008 u12 12),(R (R Z164 u2 2) u36 36),(R (R Z164 u2 2) u36 36)⟩,⟨(R u26 Z1396 26),Z6412,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2504,Z7342,Z2504,Z2504⟩,Z3373⟩,⟨⟨(R Z400 u88 88),(R Z5244 u56 56),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1631,Z6603,Z1631,Z1631⟩,⟨Z2695,(R Z7504 u88 88),Z2695,Z2695⟩,Z3762⟩,⟨⟨(R u79 Z753 79),(R Z5860 u56 56),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1955 102),Z6782,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3002,Z7640,Z3002,Z3002⟩,(R Z4176 u14 14)⟩,⟨⟨(R u86 Z1051 86),Z6100,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2189,(R Z6949 u88 88),Z2189,Z2189⟩,⟨Z3198,(R Z7801 u118 118),Z3198,Z3198⟩,(R (R Z4765 u14 14) u56 56)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5054 u12 12) u56 56),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1440,Z6467,Z1440,Z1440⟩,⟨(R u113 Z2535 113),Z7382,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3551⟩,⟨⟨(R u79 Z544 79),(R Z5311 u56 56),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1712,Z6643,Z1712,Z1712⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7522 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3830⟩,⟨⟨Z810,Z5988,Z810,Z810⟩,⟨Z1989,Z6807,Z1989,Z1989⟩,⟨(R u127 Z3057 127),Z7677,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4484⟩,⟨⟨Z1174,Z6282,Z1174,Z1174⟩,⟨Z2295,(R Z6980 u118 118),Z2295,Z2295⟩,⟨(R u63 Z3247 63),(R Z7851 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4900,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6350 u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u42 Z2360 42),Z7031,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u102 Z277 102),(R Z5144 u14 14),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1500,Z6548,Z1500,Z1500⟩,⟨(R u113 Z2621 113),Z7433,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3644⟩,⟨⟨(R u79 Z658 79),(R Z5695 u56 56),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1851 100),(R Z6704 u118 118),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2910 u88 88),(R (R Z7550 u88 88) u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R Z3980 u14 14)⟩,⟨⟨(R Z965 u81 81),Z6026,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z6837 u118 118),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u108 Z3111 108),Z7722,(R u108 Z3111 108),(R u108 Z3111 108)⟩,(R Z4684 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4963 u12 12) u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1371,(R Z6390 u88 88),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7317 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3319⟩,⟨⟨(R u79 Z341 79),(R Z5189 u14 14),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6576,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2679 100),(R Z7490 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3718⟩,⟨⟨(R u15 Z741 15),(R Z5829 u56 56),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1892 u38 38),(R Z6765 u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2965,Z7590,Z2965,Z2965⟩,(R Z4100 u12 12)⟩,⟨⟨(R u82 Z999 82),Z6075,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2134 u106 106),Z6882,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3162 127),Z7755,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4743 u12 12)⟩⟩,⟨⟨⟨Z175,(R Z5030 u12 12),Z175,Z175⟩,⟨(R u26 Z1405 26),Z6428,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2517 49),(R Z7351 u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3463⟩,⟨⟨(R Z404 u88 88),Z5256,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1655,Z6619,Z1655,Z1655⟩,⟨(R u49 Z2717 49),(R Z7509 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3767⟩,⟨⟨(R u15 Z766 15),(R Z5870 u56 56),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1963 102),(R Z6794 u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7645,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z4224⟩,⟨⟨(R u86 Z1058 86),Z6246,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2212 u44 44),(R Z6955 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3213,Z7819,Z3213,Z3213⟩,Z4771⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5061 u14 14),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1444 u90 90),Z6494,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u49 Z2542 49),Z7396,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3575⟩,⟨⟨(R u79 Z555 79),(R Z5451 u56 56),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1786 u36 36),(R Z6648 u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2834 127),(R Z7527 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3860⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z5994,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2024,Z6819,Z2024,Z2024⟩,⟨Z3068,(R Z7685 u118 118),Z3068,Z3068⟩,(R Z4504 u56 56)⟩,⟨⟨(R Z1180 u88 88),Z6292,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2319,Z6991,Z2319,Z2319⟩,(R u127 Z3251 127),Z4838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4906 u12 12) u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 (R u10 Z1294 10) 26),(R Z6362 u88 88),(R u26 (R u10 Z1294 10) 26),(R u26 (R u10 Z1294 10) 26)⟩,⟨(R u102 Z2382 102),(R Z7036 u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u86 Z287 86),(R Z5167 u14 14),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u26 Z1513 26),Z6559,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2633 113),Z7443,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3661⟩,⟨⟨Z706,Z5730,Z706,Z706⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z6712 u118 118),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u49 Z2921 49),(R (R Z7555 u88 88) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4017⟩,⟨⟨Z970,Z6040,Z970,Z970⟩,⟨(R u102 Z2071 102),Z6845,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u108 Z3116 108),(R Z7730 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4708⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4988 u12 12) u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1387,(R Z6398 u88 88),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7322,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3326⟩,⟨⟨Z349,Z5209,Z349,Z349⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6590,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2684,(R Z7495 u88 88),Z2684,Z2684⟩,Z3735⟩,⟨⟨(R u79 Z745 79),(R Z5836 u56 56),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1899 102),Z6769,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u42 Z2971 42),Z7611,(R u42 Z2971 42),(R u42 Z2971 42)⟩,(R Z4120 u12 12)⟩,⟨⟨(R u82 Z1010 82),Z6090,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u42 Z2144 42),Z6925,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3166 127),Z7763,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4750 u12 12)⟩⟩,⟨⟨⟨Z181,(R Z5043 u12 12),Z181,Z181⟩,⟨Z1425,(R Z6444 u118 118),Z1425,Z1425⟩,⟨(R u113 Z2525 113),Z7359,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3505⟩,⟨⟨(R u65 Z449 65),Z5267,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6626,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R Z7513 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3795⟩,⟨⟨(R u79 Z786 79),Z5955,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1972 102),(R Z6798 u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u63 Z3019 63),(R Z7650 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4356⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),Z6256,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2241,Z6960,Z2241,Z2241⟩,⟨Z3222,Z7829,Z3222,Z3222⟩,(R Z4781 u56 56)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5071 u14 14),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1470,Z6507,Z1470,Z1470⟩,⟨(R u49 Z2547 49),(R Z7400 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3595⟩,⟨⟨(R u108 Z601 108),Z5462,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u100 Z1796 100),Z6663,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2846 127),(R Z7532 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3866⟩,⟨⟨Z935,Z6002,Z935,Z935⟩,⟨Z2029,Z6823,Z2029,Z2029⟩,⟨(R Z3094 u44 44),Z7691,(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4540⟩,⟨⟨Z1199,Z6302,Z1199,Z1199⟩,⟨Z2329,Z7000,Z2329,Z2329⟩,(R u127 Z3255 127),Z4855⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z4918 u12 12) u14 14) u56 56),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u26 (R u10 Z1304 10) 26),(R Z6373 u88 88),(R u26 (R u10 Z1304 10) 26),(R u26 (R u10 Z1304 10) 26)⟩,⟨(R u102 Z2389 102),(R Z7305 u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z5178 u14 14),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u86 Z1534 86),(R Z6564 u118 118),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2647,(R Z7451 u118 118),Z2647,Z2647⟩,Z3670⟩,⟨⟨(R Z718 u74 74),Z5748,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6720,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2946 113),(R (R Z7564 u88 88) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4040 u56 56)⟩,⟨⟨Z978,Z6062,Z978,Z978⟩,⟨(R u42 Z2084 42),Z6868,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3127 63),(R Z7739 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4724 u56 56)⟩⟩,⟨⟨⟨Z141,(R Z5001 u12 12),Z141,Z141⟩,⟨Z1392,Z6404,Z1392,Z1392⟩,⟨(R Z2477 u44 44),Z7335,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3353⟩,⟨⟨Z366,(R Z5219 u56 56),Z366,Z366⟩,⟨Z1606,(R Z6595 u118 118),Z1606,Z1606⟩,⟨(R u100 Z2689 100),(R Z7500 u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3758⟩,⟨⟨(R u79 Z749 79),Z5856,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,(R Z6777 u118 118),Z1923,Z1923⟩,⟨(R u42 (R u26 Z2981 26) 42),Z7631,(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩,(R Z4148 u14 14)⟩,⟨⟨Z1023,(R Z6095 u118 118),Z1023,Z1023⟩,⟨(R u42 (R u10 Z2154 10) 42),Z6943,(R u42 (R u10 Z2154 10) 42),(R u42 (R u10 Z2154 10) 42)⟩,⟨Z3194,(R Z7768 u118 118),Z3194,Z3194⟩,(R Z4757 u14 14)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5050 u12 12),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1429,Z6454,Z1429,Z1429⟩,⟨(R u113 Z2530 113),(R Z7368 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3524⟩,⟨⟨Z512,(R Z5304 u56 56),Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6632,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7518 u88 88),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3811⟩,⟨⟨(R u79 Z791 79),Z5978,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z6803 u88 88),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u127 Z3045 127),Z7667,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4456⟩,⟨⟨Z1129,Z6268,Z1129,Z1129⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6975,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3228 u118 118),Z7839,(R Z3228 u118 118),(R Z3228 u118 118)⟩,Z4802⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5124 u14 14) u56 56),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1482,(R Z6528 u118 118),Z1482,Z1482⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7407 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3619⟩,⟨⟨(R Z612 u74 74),(R Z5506 u56 56),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u100 Z1800 100),Z6672,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2852 127),(R Z7538 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3875⟩,⟨⟨Z941,Z6008,Z941,Z941⟩,⟨(R (R Z2052 u36 36) u38 38),Z6828,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3099,Z7696,Z3099,Z3099⟩,Z4628⟩,⟨⟨(R u26 Z1236 26),Z6314,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2343,Z7013,Z2343,Z2343⟩,(R u127 Z3259 127),Z4877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4895 u56 56),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6338,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u42 Z2349 42),Z7021,(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R (R (R Z272 u2 2) u14 14) u22 22) u38 38),(R Z5137 u14 14),(R (R (R (R Z272 u2 2) u14 14) u22 22) u38 38),(R (R (R (R Z272 u2 2) u14 14) u22 22) u38 38)⟩,⟨Z1496,Z6538,Z1496,Z1496⟩,⟨(R u49 Z2597 49),Z7422,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3639⟩,⟨⟨(R u79 Z648 79),(R Z5647 u56 56),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1848 100),Z6700,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7546 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3885⟩,⟨⟨Z952,(R Z6022 u118 118),Z952,Z952⟩,⟨(R u102 Z2059 102),Z6833,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3108,Z7711,Z3108,Z3108⟩,Z4648⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4934 u12 12) u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1363,(R Z6379 u88 88),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7312 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3316⟩,⟨⟨(R u79 Z334 79),(R Z5186 u14 14),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1542,Z6571,Z1542,Z1542⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7486 u118 118),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3694⟩,⟨⟨(R Z723 u74 74),Z5826,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6728,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2956 113),Z7578,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4076 u12 12)⟩,⟨⟨Z989,Z6070,Z989,Z989⟩,⟨(R Z2130 u106 106),(R Z6879 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3152 127),Z7751,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4738 u12 12)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u12 12) u36 36),(R (R Z5009 u12 12) u56 56),(R (R (R Z165 u2 2) u12 12) u36 36),(R (R (R Z165 u2 2) u12 12) u36 36)⟩,⟨(R u26 Z1398 26),Z6416,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2509 49),Z7343,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3375⟩,⟨⟨Z401,Z5245,Z401,Z401⟩,⟨Z1644,Z6608,Z1644,Z1644⟩,⟨Z2700,(R Z7505 u88 88),Z2700,Z2700⟩,Z3763⟩,⟨⟨(R u79 Z754 79),Z5864,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1957 102),Z6786,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3012 u106 106),(R Z7641 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R (R Z4180 u14 14) u56 56)⟩,⟨⟨(R u86 Z1052 86),Z6234,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2203,(R Z6950 u88 88),Z2203,Z2203⟩,⟨Z3200,Z7807,Z3200,Z3200⟩,(R Z4766 u14 14)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5055 u12 12) u56 56),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1441 u90 90),Z6472,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 Z2537 113),Z7385,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3563⟩,⟨⟨(R u79 Z545 79),Z5312,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z6644,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z7523 u88 88),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5990,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2001,Z6808,Z2001,Z2001⟩,⟨(R u127 Z3061 127),Z7682,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4492⟩,⟨⟨(R Z1176 u88 88),Z6284,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2300,Z6981,Z2300,Z2300⟩,⟨(R u127 Z3248 127),(R Z7852 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4901 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1287 u81 81),(R Z6352 u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2372 u14 14) u38 38),Z7033,(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u86 Z281 86),(R (R Z5145 u14 14) u56 56),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1501 26),Z6555,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2622 113),Z7436,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3645⟩,⟨⟨(R u79 Z659 79),(R Z5699 u56 56),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6707,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7551 u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z4000⟩,⟨⟨(R Z966 u81 81),Z6027,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6838,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨Z3112,Z7727,Z3112,Z3112⟩,Z4692⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4980 u12 12),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1375,(R Z6392 u88 88),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7318 u88 88) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3320⟩,⟨⟨(R u79 Z343 79),(R (R Z5190 u14 14) u56 56),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6580,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2681 100),(R Z7491 u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3719⟩,⟨⟨(R u79 Z742 79),(R Z5832 u56 56),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1893 u38 38),Z6766,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2966,(R Z7595 u118 118),Z2966,Z2966⟩,(R Z4108 u12 12)⟩,⟨⟨(R u82 Z1000 82),Z6080,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2135,(R Z6883 u118 118),Z2135,Z2135⟩,⟨(R u127 Z3163 127),Z7756,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4747 u12 12)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z5033 u12 12) u56 56),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u26 Z1407 26),Z6438,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2518 49),Z7352,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3498⟩,⟨⟨(R Z405 u88 88),Z5264,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1656 u88 88),Z6620,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2719 49),(R (R Z7510 u88 88) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3773⟩,⟨⟨(R u15 Z767 15),Z5871,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1965 102),(R Z6795 u88 88),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7646,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z4236⟩,⟨⟨Z1063,Z6248,Z1063,Z1063⟩,⟨(R u108 Z2217 108),(R Z6956 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3215,(R Z7821 u118 118),Z3215,Z3215⟩,Z4772⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5062 u14 14),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1446 u90 90),Z6496,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u49 Z2543 49),(R Z7397 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3578⟩,⟨⟨(R u79 Z556 79),Z5458,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1787 u36 36),Z6651,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2837 127),(R Z7528 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3861⟩,⟨⟨(R u86 (R u82 Z903 82) 86),Z5996,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2025,Z6820,Z2025,Z2025⟩,⟨Z3071,Z7686,Z3071,Z3071⟩,Z4512⟩,⟨⟨Z1187,(R Z6294 u88 88),Z1187,Z1187⟩,⟨Z2326,Z6994,Z2326,Z2326⟩,(R u127 Z3252 127),(R Z4846 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4910 u12 12) u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 (R u10 Z1298 10) 26),(R Z6363 u88 88),(R u26 (R u10 Z1298 10) 26),(R u26 (R u10 Z1298 10) 26)⟩,⟨(R u102 Z2383 102),Z7295,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u102 Z288 102),(R Z5168 u14 14),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u86 Z1528 86),Z6560,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2635 113),Z7445,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3663⟩,⟨⟨Z707,(R Z5740 u56 56),Z707,Z707⟩,⟨(R u100 Z1856 100),Z6715,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2932 49),(R Z7556 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4020⟩,⟨⟨Z975,Z6042,Z975,Z975⟩,⟨(R u102 Z2072 102),(R Z6846 u118 118),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u108 Z3117 108),Z7731,(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4712 u56 56)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4989 u12 12),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1388,(R Z6399 u88 88),Z1388,Z1388⟩,⟨Z2454,Z7331,Z2454,Z2454⟩,Z3327⟩,⟨⟨Z353,Z5210,Z353,Z353⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6591,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2685 100),(R Z7497 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3739⟩,⟨⟨(R u79 Z746 79),Z5853,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1900 102),Z6770,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u42 (R u26 Z2975 26) 42),Z7617,(R u42 (R u26 Z2975 26) 42),(R u42 (R u26 Z2975 26) 42)⟩,(R Z4124 u14 14)⟩,⟨⟨(R u82 Z1011 82),Z6091,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u42 (R u10 Z2145 10) 42),Z6929,(R u42 (R u10 Z2145 10) 42),(R u42 (R u10 Z2145 10) 42)⟩,⟨Z3175,Z7765,Z3175,Z3175⟩,(R Z4751 u14 14)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5044 u12 12) u56 56),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1426,Z6448,Z1426,Z1426⟩,⟨(R u113 Z2526 113),(R Z7360 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3517⟩,⟨⟨(R u65 Z450 65),(R Z5289 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6627,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R Z7514 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3799⟩,⟨⟨(R u79 Z787 79),Z5956,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6799 u88 88),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u63 Z3024 63),Z7651,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4360 u56 56)⟩,⟨⟨(R u86 Z1110 86),Z6260,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6968,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3224 u118 118),(R Z7830 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩,Z4782⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5072 u14 14),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1471,Z6512,Z1471,Z1471⟩,⟨(R u49 Z2549 49),(R Z7401 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3613⟩,⟨⟨(R u108 Z609 108),Z5463,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u100 Z1797 100),Z6664,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2847 127),(R Z7533 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3868⟩,⟨⟨Z938,Z6003,Z938,Z938⟩,⟨Z2030,Z6825,Z2030,Z2030⟩,⟨(R Z3095 u44 44),Z7693,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4544 u56 56)⟩,⟨⟨(R (R Z1204 u22 22) u56 56),Z6308,(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2330,Z7002,Z2330,Z2330⟩,(R u127 Z3256 127),(R Z4856 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4919 u12 12) u14 14),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u26 (R u10 Z1307 10) 26),(R Z6374 u88 88),(R u26 (R u10 Z1307 10) 26),(R u26 (R u10 Z1307 10) 26)⟩,⟨Z2390,(R Z7308 u88 88),Z2390,Z2390⟩,(R u127 Z3297 127)⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z5179 u14 14),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u86 Z1535 86),Z6566,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2668 u36 36) u56 56),Z7452,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3684⟩,⟨⟨(R Z719 u74 74),(R Z5750 u56 56),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u100 Z1860 100),Z6721,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2947 113),(R Z7565 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4044⟩,⟨⟨Z979,Z6063,Z979,Z979⟩,⟨Z2121,Z6870,Z2121,Z2121⟩,⟨(R u63 Z3128 63),Z7740,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4728 u56 56)⟩⟩,⟨⟨⟨Z147,(R Z5004 u12 12),Z147,Z147⟩,⟨Z1393,Z6406,Z1393,Z1393⟩,⟨Z2478,Z7336,Z2478,Z2478⟩,Z3357⟩,⟨⟨Z369,Z5220,Z369,Z369⟩,⟨Z1617,Z6599,Z1617,Z1617⟩,⟨(R u100 Z2690 100),(R Z7501 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3759⟩,⟨⟨(R u79 Z750 79),(R Z5857 u56 56),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1951 102),Z6778,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u42 (R u26 Z2984 26) 42),(R Z7632 u118 118),(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩,(R Z4160 u14 14)⟩,⟨⟨(R Z1044 u22 22),(R Z6096 u118 118),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u42 (R u10 Z2155 10) 42),(R Z6944 u118 118),(R u42 (R u10 Z2155 10) 42),(R u42 (R u10 Z2155 10) 42)⟩,⟨Z3195,(R Z7780 u118 118),Z3195,Z3195⟩,(R Z4762 u14 14)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z5051 u12 12) u56 56),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1437,Z6456,Z1437,Z1437⟩,⟨(R u113 Z2531 113),Z7376,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3545⟩,⟨⟨(R u15 Z531 15),(R Z5307 u56 56),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6639,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2775 u22 22) u56 56),(R Z7519 u88 88),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,Z3813⟩,⟨⟨(R u79 Z792 79),Z5980,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,(R (R Z6804 u88 88) u118 118),Z1977,Z1977⟩,⟨(R u127 Z3049 127),Z7670,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4460 u56 56)⟩,⟨⟨Z1130,Z6271,Z1130,Z1130⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6976,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3229 u118 118),Z7841,(R Z3229 u118 118),(R Z3229 u118 118)⟩,Z4809⟩⟩,⟨⟨⟨Z244,(R Z5127 u14 14),Z244,Z244⟩,⟨Z1490,Z6532,Z1490,Z1490⟩,⟨(R u113 Z2575 113),(R Z7408 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3620⟩,⟨⟨(R u15 Z634 15),(R Z5507 u56 56),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1817,Z6691,Z1817,Z1817⟩,⟨Z2855,(R Z7539 u88 88),Z2855,Z2855⟩,Z3876⟩,⟨⟨Z948,Z6016,Z948,Z948⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z6829,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨(R u108 Z3100 108),Z7702,(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4632⟩,⟨⟨Z1273,Z6318,Z1273,Z1273⟩,⟨Z2344,(R Z7014 u118 118),Z2344,Z2344⟩,(R u127 Z3260 127),Z4878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24040 ok24040)
