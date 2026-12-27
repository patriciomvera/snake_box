import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s24837 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008911876090232867) (lf 90117) (lf 90117)) (node (lf 8781505959233624260750) (lf 9298023803242437673012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12987084341976450662432) (lf 122610042732618) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3244301) (lf 8560235103986494619698) (lf 3244301) (lf 3244301))) (node (node (lf 1140973575) (lf 9297933711458680799248) (lf 1140973575) (lf 1140973575)) (node (lf 2040001) (lf 8855446067257749012544) (lf 2040001) (lf 2040001)) (node (lf 1117024664621465828) (lf 7305676339897124077576) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457359)) (node (node (lf 1319049) (lf 7084360458003596869660) (lf 1319049) (lf 1319049)) (node (lf 127008023109831) (lf 81370235961356) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528306159669) (lf 1098993765584617484) (lf 66528306159669) (lf 66528306159669)) (lf 878300893047848976)) (node (node (lf 1400995) (lf 8855301941074556616748) (lf 1400995) (lf 1400995)) (node (lf 1761367) (lf 115461539381284) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 891810587452260388) (lf 16980598971) (lf 16980598971)) (lf 878300895061114926))) (node (node (node (lf 1597587) (lf 136352529055816) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 9298239976024551850036) (lf 1466419) (lf 1466419)) (node (lf 1990891) (lf 122610042896472) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 972892974139195460) (lf 3178789) (lf 3178789))) (node (node (lf 1224988445433233416) (lf 7084369458605781860368) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362559533) (lf 1117015860944044104) (lf 4362559533) (lf 4362559533)) (node (lf 110016824881924623630630956) (lf 891787497976676360) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3440993)) (node (node (lf 8043618171440365453450) (lf 864776895194464284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12101532535098123534344) (lf 115455096930316) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1135043461982863540) (lf 81371108507668) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 774708756574732316)) (node (node (lf 7046750217) (lf 9150593961442522431532) (lf 7046750217) (lf 7046750217)) (node (lf 9076798001593970114710) (lf 105014501130278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 972892974139195428) (lf 1056879) (lf 1056879)) (lf 1135002774548742190))) (node (node (node (lf 4764803079) (lf 1080983770423492698) (lf 4764803079) (lf 4764803079)) (node (lf 7852171315) (lf 864793387868880954) (lf 7852171315) (lf 7852171315)) (node (lf 6778560549) (lf 74774038544392) (lf 6778560549) (lf 6778560549)) (node (lf 3457327) (lf 9002983994349209714758) (lf 3457327) (lf 3457327))) (node (node (lf 14161207443) (lf 1116971880478736400) (lf 14161207443) (lf 14161207443)) (node (lf 8389042221) (lf 9150666047623862812768) (lf 8389042221) (lf 8389042221)) (node (lf 16040943823) (lf 81368424022028) (lf 16040943823) (lf 16040943823)) (lf 3441009)) (node (node (lf 86441664369572614215221262) (lf 9298122869240100470812) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695889) (lf 1004400583371014164) (lf 1695889) (lf 1695889)) (node (lf 16577650871) (lf 81368827068436) (lf 16577650871) (lf 16577650871)) (lf 963877533110681628)) (node (node (lf 129205167055019) (lf 8855301942174068244526) (lf 129205167055019) (lf 129205167055019)) (node (lf 136354476007638) (lf 97862910820402) (lf 136354476007638) (lf 136354476007638)) (node (lf 2023647) (lf 945847186716393510) (lf 2023647) (lf 2023647)) (lf 837769597188259894))) (node (node (node (lf 79174032212100) (lf 7084252365015470014480) (lf 79174032212100) (lf 79174032212100)) (node (lf 11437512784544503480342) (lf 963875879145504832) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577781927) (lf 74771757039624) (lf 16577781927) (lf 16577781927)) (lf 3522881)) (node (node (lf 1237139) (lf 7895981168451274506268) (lf 1237139) (lf 1237139)) (node (lf 1581217) (lf 105012487815176) (lf 1581217) (lf 1581217)) (node (lf 2105585) (lf 972870983906312204) (lf 2105585) (lf 2105585)) (lf 3416479)) (node (node (lf 6509830173) (lf 8264952087519248678956) (lf 6509830173) (lf 6509830173)) (node (lf 981902380672499858) (lf 81371108990996) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905641238745) (lf 9002983966861419020308) (lf 136905641238745) (lf 136905641238745)) (lf 864785697394393132)) (node (node (lf 7315234829) (lf 7896026217641687826484) (lf 7315234829) (lf 7315234829)) (node (lf 16980385949) (lf 127558314950724) (lf 16980385949) (lf 16980385949)) (node (lf 17249050865) (lf 1044928579018194986) (lf 17249050865) (lf 17249050865)) (lf 1008908582051905594)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080969474624847936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953444497) (lf 1116991671688036404) (lf 12953444497) (lf 12953444497)) (node (lf 876645) (lf 134148203995210) (lf 876645) (lf 876645)) (node (lf 3375377) (lf 9002983983354093436978) (lf 3375377) (lf 3375377))) (node (node (lf 5301985295) (lf 9150368766067990708240) (lf 5301985295) (lf 5301985295)) (node (lf 8254873651) (lf 9298239982621621616704) (lf 8254873651) (lf 8254873651)) (node (lf 136355549880548) (lf 7305712368694143107080) (lf 136355549880548) (lf 136355549880548)) (lf 3424597)) (node (node (lf 1269787) (lf 8855247889082935050268) (lf 1269787) (lf 1269787)) (node (lf 1035945575395639430) (lf 14965571596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121131109) (lf 127550597431308) (lf 8121131109) (lf 8121131109)) (lf 864780748316999696)) (node (node (lf 88255274414894044026257412) (lf 1008900880974020652) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103367511432038939215151126) (lf 127556167467044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250171) (lf 1098976173398310948) (lf 16846250171) (lf 16846250171)) (lf 878304193596047406))) (node (node (node (lf 2483101701) (lf 981897981551394894) (lf 2483101701) (lf 2483101701)) (node (lf 92484965266054652776169490) (lf 7600923349557583544374) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1990819) (lf 127550597431391) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 1044953867785797700) (lf 3309861) (lf 3309861))) (node (node (lf 1187983) (lf 8264979093723850162192) (lf 1187983) (lf 1187983)) (node (lf 3959857181) (lf 1135043453861691464) (lf 3959857181) (lf 3959857181)) (node (lf 13429788193594314358828) (lf 9002902895471056437256) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3539297)) (node (node (lf 10477894764999764770828) (lf 8855301932278463594524) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12175328513094792527882) (lf 122610042732556) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023543) (lf 7748380189865518874644) (lf 2023543) (lf 2023543)) (lf 810737553593761820)) (node (node (lf 162734700527624) (lf 9298276000423524368428) (lf 162734700527624) (lf 162734700527624)) (node (lf 8120901719) (lf 972882534013272102) (lf 8120901719) (lf 8120901719)) (node (lf 974943) (lf 118754504278052) (lf 974943) (lf 974943)) (lf 837768497676632116))) (node (node (node (lf 13355786375) (lf 1117015865977405536) (lf 13355786375) (lf 13355786375)) (node (lf 3557072917) (lf 9298023806540972556346) (lf 3557072917) (lf 3557072917)) (node (lf 7449944167) (lf 6567707497755597504520) (lf 7449944167) (lf 7449944167)) (node (lf 3277107) (lf 1044953867785797706) (lf 3277107) (lf 3277107))) (node (node (lf 1220629) (lf 8855446040869469945872) (lf 1220629) (lf 1220629)) (node (lf 11658900736126092673052) (lf 105014501302310) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 16040714415) (lf 91262015537164) (lf 16040714415) (lf 16040714415)) (lf 3539313)) (node (node (lf 1564833) (lf 9150666010240467468316) (lf 1564833) (lf 1564833)) (node (lf 1843345) (lf 891794096455729172) (lf 1843345) (lf 1843345)) (node (lf 113643749955258445950943320) (lf 81371108769812) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 1008913529384468508)) (node (node (lf 8633913990596238000266) (lf 1080959575597318190) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16846119123) (lf 1044940128856637490) (lf 16846119123) (lf 16846119123)) (node (lf 9445859000902036996286) (lf 7969939287029645459494) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 927848737836482614))) (node (node (node (lf 5033271307) (lf 8043483056850111528976) (lf 5033271307) (lf 5033271307)) (node (lf 12282290327) (lf 1116998268757803072) (lf 12282290327) (lf 12282290327)) (node (lf 62129454243913) (lf 74774038741000) (lf 62129454243913) (lf 62129454243913)) (lf 3227973)) (node (node (lf 12282159251) (lf 9297933718055750565916) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 1004411577682149384) (lf 565315) (lf 565315)) (node (lf 8255332403) (lf 108856349327372) (lf 8255332403) (lf 8255332403)) (lf 3441023)) (node (node (lf 1319069) (lf 6863008545114027376684) (lf 1319069) (lf 1319069)) (node (lf 5973368901) (lf 105014500835364) (lf 5973368901) (lf 5973368901)) (node (lf 17249018073) (lf 801731996492808228) (lf 17249018073) (lf 17249018073)) (lf 927836092177694764)) (node (node (lf 11142328850567594852390) (lf 7084387492795500675124) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 778331) (lf 134148203995204) (lf 778331) (lf 778331)) (node (lf 17248952513) (lf 8560262121186212380714) (lf 17248952513) (lf 17248952513)) (lf 1116994973108994106)))) (node (node (node (node (lf 1335429) (lf 1116999922857476160) (lf 1335429) (lf 1335429)) (node (lf 16174817453) (lf 9150512901047276126260) (lf 16174817453) (lf 16174817453)) (node (lf 1925349) (lf 1004421478253002834) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 972886377069330500) (lf 3522833) (lf 3522833))) (node (node (lf 11745222795) (lf 7084360451406527102992) (lf 11745222795) (lf 11745222795)) (node (lf 138001260109979) (lf 1117005965339246664) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449960523) (lf 9002812823478508863496) (lf 7449960523) (lf 7449960523)) (lf 3359067)) (node (node (lf 6107389979) (lf 819740898920677404) (lf 6107389979) (lf 6107389979)) (node (lf 40136939708425) (lf 105015306240012) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905641320629) (lf 765693303332306964) (lf 136905641320629) (lf 136905641320629)) (lf 927848735286345744)) (node (node (lf 56628540203047) (lf 8265069181109560524844) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311441748119) (lf 134148203995172) (lf 119311441748119) (lf 119311441748119)) (node (lf 8658067565) (lf 118753161936932) (lf 8658067565) (lf 8658067565)) (lf 927848737299611694))) (node (node (node (lf 4630618117) (lf 1135020366734786638) (lf 4630618117) (lf 4630618117)) (node (lf 6863008549520194945170) (lf 1008906378532159542) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7315726437) (lf 666607512983797768) (lf 7315726437) (lf 7315726437)) (node (lf 3457321) (lf 1099005860212703300) (lf 3457321) (lf 3457321))) (node (node (lf 3422724115) (lf 7896071233846752313360) (lf 3422724115) (lf 3422724115)) (node (lf 8389091357) (lf 9298167932724164952142) (lf 8389091357) (lf 8389091357)) (node (lf 7584211023) (lf 9002956938666584981512) (lf 7584211023) (lf 7584211023)) (lf 3342691)) (node (node (lf 270359) (lf 963856087936204828) (lf 270359) (lf 270359)) (node (lf 12322920488879339945998) (lf 7248535564) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986667575) (lf 9002776801278559600660) (lf 7986667575) (lf 7986667575)) (lf 837759151358033948)) (node (node (lf 90068884478223274941366282) (lf 810743595270570030) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510288969) (lf 1098983323579875366) (lf 6510288969) (lf 6510288969)) (node (lf 2105591) (lf 134148204101668) (lf 2105591) (lf 2105591)) (lf 963877534721294388))) (node (node (node (lf 13355901063) (lf 1135039058432458864) (lf 13355901063) (lf 13355901063)) (node (lf 12148170901) (lf 1135009369000837178) (lf 12148170901) (lf 12148170901)) (node (lf 6912794663) (lf 7969660047360073564168) (lf 6912794663) (lf 6912794663)) (node (lf 3522871) (lf 1098993765584830546) (lf 3522871) (lf 3522871))) (node (node (lf 12147925139) (lf 9298239956233342550032) (lf 12147925139) (lf 12147925139)) (node (lf 516151) (lf 1004384089891045384) (lf 516151) (lf 516151)) (node (lf 1657395039200723052) (lf 127550328438796) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3424633)) (node (node (lf 1564827) (lf 6715398563727063498796) (lf 1564827) (lf 1564827)) (node (lf 1728595) (lf 945837291984273428) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259417176) (lf 9002902902068126203924) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 1116999920441557020)) (node (node (lf 24741897609229) (lf 9150512897748741242926) (lf 24741897609229) (lf 24741897609229)) (node (lf 1126021967331868826) (lf 6375948356) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658067521) (lf 9002983976757023670310) (lf 8658067521) (lf 8658067521)) (lf 1116999922186387510))) (node (node (node (lf 93468824289419) (lf 9297861653864642740240) (lf 93468824289419) (lf 93468824289419)) (node (lf 1499317) (lf 9150512907644345892928) (lf 1499317) (lf 1499317)) (node (lf 66528037642313) (lf 747672309497905160) (lf 66528037642313) (lf 66528037642313)) (lf 3424585)) (node (node (lf 1237141) (lf 7600842270470639566876) (lf 1237141) (lf 1237141)) (node (lf 1630403) (lf 1004421473286946824) (lf 1630403) (lf 1630403)) (node (lf 16443662547) (lf 7248314380) (lf 16443662547) (lf 16443662547)) (lf 136352529055779)) (node (node (lf 1581217) (lf 7084387488397454164012) (lf 1581217) (lf 1581217)) (node (lf 5570600981) (lf 122607492284452) (lf 5570600981) (lf 5570600981)) (node (lf 8389615707) (lf 972868784883023908) (lf 8389615707) (lf 8389615707)) (lf 1008913530458210348)) (node (node (lf 11745452199) (lf 8855274923874838855732) (lf 11745452199) (lf 11745452199)) (node (lf 1827035) (lf 1004421477447696454) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 945853783786160178) (lf 3187075) (lf 3187075)) (lf 105557948629027)))) (node (node (node (node (lf 1335431) (lf 117660831105096) (lf 1335431) (lf 1335431)) (node (lf 131954281660588) (lf 8855446060660679245876) (lf 131954281660588) (lf 131954281660588)) (node (lf 1925351) (lf 1099000918718709842) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 118753161986116) (lf 3391773) (lf 3391773))) (node (node (lf 13892968591) (lf 8264952072126085890064) (lf 13892968591) (lf 13892968591)) (node (lf 1126004372998078618) (lf 1008926169741606984) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 137454927306922) (lf 972852292208853000) (lf 137454927306922) (lf 137454927306922)) (lf 3539291)) (node (node (lf 14698127515) (lf 8264979100320919928860) (lf 14698127515) (lf 14698127515)) (node (lf 57730333745221) (lf 122608834625548) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905641205941) (lf 81368826806292) (lf 136905641205941) (lf 136905641205941)) (lf 1080971122617221136)) (node (node (lf 1035927981061849222) (lf 8855401020266358947884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9076798002144061571270) (lf 105014501081126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249050869) (lf 972886377069330468) (lf 17249050869) (lf 17249050869)) (lf 1080959579020197934))) (node (node (node (lf 10000343173) (lf 1080981571400237142) (lf 10000343173) (lf 10000343173)) (node (lf 8929061901273685835922) (lf 8855401025763917086774) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7315693637) (lf 74771354189832) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 8560235114981610897478) (lf 3309867) (lf 3309867))) (node (node (lf 10403094675) (lf 9150449830861283524624) (lf 10403094675) (lf 10403094675)) (node (lf 4362444829) (lf 9150666042126304673878) (lf 4362444829) (lf 4362444829)) (node (lf 16175194347) (lf 1044909887589253128) (lf 16175194347) (lf 16175194347)) (lf 3309933)) (node (node (lf 221207) (lf 1134992876326420508) (lf 221207) (lf 221207)) (node (lf 16040714383) (lf 105013292859412) (lf 16040714383) (lf 16040714383)) (node (lf 16712130743) (lf 7969795161945964691476) (lf 16712130743) (lf 16712130743)) (lf 878307490923020316)) (node (node (lf 129204361732267) (lf 9297969756748374245422) (lf 129204361732267) (lf 129204361732267)) (node (lf 136904298930391) (lf 1004411579963850794) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056431) (lf 7748434242956652068902) (lf 2056431) (lf 2056431)) (lf 1080962877555081268))) (node (node (node (lf 1140924423) (lf 6420169578360718196752) (lf 1140924423) (lf 1140924423)) (node (lf 134152566751380) (lf 9298167921729048674362) (lf 134152566751380) (lf 134152566751380)) (node (lf 15638257831) (lf 765686706262540296) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 1099005860212736104) (lf 3375425) (lf 3375425))) (node (node (lf 12147925125) (lf 6862963500321660567580) (lf 12147925125) (lf 12147925125)) (node (lf 1564855) (lf 1004393985495842824) (lf 1564855) (lf 1564855)) (node (lf 1974511) (lf 91264028819468) (lf 1974511) (lf 1974511)) (lf 3539321)) (node (node (lf 1826967) (lf 6862999537914772619308) (lf 1826967) (lf 1826967)) (node (lf 102158438020456222074355730) (lf 1004421474092253204) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130793) (lf 945837292856688660) (lf 16712130793) (lf 16712130793)) (lf 810742501865848876)) (node (node (lf 59926403964941) (lf 9150666020136072118318) (lf 59926403964941) (lf 59926403964941)) (node (lf 1794205) (lf 118760074313796) (lf 1794205) (lf 1794205)) (node (lf 8657969249) (lf 7748434245155675324458) (lf 8657969249) (lf 8657969249)) (lf 878307492936286266))) (node (node (node (lf 9887652990688889487364) (lf 7084324422609508073488) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 2039991) (lf 9150548936441364922432) (lf 2039991) (lf 2039991)) (node (lf 108807751488355205487820872) (lf 8560036922513145774088) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293515)) (node (node (lf 14563942549) (lf 9150368772665060474908) (lf 14563942549) (lf 14563942549)) (node (lf 1630279) (lf 122604674187272) (lf 1630279) (lf 1630279)) (node (lf 16846315731) (lf 108858899480588) (lf 16846315731) (lf 16846315731)) (lf 774708755769425936)) (node (node (lf 319523) (lf 9297996777246626889772) (lf 319523) (lf 319523)) (node (lf 7852466197) (lf 108864469516324) (lf 7852466197) (lf 7852466197)) (node (lf 8255135803) (lf 972870983906312228) (lf 8255135803) (lf 8255135803)) (lf 1116999921515298860)) (node (node (lf 16040452263) (lf 7896071253637961613364) (lf 16040452263) (lf 16040452263)) (node (lf 1585337444088922200) (lf 115455096930378) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3293443) (lf 7969885250431186681906) (lf 3293443) (lf 3293443)) (lf 927847087293972544))))) (node (node (node (node (node (lf 548869) (lf 1008911880586788928) (lf 548869) (lf 548869)) (node (lf 12953444525) (lf 963869282075738164) (lf 12953444525) (lf 12953444525)) (node (lf 1843417) (lf 127556167467082) (lf 1843417) (lf 1843417)) (node (lf 3260685) (lf 9002956961756329164850) (lf 3260685) (lf 3260685))) (node (node (lf 3154255887) (lf 6641611572038928285712) (lf 3154255887) (lf 3154255887)) (node (lf 136352328237236) (lf 9150593972437638709312) (lf 136352328237236) (lf 136352328237236)) (node (lf 131957033582820) (lf 8560054936911655288840) (lf 131957033582820) (lf 131957033582820)) (lf 3490127)) (node (node (lf 1777825) (lf 810733699665920028) (lf 1777825) (lf 1777825)) (node (lf 1035945575865442498) (lf 122605478772748) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8389566579) (lf 1044953867785797644) (lf 8389566579) (lf 8389566579)) (lf 878301992559493136)) (node (node (lf 1466531) (lf 9150449846254446313516) (lf 1466531) (lf 1466531)) (node (lf 48934106587207) (lf 122609640030244) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 945853783786012708) (lf 16846315739) (lf 16846315739)) (lf 819750800632234030))) (node (node (node (lf 7158066364012550996100) (lf 138549404860488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32439284441139) (lf 9298276004821570879540) (lf 32439284441139) (lf 32439284441139)) (node (lf 1925315) (lf 1098997069152944216) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 1044950569250865220) (lf 3195173) (lf 3195173))) (node (node (lf 1224996691971784716) (lf 8264961079325340647440) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 4362559517) (lf 1135030259721961544) (lf 4362559517) (lf 4362559517)) (node (lf 13429734148749317144620) (lf 7969885227341442498568) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3473761)) (node (node (lf 1286173) (lf 7600923335263932383260) (lf 1286173) (lf 1286173)) (node (lf 12101532535098123517960) (lf 122609640030220) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1117027414004498612) (lf 1098959680723779604) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 878296495806578716)) (node (node (lf 7046733833) (lf 9298167914032467279916) (lf 7046733833) (lf 7046733833)) (node (lf 1777753) (lf 122606687174694) (lf 1777753) (lf 1777753)) (node (lf 1056863) (lf 1044950569250865188) (lf 1056863) (lf 1056863)) (lf 1135014320159031342))) (node (node (node (lf 9597689991) (lf 1117012567442522202) (lf 9597689991) (lf 9597689991)) (node (lf 29140480991253) (lf 8265006138411358617658) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443580645) (lf 1098953083653816328) (lf 16443580645) (lf 16443580645)) (node (lf 3522863) (lf 1044943972449714246) (lf 3522863) (lf 3522863))) (node (node (lf 12013756563) (lf 1134986279256653840) (lf 12013756563) (lf 12013756563)) (node (lf 8389042205) (lf 9298240000213807661152) (lf 8389042205) (lf 8389042205)) (node (lf 16040943791) (lf 1044916484389896204) (lf 16040943791) (lf 16040943791)) (lf 3457393)) (node (node (lf 1319067) (lf 8855446047466539712540) (lf 1319067) (lf 1319067)) (node (lf 16175079631) (lf 105013293121556) (lf 16175079631) (lf 16175079631)) (node (lf 9150697582724241866934) (lf 945837291111743508) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 981891931620196380)) (node (node (lf 6862972516324592599178) (lf 9150449847353957941294) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1794139) (lf 122607492481074) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 972868784883269670) (lf 2023615) (lf 2023615)) (lf 878304194132918326))) (node (node (node (lf 1138699) (lf 702640711539064848) (lf 1138699) (lf 1138699)) (node (lf 12282388647) (lf 981890277923422272) (lf 12282388647) (lf 12282388647)) (node (lf 15503777959) (lf 945830694041714696) (lf 15503777959) (lf 15503777959)) (lf 3547567)) (node (node (lf 1237127) (lf 8264916049926136627228) (lf 1237127) (lf 1237127)) (node (lf 2105537) (lf 74773166587912) (lf 2105537) (lf 2105537)) (node (lf 1990771) (lf 93465736462348) (lf 1990771) (lf 1990771)) (lf 3359103)) (node (node (lf 4362346513) (lf 8855247897879028072492) (lf 4362346513) (lf 4362346513)) (node (lf 1089988771729391762) (lf 122605479493652) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712114409) (lf 9003056024455457079316) (lf 16712114409) (lf 16712114409)) (lf 878307491996762156)) (node (node (lf 1417386) (lf 8264961099116549947444) (lf 1417386) (lf 1417386)) (node (lf 2072733) (lf 12818677828) (lf 2072733) (lf 2072733)) (node (lf 17249050817) (lf 93465736675370) (lf 17249050817) (lf 17249050817)) (lf 1008913531397734458)))) (node (node (node (node (lf 1106053) (lf 1080971125838446656) (lf 1106053) (lf 1106053)) (node (lf 16174817455) (lf 1135006070465953844) (lf 16174817455) (lf 16174817455)) (node (lf 942187) (lf 134155384815690) (lf 942187) (lf 942187)) (node (lf 3440913) (lf 1044932977333436466) (lf 3440913) (lf 3440913))) (node (node (lf 9731956875) (lf 9297942718657935556624) (lf 9731956875) (lf 9731956875)) (node (lf 8254873643) (lf 9298276011418640646208) (lf 8254873643) (lf 8254873643)) (node (lf 1925227) (lf 7748434226463977652232) (lf 1925227) (lf 1925227)) (lf 3408215)) (node (node (lf 6107144219) (lf 9150395794262824747036) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489704943750) (lf 105014500835340) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121131061) (lf 1099005860212703244) (lf 8121131061) (lf 8121131061)) (lf 878307490117713936)) (node (node (lf 1368103) (lf 1080958476085690412) (lf 1368103) (lf 1368103)) (node (lf 103367511432038939215052822) (lf 12818677796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846119099) (lf 108856349327396) (lf 16846119099) (lf 16846119099)) (lf 864786796906020910))) (node (node (node (lf 4630585349) (lf 1008919579315667022) (lf 4630585349) (lf 4630585349)) (node (lf 92487031301390908245950482) (lf 8265006136212335362102) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1597603) (lf 1099005867393450088) (lf 1597603) (lf 1597603)) (node (lf 3326245) (lf 118754504278084) (lf 3326245) (lf 3326245))) (node (node (lf 1187977) (lf 9297996761853464100880) (lf 1187977) (lf 1187977)) (node (lf 8389091381) (lf 8043744299713359953998) (lf 8389091381) (lf 8389091381)) (node (lf 1957999) (lf 1044909887320571912) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 10537361557) (lf 9150449837458353291292) (lf 10537361557) (lf 10537361557)) (node (lf 12175328519691862294538) (lf 127556167467020) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147495) (lf 7969741118750436147220) (lf 8121147495) (lf 8121147495)) (lf 878300893853155356)) (node (node (lf 1400875) (lf 6715425586424339398702) (lf 1400875) (lf 1400875)) (node (lf 53332287348809) (lf 1004421475300212774) (lf 53332287348809) (lf 53332287348809)) (node (lf 909407) (lf 1098997064119549988) (lf 909407) (lf 909407)) (lf 864790095440904244))) (node (node (node (lf 11208351879) (lf 1135030262339436640) (lf 11208351879) (lf 11208351879)) (node (lf 7852171301) (lf 1008908577555415098) (lf 7852171301) (lf 7852171301)) (node (lf 7986815079) (lf 666607516205088776) (lf 7986815079) (lf 7986815079)) (node (lf 3309875) (lf 972892975481421906) (lf 3309875) (lf 3309875))) (node (node (lf 3557007381) (lf 9150593946049359642640) (lf 3557007381) (lf 3557007381)) (node (lf 1564735) (lf 105012487356424) (lf 1564735) (lf 1564735)) (node (lf 8855513644349823500462) (lf 93461307228172) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3252619)) (node (node (lf 1826977) (lf 9298239962830412316700) (lf 1826977) (lf 1826977)) (node (lf 1974417) (lf 1004411578487455764) (lf 1974417) (lf 1974417)) (node (lf 13872528070710259515496) (lf 1098959680724041748) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1080953531236483100)) (node (node (lf 8633913991695749628042) (lf 1116988373153153070) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698569883) (lf 1099000916571226162) (lf 14698569883) (lf 14698569883)) (node (lf 8658067577) (lf 8560235097389424853030) (lf 8658067577) (lf 8658067577)) (lf 981891933365026870))) (node (node (node (lf 5033517067) (lf 8264843985735028801552) (lf 5033517067) (lf 5033517067)) (node (lf 16577388711) (lf 1135012667535720512) (lf 16577388711) (lf 16577388711)) (node (lf 7584161895) (lf 1098953083654012936) (lf 7584161895) (lf 7584161895)) (lf 3293509)) (node (node (lf 14429642899) (lf 6641611578635998052380) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 105012487864328) (lf 581699) (lf 581699)) (node (lf 7718199347) (lf 115454224400396) (lf 7718199347) (lf 7718199347)) (lf 3506559)) (node (node (lf 10805813393) (lf 7084369473998944649260) (lf 10805813393) (lf 10805813393)) (node (lf 7852466259) (lf 122606686879780) (lf 7852466259) (lf 7852466259)) (node (lf 16712016089) (lf 91264028819492) (lf 16712016089) (lf 16712016089)) (lf 927848737165393964)) (node (node (lf 11142328850567594852366) (lf 837768491569725492) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 778327) (lf 134155384815684) (lf 778327) (lf 778327)) (node (lf 17248821441) (lf 972870985248866346) (lf 17248821441) (lf 17248821441)) (lf 1116999922454822970)))) (node (node (node (node (lf 1597573) (lf 1135012670153392192) (lf 1597573) (lf 1597573)) (node (lf 16174653585) (lf 9298086853637220974644) (lf 16174653585) (lf 16174653585)) (node (lf 1990885) (lf 1044950575089516626) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 1044943972181000260) (lf 3277077) (lf 3277077))) (node (node (lf 13892706443) (lf 810727102596153360) (lf 13892706443) (lf 13892706443)) (node (lf 138001260044443) (lf 1135020364117164104) (lf 138001260044443) (lf 138001260044443)) (node (lf 7181262891) (lf 891787497708224520) (lf 7181262891) (lf 7181262891)) (lf 3391835)) (node (node (lf 10537361555) (lf 8264961085922410414108) (lf 10537361555) (lf 10537361555)) (node (lf 57730333745223) (lf 12818350092) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104664576181) (lf 801722100888141844) (lf 139104664576181) (lf 139104664576181)) (lf 963877532305375248)) (node (node (lf 819750800901554310) (lf 9150512896649229615148) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 135804250415303) (lf 134155384815652) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566573) (lf 127550328700964) (lf 8389566573) (lf 8389566573)) (lf 963877534318641198))) (node (node (node (lf 2483200005) (lf 1135020368882270286) (lf 2483200005) (lf 2483200005)) (node (lf 8929061901273753084066) (lf 1080963973643829302) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7047258181) (lf 74769206706184) (lf 7047258181) (lf 7047258181)) (node (lf 3522857) (lf 134148204101700) (lf 3522857) (lf 3522857))) (node (node (lf 5570207763) (lf 8043645186436697161744) (lf 5570207763) (lf 5570207763)) (node (lf 4362510381) (lf 9298239990318203011150) (lf 4362510381) (lf 4362510381)) (node (lf 7584210991) (lf 8560262102494514708488) (lf 7584210991) (lf 7584210991)) (lf 3211625)) (node (node (lf 270351) (lf 1008892084880998428) (lf 270351) (lf 270351)) (node (lf 12322920488879339913230) (lf 134153237331980) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130803) (lf 801722102096216084) (lf 16712130803) (lf 16712130803)) (lf 878304192388087836)) (node (node (lf 90068884532266470469812234) (lf 8264952088618760306734) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8120967257) (lf 1099000915765919782) (lf 8120967257) (lf 8120967257)) (node (lf 2105583) (lf 765703200681836582) (lf 2105583) (lf 2105583)) (lf 981891933230809140))) (node (node (node (lf 13356032135) (lf 1135039060579942512) (lf 13356032135) (lf 13356032135)) (node (lf 16443154611) (lf 8265069188806141919290) (lf 16443154611) (lf 16443154611)) (node (lf 16040927463) (lf 8559955857719852957704) (lf 16040927463) (lf 16040927463)) (node (lf 3277117) (lf 1044953868054364248) (lf 3277117) (lf 3277117))) (node (node (lf 99516339626131) (lf 6420241642551826022428) (lf 99516339626131) (lf 99516339626131)) (node (lf 516143) (lf 105012487553032) (lf 516143) (lf 516143)) (node (lf 1657395039200723048) (lf 7248052236) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3449251)) (node (node (lf 1826971) (lf 6862972516317008347180) (lf 1826971) (lf 1826971)) (node (lf 6107619411) (lf 1004418175557320724) (lf 6107619411) (lf 6107619411)) (node (lf 13872528070710125199448) (lf 1098959680724090900) (lf 13872528070710125199448) (lf 13872528070710125199448)) (lf 1134996726765027356)) (node (node (lf 59926403964965) (lf 9298086850338686091310) (lf 59926403964965) (lf 59926403964965)) (node (lf 1843419) (lf 14965882948) (lf 1843419) (lf 1843419)) (node (lf 8658034801) (lf 1044926380263669798) (lf 8658034801) (lf 8658034801)) (lf 1135007172595253302))) (node (node (node (lf 15944059559941) (lf 6641602564839673528336) (lf 15944059559941) (lf 15944059559941)) (node (lf 16711606453) (lf 9298086860234290741312) (lf 16711606453) (lf 16711606453)) (node (lf 8121098345) (lf 7305658325498614562824) (lf 8121098345) (lf 8121098345)) (lf 3457353)) (node (node (lf 1237129) (lf 7895990175650529263644) (lf 1237129) (lf 1237129)) (node (lf 1728707) (lf 1044940126038065160) (lf 1728707) (lf 1728707)) (node (lf 16443662515) (lf 134148203773964) (lf 16443662515) (lf 16443662515)) (lf 138551552344099)) (node (node (lf 1843361) (lf 837764093523214380) (lf 1843361) (lf 1843361)) (node (lf 7852417045) (lf 12818350116) (lf 7852417045) (lf 7852417045)) (node (lf 8389615675) (lf 91266713174052) (lf 8389615675) (lf 8389615675)) (lf 1080958479508570156)) (node (node (lf 11745452175) (lf 9297996781644673400884) (lf 11745452175) (lf 11745452175)) (node (lf 1827031) (lf 1044943978019749958) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 972875381953036338) (lf 3219847) (lf 3219847)) (lf 105564055601216)))) (node (node (node (node (lf 1597575) (lf 119859854393416) (lf 1597575) (lf 1597575)) (node (lf 131953073684624) (lf 9150593965840568942644) (lf 131953073684624) (lf 131953073684624)) (node (lf 1990887) (lf 1044957723592818776) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 127550328750148) (lf 3359007) (lf 3359007))) (node (node (lf 7600842263877932630150) (lf 8855247882485865283600) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126004372998013082) (lf 1080983764853276744) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68727060930667) (lf 1044909887320522760) (lf 68727060930667) (lf 68727060930667)) (lf 3318163)) (node (node (lf 12550627475) (lf 8855274910680699322396) (lf 12550627475) (lf 12550627475)) (node (lf 48933166948361) (lf 12818399244) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104664461493) (lf 945837291111481364) (lf 139104664461493) (lf 139104664461493)) (lf 1116999919636250640)) (node (node (lf 8486322024707295297670) (lf 9150548925446248644652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8191327264458147414166) (lf 91265841004582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140754468946164) (lf 1044943972181000228) (lf 140754468946164) (lf 140754468946164)) (lf 1080971124630487086))) (node (node (node (lf 9933226117) (lf 1117010368419266646) (lf 9933226117) (lf 9933226117)) (node (lf 1482805) (lf 8855446061760190873654) (lf 1482805) (lf 1482805)) (node (lf 7315693605) (lf 891787497707765768) (lf 7315693605) (lf 7315693605)) (node (lf 3326251) (lf 9002956972751445442630) (lf 3326251) (lf 3326251))) (node (node (lf 12013707411) (lf 9298023783451228373008) (lf 12013707411) (lf 12013707411)) (node (lf 8389140525) (lf 8855446081551400173658) (lf 8389140525) (lf 8389140525)) (node (lf 16175194343) (lf 9003056017858387312648) (lf 16175194343) (lf 16175194343)) (lf 3342701)) (node (node (lf 221199) (lf 8043708243428550230044) (lf 221199) (lf 221199)) (node (lf 1071978770998018190) (lf 81370236092436) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880279) (lf 8560090972305744085012) (lf 16577880279) (lf 16577880279)) (lf 89620667236380)) (node (node (lf 102815948431499) (lf 9150422825756193669166) (lf 102815948431499) (lf 102815948431499)) (node (lf 15101272279) (lf 105015306387506) (lf 15101272279) (lf 15101272279)) (node (lf 2056415) (lf 7969795171841569341478) (lf 2056415) (lf 2056415)) (lf 1080971125033140276))) (node (node (node (lf 1140924421) (lf 6641530507245635469328) (lf 1140924421) (lf 1140924421)) (node (lf 1499191) (lf 9298239979323086733370) (lf 1499191) (lf 1499191)) (node (lf 16040911047) (lf 801715503818375176) (lf 16040911047) (lf 16040911047)) (lf 3440961)) (node (node (lf 810733704834072708) (lf 7084324429206577840156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564847) (lf 860280996443275272) (lf 1564847) (lf 1564847)) (node (lf 17248952553) (lf 1044926379994693644) (lf 17248952553) (lf 17248952553)) (lf 3187075)) (node (node (lf 8191210140627507527822) (lf 7084360466799689891884) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410953375891) (lf 1044940126843371540) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130777) (lf 9002956945263654748180) (lf 16712130777) (lf 16712130777)) (lf 819749701120606252)) (node (node (lf 3020201997) (lf 6863008549512073887796) (lf 3020201997) (lf 3020201997)) (node (lf 16980336797) (lf 122610042732612) (lf 16980336797) (lf 16980336797)) (node (lf 8657969217) (lf 8560090984400371990570) (lf 8657969217) (lf 8657969217)) (lf 107214866546746))) (node (node (node (lf 9887652997285959254020) (lf 8264916043329066860560) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1581237) (lf 8265123235300205346880) (lf 1581237) (lf 1581237)) (node (lf 136905372803303) (lf 747672312182259720) (lf 136905372803303) (lf 136905372803303)) (lf 3342667)) (node (node (lf 1220745) (lf 9297942725255005323292) (lf 1220745) (lf 1220745)) (node (lf 47834058006599) (lf 1098983321566609416) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846315699) (lf 1098987168514752524) (lf 16846315699) (lf 16846315699)) (lf 878296495001272336)) (node (node (lf 352291) (lf 864785691287486508) (lf 352291) (lf 352291)) (node (lf 7852302357) (lf 122608834625572) (lf 7852302357) (lf 7852302357)) (node (lf 16980599027) (lf 1044928579017981988) (lf 16980599027) (lf 16980599027)) (lf 1135001675037114412)) (node (node (lf 96218744414351) (lf 8265006135112823734324) (lf 96218744414351) (lf 96218744414351)) (node (lf 1585320401457315872) (lf 122609640030282) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3318163) (lf 8560181060790966075442) (lf 3318163) (lf 3318163)) (lf 927848738507571264))))) (node (node (node (node (node (lf 90119) (lf 1008911876090257472) (lf 90119) (lf 90119)) (node (lf 11745468561) (lf 1008905279020531764) (lf 11745468561) (lf 11745468561)) (node (lf 2105569) (lf 127550328922186) (lf 2105569) (lf 2105569)) (node (lf 3293453) (lf 8560262125584258891826) (lf 3293453) (lf 3293453))) (node (node (lf 5301739535) (lf 7084333429808762830864) (lf 5301739535) (lf 5301739535)) (node (lf 1531963) (lf 9298167925027583557696) (lf 1531963) (lf 1531963)) (node (lf 136355080093924) (lf 765686710691774472) (lf 136355080093924) (lf 136355080093924)) (lf 3227987)) (node (node (lf 1777801) (lf 7600869292068403839004) (lf 1777801) (lf 1777801)) (node (lf 963883583311200390) (lf 12818087948) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8389599349) (lf 118754504278028) (lf 8389599349) (lf 8389599349)) (lf 837759150552727568)) (node (node (lf 3557138469) (lf 9298023798844391161900) (lf 3557138469) (lf 3557138469)) (node (lf 65426780905495) (lf 118760074313764) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846315707) (lf 972875381952888868) (lf 16846315707) (lf 16846315707)) (lf 878301994572759086))) (node (node (node (lf 872488965) (lf 138551552344136) (lf 872488965) (lf 872488965)) (node (lf 32439284424723) (lf 8264979114614571089974) (lf 32439284424723) (lf 32439284424723)) (node (lf 1925283) (lf 1099000919121363032) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 115455969345604) (lf 3227941) (lf 3227941))) (node (node (lf 1224996691971784712) (lf 9297978747454954586128) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8389140539) (lf 1117024657037197384) (lf 8389140539) (lf 8389140539)) (node (lf 13429788193594314407980) (lf 8560181037701221892104) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3490145)) (node (node (lf 2214830093) (lf 7896071240443822080028) (lf 2214830093) (lf 2214830093)) (node (lf 12175328519692063694914) (lf 118760074313740) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135041812513980596) (lf 6567788569145960087572) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 783715955829489692)) (node (node (lf 162734700544036) (lf 9150666019036560490540) (lf 162734700544036) (lf 162734700544036)) (node (lf 6510288983) (lf 945860936248999974) (lf 6510288983) (lf 6510288983)) (node (lf 1007727) (lf 1098993765584617508) (lf 1007727) (lf 1007727)) (lf 819754099167117364))) (node (node (node (lf 10134560903) (lf 1135026965952036954) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412517) (lf 8855301948771138011194) (lf 64324987412517) (lf 64324987412517)) (node (lf 16376463589) (lf 666607514057605128) (lf 16376463589) (lf 16376463589)) (node (lf 3162419) (lf 9003056051943247773766) (lf 3162419) (lf 3162419))) (node (node (lf 14161240211) (lf 9298086833846011674640) (lf 14161240211) (lf 14161240211)) (node (lf 8388976669) (lf 9298276029010826690656) (lf 8388976669) (lf 8388976669)) (node (lf 16040911055) (lf 81371108376588) (lf 16040911055) (lf 16040911055)) (lf 3482023)) (node (node (lf 1319063) (lf 9150593952646429409308) (lf 1319063) (lf 1319063)) (node (lf 16174932113) (lf 81370236354580) (lf 16174932113) (lf 16174932113)) (node (lf 2039929) (lf 972858889278619668) (lf 2039929) (lf 2039929)) (lf 1008892084880695324)) (node (node (lf 8633913991695816810658) (lf 9298023799943902789678) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12765696389844703002650) (lf 972882534818578482) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1958111) (lf 1044926379994939430) (lf 1958111) (lf 1958111)) (lf 878307492667850806))) (node (node (node (lf 1812045835) (lf 7600761199080276983824) (lf 1812045835) (lf 1812045835)) (node (lf 12282388631) (lf 1008911876090298432) (lf 12282388631) (lf 12282388631)) (node (lf 9076870068535266164902) (lf 972852292208590856) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178821)) (node (node (lf 1499287) (lf 8855211860285916020764) (lf 1499287) (lf 1499287)) (node (lf 17248559265) (lf 122604673859592) (lf 17248559265) (lf 17248559265)) (node (lf 7852679219) (lf 1044932977064558604) (lf 7852679219) (lf 7852679219)) (lf 3383707)) (node (node (lf 6509830161) (lf 9150395803058917769260) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970752647314) (lf 1098983322371915796) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712114393) (lf 1098959680724369428) (lf 16712114393) (lf 16712114393)) (lf 94568939323436)) (node (node (lf 1433647) (lf 9150404814656219037748) (lf 1433647) (lf 1433647)) (node (lf 138553499271324) (lf 7248535620) (lf 138553499271324) (lf 138553499271324)) (node (lf 17249018097) (lf 8560181056392919564330) (lf 17249018097) (lf 17249018097)) (lf 1080966176089964602)))) (node (node (node (node (lf 1138821) (lf 1116998268757737507) (lf 1138821) (lf 1138821)) (node (lf 16174669969) (lf 8265069185507607035956) (lf 16174669969) (lf 16174669969)) (node (lf 106994141370981130044981282) (lf 972892981051457618) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 9003056040948131495986) (lf 3457297) (lf 3457297))) (node (node (lf 9731956871) (lf 6715425569931664982032) (lf 9731956871) (lf 9731956871)) (node (lf 102816351084699) (lf 981897974504865864) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315742795) (lf 7969795155348894924808) (lf 7315742795) (lf 7315742795)) (lf 3424599)) (node (node (lf 6107127827) (lf 9297969746852769595420) (lf 6107127827) (lf 6107127827)) (node (lf 48933166964805) (lf 122606686879756) (lf 48933166964805) (lf 48933166964805)) (node (lf 8389566517) (lf 134148204101644) (lf 8389566517) (lf 8389566517)) (lf 89619861930000)) (node (node (lf 3691372583) (lf 1116987273641525292) (lf 3691372583) (lf 3691372583)) (node (lf 119311441748167) (lf 14966161444) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298289549712696230074) (lf 4966613028) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 878307492130979886))) (node (node (node (lf 1409392645) (lf 1080977173353726030) (lf 1409392645) (lf 1409392645)) (node (lf 92487031319405306755432466) (lf 8855301946572114755638) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929278100447367282850) (lf 134153237332076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375401) (lf 1098997064119550020) (lf 3375401) (lf 3375401))) (node (node (lf 1319057) (lf 864770298124697616) (lf 1319057) (lf 1319057)) (node (lf 3959791645) (lf 8265123242996786741326) (lf 3959791645) (lf 3959791645)) (node (lf 7584211051) (lf 7969939270536971042824) (lf 7584211051) (lf 7584211051)) (lf 3260771)) (node (node (lf 10805813397) (lf 9298023790048298139676) (lf 10805813397) (lf 10805813397)) (node (lf 1695823) (lf 127550328922124) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 8560036929110215540756) (lf 8121147479) (lf 8121147479)) (lf 819744752848519196)) (node (node (lf 32438747504683) (lf 6862999539014284247086) (lf 32438747504683) (lf 32438747504683)) (node (lf 66526963769431) (lf 1044940128051331110) (lf 66526963769431) (lf 66526963769431)) (node (lf 115457138689183988937637950) (lf 127550597431332) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 107214463893556))) (node (node (node (lf 13355835527) (lf 1135030264486920288) (lf 13355835527) (lf 13355835527)) (node (lf 7852171285) (lf 1080966172667084858) (lf 7852171285) (lf 7852171285)) (node (lf 7047274567) (lf 7305577260705321746440) (lf 7047274567) (lf 7047274567)) (node (lf 3359031) (lf 9002984000946279481426) (lf 3359031) (lf 3359031))) (node (node (lf 10182836931262867980292) (lf 9298167898639304491024) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 532543) (lf 74773166129160) (lf 532543) (lf 532543)) (node (lf 1974385) (lf 4563697676) (lf 1974385) (lf 1974385)) (lf 3375481)) (node (node (lf 1269911) (lf 9298275991627431346204) (lf 1269911) (lf 1269911)) (node (lf 16175079569) (lf 81370236403732) (lf 16175079569) (lf 16175079569)) (node (lf 13872528070710259515480) (lf 7969885233938512265236) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 1080971123422527516)) (node (node (lf 1417261) (lf 1135002771931070510) (lf 1417261) (lf 1417261)) (node (lf 16846119067) (lf 122608834625604) (lf 16846119067) (lf 16846119067)) (node (lf 8658067569) (lf 9002956955159259398182) (lf 8658067569) (lf 8658067569)) (lf 1008913531129298998))) (node (node (node (lf 11476787339) (lf 8855139796094808195088) (lf 11476787339) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 8265069192104676802624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66528037642341) (lf 6272640657369000624136) (lf 66528037642341) (lf 66528037642341)) (lf 3342661)) (node (node (lf 14429642887) (lf 7084333436405832597532) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 122604673908744) (lf 614467) (lf 614467)) (node (lf 16577896691) (lf 118753161936908) (lf 16577896691) (lf 16577896691)) (lf 3539327)) (node (node (lf 12953329821) (lf 8264961094718503436332) (lf 12953329821) (lf 12953329821)) (node (lf 5973368853) (lf 105014769303588) (lf 5973368853) (lf 5973368853)) (node (lf 9445854497302812360920) (lf 91264431472676) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 981891932693938220)) (node (node (lf 11142328850567594819598) (lf 7896044232040197341236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778319) (lf 108858027098182) (lf 778319) (lf 778319)) (node (lf 9482761497348356702400) (lf 1044928579286925354) (lf 9482761497348356702400) (lf 9482761497348356702400)) (lf 1135009371618508858)))) (node (node (node (node (lf 1138823) (lf 1135014321366990912) (lf 1138823) (lf 1138823)) (node (lf 16174817425) (lf 8265105214304626065460) (lf 16174817425) (lf 16174817425)) (node (lf 1876163) (lf 1044957723190165586) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 108858899480644) (lf 3293461) (lf 3293461))) (node (node (lf 11745222791) (lf 7600869285471334072336) (lf 11745222791) (lf 11745222791)) (node (lf 855786745484361882) (lf 1008923970718318664) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040943787) (lf 74771757301768) (lf 16040943787) (lf 16040943787)) (lf 3473755)) (node (node (lf 10537361547) (lf 7084387479601361141788) (lf 10537361547) (lf 10537361547)) (node (lf 48933166964745) (lf 6375899148) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104933028069) (lf 81368424153108) (lf 139104933028069) (lf 139104933028069)) (lf 981891930814890000)) (node (node (lf 1035927981531652258) (lf 9298086849239174463532) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 135804116164807) (lf 860285396503117862) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227619436) (lf 7248314404) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 981891932828155950))) (node (node (node (lf 4630683653) (lf 981902379597906006) (lf 4630683653) (lf 4630683653)) (node (lf 8929043885775664726162) (lf 1116992771199664182) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7047258149) (lf 747672307484426248) (lf 7047258149) (lf 7047258149)) (node (lf 3162411) (lf 945864778902487110) (lf 3162411) (lf 3162411))) (node (node (lf 5570453523) (lf 8265006115321614434320) (lf 5570453523) (lf 5570453523)) (node (lf 4362510365) (lf 8265123247394833252438) (lf 4362510365) (lf 4362510365)) (node (lf 7449927759) (lf 972852293551194120) (lf 7449927759) (lf 7449927759)) (lf 3178861)) (node (node (lf 516129) (lf 1080949679992668188) (lf 516129) (lf 516129)) (node (lf 16040714439) (lf 134148203995148) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 7305712375291212873748) (lf 16712130791) (lf 16712130791)) (lf 864780749122306076)) (node (node (lf 102816082665643) (lf 8855247898978539700270) (lf 102816082665643) (lf 102816082665643)) (node (lf 8120901705) (lf 105014769516586) (lf 8120901705) (lf 8120901705)) (node (lf 2105535) (lf 8560054953404329705510) (lf 2105535) (lf 2105535)) (lf 1008905283517022260))) (node (node (node (lf 7305658333200028598407) (lf 1135043458626453624) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322573461) (lf 8855446063959214129210) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577798375) (lf 9002677715489687502856) (lf 16577798375) (lf 16577798375)) (node (lf 3326269) (lf 9003056061838852423768) (lf 3326269) (lf 3326269))) (node (node (lf 10537312389) (lf 6641602571436743295004) (lf 10537312389) (lf 10537312389)) (node (lf 1581247) (lf 122604673597448) (lf 1581247) (lf 1581247)) (node (lf 1657395039200706664) (lf 134148203511820) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3473785)) (node (node (lf 1237135) (lf 7084333445201925619756) (lf 1237135) (lf 1237135)) (node (lf 7718264915) (lf 972882532805312532) (lf 7718264915) (lf 7718264915)) (node (lf 136905775554777) (lf 7969939277134040809492) (lf 136905775554777) (lf 136905775554777)) (lf 1135014318951071772)) (node (node (lf 3020251149) (lf 8855446057362144362542) (lf 3020251149) (lf 3020251149)) (node (lf 16980386011) (lf 115461539381316) (lf 16980386011) (lf 16980386011)) (node (lf 8658034785) (lf 9003056034351061729318) (lf 8658034785) (lf 8658034785)) (lf 1135014320695902262))) (node (node (node (lf 24740957921293) (lf 6715389541134645952528) (lf 24740957921293) (lf 24740957921293)) (node (lf 1581239) (lf 8265105220901695832128) (lf 1581239) (lf 1581239)) (node (lf 7584161865) (lf 747672309900558344) (lf 7584161865) (lf 7584161865)) (lf 3162443)) (node (node (lf 1777815) (lf 8264925057125391384604) (lf 1777815) (lf 1777815)) (node (lf 6778593349) (lf 105012488142856) (lf 6778593349) (lf 6778593349)) (node (lf 16577880275) (lf 972886377069330444) (lf 16577880275) (lf 16577880275)) (lf 734172510832263184)) (node (node (lf 15101075617) (lf 8264979109117012951084) (lf 15101075617) (lf 15101075617)) (node (lf 7852466245) (lf 6375899172) (lf 7852466245) (lf 7852466245)) (node (lf 8255332443) (lf 1098969576328445988) (lf 8255332443) (lf 8255332443)) (lf 1080971124496269356)) (node (node (lf 16040452267) (lf 864790089333997620) (lf 16040452267) (lf 16040452267)) (node (lf 1827023) (lf 108858899685446) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 1044932977064706098) (lf 3227907) (lf 3227907)) (lf 105557948653632)))) (node (node (node (node (lf 1204363) (lf 123158389325896) (lf 1204363) (lf 1204363)) (node (lf 131954281660560) (lf 9298167918430513791028) (lf 131954281660560) (lf 131954281660560)) (node (lf 1892547) (lf 118760074477656) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 7248363588) (lf 3408159) (lf 3408159))) (node (node (lf 1187857) (lf 9150395787665754980368) (lf 1187857) (lf 1187857)) (node (lf 9224227823600260169882) (lf 1117012562409111624) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68727060930661) (lf 74774039003144) (lf 68727060930661) (lf 68727060930661)) (lf 3375457)) (node (node (lf 12550627467) (lf 9150422815860589019164) (lf 12550627467) (lf 12550627467)) (node (lf 57729259970569) (lf 6375948300) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135043461982863588) (lf 972858889278357524) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1134996725959720976)) (node (node (lf 2617548809) (lf 8855419034664868462636) (lf 2617548809) (lf 2617548809)) (node (lf 9076798002144061571222) (lf 122606687125542) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056891) (lf 1098987168514752548) (lf 1056891) (lf 1056891)) (lf 1116988376039227438))) (node (node (node (lf 1105927) (lf 1135024766928781398) (lf 1105927) (lf 1105927)) (node (lf 3557187621) (lf 9150593966940080570422) (lf 3557187621) (lf 3557187621)) (node (lf 7852564549) (lf 972852292208394248) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 8560262136579375169606) (lf 3359023) (lf 3359023))) (node (node (lf 14161191059) (lf 1008885487811231760) (lf 14161191059) (lf 14161191059)) (node (lf 8389140509) (lf 9150593986731289870426) (lf 8389140509) (lf 8389140509)) (node (lf 16175194319) (lf 81366276538380) (lf 16175194319) (lf 16175194319)) (lf 3285391)) (node (node (lf 188431) (lf 8265069172313467502620) (lf 188431) (lf 188431)) (node (lf 1843407) (lf 122605478903828) (lf 1843407) (lf 1843407)) (node (lf 16577781975) (lf 9002812830075578630164) (lf 16577781975) (lf 16577781975)) (lf 107212853280796)) (node (node (lf 129205167038635) (lf 864786790799114286) (lf 129205167038635) (lf 129205167038635)) (node (lf 16711885015) (lf 122607492431922) (lf 16711885015) (lf 16711885015)) (node (lf 2056383) (lf 8560090982201348735014) (lf 2056383) (lf 2056383)) (lf 1135006073083625524))) (node (node (node (lf 4899086345) (lf 6715317483540607893520) (lf 4899086345) (lf 4899086345)) (node (lf 11437512784544503578662) (lf 9298276008120105762874) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16040911015) (lf 74771354386440) (lf 16040911015) (lf 16040911015)) (lf 3473729)) (node (node (lf 1237015) (lf 774704902646890524) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 860285394489851912) (lf 1581121) (lf 1581121)) (node (lf 17248952553) (lf 91266713174028) (lf 17248952553) (lf 17248952553)) (lf 3219847)) (node (node (lf 2214830097) (lf 810742495758942252) (lf 2214830097) (lf 2214830097)) (node (lf 133605092909203) (lf 1044916484390510612) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303956283609) (lf 8560262109091584475156) (lf 141303956283609) (lf 141303956283609)) (lf 878301994438541356)) (node (node (lf 7315234853) (lf 7084369478396991160372) (lf 7315234853) (lf 7315234853)) (node (lf 2072801) (lf 127556167467076) (lf 2072801) (lf 2072801)) (node (lf 8657838145) (lf 9002812842170206535722) (lf 8657838145) (lf 8657838145)) (lf 927848738104918074))) (node (node (node (lf 1171471) (lf 8855211853688846254096) (lf 1171471) (lf 1171471)) (node (lf 16711688373) (lf 8855419045659984740416) (lf 16711688373) (lf 16711688373)) (node (lf 136905372803301) (lf 9002758780282980319240) (lf 136905372803301) (lf 136905372803301)) (lf 3359055)) (node (node (lf 14563844233) (lf 6715425576528734748700) (lf 14563844233) (lf 14563844233)) (node (lf 98531217821735768226848834) (lf 1099000913752653832) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16309182643) (lf 134148203823116) (lf 16309182643) (lf 16309182643)) (lf 878297594512916496)) (node (node (lf 417827) (lf 7600923344060025405484) (lf 417827) (lf 417827)) (node (lf 1531287650886631444) (lf 12818399268) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 16980599019) (lf 93465736462372) (lf 16980599019) (lf 16980599019)) (lf 1135014320024813612)) (node (node (lf 131403384971431) (lf 8855301945472603127860) (lf 131403384971431) (lf 131403384971431)) (node (lf 12987084341976450662432) (lf 118760074313802) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3211529) (lf 9002902918560800620594) (lf 3211529) (lf 3211529)) (lf 963877535526600768))))) (node (node (node (node (node (lf 155659) (lf 1008913531800387648) (lf 155659) (lf 155659)) (node (lf 16174669997) (lf 1080962874132201524) (lf 16174669997) (lf 16174669997)) (node (lf 17248821465) (lf 7248535626) (lf 17248821465) (lf 17248821465)) (node (lf 3326221) (lf 972875383295377458) (lf 3326221) (lf 3326221))) (node (node (lf 3154239499) (lf 8264925050528321617936) (lf 3154239499) (lf 3154239499)) (node (lf 3959840811) (lf 9150666030031676768320) (lf 3959840811) (lf 3959840811)) (node (lf 136355549880550) (lf 801715505026449416) (lf 136355549880550) (lf 136355549880550)) (lf 3293523)) (node (node (lf 972865490509791368) (lf 8264952078723155656732) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1035941177349128326) (lf 6375637004) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727597867061) (lf 1098997064119549964) (lf 68727597867061) (lf 68727597867061)) (lf 878304191582781456)) (node (node (lf 6778429477) (lf 963864884029227052) (lf 6778429477) (lf 6778429477)) (node (lf 103366625961301253300994070) (lf 122610042732580) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846250203) (lf 1044932977064558628) (lf 16846250203) (lf 16846250203)) (lf 837765199141748782))) (node (node (node (lf 1409359877) (lf 963883583041880142) (lf 1409359877) (lf 1409359877)) (node (lf 63225878470707) (lf 864791188845625398) (lf 63225878470707) (lf 63225878470707)) (node (lf 1990851) (lf 127556167499880) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 1098993765584617540) (lf 3260709) (lf 3260709))) (node (node (lf 1224996691971768328) (lf 7084387473004291375120) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 3959857197) (lf 1135039055815114824) (lf 3959857197) (lf 3959857197)) (node (lf 13429788191944845590572) (lf 891787500258377736) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3514795)) (node (node (lf 1946329101) (lf 8265006121918684200988) (lf 1946329101) (lf 1946329101)) (node (lf 12175256455500754599946) (lf 118753631862796) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135043461982748852) (lf 747678906567671828) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 878297595318222876)) (node (node (lf 162734700544008) (lf 9298239971626505338924) (lf 162734700544008) (lf 162734700544008)) (node (lf 5973401673) (lf 1004418176765280294) (lf 5973401673) (lf 5973401673)) (node (lf 974959) (lf 1044953867785797668) (lf 974959) (lf 974959)) (lf 878301994975412276))) (node (node (node (lf 11208302727) (lf 1080987068958376032) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412501) (lf 9150449853951027707962) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892455) (lf 6124985639985762959368) (lf 1892455) (lf 1892455)) (node (lf 3227955) (lf 1098993765584617546) (lf 3227955) (lf 3227955))) (node (node (lf 14161436819) (lf 8265123208911926280208) (lf 14161436819) (lf 14161436819)) (node (lf 11658900736126495391772) (lf 9298276037806919712880) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 16040911023) (lf 1098959680723648524) (lf 16040911023) (lf 16040911023)) (lf 3506545)) (node (node (lf 1319055) (lf 9298167905236374257692) (lf 1319055) (lf 1319055)) (node (lf 1974497) (lf 122605479165972) (lf 1974497) (lf 1974497)) (node (lf 66528306077785) (lf 1044916484390289428) (lf 66528306077785) (lf 66528306077785)) (lf 1008895937198424092)) (node (node (lf 8633859947400709554314) (lf 1008901980485648430) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12765696389844702937114) (lf 972875382422962226) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1958079) (lf 1098969576328691750) (lf 1958079) (lf 1958079)) (lf 107214598111286))) (node (node (node (lf 2885787659) (lf 7895909104260166680592) (lf 2885787659) (lf 2885787659)) (node (lf 16577388723) (lf 1080969471201968192) (lf 16577388723) (lf 16577388723)) (node (lf 1908841) (lf 1044909887320260616) (lf 1908841) (lf 1908841)) (lf 3195205)) (node (node (lf 1761431) (lf 9150359765465805717532) (lf 1761431) (lf 1761431)) (node (lf 1597507) (lf 891817738707189768) (lf 1597507) (lf 1597507)) (node (lf 7986896947) (lf 1098976173398310924) (lf 7986896947) (lf 7986896947)) (lf 3408255)) (node (node (lf 6510092321) (lf 9297969755648862617644) (lf 6510092321) (lf 6510092321)) (node (lf 8929206034056095482002) (lf 1099000914557960212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018089) (lf 765703198936973348) (lf 17249018089) (lf 17249018089)) (lf 107213927022636)) (node (node (lf 11142112669538808283150) (lf 9297978767246163886132) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 794719) (lf 134153237332036) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 9002956957358282653738) (lf 17249018081) (lf 17249018081)) (lf 1080971125435793466)))) (node (node (node (node (lf 1204357) (lf 1116998271643877440) (lf 1204357) (lf 1204357)) (node (lf 12953428113) (lf 8855364995867386429492) (lf 12953428113) (lf 12953428113)) (node (lf 1892581) (lf 972892974609006674) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 1098976173398786098) (lf 3490065) (lf 3490065))) (node (node (lf 11745239183) (lf 6862999522521609830416) (lf 11745239183) (lf 11745239183)) (node (lf 138001260109995) (lf 1008919572671742024) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315742763) (lf 8560090965708674318344) (lf 7315742763) (lf 7315742763)) (lf 3490135)) (node (node (lf 6107127819) (lf 7084369465202851627036) (lf 6107127819) (lf 6107127819)) (node (lf 57729259987013) (lf 105014769303564) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104933028083) (lf 747678904554389524) (lf 139104933028083) (lf 139104933028083)) (lf 107212047974416)) (node (node (lf 30239724199943) (lf 1135001672419442732) (lf 30239724199943) (lf 30239724199943)) (node (lf 135804250415315) (lf 134153237332004) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 115454224400420) (lf 2072701) (lf 2072701)) (lf 107214061240366))) (node (node (node (lf 2483134469) (lf 1117005970372755534) (lf 2483134469) (lf 2483134469)) (node (lf 102816619585683) (lf 9150449851752004452406) (lf 102816619585683) (lf 102816619585683)) (node (lf 1876069) (lf 134148204101727) (lf 1876069) (lf 1876069)) (node (lf 3424553) (lf 127550597431364) (lf 3424553) (lf 3424553))) (node (node (lf 1204243) (lf 7600923328666862616592) (lf 1204243) (lf 1204243)) (node (lf 8389091373) (lf 9150593980134220103758) (lf 8389091373) (lf 8389091373)) (node (lf 7584211047) (lf 8560235080896750436360) (lf 7584211047) (lf 7584211047)) (lf 3309923)) (node (node (lf 87971467575444) (lf 927827290380369948) (lf 87971467575444) (lf 87971467575444)) (node (lf 61028197556295) (lf 12818677772) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147447) (lf 9002758786880050085908) (lf 8121147447) (lf 8121147447)) (lf 878301993364799516)) (node (node (lf 90068884532267570048622626) (lf 7084360467899201519662) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 66526426882121) (lf 105014501408806) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105595) (lf 1099005860212703268) (lf 2105595) (lf 2105595)) (lf 927848737702264884))) (node (node (node (lf 11208417415) (lf 1117024662070427760) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 1116994970222919738) (lf 64324987297813) (lf 64324987297813)) (node (lf 7047274535) (lf 7748299118475156291592) (lf 7047274535) (lf 7047274535)) (node (lf 3424567) (lf 9003056058540317540434) (lf 3424567) (lf 3424567))) (node (node (lf 10537312403) (lf 9150666003643397701648) (lf 10537312403) (lf 10537312403)) (node (lf 516155) (lf 122604673400840) (lf 516155) (lf 516155)) (node (lf 1657386792662171752) (lf 118753161674764) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3408249)) (node (node (lf 1269903) (lf 6641611587432091074604) (lf 1269903) (lf 1269903)) (node (lf 131956429406352) (lf 122605479215124) (lf 131956429406352) (lf 131956429406352)) (node (lf 13872496543863466164312) (lf 8560181044298291658772) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1116982328255512604)) (node (node (lf 3020251173) (lf 8265069182209072152622) (lf 3020251173) (lf 3020251173)) (node (lf 138003407855771) (lf 12818399300) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067553) (lf 8560262118987189125158) (lf 8658067553) (lf 8658067553)) (lf 1080971125167358006))) (node (node (node (lf 11476885643) (lf 9150287701274697891856) (lf 11476885643) (lf 11476885643)) (node (lf 12953510069) (lf 8855365002464456196160) (lf 12953510069) (lf 12953510069)) (node (lf 7584161893) (lf 6567788562548890320904) (lf 7584161893) (lf 7584161893)) (lf 3162439)) (node (node (lf 14429905047) (lf 783712101901647900) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 1004418174752014344) (lf 680003) (lf 680003)) (node (lf 16846332147) (lf 127550328700940) (lf 16846332147) (lf 16846332147)) (lf 117660831105059)) (node (node (lf 1319057) (lf 8855256905078282829868) (lf 1319057) (lf 1319057)) (node (lf 7852417093) (lf 122606955348004) (lf 7852417093) (lf 7852417093)) (node (lf 2056315) (lf 945847186716147748) (lf 2056315) (lf 2056315)) (lf 1008900885470511148)) (node (node (lf 91277957943849737030778894) (lf 8264979113515059462196) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1843423) (lf 1004418178912763974) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 891810587452407858) (lf 3162371) (lf 3162371)) (lf 1135014320964337722)))) (node (node (node (node (lf 1204359) (lf 113262784528456) (lf 1204359) (lf 1204359)) (node (lf 105564794618000) (lf 9298122882434240004148) (lf 105564794618000) (lf 105564794618000)) (node (lf 1876131) (lf 115455969452114) (lf 1876131) (lf 1876131)) (node (lf 3326229) (lf 1098987168514752580) (lf 3326229) (lf 3326229))) (node (node (lf 13892706439) (lf 7896017190651223769104) (lf 13892706439) (lf 13892706439)) (node (lf 1126004372998078634) (lf 1117010363385823304) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16846250155) (lf 945830694041976840) (lf 16846250155) (lf 16846250155)) (lf 3490139)) (node (node (lf 12550643867) (lf 837755297430192156) (lf 12550643867) (lf 12550643867)) (node (lf 57729259986953) (lf 108858027065356) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104933028021) (lf 891794094777729044) (lf 139104933028021) (lf 139104933028021)) (lf 1008913528579162128)) (node (node (lf 1035923583015338118) (lf 8265105209906579554348) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118211661586583) (lf 1004400584578973734) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599029) (lf 134148203773988) (lf 16980599029) (lf 16980599029)) (lf 1008913530592428078))) (node (node (node (lf 4630814725) (lf 1008923977362178134) (lf 4630814725) (lf 4630814725)) (node (lf 8929061900174174208146) (lf 1135007169977581622) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7852630117) (lf 765686706262343688) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 7969939304621831503942) (lf 3244331) (lf 3244331))) (node (node (lf 10134659219) (lf 8855301925681393827856) (lf 10134659219) (lf 10134659219)) (node (lf 8389140533) (lf 9150593984532266614870) (lf 8389140533) (lf 8389140533)) (node (lf 7449731119) (lf 9002983960264349253640) (lf 7449731119) (lf 7449731119)) (lf 3244397)) (node (node (lf 778273) (lf 1116978477548503068) (lf 778273) (lf 778273)) (node (lf 13893165199) (lf 134155384815628) (lf 13893165199) (lf 13893165199)) (node (lf 16712130775) (lf 7748434233061047418900) (lf 16712130775) (lf 16712130775)) (lf 864776894858919964)) (node (node (lf 96218878664843) (lf 9150395804158429397038) (lf 96218878664843) (lf 96218878664843)) (node (lf 66526963769417) (lf 122606955561002) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056439) (lf 9002776811174164250662) (lf 2056439) (lf 2056439)) (lf 1008913530995081268))) (node (node (node (lf 1122313) (lf 6346382602065745772560) (lf 1122313) (lf 1122313)) (node (lf 16443154581) (lf 9150593969139103825978) (lf 16443154581) (lf 16443154581)) (node (lf 15638257863) (lf 747672307484622856) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 1098997064119713880) (lf 3350935) (lf 3350935))) (node (node (lf 12147990677) (lf 6715389547731715719196) (lf 12147990677) (lf 12147990677)) (node (lf 1564859) (lf 860278797419986952) (lf 1564859) (lf 1564859)) (node (lf 16175194345) (lf 765703198936973324) (lf 16175194345) (lf 16175194345)) (lf 3506553)) (node (node (lf 1564823) (lf 6715425585324827770924) (lf 1564823) (lf 1564823)) (node (lf 6107586579) (lf 972858889748545556) (lf 6107586579) (lf 6107586579)) (node (lf 16712130805) (lf 8560235087493820203028) (lf 16712130805) (lf 16712130805)) (lf 783720904101576748)) (node (node (lf 7315234859) (lf 9150593962542034059310) (lf 7315234859) (lf 7315234859)) (node (lf 2072795) (lf 122609640030276) (lf 2072795) (lf 2072795)) (node (lf 8658034753) (lf 801734196724121642) (lf 8658034753) (lf 8658034753)) (lf 864793393975787578))) (node (node (node (lf 80999653353768227677749252) (lf 6862963493724590800912) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16711688375) (lf 8855401031261475225664) (lf 16711688375) (lf 16711688375)) (node (lf 8121032777) (lf 7969741112153366380552) (lf 8121032777) (lf 8121032777)) (lf 3244363)) (node (node (lf 1319061) (lf 8855220867485170778140) (lf 1319061) (lf 1319061)) (node (lf 11953940559313576148996) (lf 74774039224328) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577880243) (lf 1044943972181000204) (lf 16577880243) (lf 16577880243)) (lf 878287698908119056)) (node (node (lf 303139) (lf 9150422824656682041388) (lf 303139) (lf 303139)) (node (lf 5973254165) (lf 14965833764) (lf 5973254165) (lf 5973254165)) (node (lf 8255266907) (lf 93463052107812) (lf 8255266907) (lf 8255266907)) (lf 1116987276527599660)) (node (node (lf 11745419407) (lf 7600923348458071916596) (lf 11745419407) (lf 11745419407)) (node (lf 1843297) (lf 1099000917913403462) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 1098976173398458418) (lf 3285391) (lf 3285391)) (lf 107215269199936)))) (node (node (node (node (lf 1597579) (lf 131954482479176) (lf 1597579) (lf 1597579)) (node (lf 131954281644176) (lf 9150666023434607001652) (lf 131954281644176) (lf 131954281644176)) (node (lf 1892515) (lf 118754504335448) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 134148203823172) (lf 3522847) (lf 3522847))) (node (node (lf 10035172900632860393480) (lf 9297969740255699828752) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4362559541) (lf 1080987063388209224) (lf 4362559541) (lf 4362559541)) (node (lf 68727060930605) (lf 1098953083654275080) (lf 68727060930605) (lf 68727060930605)) (lf 3408225)) (node (node (lf 14698373275) (lf 9297996768450533867548) (lf 14698373275) (lf 14698373275)) (node (lf 57730333745161) (lf 115461539381260) (lf 57730333745161) (lf 57730333745161)) (node (lf 9298276040563618513076) (lf 1044916484390027284) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1135014318145765392)) (node (node (lf 7046750245) (lf 8855446056262632734764) (lf 7046750245) (lf 7046750245)) (node (lf 9076798002144061472918) (lf 1004411579695415334) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056887) (lf 127550328750116) (lf 1056887) (lf 1056887)) (lf 1116999921649516590))) (node (node (node (lf 2617319431) (lf 1008926176385433690) (lf 2617319431) (lf 2617319431)) (node (lf 3557187605) (lf 9150666024534118629430) (lf 3557187605) (lf 3557187605)) (node (lf 7852564517) (lf 1044909887320064008) (lf 7852564517) (lf 7852564517)) (node (lf 3440943) (lf 972886378411655238) (lf 3440943) (lf 3440943))) (node (node (lf 12013723795) (lf 1080943082922901520) (lf 12013723795) (lf 12013723795)) (node (lf 3557138461) (lf 9298167939321234718810) (lf 3557138461) (lf 3557138461)) (node (lf 16175194287) (lf 747678904554258444) (lf 16175194287) (lf 16175194287)) (lf 3375473)) (node (node (lf 778255) (lf 8265105201110486532124) (lf 778255) (lf 778255)) (node (lf 1974479) (lf 860278798225293332) (lf 1974479) (lf 1974479)) (node (lf 16577781943) (lf 891794094777991188) (lf 16577781943) (lf 16577781943)) (lf 927848736091652124)) (node (node (lf 129204227498123) (lf 8265006131814288850990) (lf 129204227498123) (lf 129204227498123)) (node (lf 16711950553) (lf 1004411580500721714) (lf 16711950553) (lf 16711950553)) (node (lf 2023663) (lf 9002812839971183280166) (lf 2023663) (lf 2023663)) (lf 1135014320561684532))) (node (node (node (lf 9740205138888510980100) (lf 6862891436130552741904) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11437512784544503578646) (lf 927847081589669952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577781959) (lf 891787497707962376) (lf 16577781959) (lf 16577781959)) (lf 3506497)) (node (node (lf 5838921751) (lf 7600833263271384809500) (lf 5838921751) (lf 5838921751)) (node (lf 1441222253865320480) (lf 1004400582565707784) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1974505) (lf 93463052107788) (lf 1974505) (lf 1974505)) (lf 3391869)) (node (node (lf 4362346525) (lf 7600869300864496861228) (lf 4362346525) (lf 4362346525)) (node (lf 1089990970954113218) (lf 1044957719029415956) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 17249018101) (lf 972858890620960788) (lf 17249018101) (lf 17249018101)) (lf 837764099630121004)) (node (node (lf 59926403915789) (lf 819754093060210740) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843357) (lf 127550328922180) (lf 1843357) (lf 1843357)) (node (lf 17249050873) (lf 891806189405896746) (lf 17249050873) (lf 17249050873)) (lf 963877535123947578))) (node (node (node (lf 1140973579) (lf 9150359758868735950864) (lf 1140973579) (lf 1140973579)) (node (lf 2039989) (lf 9150566950839874437184) (lf 2039989) (lf 2039989)) (node (lf 1117024664621465828) (lf 765686708007419912) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440975)) (node (node (lf 1777813) (lf 6862999529118679597084) (lf 1777813) (lf 1777813)) (node (lf 98531217821732469624815622) (lf 105013292728332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007157) (lf 972892974139195404) (lf 2007157) (lf 2007157)) (lf 810737552788455440)) (node (node (lf 1368227) (lf 8265006130714777223212) (lf 1368227) (lf 1368227)) (node (lf 1531287650886516756) (lf 14965882916) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 16980599003) (lf 97861098684452) (lf 16980599003) (lf 16980599003)) (lf 810743601377476654)) (node (node (lf 131403384971407) (lf 9150449850652492824628) (lf 131403384971407) (lf 131403384971407)) (node (lf 1585337444088922144) (lf 118753631862858) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3178765) (lf 7969939293626715226162) (lf 3178765) (lf 3178765)) (lf 981891934036115520))))))
set_option maxRecDepth 524288 in
private def p24837 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ce33186328c23198c30846838d4e1a0a32bc6a70d2d183e353860e8cab195c32a462b8cae18aa303c6570c0d002634d80088c0b1a6c30246878d361a1a361c6c50d851a0636286808ce71b1433946418d8a1902318c6c50c611a2636986888d1b1b4c34646718da619c235ec6e10dbd1a4e37086928d5b1b9435645f98dca17e2348c6e50d2119f6372867c8c9b1b9432646538d7a194a33bc6cb0ced180636586008d571b6c35545ef8db617ba2d6c6ed0b591b8e37385ac8d631bac2d646af8dd216b2356c6e30b591036356840c8d571aac206461f8d62103230dc6af0819050630f81408bf3186c0a040098bf200222fac5f5001117be2f780089d2705dc21b8e92878b0fa41e2438987d60e221c3c3eb070d0e2e1f5838a86670fb4199432785da0c9a195c2ed06550c96176832487f30f9c1fc43fb87ce0fea6e0c1811b810ff60b383fc9dd70b5c7824ee782fe3b9a767c3f31d9d3b6e16b8eda9dd30bcc7744eb188c63ac2772c1651d813a7e2ee8e9e9d97124c7654eb589fa3ad2744c43b1d113a360248e8c84030b6c100433b87ea0cea0e1c1810385071e0c081c6838b06040e245278306149a136c2d904d90d7e179835e853b0b5c14e429785ae0a5a14ac2d7052906660bf8198832b05fc0ca419b82fe066a0e4c1810391396e0c08e5a8463060c1184235830608d21b3c2f306cd0d861798360832705fc0c9430985e20c221d0c3f307410e7e1f9839e873b0fcc1ce4239830608e2119c183046508de0c18236839706040e5430785e20c1a181c2f106050c16178830486cb0bcc1b2439987e60e621cdc3f307350f461f883d0812b0bc404a4e9585e63b92215c42b1dd539f61f98e7c9ba3060c74a419788c6065a30ec61d028134ae6958d2f1ba20ddc6e34f0b8836147a317c6d30c5d3bce0738ef3020d1a3e353868e8c9f1b4c3274e21836a0a526e6c117025d34a66948dcc9b8307cc03681c686171864316409580a6118c1854091812a02440114d55883a006c75543fd87ce17741fe4d439aaa0dac1bc83751a8535566aa837306de35126aacd5506f638821b1c2f306c534ae6e08dc306f634aa6e0c37906ea349a694cf0b1a520dec6e04f0b86e60dbc6934e2386f60dcc7114f098baa0fac78383530d221a4c37286e10d3a1a2c762813107113c1e088857906a60f12782c581052d10061f384009e070fcc1f783c09e03116424244bb897612e42164eff8d421b4636986d09dfb0f9c0b083fc9df730fc0938c529df329dc1a98a7c9def11642404e279a9638b41b68e2686c713f41b14ef58bc2166a779c3f31cba3b9c29e839e9b9b34bc6e683711b8d3bc65b38c1906e22faa1b1c0c706c53bbe2f08e991dc610b2776c81105461faa775c41d0036066214cc2d7053118ee32b863a9dd302f41b24ee7808e0662772c3f107e60d7a771c46108ba1722770c1b5052d08ae0be822a9dbf0db41b88c989dbb0bcc05e83629db7160414c4e998bc23a6276cc2f306c53b5e1788457060d39e60bf8459032918f673c863c9dab020c0f6429b85ae0a6a769c2d70b020a6a768c4c7098610b20d9c17b00ce06ca71ece3d1c520c5c7084e3d863a0c4471e4ecf81ce0e72739c2ed092639cc7654ecd828605340834ecb82f601ac0d9466b8d3619aa30ac69b0c293b2626e84d70b91185e32b86169d8f106420d858c9cbb118c72e4ec587660ff2761c4b305a6020c0f54ec187ce17641ff4649886e192275fc43b091e05ec0338e89036239dc3104ebd85e20fd41f9830a9d7715642b385c89d7301ac0d846458db6191275bceb7087e10ec7194eb79b2a10dc6cb4eb5818e0d9a12fc2d104bd17f601582f700be17f43334e9f859a3a7a759c02b05ed065e0bf805303f2065a758c2631cb91866372863c82530f9c1ff81290d3e1b8430c4e9d8a5e3a72757ce790cf93ab62be857b08593aae0bf81969cbb05fc72e4ea982160f1a753c4b309a53a96259818d03d93a8e1f381671d3e0ffc750c65f0d4b1a9c3524e9f82ce0b7a74ec2d1031a12cc0f6813d04c13a6e16b85891d3312e42e44e9787e20b5c2c585c89d2b13f406382349d17103474584a68dbb188c2fec6dd0bf93a4e12581dd03113a4635b86249d1f17c43324e8d882a103c1834e8b8d6a1b6c3554e8982ee00bc0ef81889d0f12342514e8585ee129c741c6690d6f1b2c35b46359d0618d233ac6751d071b6c3324e81802a00340304e7f887e093c0c44e7d8a8203bc1ce46138d7a184a254c6750db617fa252c5510c9a1b943664409895210242524e7581ee03c40ad40b9891a129a05bc0b9016e056a651c3f509920cea001c18304aa328a000c003000239d2736ce6d0c6939ee2d684d30dc639e637286be8cdf1b6c33a45f18be219ba73bc6db0c691ace073815a8be717cc35946498b26129a2fbc5f70c9139d624683288d0b19dc36586849ce70ca42fd86389ce3129c737c6751cdb1b6c35a4e6b8b9a134a734c563090d19e626f84828bf717ec33c46478c8e18de36586369ccf029c732c6a30c1b1b143064e6381d603b40114e6181c603840114e5f8106029272ec0530331396e03681f30395149e12880bb0469027e03a809e8a43149c2098520994702ec279823498630c3c18e83191945009e0138c31004a00a465e4c31804e31140178c30804f009c01680331865) (q (ReplayFast.packedGroup 6 0x1ea17ec44d05f90b2e0248308859301a403d41e997522e5416a85ad019205240a8812f05ae2c2c0938915050e0a2416c890f044e2da45d28bad086a2b5c11d864300660624313865305921cdc16d88ed0c4205dc56482cb175e3e642c886ab0892112c0f44ba99f4a2ec41298ad6974b190c7c585ad174a2da456b823b0066062431286b7175e3e642534ba58b1e3e945d885ad1732110c1bb837117522e942b08fa789e214727d2c5ad06f62e627d1c2d705b22cfe06384fd047116b62d68b3e89431adc2504f919f2e01e22d6c5ad0c873e445b445ad96d22b5c11d8b0b175e3a247cc86250d6e192412b8bb083d307a432185ac9f4313cc1194f9f854627ca7cecf6700f53e6e033807a9f3312345d04f978c0218927cac90111fe0a944864f9388ae0c227c8cbaf03be2c2a7c5cb6908822e6256bcf9117522b5c07d8b3f06ee2e6256bcf9117523e2c56b8f93175a158c5d8837517313e4e0d18b689f232da47c5856b020a2eb40d18ad69f1f137c10e4f8d89e23ba27c5c2d905aa0a0a7c4c2d905b63e1e02381929f0b0b3c2b986ac828f051c0a7812e9f073e0c4fa82a513d53e0e15582b714810d7620d830706ba0e827adc4fb1eb53e0629683af0a910cc604483309eff039c083408b811602340114f1d9e3a0b7a485c16512153df60b284009ef714c406f82609ef318ac30f4f77896213427bac52f04c13c162398f049ee703bc1d04f718a5a15327b7c113025d030606280c102b53db623a83209ec70b5c08b815a9ec3045c14d4489822e3b6a243c487081e12227afc5cd1ec53d460ae85d91ec13d0e0b08f4c9e3f1a043514f1b817608c2783c0ef073d3b86073839e8ca319442d6467f9e8619fa511c057014900fe77080a4801300fc2278008943f062c0d340438c0e19b201cc0390086008a50dc08903563d62508c1c713ff1044210852293cb110c29149b78d261a7a4b2c0b50011242e04280a2913b039c1d04135913a0d2c44e834902691b260da8ed2822b044c08a8022826b286c50f86c9026604d40b389ff113a176410489b713ca3c1a364ca1b113a0d0450886c9011226dc511890b041208144b289fe944722741a08a110d9202244db8209040a3c6c4ff49659ebe2592364ca1f113a288c36489fe9e370ae44b246c98bb23c1c3648f098cc20b7a511c89d0bb208244db8f0705a6279635f86191d4a09d44f2489d9e120f7c44e4a0988ea017475f489d9ea2227450d81651412288c4db820b13fe177478f860d0d463c6a511c89d1ea20cfc5088a091eda259450d81651e123dbc7b885cf14453dc60b28f1a9edf021434e86a30c3218347ac81d501453db644e8f51042227fc50d81651e3e3dae306865d1d3d3d467a88a1b12ca287c44e8ee50d461b0c7848f6b093e288e1f18a229ed7133c23a8a089eaf12cc041869d0d46186430686c31d863d5c0514f69894e3d9e30386ba9ea3286c50f85d91ece080c7a84f67943e22744db8f658bb23d8e0b28f619e963b927afc3e30576288a7aec53b0b910cc625b83309eb713dc2e44f59896e07aa7abc1d909a13d5632f86a5080117ee2fd861a9e9f00c403d4f49892e072a784c89d12163d3c1a38a1f141211d402e8f090b9a3d227a7c90b113a057450d8f4f1e3e282430686a31ea70ec41fd4f4f9436287c2ec8f4f1ea31b9c4ff4f4f943e22742ec815d07fe3d2c4db820312ca01d4733805d14113d362e783fe9e971a8c361860d0d3a186404184b31d4e1b4c0d080a49e930f7451146b387e61aca7a3c6730d453d1606a80cf00453d0e346838a9e1f3c3c2684f418c5619b279fce6508013cf630c86089e7702241994f398b160f42670cce103be37aa79bc05d1d453cd608883c69e67051c0aa81069e63011c7554f2f88b23aaa796c4b106613cae02e80a49e53118c1844f278ae20f1a792c085096202940d184d29e4710ec790c1df1d123a442534f0982ba0cf47848a110c1e12c436384d289ab16fc1cf44cf89aa16842674f1f941201740528085067e2842783c3411e0e282278ec60f0cbd3c6e1d884009e3303941414f178886121278ac6c309a53c4e25882fb06653c4633086c89e1f3bbc2004f0d821615c41a983c49e130294042833d14213c1e50884751e0b12c42694ef387fe3bbe35286c68c2318440524ee18cfa182276ac4751d4d07b625b81ec9d8b11647734ebf814a18442694eb98ae20f12759cee51d533994052463b8c76187a022c6ad0d39010e021804502b50026004861a9ccf399c77246118c221b22751c08501493a662e784009d0b031c27e82369cff002c00b80da9ce705fc7774e2785d23a12710c17f1de51bb62968f088253058409445fd85d217f2375cd431c4d1ba62ea8ec48dcf0b34751409f82ba027a372c2d71c411b861f48f068dbf15f474c46db80d639ca369c2d31da91b2e16d8ee08d8b077c75f46a785d23aca34dc4931d711a5e1f48ea8845300cc73f417d82fa08a216fc2cd05bd07ae16981ea835f05ec0d741b182f606c2331c1631cbd0ffe1f383fe85fb0bac17e42ff85d60bfa130c2d104c107b616981ec83cf0b4c0f3432985da0ca212ec2d104b907be16981ee83d30b4c0f4418982ee0622116c17d04590bde17482f686b30bbc1ac43c787d20f1a198c3ed0661050633181408cc3198c33046518cc61942321c6630c85) (ReplayFast.packedGroup 6 0x10c4600858f094e1ae43358ba316fe2fea600cb4b1fa22be45af84311faa2bb4034848d17462dfc1f783f107ca048c03d86070cda2fee5bb8fd716c62b5407e8b8697470fbc1f886290c4a18147ec4b7f96be2be40d18e89033e03ec56c823d1f7e2b7a576cb5f15f22dfc6058aed17463a22576cb5f1f522fec7ed8aed17a60da407e8c009fb718a4335843117a63f3618e86a69817302c7d48bfb06d63f327ecc6b700f6129c60dc12318353f5e5af8fd116962be424680691faa10c41f783f1063a1a9c713866d0b1e181c03d812307c93f56017803116ed2be607d8af916be068c5c64fd381ae0f927e8c1e103b62e325d1c19f17453f3e227844d1f6b2dac04a8b7a96c70c6417b4b4f82ce177416f8ea107f9010e02182f696972d3c5a58b4700622d7c219830f05ee2d8c03486690d6e0fbc1f88fb502460f942c78fd09f6b2d8c5a3803116be10cc1878fb505ed2d2e5a38b4f16962d7c1f7814b02a60fc421980311f9e0bdc5b18fd30b1e04bc1f24fd38cd21adc2198fd183c202e27e7c3f307ea0c74182804915a13f3607f8c009f9702140b28f3f9e7e02927e4c3f307ea113c2268b9d012a2f327e3cfa917ad2eae1f983f5175602545f84bf787e60fd45d9809517ed3f1605d82369f873bbc2684fc1886a00bc0c44bc389e602ec12a8236974708f45d18bc31f7f098c001490f8882243a7dec5491f771b44357467782821aa41fd45f58bea19dc5d64fb99dfe15427dbc41103913af60248ebc9f6b19b430381e100f53ece2b28f029eb30fcc1fa8f88985713cc11b4c1b8b1e0f9260ac0891eb12f860b08fad07fd2d7e5f08c1518562d7a60ac0ff1f52306c1b48c1498570dec1b88c2b1f4a30527d8c5db0962058c78acf1505bd3ebe2ec8ee51f5b3bbc2694fab8c0217d278acf150cb92c8e1b48b231f530fcc1f88f8a9f4b13c474a4f998cd60bda7c5c0bd06c12c661798eb4961b2c6404a8b0c9f1301241824f738b16047c14d4f2980a63ca2784c3e70a0a1ba477f854c9d23030476c4e7188b22ea2642c1d11909304e6098245048e3112609cc49049e316a5f9c41b03312f7603480789793040c07a815a976304641e84baf82d204ba5d6c0690653123419441b3891e07640d94ba984c606625d0c5810b352e661318234963f039c1cd4b0f861a0bda57fc5b70b622b8628d859a937715047b9490f806e0622476c069091a39c41944653805e00a461c418f816a08f4116818f0311187e02082d905aa067c0ce828301f6158c57945ef962208f4220803717420624314866b04ae03fc59282f7076a0c6409a85631655063e322862082fb01040ce810515c105265828591029205445898b1115fe04bc01b8441047a2e840c486210c52189431586150cd61adc30f82590ca62cbc32280b1045a138c205817d1cee0ba4020817905ae0b6c5cc8b0f163602e417b84a30b1e0ddc59285650a3a104422181cb1656018c23885ef031e26ea329c0b105d20b6416d82d5050e2c3c58d8b1f165e02e415288ed0ca6243a58fcb1b056202e45974653844e0646020817905ae0b6c0c8461f81620ba43298ba5163e0a1c30f8b0e963f010416b8b1e8c3f01040bc82d705b60b5411382a3135e06460c8818f0c3e17bc245806303952e9605880cc974307745974b9981620104143848f02fa06340d74b81891e129a5bcc6290c2a03325b6c2a512b52d6e20885229673159429049db8cc21b624d6c9ad031a276a58fc2db031a26b2573c5d70a9a3c2436c4add8bae0b7a565c96912a706344a949dd857a25e24b2c41108421472329c2d705b20b544ed89dd054623f2321c48f0945189e20d8413090916460f48aff1f462c7c1c0837316650e0616b82d909e6094c11941e985ae0b641288f1a83370b6c16a821c8083066c020838103d2068c7c48ad715b9112e74884a2833707a40cd8acb0b2207a40e6844b07020744313419b870201040d189650702010421a8ae712ca0e04020843503d2066c314866b0c86194c0f44ae7847a0622321c64305ed2b2e1c081a3008125960f48f89070200a401b8ae08b233e24565404183d23e242c88041184d111e034832880831644595838115e600a421d8c0300d20104314866b17ba2e6417b40418b22199c1c0843b03d2066c5f9804100520bac0bb815705b2170c16d8e89032a2b5c20d84471792090c5ad80ff073e3b7460984eb12c9199e2468c02870307a47c4838115a60094582438196e616445c482d705b607a416c81950832064c00a81cb088e106c00b803d0866066c7c48ae705ee199c2f9866d0c0e19942f88b7916da0bfc1c08ba5099a11e45d08b391db20dc45c04ba585b60b5410c821d039a027439b8b0497430b6416a8545050603fc12b8b850a8e2e3a5ccc59103d2066c18e831117e52e562788ed896d310840e54b0b80d22f3a573c30f063a2b9a225c2d705b20b6c0e2844b03852b6e56d843508662dca56dcbdd08822e2256bc2d705b20b6c0c980170472106c0ca4ac985ae0b645f38fa11775190e187831d0c851cde03380788ca73e2457046439f122b9a313cf8915b516462c881e88b5b124c194419b85b20b6c23180530335164616c82db1cf1112e20c8015033507a632181e916d22b5c11d8b99175e2c2c5d08441006e3e6474480690c52189430286b700f60af425344498c0a))) (q (q (ReplayFast.packedGroup 6 0x100281cc45309053c7e78f8f3aa013063463c4e95a0123a5281bc6d10a9d40d620d84210995236646c88d505462562739c5c70b7217142df84bb1ce606040c1903491b30ad414f88d8823b04740e3503584da053414e50339dfe153a818c5b90b66166a371c3eb1e1a15c434986e2898b114c23f44c1898a1302817c8e5057a269a816c5cb0a0a15326accd5906d23522815c2c311b540a62cf898707522632813c4711fb503b61ce839901da0c1a812c2f305e20e62811c18305e613f421647718eee1de4216476f8ede1dc421650218b6616fc07383bd0ada13c41ce501f849a36aa80ec2471b09266e2bc81110789265e4cb89a10756266a4cbc3b7075e265a2cfc3a7076a266a2a9cd9b0622364a2a7c5530b3e153a74acfcd06060c1c7bf80171d2a04ac06d501b82c2218212fc52f1fb6088c7ee86cd0262193412f500d873e40341cc501980da071a80bcaa90a16282a80ac0890cff037c33f50138a1a04d233fc2fb0a6219fa808c2bd11c53eae7d5807a9fdb17542004c13803a005c04d40ef81de09b2605cc0118160c5c6094d1781be0e22600cc011a2e40446d74c1398263fb2808c247049e361a328c2d10a6219447bd500f98ce0914647467f8cfe0cca806c0eb06c935366a28d4d061e3572805c14d04d940260058306a00f176420050058bb20fe268bcc011a3d302e6058d169c7b04f41994c319c7a30c2801c31d062e362a800c5c70b8a16fc136828d02b53ffe08f811b06c938fe715830f1c7d33e66848cf1061e33e27fec3b50a0a154a721ccb91c5e0c4472144a189421892252c4a51ef53fee32682609ff31a941fc4ff79aba090c7024ff581820d9265acff5196a329c1868c9c9feb3fd470a83151c553fd6188831b1c7d3fce2b584869827304c62a824319212b862dc85b315c1367602781989b030a042434d179b3a345c1238d809fe317547ee4fef80a63aaa7f6cc1318d53fae4ed85509e1314bc7844c31996630c464c4fe9995232ec1878c9e9fcf172c283854c9fc73f8c7f38c5d061a317a7f3c3150636362a7f2c3bb1dc13f8e6328d91062236627a3cf47080119ce33986d49fc302ec11a4fdf862e0c7470a40458af201121b3c0c106cd3f761db8fb908013f6e29785509fb3012476b4fd79dfe10027eac6d10d8107f60fe84ca92f33f5415b829f12f13f564b882ab13093f46286850b13513f3e0b5812e9f9b01241834fc9802a071a5d4c413081e098c5d480170471063e275818e9c4f10e471345ef8b2217ba5b1c03116c52c3e0188b0e9e13172c78446ed875a1bb25fbc0c317ed187e12b861e817310e405c46e987ce1ba2752c2d31d492d2e2208b4a836307640d84653806e194a34dc17b0d3508a60bb82289f7f10cc7e641b180ce123c0d84fb5816e036a783c5411e0d3ece22185611e01115622984550b913e6627982530a453c261d98f0884bf14bc12f4f31836a3dca778c41d082a11fa75ec05106090d7600b80eb06b93ad622d83069d2b171c2df83f301da0e7c733c04d02b534d669a8d39047a347269ac249047e3612605cc0b048a090c6a84c0b9a6a093c6fe4c01980238341278d3a980309141218d6297f7385c1228dee8bdf17bc5894bf782a605445f9cf5b046d2c8e1d68b2297af319411e8c8c97a7275c04188ca977f0a7c15189068983130421646e78bba1b9a5dec08509620cca5dcc5df0ad92ede2588fae95b30db41bc837715b22faa5d5c3a50dc226dc1fd4b9d82ca3d32591c5d51ee117de127824716e108ae7d9846704561ae4594846704562c0c35c8b230bed2c36129823495b33e945eb45f78456119c5818b7701f617da325c4f30a3d138e11f824916e110360f8829a845708ac586840d09c617de0d18ae489c73e941b881a315dd10361158fa5081a0ddc1b88105182110361158fa517ae0db40828bda84572c3421a8177012a0bac56c83f307e2192c5ce8beb049e0dcc5eb82f31d6a0d8474a8bbd015e005c20d84e317a6068c5728ee704b63aac11585f7081a07c42498bb68c972c340198435019202541f983f106f60c3c7788bb305e63ad41b08e95179602bc00b841b09c6090c325822b04b60662325cf990c952c365868b77174f0dec5c94b9f802e2fca586cb0d1f4a2e0a586c37116ed025604a83f307ea3ed204ac0951801102e1318282812b3d645bd8b0d012a106c23384350d72102c124803303b6049c322cb790311102e1f983f1015e02cc1b38ba6812b102c5d5809488173af45cf8ee71e622dec5fb8435048607945cf81f117722c3401981d100ce06243108e770c8a06c42058bbe97ef119c5fd4bab9d7a302a5bfc263046a005c5d4409587e60fd404a4ad9889a113c5fb8bab020a2b640d18b7e977f096c1318bbf016208aa605cb9f008e2ea2600c1a315b12fee07d8b0297ef11342278bfb17ee3e945d383691f912fee226844f08ce0dac1bc8ba71f522c0a04acbbf012a2e5a5d3c3f307ea2e9c04a8bee95b30fcc1fa8ae9012a2b62586c3f307ea2c325d1c19f03462b625bfc3f307ea3f3a581c6b916052d2e01b82f695f30c4c1878bda95db059473346b98d722d2c7e88af915da12340348fd516be10c45d18b7f01f6068c7498afc96ff1ae45a58fa917062dfc56a8b4b15da3f5c5bb4b7f972603f41b58b868d732d2c7e88af915da3f54034848d16be) (ReplayFast.packedGroup 6 0x2a8c53282bd12653fbe23a84ce9fab3f542a44b6388662d8a587c439161d07f624a81fc9f9f11048604fc38baa4182046c5d301193f062bd904e9e7712dc79d435d8a760d726f6c4631fdd114e2dc85b308a63f042cd4a979bda2a841d28a969f83146c8584f41a132401a75ac3351d693bce22d842c9c9f3d047444ded876642b266fccdf03be07646bb4cdf99be074c6664d73834e18bc32d4d679b5a37b46844ccb83c2075c0ee8cca9ab703cc0ad44cb88a6132a693c6eb1a860ddc1b48d5a99c3011c85d40ad815602b266cccc903aa359a570ce4f06e2358a33fc67f145f42e4691467f86de0dec68d45c59c62067c6e3459f9a2a349c0cf8d46898b3364666819f19dd02b626c80ac898333846b940ad869202b2076c19d1a5902b60568ae10b7216cc2cd8517098a144c0b78205041e09c412b81e303021254779859f1f823b347bf80a90396171400f83d1098203b482086e71bd60a8c52583b514ad03b625580ed145e36d433f4a2f969e28bc5208a610dda298a779c0ad03c612542dc85b30b36094c28b851302de08142df80f520aa3b6c08d811f06ca43348554deb92660ed44a2459f81ae167a6e9c5d91f8640126dac9330546292a22ec45d03291a6e48982a3144918ee249863b0d3517fe2ec8ef309a1167e7668fce83fb11740fe40ad8b7216cc811827b015903b61f183d720ed02b61a482190992131c26180a9015a431c6da84871ba602742df83e307ae426c8538deb215211d42ff80ed18623b842cf5077a0fe30c22ffc1e50b1e08ec2df83c101ea03fc83b83a1004e422c289909d213e319c2ff8c82a13f35ec84f8cda9bd737ac6bc50a7a18e121c6e990a7219f25ec3738988a0ef13241788eb5003241da6e9c5b90b66374c811c5170b35374e2438dd281db03b483f90231dd541fe75a801520fd431e0fa821898ef32cc63b819f18c9429e6bc8db51bd735ec86381d92191374e6da8c7a9af3374c8534ce199c235e40ec8cce9ba707640ef8c589ae737ac68281d11b5131ee63d8dd31b5a067465c4c7b9ae631a40cf8c7a9ae7068c6b950cd88b60cd4265509788e642124bac975212d432e6e7819d1b4d3f0612982571d9a3b6a2ffd0cb0bfe30d261dcc3b061e30fa2d6c31d06223912035c06b0b593a461bc8c4a99af076c0e78cd6986f073c61b45c58b8e17147484cdb99a2067466d4737a19630cc0ea8c588bff1cdc2ff86051cee18a434d8fc11955432e61a81d118d930d661a819f187d432666881a11991431e6bd819d0346074466d50b59a52067485a4db588ba36d2862c3691b4935b66cf81a11ad935ce6b981a11b59430e4878f4116951b76131825880bf00a402f86dd0311430621c84331b5942fe1b88da2a17b10d421d84411c5d42ee22e8eaaa0ff171c2e2801700a241fa658ccb11896313c1b78c54996342ec1bd8371196142ee64f8373192d42e61b88da4a16f364c6b581a118b931b6641819f18d942d669481a11b5e388c68f50b39b1e34541b98d96a163145c24250af84ae041a856c3a9152942ae44e83c0a1532604373899e9b6b07e410c826f032935ee6bd81a10346359a6bdcd7b033a36d2853cc3703a630ca6f6c1d11bd932166208c8518d133860e98ce0a14b0da41ba8cb0a147428c7158e3306d63892851d0a306d20dd472850a39cae0dbc725506989fa41a2850c0331895427e24781d900ce3da403c509d88723ada84bd097124d426e28d8444a12b4254490897b055a2902260c5b90b66166c5708513098142662ec8faca12f290c156897ea12b425415c82a312e5425646e82a1122d41ce2eb907305bd424e0608360a12306b460a508fa00e11c47d6508d88e2134a076c5bf08b603b4829508b8b8e17147fa50898bb60b7a843c5db09a142168028eef9dde133a841c31119ed42062ec8f0e92eb25d448c82a111c525d615c82a312e941fe090815a823b3bac08e8edaa0fb41f415282bd123141f652c82a3128d41ee0da8f60a0f315c408583c4a0ef16e42d9859b15c2144c7684a5d853e297248ed077054a0af448e5077929a0a8c52e50638b7e418a7ebc5d5075a3f5c591507590be22ea038c14d02aa01c473050558b8e171424a81cb20aa01b40ad507393b6153a836c2b720d9217e42f88610562229a838c2a9055624b2837c2b70556291a830c5d720c1273e0428083139d217e15282bd10bd3dc64ed8f70a0db0aac522506b8d7a1652834c0c706c940de2859036a0cf05947f8506586223902831c3351fc9034e069812e83df02240f750618b962a1282fc2a91481415603790549e8f3d1c190505d924e290c1588a84a0b71b447ed5059854a245a82bc4f3046902362ea85d7150101560468054947314b42978a389fef3fdc6d35055892a072a829c45b060540562079014a0a32a2449482b11489413e2898ef4a0870a7c15a82b7123d410682083a9208541361db83ad14c1405620884ca94eb0ad415b894c8cff26fc53a8a6d01122994536867f145529e63fb873d056a1eb2517c9c314d229e45389015145d412e005800d013538f60268306871714b417d8e3d0715412624a81c6a08f01bc0ad50459dde401274ac5bf07763a547f25043874e29a2820ca79076a298274ac45b1d2940fe15887d8a07b0c7461e404587ce011477e503b9faa153a3b2c7670eca10b278fc2fb1e3e)) (q (ReplayFast.packedGroup 6 0x410e17983b1076a0e9c4248ffb9a0220da651c09919453fd61258d849fdb13e41af4fcf82d23d8a7e4c2bd0c053e7e30190431f3d3e5e1da8a829f2b15fc1b24b559f2a092c5aa4f959f2a348c1208d129f2b08fc1268d888ce719cc1904e0387662a7a165c45f0a820b2a69cc52f1c0525561db84771e8d091e123895494b7358468e82451a71252e828891b9296246c15e8a5a92970a8c4a54f6d9b2236841b88d1c9ebb13c41b24f57a17a3f3c6ca84311b253cf628785150859395e1618a489abf178c5d04d079a0e357c1ba8d649a0f0ddc1bd8e5699ff254c67f836f1a0d3c8624b82989ddf14dc1ce4e6d9a8e0de47184de39a3e08fc6c34d0181ce14dc1de839c99c706d41004acb82162b2a611d0070d4219c47b64c1d82ca3fb2077c54101dd25564aa8d9684bf11c412f429d837a162414e4c0d8aaa0f025fed0e906c92f1620d841308fd2e1626f848696ab092411e8d3c964b0ea42a843af8a5a0ebc83f44a783ae129c7368eca9597058476089b70789184e20884210a4902c6058817c8c073e5482190711229063e1438aca8163307416b8ce3184602c45e28fa3178630341b88b54816302c401b8b8481632ff46718c23087202c45928b8500d20784246823d1d123c8431086290cde1814195807b07860ac47c6818f181902c65fe8b55016208fc59281e100d2049c03d86030c260332671cb85006e164c0ee8e930c4a1adc05c8bfc99bf0fcc7ae41339eb608e2053c1f71d5502860508133014d334e2e9865b0cba1b4436190d50aa1097e1db85d904bd2f9e0b1803f810a00fc5de43c787fe26dc1e34be3881e106c2924bd9832a064c20c8fc897ab3bbc7724bcf80ba32ca5ddc09921d23fd20e1c1c300da411a5dac18d010612cc3698f3d01492dce2598b438bb23eb486b4b138bb23d5c86b4b0b87920d7a564c473034d17be2f78b04935b334c0e78ce292d306040f14955848e37dc1218d4a92a70da41ba8d0080ef00bc0c48f9700ed254620f84170901112620c841108fd089e0c090b8822b0454097419199be378c6ca81d119e105f60c8823b02fa07345b98bcf17c62c4c246843b1d122c2c79086290b2618145f38fdd04ae2d0a112c563090d06465b9804105ae0b6416d8191044a08f44d6422583222dcc589802f047a05f40e68b73179e2f8c589848d08763a245858f210c520ac4224419185ae0b645dd8ac9167e3c6c5ea8373168505f65b989531ff606441138b43044a05f45dd422580820b6412182250c3f06344ab422796e63fec0c8895300820b5c16c8f1b177608940c68957048a187c5f3422585b20b6c4a7822312a1064658982d505b206444b582db0476254c5b982d7044a2ed40e28be3091610ec1528f20844b25a45dd828712a506464b48bbb0476254c113822516e60b5c16d82d5050e2ed40e28bcf17c62c4c24582ed08763a240178f210c4218ac152819112a925a60be8251168505f616c82d7167e2f545b9817d06da2f624a9c96900820b5c16d8ffb12a525a616c82d712d23fee5b981dd17c5085e10c834b042d3f76016812700f5392e2b08f169ab33564712cd5f1c560dc47254d599ab20ddc1b68e2497ef039416c85410b9209b4138829117ed380e1db85d508ee06347ed8fdd0d9a04c47fd4d379c0634f41b78d369c070dec1b88e029d43435c7509088a22b14dc1cc468b8d261a2a22bc4570605444e2788ecea223039c887c169020d442e08f858706c6442a886c11f2217162c14c5109982e0dc45f2510788ae0b2a882c9db0a95440e221851c9e730a0410e4587823e3ce22c1c5830b0e10b2880c1f11bd943fe01883270cea0bda5f6c38d17d943f62f290fb8a6e15b287cc3e907ce0f641ef8a98a1ef077432450f591da1434744432787da0fa4193432587da0fa4246832485fb0fb41f582fc864f01a419350f387960d941b0853b1dc1400e246832a9bbf12c45f04d338a8a14142908e548c770ef4868417b82f618ea29cc2d90a72172223ec05321e911ee23e847b0859091e123824f048a34ca63fcddf1bc20c5c63f4cf599da33d41878d028aa743cc80185529817041407f8c0aa1eb118c18350f398ce31741878c5ea1e314f41cf42479a2a091c6bf50ef8832104424250ed9eb608ca80bd013202d43ae6468c89061a321a809c505202543a627c84f50b91439e29d85c909f20e82872c4590331438e27784ed0b913dc60b185d71ee20b7a870c5710b293cae0b18f2a83db02240f650df896e063436950dd8a6a14cc2164f1d82c63c7286dc163010a176c2588ebea1b309fc2434f1d9e3a029286bc5d91ef918f623985d301063a9c31e8ea4a1ab169c26950d38a1e2ee2868c537073d433625980831411431e18190532183117c2e450ad9f0642b2832ce2d20ca32da84fc3af213d42e60bf8200a07711c481d908ca163013418250ad94d60a7c528508d8ba6423284fc4b10ba611c426986c10d8e1a3484f50a79e3a028a7eac4711fa9427e341838aa13313c41af508f883611fa83fc4710aa141f65708e30a0ef0acc1608a6a9fab3f542694b6d92b22db44b35061809201827f5cfeb05bd41762e9908e9eab175c0b38e9f076e3d52115c22b16bd39066c0821e97c317645f04df19caa0c5c72040b3816602c46f84ef385e23bca4a5c2a51295413e83e905ca04717642e78a88a00b) (ReplayFast.packedGroup 6 0x1c4c41385cd02ba202e04284b11411201e1d888188fff0f8c3a447f78e921edc3f181690fed1ff61d3873c8ff7035c80947f781ae37323ecc3a710351f5613a85268f8b09d411a478d85e20bcc58f477582a617223b5c7a713761ec2323ccff19d908b605a8287045a191c7654767822e0a521acc3eb07d20d620bbc177087612347bc81888ec701841f0475d87c202ac85c83e08e73092c1248d608cf3084404445259f923e7a215c0ab07c3105420e82f107c219e461843e1882a10741f0842b0a4a19e4385d0cb03461bee0d08d708a4b31dc20a841d0cf10f8613887ad084e008438583e10f8e08d46c282230fb636141208d350a4a36aa1f0c70b0df60f8420a841d04b602246aa82771ae212140d08da687c31eb416e82b7169e29e441283e110391c2e37d87ad0e1608f439c470b8df61c2c0d1819d0eba098c6e7475d882a107413c84848e731eb420a841d030a068c0ce87671c0a36ec24182071aa91c2e2138021046a1c2c0ce842b1b751c2e11e87ac8a4b109c01084150026149424480da8df71eb421380210df608d45eb46fb8f5a2f5c17882f3137620646568427004208dc1428353176d1a5621c86a68d2712cc258882f208e1e7a340c281011119de1798d431c5a19066b083711c9917e62db859a8a731f544dd883c870b0b441698784866702242f184270036105420e801305e20bcc0308485186242ac13d85b70a46166a044c385102a446c12d878d0cee1fec04484b70a72201c320873902c21fdc1d883e706660b4c17882f302160fec34e867d1e7617e417d80dd0ffa0d2c1d0880b0a6e445a33bc341066519061c283e3102914e61a4833384b6087412d878d0e16020c1c2881505a60bc417985e10d260f8c1eb83dd0e721ffc403815d02160fa419f87fb0fee3d4c34e867d0bf20ccc06e82fb0ffa0fcc4dd83a10f8a16dc2df85391a72204230ec3a31a4d028e0b280a2870b0e1440385cf0c3a1c2c0b283ff0d3a1bec1c288070e16059412d878d0b9e0f9c34a82d305e61a4c356833f0a5219dc3fd87f70d02204478f86408df70e14403861d0e16096c3c68f5f101518761c288070b9e0f9c34a825b0f1a0b4c179834b101612cc30e83410fee1fec1d883f91ff21a74358867d0cee3c4c32088108d030e8c1d290250ff90e1685e8385050a40fa1c2c681100e0e143fe86db81ce1dd21c2c3851022172c349825b0f1a0b4c33b82f30fb2161c37187fe8d2b0bcc2b9907e8d031a4c1c288110b9619dc12d878d05a60bcc1f381610d02100434e86a50d623e1483f469384b61e3425984b710160cfc3fd468187621fda30ec25b0f1a020c044870b06821fea1c2c2f3070a161c81f4385870a201c17987ff0c3a190668087fc8c3b05842e783a51e1a26dc2004385868e202c86a87fd07a61ffc1c283490e150e1608583e902ba096c3c680830966173416982f105e63c341a986e30d2a1a4c30e86410d020ac41c28ec3177a38d416286da84b7096c104825b0692201c37d873902c2411c3fd825b0696202c25885d91d821fdc35186c3101611d426946fb84b6081412d820d04b608243b183e3102a202c24f90470ff612c41ef88070fee0ec46e9425b99f21dac3ae820b04b60f7c823834e84b7082c213825b004209ec11a86fb208e1cfc395874d010a12c41018723030a28bc3a481650bb2282439e4a2f8e56109c010841500260bcc1ee875501b614942868a2f048d1eee828812e8ef3174c04284b108e63afa3aeccf90ed609ec3bc875c8efb09ac0cc475d84061d7413a87d505821e9a3aec2750eb91de61f182750e5d1dae67c877904061daa3bac2f105e60eec1cd476b8df6411c3dd876b010a1df40ae820b0eea12c42e68a090ecd2ede17987db0b0e206a3ddc27b057e0b143df477999f21bec1ee91230416411c2138415084610743dd876b0eea1dbc5db847305021de23ddc15d208e01d4864882d108e242c30686a307fe446413e82bf0f75432603a801b083a0a0413a827b1de2066466d8aed057e1eda66dd0c90346336a891c20319f11c063e689bb106d1bee380871704060f7c37b83dd0df60b1438f47018e02082c38c47018e020a0438d51218e0626ec38947018e021bdc823871109623ee62398be08e03411c38883ed05e63ee438182d10e021c6c2ea852f04161c64258911f0d3a1ab42b78bb10e2a15c41f1871ea23f17541fc83b70e1d1c0613e870107c61c7c10182c10df53ee67dc82770e353ee617882f313761c4c29683ad0baa082c38c84731f720fe27d6cfad07f1446688c88490bb2213a88cc5d30baa211a828c11704713d3639789bb0e8118467f7805d0c2130de61b8c328cef0bc4179852f0a5a1f144dd87fc8a7314e429b87c50ffa0e9406f867699f3411c3fd870b20a20d1c4038165010a33e41f188151e9a1a8c3069119014944760f0890a99f3414410387390e1641443b180750fee1d8c385801b00260bc426f806119f2154c02e8d7903e230d288bc81120bb0edc82e50d58a6e0ee48125051a08e1fec40584b10e16021488b88150b9a4464828880721aa28243fb5119a2321c2a88dc3d70ffd445e3859117223301743fb51179016411c3fd80851d660f7440350d582ba42f61ef8738a173006c0098060a08f1324823507f8fb215c42c387fea0a30214759c1651d65411e17880990675)))) (q (q (ReplayFast.packedGroup 6 0x50434e86910d5a3cd41e282e71066411c10942e786aa12440a086a10da21bcc17382f1096e12d419787a304b60a8440c850906de3a2c70a428b808a007c1ec875485130f7c426421384261e8a0a0c5d5070d0376179856f0af22ec4422401f884e1054022851d050a036c06f8021003e108c15880dd109a17540b084010d3a0504151825b03960cc411c82f305160a246eb8ddd06de3762198c2b1008a0a8c04482a904de1efa0a0c5d507ce14e416786ad042605043d14213896e12cc419833f10a5037606d804505620cc406e85d304250cc62bc83d31089037602282b101ba0cf441940dd808a0ac406e8213868e214a06ec045056203741a4871e81bb0fb406d8045056214e416784b10d621a0c04286db107a3c4c412404587ae0f7406d80df01ba011441f85d506621db4109871502ca100435486611d3e19e2198c5d5067e20a4198834b0e290cc606f8f7d0d3a1864150825b21221e52169ccd719b1011606e82850042006c00f833f0696011412d808901360b541f1880702420f040b886b2808b011415187fe808b0f8c06d85d5067e15e41f482cf01be0114408873f169e096c39384b706f9011602281418546096a022c0db05521bb419f82d30662036c2ea82cf01be05043e484b7008a09ec3b5414181be1754167852f008a12dc13d87ae81bb036c06f82f105e6446406e884710821bb441c89bb07f21a8434e86a30c9e1b4430c86c30282096c53c879a82830a8c1f1874c81bb03741f1874305521ecc1518a2e81bb0b3c2bc80dd07d2446438980db0e021ab435f814086ff0d4c68b41418e26423440e40dda232037c06e814106820dfc25884b30f2211b65a7825a86ff446406d847301be3eb21bec6ad0d3a0fe20a0c57907d20b3c06d86ed103614bc0a086ad0d3a447a0a0c4b109661c4482386fc81bb04442bc82cf02ca2eac06d80df21ae1a74348816507d2163c1e383c506aa037437781410a5e1ab425884b3104e411c3c9414181be435c35186c30d3a059417385750d5a13447d7852b091a11b47458ea11626096c40a40dd81be435c354869d02ca0bc4179837d0aea1ab429483a101ba0504041808506fd15d625884b306ff1f24823881486fb037c86b869d02ca14bc35684b306fa3a8412d437d81be435c35086d1204e1e3a198c27b0f010b4e151808881b735c442483e70b2a1a7406d9119109e1a4c16983310d5a14a406f82f105e60df2198c5950d461b0c306869d0cfa35c4424837f1086036c42786930de20b9c2b885770aea0cc4823825b105e19dc38d908712162ef47d781e1089a10c474546778662096c1bf88430ae221542138415084610741f18751057208143b8433186fe210c2bc85770ae2165435186c30d3a19f430c8d711092036c42786932232037c3cf86890112059c3a09081086219dc38d8341105e0cc42538c148d131e7c1bf88430af21fac2b888550ade165406d884f1ae2446442484150846178c33b871b041e04747cc859a8cef05947a542d3859a0b4c12d879e8b2b35c442480db22320e1e06f83f886ff0dfc1ec875086ff35c442483d710aa0bcc2c387eb0ae60b3c06d884f0d2644641f380df05e23bf434e86ad0a520df6855875c81b70bcc06d858707ae1fac42a83d905621d4206dc427082a0df41f1875101b6148c5178d7110920cfc417816106fe1a8c306834b0e360214795882086ff35c442480df07f5036e6b885e101be036c33b85e105e20bcc2cd85b72155036e3a880210026036c13d8ba11dd90df66b8884910860cfc41780df084e105428e885507ca15c41a5871b06fa2e7441d86a10d3a0d4c3468691078a04e41c382fb10410df617882f313761f442b88d7110921c6c5ce86a10d3a1a24348837f078a04245d780df01921fec1be437f9ae221245ce86a30c1a1a7c35e86a10d121a7416885710b9e374c6b888490b9e0cfc4178427082a108c20e837f06de165488e87710422035c04482b702690dfe06480df0ff60dfa6e9c33f105e35c442483e701be0bc417986771ba60dcc1b88e1f1c2e0cbc3568e358a5242aa6e9c0df0cee0cfc4178d7110920f9c17882f31ba642ac29486ad065e35041b78d529ba70bc46a8836f1a7d35c66b883d3108535c6410833d105e037c17882f30db620ec17d8353080638da693c47720cd1f3e06f854d0a9e14bc3e747c5884e008421187c5023933e62598be097af175477e4bb7810a020c39f90470e4d14e617882f30a5a14e2589c16516251f3e3e384710f9d1e3617986ad1f0a15c43c6476b85e20bcc296852f0ed52c8e0b28ea894f329e440f8e9d0f8d29e606f84771d4e3f6c3e74a2f84f602224dbc7010fb2037c38984711f791c0617882f30a5a14bc380483587d60fa441a47c985e20bcc3e489bb104d206e17882f3224120662ea80df05e20bcc2a68b230a7314bc29c481585e20bcc3c289bb0f25204617882f30a5a14bc7a6480781be1d723fed06b0d3d08b6275822c8d3305a46e640df81be1a64821881c8fb30b34169825b0f2d1e3641f85870fc51d062ed84d28e2712c4259882b208e1e5a34cc3a50e25037e38983a707d60f741ef83d3104a1ff43ec8f0d0752042c34c882104f21f1c1a4833d05a2037c387881702ba02140a0471387461e3440388370e260f7c3a04713900e20dc1a3881910720f741a4833d107a) (q (ReplayFast.packedGroup 6 0x22d200dc5db1e29004e01080df0eba004c00f83bf04fe1eda009c01300360acc044401381be1d7400f83bf01be1d74213841508461074010876f020a083400984cd082a1074241801f05e608142b280ff1aaa085685a8cb0841b004c266801f069e411c79c4021865e0cc200dc281003d004e13e802106fe006c19980df00260854106806107c20cbc2018716841b0d14106834d04b60cbc3e6425b8512063412d4289865e1e5a12dc32f0f2e007c179882b03da18fc3278f7b1ff50856044825b042a1c3a12dc08904b6006c20e8199003e037c00982f1042a1c0c03086fd07c206342b58c7318f20c3c638427d8042007c38c86810156007c06f83e1077e0cbc4234021813a0dfc00d8333003e037c009806107c200843e385650ad60a24044827d06aa1e9a144c01f065e0efc3e6402186fe0ccc1c280df0026006c04e806107c210740cc801f084e00842b2828904b602243c7827d031a08d43d68c7d18ae0914637428981be004c00d809d00c20f8400f8289077e20721c2c0df0026006c04e806107c20dfc199841d0332007c17885650ad63fa41c38385194a31cc0cf8c5e870f037c1f0801f0ad6326c638819f18b90e161bf82f3061e0dbc657437f80360ccc20e8199003e037c02b83e105e615942b580ff21690d56178855304963fa2199c279003d0cc6340801e85131c3c0b180df0bba100410986a3102e183482386630f1d084e0428f3e81bb35e464240db863a3792022c50b1ee1007e19880dd003e1cf4022834b103d01161a088170962036c1448fb91039007e06e83310512007c3a480db084e1054211841d06964464423871308e201143b784d301b60a2438080df0d821b442a482b90a16022413d87b6808b0a2438980db01be0bc4179820f0eba02241e0874113761b0482d87cc803f0d2c06d85d50426007c2c0828901be0bc41798045078242ac4dd85b102821a84368859b09fe1f3a022c0df0855007e1a08289003e036c06f87e30e661f6c3ee8bd70d421a7434686d10cfa01141a587e6808b007c14487e301b6175406f84b1204e0e2c02240dd81ba0cc61f1821281bb037437b82890e921cf406d80df183a1a8c30686a10da205945db82f105e60cc48558a2307c10cc62d88213003e1ccc2c080db05121d242ea881101be166c27f84770a91037614480df0036004c06e83c10ec503761448213082a0bc417980e7074216c42df85b701ba0d3c823833b0662053c2cd8f990531037617882f301ce0e842db852904260cfc144801f01be0d5406e825b011209ec19987c50fb5037614482b901b90d56144821301b6037c10880891dea13fc1aa86d70d4a183c0a0882b103a1c5c1bec0851e550d5606d80890bae037c2a643318512007c06d80df0fc61f6c3f3870706621e22144c3dd0427007c06d82f105e6084c14483550fde21342c3884506fa20f41a9834710a63bc4412847105f638e21bec35505121b6c426435586aa0a2400f837d01120adc15e87f686fb0a2406d87010fb2172c10983ed01be0b7412d8797096e1e34366902c86ab100c403428985120cbe06f8b4e85130a241aa80df01b60cbc0a086a10da20224816826f0ed50a2606f80db065e050435086d1003e0df414487c286fb037c06d832f02821a84368828905e6161c06f87cb08da036c2ea832f01be05042b888070d4a0fdc10983ed05e20bcc1c28785096e38d4358435581be036c19781410d3a186435086d10426007c213802104760adc12d8355046a0a243c287c305861cbc50d876686ab0cbc15b827501110cbe19780db01be050435086d110310cbe06d8505104a0cbc1a5871f0a72349a197c82501be036c0a086a30d86084c429828b89624232109c213003e036c179828b065e1f8c3ec8701109a0cfc2c385cb108e207441f871308e20fa42b88e7a865f0a2c197904701b6037c3d18341067e1c7c4298825066311c45b9432f81be036c0a086a10da2084c40380db01be0bc417990ab0a5240b2145c213003e036c06f82f310661f744158587028220a4350869d0d1a1b44348828b0f9214b4173c35302730e2409c8eb88517037c144c52f2059084e1098427082a147406d80df068e0cf44168ef1106611c428284031ca9084e19e8816828317541fc41118bc22e8206ec0df084e1054211841d169e1dba022c2f105e61f7c4dd87c2803f007c1ef8044803f007c06e82a50111007e13d80dd003e0aac3954045808a007c06e8749054a096c393808902220abc39141118422083c3a68f5f0ded01161ec814101b6037417882f3008a0444294889c8223172c06f83f905161a82022c0dd01b614142b98427082a011428e82f10e0220fc1f4811105561edc10983c51e4e0a24423833f10560b9c1978e1706e2035c6a842e78b9615cc16780df0d5e0a2e368902c851314142e589b71039084e38085cb0ae60b3c21384150846107432b86b1054a1c4c04482af108e08443b741418426036c06f8141106e1c0441f87cd06fe1a2c370421385e20bcc4dd883501b603742e58573084e1054022851d059e141410988370e0220fc37083530cae391c71d86b1065e1c4c415833f108d084e17882f3137605060a080dd054a0aac51787b08283037406d86ed054a0aac51787b281bb011400f87550512011400f875501ba036c29c82cf07ce175414588450222) (ReplayFast.packedGroup 6 0x14262788fff1db513460858161078d12ee22184f10ac6095c29144b587323c1c29d8234894f054c5fb44938afe166a0f7c4b703dd11fe20a86df08fd124622c848288b7116c860401380263cf2240c0130b050456009811488f7004c86e446b802611ea038c01300e110b60098e728117004c045442980263d12212c0131da100e600980388847004c25d441f80263ab220ec0131cc1105e0098e628047004c0114415802610b21e2c4711f010ebe6bd8c6d18b10e260a88774870f14bc693438585ba14921aac5d3075d0b3e0b982ce869b13e4585430b8a66434a169c5dd2045024600981e502f60242167d0631d29089e1f586508447172c7fe4113853e41c2069c11301a502262eb8fda803302241f18018835b0a0409a40dd8c7a04d2044c08912d20372044c9690112060c0c080191dd610743b040898306060400c8eeb039a02240d6841d0fad06b60e680dd8306060400c8eeb01b902260e68183030200647758089055a1cd406ec27b096902260e6818303020064775841c8033037404481cd0032060c0c082bb058a0f143b3873481bb022400c81830302204c15082b901ba1fb2044c1ad011200644b484230ec1084e072826c811302240d6c18103c61dea0bfc493094d037e1a48347043902260c18181052a045c04481e30e41022600c82bd12d21d8200cc019041e02240bd80df031a06040bf82d281bf00641078183030206b43b380df0e5a1f4c162875a835b0064107827504461d6a06fc18302fe060414b82950b6e402a00cc0190422089c00c821101be060c0c0827b0f720aac16187e50ece1d2a06fc0df042606b47af817a803305ec0f280190435088e3e982af0f8103763b38752811305ec2148183082e05fc3bd828104f61ddc28f875904ea141c3ad818d1b7e08f46ba40198852105c212841f011203740d6801900ba1d9200cc0110032018420b841f050212141c241ad84f60b3a06ec0df042602242e780110032018406e817b0852105c212841f0df21d940418165014a18343518f7d076e0a043b8408980220064030817b01be084c0c181810e3a1dec04481651cbe182430c82230ece1fb40d68c15067e20c2111c77b0e3a060418540df82f6079406f822286171d4c03a8c3681bf037c108822790a205ec0c1817f070e089c411808908ea31e46338c8f031a08f43e9826f0f79089e20b841f0905088e1a3821a81bf05ec0bf81810446037c16282c105a61ca40c6826f0e59037e06f82230e420b0c13d87588447037c0c181810ece09ec24840df850209ec111821102f60b3c06f81350f7209d431e87a481bf0b0c1ef80de844708440bd84290306105c0c08275050209ec4a8851f059e020c18582ab05862d5407d82270ece088a185c17b026a1ee43d28473031a3a9418581a6859f060c0c086ff05560b0c38287670de9088e0bd817f0e961d3c111872c844f05ec0bf87e50fd21f04111c4732011084e425821304f61ed2109c18303020aac16187e10ece1d1a0bdc17b082a088c1c487e10426200c15282a310960f8c3a3421384460824235417b844605ec0478205044e08241c482130ec21f5c1e282a7015a1eaa109c21305420aec15987ed015a1ea2109c75f054a0a7c3bd80ad0eb105ee109828109022d3c1118389042612041f3834d0e121fe43eb8165010a0b3c1aa88090bb2435c258869d0d463c3c33e860d0d8644740bd435584460e243eb8183040e137c3b083c5054e1eac28b825901f60e12109c48104460d340bf818108d60d5428487090ff2203c0b285d5183a1a8c30686c30a56081c3b0821309a2242a295cf05101114262408b4e89d31aa43308e9e86ab105c20f835489cf11cc269438582fe06041c2448188d612021c2c3850e6e13460ea8d7a896b12d4268875f057e1cc2268c2a705521c8225ac7590f520ab4394449189221d643d482af0f79124624882ab05821d7a248c77b054e1fb2240c6e707621fca236c0e70c7511ae111834d082a082c1a7417b814a060c0bf818109622ef47bb8f2d1e4a134c1758467086211ac0d08d7b1ad205ec27384e90d5910ae1d98e98884f021478e4423854a1d7a20ac34907be088c20a820308461be437a8389055a1c12211c223082a080c1c38347082e107c2418427069a060c0c084230ed21dcc3908085070a11d402e815d191e320c6338611047a1b12211c417083e120c1c3817f0302108c06f8736884f10a420b8425083e1c3439d8765084701d41c2441d883a1c84151875e883b0a8415c873081bb060406e4415868e25a410f4331810a0cc21f0c16321110f163b08813055e1f5a1c5c47300350e260c18181052a0a5c0a785b9044d0e1e00c801100c10e160bf837f99b630d4619434d81321324113422392d21d5c111878b05420aec3c383450f41088e1bf834d0f0e10a40c1841704f61dfc153875704221e6414082750f3a25443c184730446148c706437f86fe09ec3bf437f8502142c3ce435589be12021a6c27b030606043b387250efe3bac16187a0868b060c0c08eea86670a0413d85208663175c78e432f8baa3f6a179c4b1003508660f8821885e315542ae85c88453093c114803316f10a262df85b30ad909f66a186eb0c3a190212dc1a11add083600985850b1211ea06fc6f500ba1cea044c71d00ba208a010c2b11401007e0b0815f02ba))) (q (q (ReplayFast.packedGroup 6 0xa8415d891e8ee30ae416282ad14911dbe3b78a6b055e29023b7c2bb054229423b6c5c907ea09623b5c2b3057e0b04496476986360c545fd4767872a0d9a3b2c49908291d8e03781c88ec31154734475f8ba615423aec43d088242746d8474185ae0d9c1dc87408eb7170c0ab839e8eb30e6c2a1447b88f615b23abce3f1ca51d563258ed88ea7292c1558a048ea301d4484474f80a20c223a6c5c90a46103c2a1474b809e064a3a4c04b03311d1e3a38c3b063a420a3a3cce919de0c5c61c474384d60d9a075cdd101d51d062c284148e7f337c29e84148e7b300412383190dd7296c375901d1b551cee21081c88abb1574674831319dd157618c855c8e6b1cd46c583131b251cd618c830d1b351cce67d8cf30622310a398c64b0e5f030476c472d88b60c1a395c72b1a8e314c1888d4e8e571cac18e830f18991cae62583171a7d1ca60e4842104711c9e6838e2a8e4b174c2ea8a9e8e47155c2af83668e43369c6c8830f1b311c7e6328da7063a364238ec3f50a4d156e2ad856906cd1c6e036809a8e33390c7ef8c9d061e329a06dcc7f0e32036c6404719861e0c44641471780ea248238acd03207a33b2389c4610ef91c462ef859a8e1b1c4438689208e230aec15c89388e1f05a4359470d858a29aa384c10101e6056a383c1bd093110fe21d843f1ac9105e20b839a8e0b00bc5ee451783be145a2b9c5730269129629784a48e070a340f1470187ea08d237fca1d057a27ea37ec3cf07111b7e36f887285270a4c0e446f99ae60b7a37bc29303951bd62bf81208de70b5c10683668de301a428b46ef83ba1bb60ed8d048dd7296c12782431c111b864cb898d130e0eb44c446df92c2255c1c3895c894b063425246db85b203940ad46b99ee641a2358c5d502ca01744aa408f82de023c0ad46af872a0f241e5836700a23ad2027c04f0096056a355c0c709fa2e6234fc4df01563902228c2db05b21144020469380de056a277c16d1b9913b628e809509da13bc22b4095a11e1472028c09500a1116e04a845a8a33025428c447f812a11fa178c09505e11a2e04a90ec8d1302545fe4681812a3f3a33ec0951791070e04a81c2826702540994677812a424a331c09521cd194604a8bf28c97025487445c9812a438a2e0c095218d16ee04a8fb488ab025422a4457812a3b221fac0951eb50fce04a8f62818302540604039812a00e21f8c0951dc50fbe04a8eba8773025474d4383812a39d205bc095016d0d9e04a85c882b702540ad418f812a43a41b3415987662d3a0a9c09500a20c1a0a5c5e7077243ea04ac095029605640a980fb16b1054e0c78095029604140a9837b1849054e0c78fa506e2304204ac18f012a0c342dd838302a63e9422b422189be43620a9c15307de0fcc56c8b5308ae2a5c1f88538812b08840a58f5916be02540cf8b7a8443052c1fa8fd9031e115c1b482208b7716ec0c7830d07de0fcc54b45bb831e0c340a983f304fe280a03bc12703b601da28bce89005e3e42241c41b0826120a228ca31031a271a206c4510d55063e0a5818f01f62d1a1f8c3ef07e2145c7e9418f82b22b645ed4159820a052e0ac8b7702b22c240a5818f0ad615945d386b8831f3c0c0a54159829605640c78f0284433e945f7418f8ad610320accae502b2052c07f8ad082b30dec1b88afd1f4a2bba0a5c14b02b22bc45c3802902a62f6c22082f71652393c610415995e208845af831d17b5052e0c785c115fa052c2b18662829705640a590af0b7517060ac814b020e3ea41b58aee8b77054c09a815307de0fcc2b9c3b307522852271c1f103c5115e56c845717d62d9c1b48fa91831115e56c837506d63f1c5a3418f831e054c1f783f3152e09fc29c418f862a063a206c1a316bd088622b82208457106c29142218cee2fc40c7c18f16be115c574831b1799063e18c864a82a7054c0c7822b16be067c0a9840d031e19441108b83020a0db45c3418f82a6110c2068563031e3e6427180fb168110360a9818f0476103456a8adf049213cc56785730d7110362068b5f02a60684115440d82a6063c2b18443081a3e645b8440d82a606742218563031e3e647808b9682a717045c9824916ce03ec57e85c1172619f41248b67031e2f2c11d85bb02a606742068bb28cfb092435c8b368b831704125836f16ed10361318e79081a3c6a2fbc5931c4d17061108b8304963062110c3511f4a3ea42fb41c5803a07220c7c23b048208fc11e8b930ca2110c2b1818f1e022daa0c7c2210b8205640c5826d0ac62e3422185230842106c2dd815305320a0c734820b042207145b781d7031d19465af8b03045603ec328467983a62e0233bc67715e20c445ed4677862a0c34572464b95f20fcc1fa8bdb179a0c7c7c48ae48bef0fc41f985f71632192c5a9445787e60fd422b45958b2a24e2331c22b16be19460c58ba303422b52325cc19049e2e0a2fbc5f716ce2cf41228b408bef17dc5e58243172519061d98efc8c7f09b413882368c7713241fa82db1775165682c89208a3301bc0808d5a8a23146428884148b0737b478344b59ee608e2075c4b501d60e6a2bcc4430ac6192a2bbc11f0b160a646e885868aeb176426945738ac627922aec30d19ed155620e81068a73280c1d28a0480a30144733452b867e087a04bc097004514960de8aff0829147e0b4814d025d) (ReplayFast.packedGroup 6 0x35d2574cc6b0482316a572c2590d7209f256fcf11099d2b668348f311d090a6e68f824d1b5d046e08d8233206a1a2a08dc29b0236053c81a89dc95ab40d43b64ad1800e3f72567c7ff049208f40cf8d2494f329e41208ff494f3382411e8daa8b8716dc2df85c30e7d1e1e3c382348d731ae459f47998f322d523ddd0690f760d92511d0c31935128e51184a294eb06541f885810deb062c020819503261d2c1f88015002e1bd248fd07d1c46355c1b78d468b5b3fa42d68e17062e38c2149c06f0525071624b828f038a04ca3d3ca750f4d20b64168015002e247a53aca75150a0b144934a7585760ae44a3441f883e166a52dc05102b601b401147a58a1641ca349c06d0d250d7605d865082a70d740a98307002a048238ac7150f4a30fc18c8c388f4b0c6c18f8cee8edf1dbc4bd8973054a263a386c70d0f491c5e38b88ac94a326145a789a28de7179400c86f30ca1291e57d859315e9290e628837b196d1f2e42287ca945f21e45a7887a94473a0c17b44658b6e119250ec2071bd9112e21d844b0311286e325835e8fa715cc3e987e4906324744184a1588ea26924eec0bf0469276e073873f09aa16fc8898ef2939f0c7c649419981ce3c1c8788198936f25ec15a88dc935b020c75449878dfa056a4b8c45508292556264895492d3319418b8d9892ab0264100495183e2252c1378216929707c45ec492d86ce116c2a1491f8242014247fc20b1bd923660fa9048913b3ca41ccce7d1cba0e641cd84611b39215616a82db042d214e061829a90a302fc11b484f9992049c6874841929621042398830909b27bc1528a1c906320c452382b1151521164228a6b0586248241dcd451b22090c6f9455f8abe172441d484b9b8636440cf8e289093076c684477d9a061df4729484794d211cc5334845856e0ad449c482d905a0c22421ca4305562a12377cf83215a282a376c6ed03c21bba420c94b08e6247241fc9cf1e3919fe33f90b2907b0dac1bc8d1a86e7368468e83731b551e0666587809077163439148399072092c11e8df69073365c1208d7e906720cc6cb48379afe363c6bb822d1b1920d61b58cea906736441b58d8e90632474495482f902a0622416cec708b520ae2e185b50ad91f862078f0a8e6b08dc81a8650817f02fc3f047218e6a1c82414c98d08e6262a413ca05169e27d237ec6fd0f8d209682b84f30f0f030c05f87870465208e09a847708e6281a410c4751695207e81a85c882d705ac6e6481d858a0ae4500478d892e125439144d589aa1e3240ac0371029206e23b8475150d1e963d2897a90333b6413e47d7851a2da411c41c9892e1f5c0e448179c5235741bd8e548f1700c43c54815805e00cc6604813822e1f32408c0491d69203e2db85af0ad9202615e8a40900f11d423b8948900716dc2dc84648fff092411e8d3a8ffb174421347fb9afe08fc68a47f98496430a379c5e50de501de12480768c7f039431f4045875201123d1c57b1f29045600c81148bdf17bc46c476b8ed61e8a2f7c2b30bdd19e621d8678878b174c1e247f782c23a623f9c4f31619023e16d808e8c831754320457984a615e23cbc4fb0f2d0fc60c583f08fdf11841b347ed81561c2a3f5c5d31e09031606290f28fd31eb44c1476580321d9228cc06d0a311f963f287e78fce0adc15e89068fa71f4c15a82c3209a2a2a37fc6ff120d07be30c81ef035612623f3c9fb0586249a3f2c947150a0ad450e47e389fa3ffc74247e18186056a3efcbdd1ece3a1a045c01901151f763ee87df13f60aa452147df977e0ad44f747dd924e2efc48c47db8b96141c2a547538ea62a8a3ecc3b1076629a2010c02113d11f5e14782588227044c72b47d38fa60edc53a892a8fa724c41d689368fa30a8c528476588461d923e7c9bd031a289a3e6c06f0395173e2968b24844f29844de8a2714be173c25b822687ef0fdc1d88a968f97240c4fa82bd14151f261d28a608f8f030434447c58b9e1ff41ff47c388460d9a3dcc7b912f51cfe39f83668f431e8c3d047c192f22db23d1c7a3205626123d3c7a712fd1efe2a982490e551ef64c48b4f12f51eee27882588f73237415a895c8f6f057c16f425d8a5e193c368825d048215323dac5d50a1640cc32047b3856225c23d8c5c913c91ebe3d78989076a26823d7c3b1076626323d6c8e7057a26a23d5c2a313b91ea65a789a08f4f40444d1470b8e1631da3d2c98f057a23723d1c2b7056a23a23d0c95b12ce0af446a44a1894206223cfc18b032a0fc602083f08f3b260c15a88e6877310642108543077105de17681768f37179426b85590de5160e2c180ee8e6f1dac48082bb12190ab6156890083ab1cdc6bd81d519b51e661b1827c8f2f0a4406182388bdf0a8415c88fe82370a6c08d8701052d05262f781488f2b1eec12c47939d2e0f923c8c10517711e3e2e4851c8f1b198c87884148f1700d465e47899b66067c6f0478785ae056a009c0190026166a3c2c70d022e1dba3c1cd6d18c11e064d681d503b635f2377c6ef199d1dfe207841b0a391dce366854a8ee31dc43b98915055e24b2376c6ed1b510cbe74f89db065d1dde2f2856d0b861dda3bec1df1b4d1dee6658d668eef17942b690fd0eed0f3e07282d90a8226ec3318367018a0f3a3bbc5b70b810f3e0a683a1079e0d923bacc7b03ba078466d8c328ee7)) (q (ReplayFast.packedGroup 6 0x1d34138827f047603fc1a5811d04a6036e3c081e50782433c41480db1cba0e341d7837f18f61b1411690bf106d047612c86b91761046e42a80f502de0d2c253827505020824171811b0a4214943c081c30682207c08e80a90f0d149642a84a705c60d2c08d82810a42165c3b0820904ea03fc2d983410a42165c40f8523202a0d9c29283930f7e20a4469898d0f42262208dc4a7041209d442a80f502de046c0e185771abe0f9208dc855015219f425380f501fe0824140885506961e042d9811b16a916ce09a88d512c6253c4b0847319f1046e1a0811a894f03d410b808f0e9a02a407f84a704f215943a181f903ea16ca3a1c56510aa156c3cb8b5513ba2e9a2d9c2010b721c4439b44a7842e03d404780a910aa0e8c14185b30a4216642cb87430f3a07d425383c08f3b1e043ce474383f21d0a3cecba709fe0d2c10084ab0f3a023441487b90a9e40ec36b8b5b0d4a2e1a2d9c28301ea085c047816f0152215407f834b0b66086439d80ef07811cee037828d0e7621422d9c0a9042e16cc2058b550f022e9a2d9c2010b6616e42cd873696b7250c15a8a80823b0b5c08e881f16b5030e27980c281b71d1c2a980db0d8a1c62574d05f1241129650a8aa11462271c54a808d0949280e574823d049632424b4c1351046277c50189b10ae625a24dbc245136d2fce84a8edb0e1925a639284a4848b0acc15f8920813743ac7f1809b12d20914186906497970d0475e4a1597962a82414c82908ee28525f8c55301b607443a34bef862637ba5f5c7ff1bc5234e46988dd11c6239c69c88d697b7014c2318341060d2f6662e831f1b252f5e38a83171fc632d43788b7a979b3ca4100895520a52e8e6778cc306f6342a03bcfe300ee1c524a6c0bf0e0630aa415c5ad0b261c62153c2a705590c5e41583168f5b1eb415d82b9129925a65e68c5e90572f5c5ed831517b10c5e41583171746369a18bc969048a323418b8df8823705bc1a5827504120b8c08d4bdd93fa1b9c50c4bdba01e32ea5eccd9b1c8a09146fd4bd786260c7c4b48bcd991209146544ba3848a3812126c795049a2bba5d0cba1169e206a423c47119a5046e3eb87970235206e40d884697432f2c5d08ba2979711dc2398a9e875b0afc1d64bc983c233424eec78112961dd24b4c969063e0c4c62f48538346067c3788c748faf056c05f87d6882b277480c8852853b006414c829d08292efe0728106974311d45504b8787fa10040b089288e831d041ae44658b36119420f49258fae078a075cf0701d51dae53c85270e711cde3b587368e032e1c380425b9b46096c63143ad9256249c1d68924972f0da468d4a49974227ea4bccd03187a1fbe0d18cce8e37065422e8ec70fdd07ee0fd871a8faf01bc3eb46f183be1bc248ac5d91da923a65248978903b012c5cb474d89be3fca0ffc49503fd14962d8874c89db110c2764345868a14923dac58f1a651e861d987b48027177c00941c591b207122f7c50511d10a9e15f85ef054e245239bc7a1103a1cda524c2b3054e0b045244853846a214c119481d903a1e825ddcbbb057e0ad44bf4bbb91c60acc4934bb781763f84584823097670dd486241c5838a0d9a5d8c91f0cfe068c6584ba792b61b9c4b040c3846a08cc0618ed2855b17bc4f482ad12b507fe0ff901897472b045a78a868b8716c42e14ba182ca22425cec1b51f892e660b2901a915702fc11847398e72407c68e485fa0ea217c45582a310e120f641e8da506da348a069ce5d1946034a5cbc1fb032520ae6f88cb690070b644158282882b200c20a4407880e17b25c9d0550675261e1c8838f130d2e360b28fd6970f0b5c1184b7b96f60c7c18d8e1a97070c3c6444b7b994232ac1878c9496f30a3c1ae409b993e0914643404d80da013404d4b77996e0dbc65645ff8b4a17fa5b8c35f04f92db62ea854c8ecf192c3b3422d9a26346c688822d1a312d9e11d86ee93d727ac4fa82a3120520261318b548fa3248482f89f48523099413382910712056a3cac79516cd16562ca87d116da20225b7c2d505ae00825b6c285056216525b5ca67154e0af449a4b69833e31c2126c24d1a3d2d9e1258b59997606746ea4aff95520b0c49b47958496180e0d1819f18f90e165ac8aff04822ba46b481a11b0d044e0cf8c468043008430183850225034e6f6819308ba012c19d4021870a0084301407780ee1caa04bc0d30f29024e0498096922f0a7c48b4a17817e04ca4fcc1271a3d084e109828293db13e41d289f913da0a9450b4a39947228fc2988ab8956f30c41d3c3f7076a0e9c55b4b5f82fa02c418d831915e52d6657f8aee96a718f44ef4b47825a041a5a0cda106de36aa59ecd871ad2068462d4b3787621f92096c12d0256056a594c0ef15f239f252ccc71033e326a3b3cee907921d9c52c4a239446319a592c2b114812c4e0d08ad2961b295c54182a312892c2e0ce8afa961313ec7b0429182b60a444284b038afe3fb257fc23d049632440d18e0c94b3192c76e47d18fa229aa27cc4f91087210c15b829f14b12b7e56f908895e33ca4618484d9a0239f414144f9909a27ea14bcf7320d20a5c14a84f91ffd2b5e56b8af088c3365c64f819d1b8d0e866f681950e961174230814d029e1bf41d04afd8a4e08d4070810695f341a47b98e8495e306543a5879707e12bbe6358daf0342) (ReplayFast.packedGroup 6 0x452068c5210429031600883e30a42100c1e08baf02de3dbc0a383a306960a0c20380c51742034406cc38d123d03460088205022e0f3c3e081f903ea0752062c0110682045c08c816f06961cd40778bdb079e26ec81a908a816f08140a9409b8a3e041a031c063168220ca047c44508f501be80c8f2103850046055806f011e0044058815702de0d2c0be807700e30dd40384077a15e158c115407180822bec0ce8b8e80df02ac008808f02de055c03890af00dd01c65af85bd05ae16d416a859b0b2901be5af82d705aa160a01eccff10690046055808f002200f41a58d8100de02a4243827921b205bc2418afd0ac601c473f85bb001a0d0476b809b0e6e0ab4775858111b20fba038cf7f0b8d01be1a48011007a0d2c86c8d81219e09142bb403d869200f4104828104ea09ec008808f00de01c4047816f1efe041c03b89970ae60fdc15f8dea80ef2f2c618406f84120a0413a827b011e05bc1a5806f00e339fc0c980710fd901be7bf810712d22a5c07087390fe634d201ec3490079018e5d9883280bf031458f403d81520044047816f00be03c40ad803d04f209fc73f80630e2a1cdc03b85df00de434468085371d6a1bf2037c06f054e076c2c0872108b60c22037cba707622eea031c08f015205bc0ad827f00c601bc8688d010a6e3ad437e85df0e6d01be4db853880c70d2c03187b8807b02a40b7801100be03c40ad808f007a01bc1388f071cfa15043f18bdb042501be047806f0e2a01dc3d781db0e42397485b809d86360c646334077986239743f6406f811e01bc038c9dd0f5d01be1a587bd00c7130410c87ec807b023c01e405f811e05bc7bf81071d9a039401e827f00be1cdc1858afd1db60ab44ba83b11a69017e047816f1efe041c072803d04fe0384766805f0fe62fca02fc05f0f3214e202fc7b9048a209a01ec03d074e2bc43f6403d86962a5c3de87ed174225e410c8da703a237a2011c78f0196208a008c0ab0696004486c827b04e209fc11d81cd02de0814054806304a203c412b80d901a200640f1815b00de008c1a48341007a3d5c047834b013a01c45ed805f0e2a01dc05b83b50762275c4a28aaf15822a0c09284b7003502de38f8e530de2392203bc34b013a2e8418f8319193a214c85b405f8696027403b8a2300be07f203bca150dce206a038c08f0696027402a80c5073202dc54b8ba1094a1b9c06f4063811e0d2c00890d902de0814138827f020e00ec00c841d00c60d240b7808f1d9a1d2c0838f7f1eae02741a08ebd0e1601dc54b4011802201c410283410696121c2b3855901e205bc29281e3015202b40ad40b797ae30c2008c34906820d2c0f1816f00e202a42dd801101e2056c05b820f1cfe08140e6808f013a0d1413c8389060a2adc54b882717420eac5a780de868b0a0c2aa8d01068a0f2c1f2455583263d5c182870b06fe31ec2aa8fe316f62cdc24687050b1e3da22aac53903760eae5328229856a24ca0ddc6e70f9101c61a4808f02de041c799820f01ca0a0c7bf834b0bfa01c2071c3ab169d01c6038816f0076023c0c085550376018c083820f01c63dfc1a08f57013a0c1403b82288bfb120c2b185c78e5e09f2038c08f02de041c00c80708b0727ac20fcae9056a245a114c2290fa10dae1b58c96868b14dc6808bb90bbe1e8c1a243899cfa1f8c2c143458a2a1e344ed42378032111420f422b978a2792038c0f100e1026e53c8fe30ed2026a0fec5fd1b25047e77f875e823b2a742398a9a81bf299411b8a5e815b01bc1c484970ded023e0568279077a023c102810506820064054827f0aca15a42b580f501fe05bc1a5844501be04740ad85c705ae2dbc37a8464823b04745d840df86820ef41828303002e106c76c8bb0815b0d24047810502de083c1a5848701ea0e8c05480ad02b601045d0872a815b0544047820f040a0d0406f834b03c602b42f6881f0a3a10441f2811f0f9902b604781e302a202a41e08019041e04140b782050682037c1a5848701fe0e8c0fe82710a2602b41eb85990e521f1c1d083930a7a0d141158ba104521f3c3ae41fd83c60a0c2a0879d01de07f4394479d82a225323cbc0692005037e1a480de8f1f201c49b84731269037e047820f01be05bc05480ff0cfa1b6c2da85bd0506166c12c8fa307a20f92395caf30a2f06745c442379242377c53342298dce36d20a9c7cd03c5037e0a7816f02a208a405f808f040a037c138892481bf053c0b7808f040a083c06f83c104521c0c1a08151017e0d2c14187e3046e1cd44dd841b080e0f5c0a9411d82a2053c08e4229820a023c102820f01be03fc1d1878f04b20d2c24381cd013a2d54411882717461cac2a985ad0e32049c28b800704511e3e0478205041e037c1e080ff17b60e4c12c82128ebb34b46e583711b891d1e208878e811f02ac0474743a0263f444b347298b32165c1c445b38eba3ada08ec0c1023915de481895d057227d2292d0152071146e208851c84571c6428d8746823b1cbc81a87548237103c1154071807601c2047c34902de215408d827104f602a407a8217011e0474253806f03ea252c0f2817b0e9a09fc07f834b04b20f044ee90cf06fe31ec28d840707ca1e3c8868fb68a3708ec2c7851b0b32165c39f836709160e4c7918552894f01bc05f828d0e5108b605f828d0265047608d827b042e))))) (q (q (q (ReplayFast.packedGroup 6 0x13b2045c20f0116315221acd4b006e348a045c19d011634ba1a2cd23020a31540d1874d1ac5022e04584df068a0a145b281f103f234c427a828700090d166b2834508b210d40ca4345841e31540f281f11a62123c6918029087e074c0d78e770c42062411d8491068a2d5227ac2631ce22ea400b81330ace137477b44ed98aa083c6b144db841609d47c3420f820a137c2438483015601846b084db1a4635941078cc689b711b476c861c841f35844088d4b09b6358c7ec9107066e04045c28d0116ca1acc5c2820f0ab21bf226dc3191696067c3328d2f0cde11f41968bad1aa506c60f881e5036234c2252cf2912aa42c45e64489850e36da23dc6750d2911ae008821c885f199c61340958ac2025216bd10d07b20082075c0eb06c50a76474829d1402259c15089f2853b163c3e082af057627a2106c3211ed906ee34c80cf01aa0a0407886810122085c106846b01e20b5c06a8011003205a4067811708f6296c86882790d0202443a5828101f6035c0e684a50532161414e842f043a13341a3848902460dfc63d870b03763f8c5bd802f1d0e01a47ce41bb8a7206ec53282b71545129613c828101f6035c0b4801115fa000c27b856d0bca0872106c0f10d020354067809105020b5c00880190ab208741068456822b01b40ff811507dd11ee13c80d7052b045c5db829488f3004479c446b81fe1a6222dc1f5099511460cf845087eb209469a429187ea0a42228c1dd03b633721afc01106ca0d7c77480611efd055e2db85b107e2055a226c5b104ce1c02195c5d71fd50bfe2ea83b700ba3cfa03dce890c521814310866f005e1234034832b1e4601ec1e18c1a8557049c156406784e23b9a002cd89000a36fc0cf8e0d033a32446fb874d1c1203ec1bb8d3c800b362400282ff1c1a019c103844d19220aac6fb8ff31c120c6c5a542ab80ce0014707844d1922362401481f11bba123c21d81cd03ca199433686691cee18ac35b81af03120aac33c444d800a0bfc7068067040e3b1421ac279090d019e17f8e0d00ce1a7c648406799ce0bfc0338e0c85ff362421a800503e237740f28e0f03a6339c0d886391cee19ac35a8643104237da002c451039a36240458e0d086a068c64880fb1a7a00cc0028b55031100166f68dfd011638346c48451039a068c6488f87020a3824189801104ea087426680fb1a7a113421a86210c52188c2f886050be611e417f80051fba339a17fcded1bfa0c4c22683a905fd11460458e0d08a232447c38275042d11460d18d8880cf022c6c48e0f03be00a40f884511bba18e403386050cd601e402e8b4b1bed022e0088f8f08b2022a228c1e503e206c46ee41b380ce18dc30086b7036601ec1588b80881f103c65d8c9f063232da207c40f06360c7472a440f9c620c7c7164407850626ec74280ee87ef16c42fc43f38b32165c2e48970875740345b843a7996219fc0ce8d288663257c09a887312b60e2419843958aca3e621c8cf9b1ece2e021c4c87300ba25721b6c46b101d00f601e864686ab12c425989d08693004410d429185221e1a1a2c413081e2dfa190c32106ee2e5a190cd8f06da345205bc3f3016d0b661e487c6855b0b6447182ad068e2392180c6d70d1e195c09c42fb8022087a156c2ad11b62374180828111ce174c23882fa86030b6447184b1067a237a17dc2d911c60ab446d88dd0602004442b84d30d821b1c341828111ce0ed419088df010a3c4c47082fb07ba17ba190c2d9067a238a17dc6710da20c842a482f90a523f92156c2d911c60c04008885711ba0cf446f90db17ce11c417c82fb055a239a180c0110602215a185c84707c10b6616c83b111b90c0602e88dc85b30b645a7827511b50b6646b801110ae2d3c46d828111ce0e1c46e42ad88da2382153d08d0d821b441aa4245822a0d9a115c61f129d010e01880431e9d086640a878a812b110c04a420f8ace136c2434209874e2a5a102c8c100ea24da0fec56109d90186007801700c10746180839e82d70c6c0b5416f90620ed42ca416b861a32920abc26b032900f64a9803d19e5054e23a8ac6824b12cc81d4115892e071a06fc5a71fe1036e3d68a8b058a24aa06cc2650e76056a068c7a9130503168178980816f214413640a992ba263c155897280ef0e4439740718f66261202ac39508be13d42a1401181560d2c0b7805502ae01c405480ff00ee010416c82db05aa00445af87cf0dce0f7c2284071815203ec02a80a901fe02c4038817c815301540a88baf00210156055805502de02a400880b7168d01561a58ff300a902de00880f10a3d01560558054811709d40ca405580aa004406a80cf01e2022a04dc3b50269022e045812c80ab00440b7809b00aa004405b8baf050209e413f811707c627743e040b780aa0ef4008816f02d608145d7814704f215a42b281190cee0f8c38d821480ab00440b7809b002205bc1a58055047609c46e6827b175e100c1a083e3080e02dc10b80c504a6036c0fa87470ec5031605b827b0022085c1a583a317420f040a38baf02de03140fa8987123d03161e083a301b203145f88784818b294441590ce816f00445d7816f1b9a0d2c10280c5103e146c05b40c580220814138816f06962b5404b405581ea00445d784030232045c1e083e3018a09d410482e30e3601541c680d080ab00440b780550076) (q (ReplayFast.packedGroup 6 0x3ec56640fd81fa03e4580802f06d22c8458381a309762cb2178c4eb016a0d6207ecb2701f203fc58040f9962a00bc1b8803506ee2c8459384f1080603e4596844303fa15842cb85990782113400c838f08fd03e6201802f08662cc458e83250cde199417b8fbf061e2b3458b8811071a0d3417883c0805f03e45988b1d091a0c9433786b501f22c1c07c8b3121ee00ba07cc0fd01f200bc1b78bd107da12345d6866f0d6a0e0a21ecbad0cf618ac21b81df21e90dbe21b83ed06ea07845ff859311d903f601780f9086e0fb41b780fd087a2f4207ec36f005e03e421b83ed06f603fc07e443d83c223b21b7c02f0b2603e217eca09157503f659d8b4d03be23b207ccbe5005e03e41ba8c1e81f300bc07e8bf505fa305c1c6837b16c23b747c5841b079603e42f742fd86de00ba07ec2fd06222bdc017837b01f90bf6017843d21fe301a07ec0fd16c10bb617e82ec8d272f7c57181a316e91a2e00888bc85fb3a3c17e402f985e00bc5c8445380620bb2017cb35005e077c21d83ed17d230245d688ed0cf6181c31582c90586243a1f9d0ef0c4e0064881844313ca114c1f94689870e25fa340c813025d191678c910e8c2700cc322431582c6429a0dbc019012206dc18a432b8c260caa33fc37706d2355a20ecca317250c4e69f83131a8d05ae0b58c30862b10740ad416b862a0c640b543158cfe0c541898c9a8cff273c709467d81ae19e67668bae8cef11cc27385a70ebd0bfe0b282fe82fb058c0be46758bc20b6a112c4df0449199e2a183668cc727e4668442d997e32f40cf8cc2808301042164269808209a2328c0410e11192e020869285b3010416c43f380820fca05bc041016d07f602081fc81b3010406c429180820a42037c04100dd08b6020822c894f01042534077808201da324c0411155105602084148c8f01043a041c580820712321c041130d0e8602083a08c7301043b3412d808204b231bc041142d188e0208a1a8c3f010441644f7808213da30ec04113b51806020892c8abf01042af45fd80821d522fcc04110a102fe02080be8bef010439745f580821f1a2f9c0410e7d17c6020876c8bdf01043a745dd80821cb22e4c0410e45156e020855a8b8f01043a545c180821c3a2ddc0410d5d013e020804e831f01040c740518082014228cc0410a3111fe020847e85e30104178459180821a2a2bfc0410d11145e020867c838701040e14133808204ca276c0410ced132e020866288bf0104328445b8082192a22bc0410b91115602085c0889f01042dd444d80821152060c041018100e6020803886cf01041b3415b8082056a224c1f919c10fbe020873086bb01042f0857f08a90ce63139102851b010481a864a8483010434981ca83030a0417d40718ee20ab43d58070829308fc120808a822b05241f78181029207d408a418181ee01040a483ef01760944053818108b6159c1ae8339051a03c43eb43ef8082159c1288b7907dd0a361328263200241520a4c04104a202ec05380f7089a09940a4844f06ba115c5e284491f8a0a3c146836702b60ce426544578082135c5bc8456889f094405d80a701ee11340a4801109ba0b8c5e28b9d04391136128844d05c60a0a0a4c04104ca03643498dc103e6052426e84488303010426b86f2822b01041288181042e045413b82e1002222ac3cd821a86bb01040da81f506b9113629381e909ae2f1206fd05d08e2037a217c37506ee022a206c37b18a50e0e0f08648870301041c1432b8082157c29042ed88720bda16dc0410f610b560fc8f2e848b09140ed81e11b61091666a81dd1a19066e020845e82fb11dc195417790521e3c03a840d0409052602081ff04890026034848d001102c617680690be9010642a82d5016205245798517008105260588041033e2c4a058c177039a0b540be804115b6052401880fb015604141c0819b0162133416d831905ee067c3348b8b16fa1adc22642db9712309c21787ff089505de0e682d502fa010416d8591160a00dc5958b11165e2ccc125844f09ca05dc58d42db839a0b540be82db09da309c5c58c2d15ea0c743fc44ed82fa00c427685c70082092c58545c782fa243c86186250d6e171c601831d15d5171e02080b9033a291a276cb8916fa2e3c569831d091a17da16dc2d5020a03ec27682591f4609f216ac2db05aa16f60088f8e8b6f0e345ca45b58bb61eda2bcc5e305c207c453a442d814e13cc2bc87f3185616642cb8367085a1d820bfc43902fd16c60b1852f0655160e1a6827c8aef057c56e455584f60bea206c473117d0bae175840c84d309a43a545398c32193474e44f59866078463444e78ba6139a24ac2630fe50f6e1ed906882a3054427a41e983d21c7222dc49508b5113621c8e8680bf0eec02f40a78b7e1132025c04b014d074629e81d083f7012c0fd45258032062c02085e10f85146e0b380111731128e21c84a289ef060452d44f582861bf226ac75b09a913b616a8802892342945bb445f8d26071a21fcfbb0a950c5e6058316886b0aa44b943458ba61734554424f873a0e6c22f8306841f083c2ea85d714c9083e55085dd14d106c61278e308117348c0d8808b1ac506c61078d651a46352c66381df2186068c0cf8c551a5e06c44048f868363352c10784351aca10e466382f70cca39dc0d8420f868a35846a5831b0632) (ReplayFast.packedGroup 6 0x45c1c0809303fe09940fd81e284cb06ec06b8011052a099414180cf01aa045c07880fb01fe0f7c0b48489041213de7c7870a89133c1c27b8b28852b004400c80cf01aa045c1c0809303fe0f7c108834e84cb07fc08b80cf01aa035c0b4809120f61b9436d85850f0d07fe1f1855105c609d414080fb01e2035c06780d5019205a4290812d029e02442e3834900de09943c082950e8616ec0ff84df070907fe4ac822b091101be0a781ff0e0201ba096c0f10259154607880cf01aa085c048812c894f27f415289f088cb059c0b288b888471f647cb42ab83c20aaa159c2b505660ab21c8c08505fd09a62c48706829b053413442eb82f20baa116c5af0459050e0a7814282a3053c0a840378bb6108a014c03700510d2e0a784a680ef055403b42d9869615420ecc01908c9060e0c1864683af07641c841b383ae06ca037c06f02b508b62dc82d88287050c11643ef8c860fba2e8c09d0e3d129e0a184a680ef051403b45bb800a3c6c04544f5850605cc5df42fd85fa076c27a455d8aba33d22d5c13514d20ad449b436b99320dac64f45a982be058c42d45a3804216660da81e28157159c05545878e4e341c6a483791c6502ae2b180ab09be15ac241806101f6206413e846d06ca04042dd402b8b0e0096015865318ba0094666458781f600b210cc0ab00c100b610c8815199a00b468a428d851a0d922bacc130181154625f84bd182512ee2b0910284bb097435040db81b61c341db87a6895311a44248dac88d307745e4444d95520b1449b443195fe04d21aec19504160a0a004c0250862002219cc5611c960ce47ae835d090d10fe07880f70335109628d801f124d108e2eb85d1158d071632581c484cb08c4584823481f308ec07c423985c617b205fc259017e099411c41d39b4a074c6f343f38492092c04540db81b61fa2018c21f03720872015c031005600dc61943f18b2e16641b343ed82ca037a1f5c1b5043d0fa62eb83e7810a0c521cbc3971dbe325c1bb8cac872f312c6288369189d03a61b08b190c46005c07490bb04d90e0e651834e86df41142ba43598bee09f21a0c95d1416127c5034337a22a13c480643278aca05aa099c13304b10c9626c8366861f0c6418f8b68813b02745ec42fd9882077461942f59a3a0dec6d542f19f861542014c02921410bb64398961129e05941db89ad18390ba633a8520845f007411781ca85cb0e4c300429187e23aaa12ace6521ad07f600c842282f707940bd8424827f165c1b3402f805e10fa09bc02f0d5903e61488b54817b15841f9409582e23dfa017c09507a600bc04a83ed07d20cf41ef893a805f025420180bd064a03e4017830f169a2d5c19383690cde2d4419e866509e20d945b08b63161e005c5ae8ed71691025604a83e907ce2a641f68aad0682231c09b813f0b56168c19f82fc812b02f407c8095169a2d841c18254812b0c3c04a83d703fa03e4192803107da0fac1f3893f127a0d644a382e5067e250c24f82f106de0dc45fc409587ae07f4192802f07da0fac1f3835105ea24fc49e8359128e0b9419f894305e20ddc174809505d90bd605e80f905ea1134187c12701f10bd607c812704ab02f419280f9169a2d8421c90fe83fb095419f8123064a00bc1f483eb07ce0f641f190f9156a2aec55f82f106ee0dc417481fd05da30a4884830f071a2fd2176c0f9064a00c424f836f180a2fe41768bec85d303e41928031183e0ba45ff42f1817a03e41928031169a2d84174c49f06dd0b9605e8325005e2d84884837706b6307c2db81fd17ea0c3c614425587d20f9c1f683d9155902f601784bb0b520ba42788edd08d20d0400c80bd067e0bd42d58137027e168c1f382e504aa44342f7893310d628244a142558006095478383bd0a410b962d482e9079600bc25d84f11dba11a400c80bd05ea0f9c19b839702b60b94886825502e21f92172c5a905d20f2c2348337005e13c476e839702b60cd431c84bb003202f417a83e705ca413a05ec0bd05e111a617a84bb07da0f9c55883e709760fb42d4802f07b224f42f782c30952283217ac3d70b510bc608c85c101aa024a174c5a90b0e12ec07c832500620fb41f383d707b217bc1ac8745127a251c48c833f12860ba4157836e85d30c9417a802f0b52161c5e182e917f2301c5e0836905e213ac24d8bff0d0e186c0fe8469180917be25d85ab07da04dc09f85a307ce17bc5298341067e292c4548a0914a917be25d85a907ce0f5c2d583ed026e04fc2d182b115620d0419f8aa3119a282456145a989760fa41f383ed155a0fac55a802f1f1a13fc2d585a90b46340455e85ef07462a6419f8fd5157517be25d83e707d20fac55a802f1f1a340455e80f91cfa000c54c83b517fe303c5e383270d0a0bc225dc02f07da0fa41f58173067a0f4c7c68aab1a020eec0738b1f1d9e14f41ee8fcd215e1482254c255221911fe00c85f285db03e41928031061e0bb2226cb4d16c20e0e1c18b3a864b2f9407c832517a22dd41c1c3ed175a19bc35a867b0c0e16ac09b813f0b4610ec0ef870514123a1a192c3ed07d20c9419e83d315190c9687c83e7064a2d1407c812712650dbe19384a905910d661f683e7125e0cf44994325864a0d6407d8ae286b300bc26f8b75033a2e6c22c8e68864b03ec34940f981f22c5207ec58f0a4103e607c8b0101fa))) (q (q (ReplayFast.packedGroup 6 0xec07d80f3038a041408d80af20960c1c32881c71a6a40a402f87ae838f04d44ae822b076a11dc6e740af80220d0c3d78d35015d0716082820b0bd21bb40378a110f0101be3c0824511b2071c03790ef01f204d42a384a8817b02f409a403b841609d41088281007607143c0843f21de27720e2c281041609d40058193007603fc1088b850e160d1c3d740bd92ba08ac1c4847718f102be09a838905da257203bc1c30772066a020c20b0bd209d40b884db029a05fc53a40078882077c74486130c52001c3028f4e806b185c01a8ba500820ddc03b862b1b0a243c0ee8e0680ef041430b837b006a2e94020800506e20ddc03b8dff191602bc7d98e010346360a057cc8b1b72068405e8e0080ef18ac01a8617174a0ddc06680af00820dec00284f11eba0f240e28077067231ec0e98b3c80ef185c01a80cd015e0dec5d28041000a18ac1bb84f11eba0f240e2856509e23d741e481c50b6e2e541c7807703b60f2c1eb85210efe07ec13887490b8107ee1e98937126624e4138827b1222146c784407780ee12ea0e2cc8d1b0a243c0d1819d039a38146dd844308b2158c734852312a21d9203bc5610886149477b40418c2e00d406680af00ee01040e28f5d06ee19541298b391856163c1ed83d5050a0b1c5a78906838b01040e28077006a185c06680af06e218ac3f9826303f6096c48781dd18f507ee22183948083071403b80350c2e0334057837106ee032402083971b42067424a8dc88083071403b80350c2e0334057837704a61aac38584430081071601a8617019a001c1bb862b0c0e0414376890f1e9e333a03bc62b038a01da0e9c1dd121d071608281fe80ef18ac30b81ff006a0334003837106f6181c03b890f1b4a0d8c1c681fb1b6101de315861703fe00d406680af06e20ddc1bd80c900ee0e9c5d882631cf207c40e98e5080ef073427e836300ee0e341c78287046a071410b826503e609c41a5851684cb41a427e82650969071617182e104de071435c423586c613f411a82750776209a143c74d0b5909961388af883ff03241bd83771b56243c0ee858683f741a41e18f4f18861ccc67e847b2005076e0ed8b83191d076e188831d1bf506de2c8823105b219220c1c95b026a25847aa895c82ff00e4887417d892e0a4a09ccc4506f631aa062c011043e03144cc817d055a0f7c4cf83a5002221f414089a50a5a3074350869d0d1a1a441ec899d02720f8c4d3413986a60e9409c417d82fa269c1ee801110fa05740628999133e0e941fd86a10da242a413d896304ea0a0451c8183134905f60be82bd130103160bf899f018a0a040db41bf859e18e20dbc17f133e0f7c15681b712c6032c06289a50a1606fc04583dd066506fe0bf899f134a00441dd887d01f6121c4c58829076a2f3a0dbc27b018b0f7c1ee80c48307142c5b6417f802221f417d8281134a09d44b78387131505f613d82c312c5054e5ac8aee828315d4146412d88e60e2c16f85a7220904262cb83e4812f0d44680407b87be00e409689fb175e046453d8109002222d40b483e3150a025c27f827104fe28ac541877f12ca14bc7e18f1714ca017421180cf08ee40b40e686d70d9e1b6432b86bd0c663c9c87081e30d0207c40d4807b186a0414681409780722ebc08c83df025a27ec12c906907c62a140b4827104fe025c541841b082614140a0810504f905061ef8a83002222d4532848500ba11dc65d412d87c60f7c01c81691b9a210a095c1531551035e09a906f026a297454540bba0da129a053c2510176029c0c140d589220daa067c27104fe09ec1ef801101aa035c067812b025a21ec43f832f10e904b65a789a10b6225b2095c87912d61a244c140d7807205a46e680d504e20f7c00880d7025604b40a0865b0da22d3c45184770111050674f82a1115104b609580d701aa09c41ef812d0a5e05f2096cb4f05422892095c0d701aa09c413d8011025604b402e88a0825b00441ef805d116a11dc2ea812c82570f7c13d812b04e228ac00880d708ee035429788b502820f8c17841418dae1b6430786330142076c0d4412b81ae0354138827b0022175409588a108ee04b67ed86d70d4a0502095c5d502ca3f2c06f838714520cfc51640d781aa09fc13d83df0022035c45c805d02562a0c45c84651d4614ac538412b87be2a0c008846501db183435183fa81af2d3c06b40d584fe09ec06a83b1007205a46e683df076a2a0c06bc2a114ad03561ef87ae819f11dc068409381da314a048cd211a22344c68c828702fd01b61f1806d020a08446c0827504f60a04290803907be05a46e681470c922d542908823102e04d404d83b30ea501b60b4827b0072051c13a8dcd0c92013407a82111b020a0410182e307c614840f18b5520aa208c1f7891e809b19e401cc3d903f604b40ff803903c6396c210816900220064067806d0502125c20c80d50122055482a8093009a3ba400c80ff04ea0b8c20b866680a302ac24340398256033c0ff80d502d200640f181b70072013c2e3842901ca192a01cc01103fe035c0678169025603540f181b7043a07ec1ef801904ca12e40df8497085200e402882950b9227fa14ac4211f8a078c24b8011043a3bd414a84891f1e0e12244c48908da27b2244c4070ae50a5607f801109ed09960ff812b03c607ec72d838083f7004400c80cf01aa) (ReplayFast.packedGroup 6 0x9f40828545040e119c10a8157143a100c855404184f20102025c1491a6e091a020c27d020a081c73c8bb08067081c20585e502060102009c067006604cc69580eb0346069c0258013009e39e40f88ae4809f1b74009c27d00a6004c07e826b1e0e06dc0fc82d501d20f2c02782e10b7903f6029801304fa39e487281f9002e06dc2fe8559012a0a0a029c45909ba135c0db826b0ab20d72025c13301d6068c0d384df1cba04cc07581a3034e012c36e80138ace3bdc17184f5002208e4009821e8097118c025819700a61c4c72e813301d6068c0d3827d06ce0d341e4822d05c20044013911104f2087c1f280131ded03ae0d28c9f18960de464c4067806604140e281a71a5603ac2318eb11cba019c07e8279026a11dc2398a0708c6012c03380470e26112413e8a1d11fe19440a885e1022d03ae01981051a56011c38981c5089203ac09c84e1036f09f422d836707920eaa09cc1050272069e40b842f1cd904e60238713020a09f422481391f0e3b9c0fb841b07560f2c32840eb84fa08ec07580fc8273041413882791e0e04d42c1847306ce10141718bdc8067062c09c819d034e06dc0e180330b8a071626f8050833f07742254033831606740db81c30b66067c01981c481f307742c980f8838b092c40a81c4800339bc00041c58b0e077409f86250d6e350424690f68067161c13e83790066205c0e38363220e37cc70884e5038a1884175848d1c31071e2c381c71c223f64676832d087a38620e3c4df05f211b424341c59d26161a0e1cc991d2211820dbc19f033a04143a68c9a834f04e40cf819d031610bc0d38817020a10340a941a78e9a137c02881a5885e290a09cc133020a04e40d081a50e9a364a0d2c133020a04e40d0818b034a1d340a941a58266041409c81a106f61d3468f413382660bd46c84139827231720cdc5ff0f89062623a8a14822f1cdc08b829c82ab14dc19b403da14600f40ef8062829f078c00a8f48827f10ec0c4413d84c60b841718ad6826710bc68a83791b2d046e06887bd01be25fc844884701a1041e3e682070ec503f6123842f0dd500a6014818881f310ec25040f582c6057c43640e194d2293c15189368027004c20884e31e5e00540e581e2802711642c084110026044424340c382660a0a05ece85042502be117863e813f021425885cd141101de0f1821a80bf26f45a789c68083098c56b403b87d62552013c17307763dfa005c00f0072084400880ff01f609ec2f482750502002c013803b00be000c3c082ad041602f42908eeb086a1e0415682a90e160ed44bb403b801e03fc105827b04ea0a040ca80410fc1009e006827b0422003c008800b0f0203ec10585e904ea0a04013827504f6082c00780391cfe064a013c0bd070a13640f4400b801e00e4108817101e209ec005820b04ea10fc0e18421092e149c14c814f089d003e013878102e209d413d800f0076119c013821104160a0403b80f313b901de4ff819a80770a04007827b0422082c13a8171002200ec3f98fa109e603840308107167227fc2c08414807700ec1408b8517d500ee140827b026a009c00784ff041609d4008803b1126277c4d8852f0106063403b854b0d9a1b6430c863303ce073c0d2407784f600ec14081350b96175450583dd140900ee140827b026a009c00784ff0016082c13a8077007609d4008827b111a082c441818d050204d42978027001e17a40b886cd0db21864326863303da3dec13081a7112a225c09e8057097a079c17481ab0742075203bc13509fe017403b809f034e18c436a854b0a5e030a04fc077026a13fc04f89ab070e03f4057409f80ba020c0c680c30dae183c04f88fd07be0bfc4f140c380223e042a5854f13c214a41d1809520c23b8203bc13509fe172c2ea8077015e06344f383dd13c502be4dc83dd136501de02e81a70c621b5401dc3b50a9d009e00784ff0416084413d827505020044013813512ba21cc4a7822b12ae0e2423b81a70a5e18b431886190daa1b4c2d0854a804f003c013803b0422002c2f4828102e2004403b8d3509b2115c199902907aa039c04a835f20c20e6a03bc00f004e09ec1ee8b388077082c13d827502e200443f988250686304a013c00f04f60a042908011050209d413d8211015e003c0b880270dc200ec0aa80f507e900ee1408211004e1b84008827504f602bc007820b0bd205c403b80c3078234d2013c011050209d413d8211015e003c01d802680df067c637403b820a01843f987af1a69009e0738011050209d413d8211001e082c2f48171020e27fc1d0819b09b2030c775811b1e2e163c05785e9027e3d5c01383930f7e25cc1bf83af18f60aa40eb400f80de08440b8827b0bd209d40088281068e02bc5aa81b71b9a0ab41058ad7007604145c2800e80df00ec07a810504ea0a04105821102e21e044a5819b21de1dd201dc34704f608442f48275050205c407c803b02e20a0413a827b04220d1c07c820b0bd200440798e8100c201bc37640f98022071a01dc6ed1e663dfc2b980f909ae2772007c37f049a1e54093884f03423112006c2811709002e108827b04ea0a040b88011001a003c01d80fb01e604140e2800b068e071e05787af0e7102be36f8134801717a413d82810016017e26b82da8017003c13a87f3002205c4140827b04220034105800b0326)) (q (ReplayFast.packedGroup 6 0x2ce05e800f08d60f7c17d80b301c600e45ee847503c600c40fa8baf023205a46e683e30abe069a071c0bd0166003c1ef803901c60f8c23c81170e7a04bc1ec81bb0655045e0dd8279016605a401c86490462086479940e38166003c1ef816900720f8c6e685ed01c6045c235821908be04be26482f081c7038c01c83e30166148460040e382d200e46e683e30166038c290803916a9038e05e80b3001e0f7c74284751036213423b8ab901c62b0208bc0bd016600e432240bd87c602dc2b4856b001e05a40598b39020a0f7c01c82f107b211e431d8bb0816f02cc00783df02d200e405e82d31b9a1bbc06b8f55076e02dc1fc80bb0d4211c406f836f0da20d342d38fe6817b02cc1ef81690072373427c40b795120fb40cb40b3801e0f7c0b48039024608ec86c827104fe09ec17880bd039a0f8c1ec81471ede373428f81e30bda1eec0698031083a0cd42f886370b1a0d9c17280b3016e3564106867f1a06001c6ae40b39eae167c42580b30c260c8205ec00f0aa902de5d0831921860c82019c33f049d003e01c8169001e2ebc0a3811909be00cc7668565077a13b45d840338072003c5d78119028e05a40dd827f0bca0f8c08284d90bea0cac13e400f87c600cc1388039001e05a40978f6f1b9a02dc0f184e109b2041c4b280c2816f033c3b740338072003c1f183d90a4202dc5d78147022e05a401c84e109b200cc07483cf031d02de01c8baf016e0f8c01c800f022d02de01c814702d2373407480e5001e0c240828049059602dc0f1910101790c2601c8baf07be3b341e0838d07c600e42908032816f05a4426889d0612106c05b432589c20c920c1c183026a15cc23b877c80eb24cc03a868a84ab05840ae829c81470954051435d803e146c1b5835c86e72c8c86b4337866e0822102c205131905ee0bd846a82430f2c090423384622e7c119436d88e6139c2d387da86d7058c0ed40fd841a0e5c0d1819d0eb9004600880fc8097004402540f5802203d201dc011007501de008807686c70044232414180220502047c0110b51006600c808e86bb00442124031802200c21a9c011070505de008817686630044198434f80320db2102c01104090d360088a48869700642e1434380221c5a19cc011145d0cde00c861c865f004442f431d8032135218ac0111d010c4e00c8510803f004400f43118032120217ac01117a50bc6008834e85db004444742eb8022227a174c01111210b6e008889285b3004444642d580222262163c01111010a860088872853b004443d4299802221e214ac01110fd0a4e008887485230044454428d802221da143c011114d09be008885884cb004444542618022221212ec011110d096e00888c4849b004445742458022232a11cc011115908d600888c2845f0044464422d802222da115c011113508a600888a2843f0044434421d8022230210dc01111110856008885a8427004445241ff802222820fdc01110c107b6008886c83cf004442e41dd802221ba0edc01110d50766008886283af004446741d5802223420e9c0111161073e00888b4838f004445c41c58022219a0e1c01110c906de0088870834b00444664197802222ea0c8c011116505fe22884a882af3534189830d0632353a07ec1f102ae087413782e105c6207422e80fc82b711140ec40e980160a0a029c00b042d01161a3804501d2056c108805307c629aa029c15b04220114138858f00a5056e022800b01d209c44fa897b07c641da074c00b008a299449080e90c1a1a8c13c820f02b503a60228921002222b4532833f14be242c03a897b084a03a413c8271041e29a44fa8207137a056c34e861903da06843d0415b8fb23bf2074c011115a3a8c19f8a5e808b0d1c3738271140a1b9c114833f00221b9c1ef88bd05ba09e410780e5151e109c02b817f074603a41ef82dd041e2a8c022816305ba0b7c32c86190cbe1a0c5a78a8f010a0c540ad87bd00ea0f8c499415b810a081c02f84b71e7607ac86f81ed05f206ac518818b137609c420380ef0fc63b4a022c34702c60b7416f865b0da2193c1048b4f15422a3c54a85cf008a109c41381a104e23dec5184151868e1b9c551404f82ca013c1ef8a648207040c008827b04fe22fc5338aa502c62b7432f86a502a224d43208a9f07ba2daa0a8c011117e058c56e865f0d4a0f7c54f842b02a1040e0818935140e00441ef88bf153e05940ad828104ea2a94519850b076614bc5b686d70d4a1ba20adc103126a281c53382b702a30f8c5534103940e0ad45338011117e057415f80c50552293410189c905862a9c6af815107461594552810304ea1c9454f8a330802063412e4151940e0ad453382e1055229341618aa71abe0544030c4f3002209d482b806115f9054650382b514ce0b0c55382a9149a357c11281511a6a2fac1408aa502060ecc50a4151940e0ad453382c3154e0aa45268d5f044a160415f80c50406178c09180fb1cfe0a44140870b154a040c701414983e606d42fc413982ca3dac751413383220c643bd410382060f74553410382060f7c49a4103858609ec50340fd829a02b40ad40e984e20adc502405393ea21145b380390d31013e0ae81631241012e44d87510189010641e8372806700cc020827d020a0852020c74d04f900ce108827d0066012c13e8041026a013c3a6891e809f) (ReplayFast.packedGroup 6 0x10647e6875880670cfc010834706960cdc7c487570aba0aac0ab4017802a085c25f800f008a137c270801701ce0154019816b09962c7c10c8101007a0d7c010805301ce0c748788015042e12fc26580b70a3a0704061403d888a15fc129910d00e100ce0298055002a137c270801701ce0cfc72e805f062a3a3402480330bba0cfc0108015008a0d1c7d381c90266026c01e405f80420d1c2e887150e1631ec0ef87ae80ab137c00a805300420d1c07d801d84fa045c72e87af0e15005e19f802100a6003c00a8347002e05ac07d855d0042003c00a834702ae08241558756802f39747c480db0e150056108800f00aa029c19f801700a601142f090311f823bd408883f709be078c10384971e9202b40848e5b002a00740ad8517070202fc18283650065015602a801709be138426c84450926078c02f859480ab005c27084d9040e137c22281e30042014c1a3805f00aa0f0410480af092e3d241e68e5b003a0e0406140af8f3e1c2c07d806680ab138426c804509be0084029823b015e122c20c8497032a0c9402a83d10286096407d80ff004a103c07c85d080ab0d6c1c78055018603ec0b540af820e396c23f834b0a2e0f24767405f8b1606f423f910a802f011410883470042014c007835d040e078c12b802d04a6089427f81cd04760cfc27084d90be202bc1eb859707e214a4074848b04d2005c1d18105017a067c107805f01c2153457386cd0f9e07bc52f4017808a0894129802100a6084400784d9067e073410384e1068e078c05783d70b2e0fc407484190212095c00b8fcd00aa03f200bc02100a601141088253044a003c19f84d9068e078c10380af07e2095c27085f1039a0f5c2cb80e90832150c073848b021200b411d84cd073615fc00b821902f609f4225833481d30114112909b0b1e008412b802d04760d1c266847f078208243118e250812083435d862b027d02be112877f12ca0f9488681cb0f9a396c00a83150a2e0c1c0b5859480a709c4022404782ae1c84121883b17de37d2022c33f09be03a40108347008a011c09c87810952014c10581f3001e02bc2a08119020a1bb40c182b3075904660748045008e04e426f84a900a61e040f980af0a8200841a383c105f902be3c0832502fa145c32882fc808f03a4022804709be0d1c0f18211040e0514057853f0a82099c181814f0232303407d87210492055a0a7c3171816039607d8040815f0394192826d09f6125c14780ae828b00841a38135031e175c7aa82d500ba20fa09cc00b01d2011401083470662003c5dd809b8136264c4c1829500ba04e204dc3b71eaa0ce41c8897c808f00840238135013603a4022834704d60c94005818f001e3d542cb87e4808f0cfc23e80e9008a137c02381198f7e03fc0b5404781d20cfc23e809b028a09ac1928021068e003c02380fb020a002c2cb8d3503321f4a04dc33f08fa03a402284df0136098c08c409b8016026c0c78021026a03a402283471eaa003c37f409b831e03a40228021068e0f8c088809b169e1f720a2c26301d104665aa80fb062d042600585e10f3e064c10b8581029d03a607480218016003c0104063864e16b201ec29d1322268c4bf805d0ff900860a384d900c600f42ad8021014f0d1c1f240218bca124c01040638aca00f626f84d9068e133416b803d0b923d5c01280630e160dfc63d80a70ba20c3c0ef831f19360da465783c90211029e01e8557028a13642f283470f261652031c4d9007a137c16b85c90ade051419f8347031611f40b5804502a21c341038195023243c403186e72009018e1138a64807b137c2f2856d0a6a14cc16b833f0eee05ac87e84d9004a0064222848b099a004c0538edd214600f403184a31072112a16bc2d701f6004a16bc145068e09fc13c83e50432415c16b402184fe162c010434d8b26054e577860302a50c7e18d831f00ba1f7c70d40f9899a03e463d4133826613021a4c081014905460a88a6a833f13342a9819f0e3105ee0bd8c7a866b128c85b42fd85fa0c7c376432b80f6249a190c46b09c60bea020cb550642099c11d80411d0a41a42c5832506210c8611d8dd100830fcc020431185f63cc42354309857a070a100c47d1c7a0802066c1270c2a181456880cc85d3014c1a4418183c60602172c1a31b890b2e21b85011d1506fe2f390d1037e3bba13ecb8502d505ee1038192829b00ec235409f831e27f44fa814d05d205ec480815d013e27d40bd8901029a063c4fe8147026a11c41ee8ddf13f5027e04f8a0082f30be401f414d93ee063c4fe89f5067a05340bc8ca3135d07f6239811f9686401c2d3811e831f0d1c0c78a0105d227ec1a6817b120227d47a186a30c1a0cfc79b89f6831f0d1c4fa89fb05d2051c09a833f072227da0bdc0b313e905364fe8475029905e64fd82e90bb20d34866414d93f60ba44fe82f90bb20d3402e83b11e8d051e13f81450e22051c1de8b0307ee15ac3c880ff1761051e0a285df09260f74388857d0af60f8c407834f08f20d4c0098e7f1dd234047c941458502143c28a814503fa05ea0a2c5970b91013e0b1804e825f16043654119828a053208bc1cd13b900260bc800881c7168c39b40bf828a02fa05ec2e506cd02de188876480a3003c7f98051009902ce0b48039001e02f4059822509060144799911106b102ce05983e3016d)))) (q (q (ReplayFast.packedGroup 6 0x21401b809f050202b480983dd0096148409a808f04ea2e140cc8b531cb226c410181d6817702b40428037013e0a0409a83b5009611c480983dd0a42023c02e8b850f6a041465d40ad8176021401b809f050204d402585d3011e0f74105890d02ba202c19e8a12809702141ef808507ba02b401b809f0502404c290804b006e027c1408b850332342a025c037013e021414083dd015a404c29081750bd6012c10183d3067a05045c281991c62064c5704037810a00dc1ee8210806f023c0b1808507ba04d456e83df0cbe183c01b837d067a284c15e8904806f02141ee8037026a023c0b18103202e04b2047c085011e0a0404f83dd05d60f7c15e8214811f04d408382db08e2023c042800d07ba0bac1da84030f69023e04f8135010a0f7417580bb011e404c04f8107010a0f7417585cd025902ee1ef80858176021406d814f05423b94354866102860f8404f4143810a053c06d82a102ca0a0409a83b30285053e06d814f026a06b40ac809e829f053c0d6809f028e059c17582a503760bb20b3c0db017606b40b3809e829f053c0d6809f01b602ec10a816782ce3b04354866107c106b60d6814f00da080c47541ad83ca00f40a78085035a0a840368214835b02ec7b280da829f036c0b080bb1d821aa4330814f1d3e027a0a7c14f0359016602c8348829f036c1d9816101763b0435186c30d421b4433b41438176021406d81fd054104fe29784730ebd02ee06d813f026a041c04280c50176027c1018143010608aa09fc28f017702ec06d84e9026a0ecc1fe40bb85ba051c05682bd017606ec0a74085839a00cc0e682e903c2036c0838205027e0214140813504570bfc0814205835a078408380db02061ac417c8ca283c308ac0f08147026a036c10281e101b6051c1d981348457078411583e3042908ae0f08147026a036c1d98147026a176477e86a10da20ae404f827505b211cc7ed41e185560a8c06d81cd03ae07841d882eb21ae1a8c306822b01410ace0e6828100650aae15180db05562f54159814708ea082a159c0db055606645ea42ab8546036c1758147026a0ecc06d82a305d6051c84b81348547036c15182db0762127c155908502ce11c40d6809e8557127c80386a30d863fba151c49f01b605940cd82bb013e0a0480940dd828e1f940dd84f881b7036c16a8a05055611d415980dd013e00f405985db02c6109c48386f9141a062c01d82a313dd037606d82d504060a0413a80dd13650ace4b08033001a281406d84750951037606e89e285570b5402e8a04851f0a0404f427d85a214c4371424f872e03ac0aa909880ef255403b419381f603fc13a820307be09ec73f8193050203c40ba85eb07ba0f4c19e800d0282093c182816b202e054a136cee91f1a15ec2cd4019803200c424c426b819603f2134c3d707b220c413583d715160f6449582c504d109ae07089c3038e0f4c54183d91ea224aa134cf311305099e19e8a70846b18d4229423382ba2ed20d8c1b11a8d08be0e68032845b082c24f81028257082c23b812a84570174175402787be0eec0738027059e39fc31c824e844f0f4c774421787a60d7a0dfc3bf01ce06fc013421184fe0a041ef80e3002d082e11a820714d6040c1058fb1152607bc19e8aa28417082c554820f88e6040a105c20714d607bc55183df127209fc15a8a0a840f040c13d8275050228dc55483450a5e11cc80b854b040e1b3429c89cc840f09ec50581ef15460f7c49c8203057e263a0f7c207050207ba103caa9076608d40818aa9040b05940fe41ef8dce29aa000c48d01720004713400b80160c820f6c00b0621060600581808047002c011414d80160532008c00b0021040e00581028097002c02541898016062207ac00b01e900ee005803a80ef002c03b412b801604aa0a0c00b028102ee00580ba818b002c0624037801600da018c00b0061077e005835283af002c1a04177801605da08ec00b023907560058a148397002c5d041c980161e3a0e0c00b103506f60058828833f002c42041998016208a0c7c00b0905060e005880682fb002c48d417b80160b4a046c00b0119056e0058ef882a3002c178414f801624220a2c00b1381050e00589b4827f002c5074139801629ba099c00b128504660058a3a8223002c1174109801608b2083c00b045503f600581ec81f3002c49440e9801628b2070c00b150d036e0058a1881a3002c54040c38016291205fc00b14f902f600589d8816f002c0eb40af80160752056c00b1441029e00589d48137002c47b407580162b02038c00b147d017e0058a7680ab002c4a4405380162a22024c00b158501160058ab2807b002c235403380160bea010c2b3055a260c15482c312ee357c4d4401d9abe178c13a8590802f002c23c401584c608ca002c23d0009003e1a68c7a8017002c0298015068e005c00783a3020a1d3408b87bc801f005c1a38021041e003c00a833f09be00cc00e87af0f7900ce548821d14d208141f3401d801e0d1c00e807502b20d0a00ec347003a299434583e9151d00761a38021041e056411c8a5f0fb23f2c3f7877c802f0084029801701fe04141d1800f002a0d1c26f8117055a034419c847700ba3bea00bc0150042014c1a3801709be007402a800f01e6004c10c80450bc2137c19f909b002a014c01085130b2e0c941eb8f5d0066) (q (ReplayFast.packedGroup 6 0x140c2fd844680a711bc24e84ce808708e408190d70d461b0c02184330872133a021c2390206435c34e86910ae2013c091804301462bb409d807f0d4e0f1c75c866506e200e433783291989010e021806500d20f1a00fc047045e007c029805d12f60f6402e816502f6040c2008f4b137a07bc040892080a7001c023822f02120a640cb823908ea02cc1ae81fb1e8212cc1308f3105620a1a00fc03d008e05ec0298fcb02ca007c20086a30c1a029403e83d9124203e44918c2309920be40394053803e0f640fd401f808e05ec003801f00a604240cb87f70d461b0c11c84751e8e245417c81df04c1014e023817b1f96001c00f84010d461834052808300f6014c53989c51946082c17c84751e8d01ee003801f008e05ec20086a30c1a0294041807b024608bc046847512f602ae4de8f310b29023615880c280f7011c0bd8007003e1004351860d014a020c7e5822f00f6054400f84010d461834052808300fa0cec17c8f4712f626f4040cf31164901ee2558faf027213240a24073800e0cec0a84047803209fc0038019008e051c54281230fcd017e0a38018808f001c19540198382001c1178019007e00dc023808d00be034440088050656299403d801f00ba202c536808103162b24318862f0daa1b0403984ce8103001c0a687dc80bf011c00c8165007e00dc0e0805f076e307481b86a080e7134c1b685a7095a12bc165854a808f29a40e08019007e001c541816501c21764405805d008e05a401c83e31b9a035a023c26914fe03842ec880d00e624aa01fc0190382001c01f835d008e2a0c0708269101a29a449585d9101629fc02e80739d662bb45f08bd5010201cc2d28acb09a20d5c0584047800e00fc1ae80190382011c532805f8fb2047c081404780320174023805f04e20be400380d1038228ac1da8673027d017e0038047007e0d7400c808d01a2202c53690cd194626fa023c019007e0e1c023827101d1012e04182fe808f001c35882f9076e01740a8835d06e6417403e84ab067500fe00c807b02ca0704059810314d21f6408f4019838e08e400381cf02120064059823880330d7406f4007845e0f7402f800700ae0f7c00c847500ba065c0fd8299007e2e140e383b50a0a011c0e983c50dae1a3c32b804b0562050c0c840478a0a05cc1dd80e70f6a42bc72a403f80be0f74003801900ba065c2e683df03f6015c13c81ff067a0f4c1268191096209f40e9827f037d006600c83dd04160f7c49082c3022d00661ee820b14d214140e0805f0b9a08e419e8a5f029e1fac17c86c102821b4453090410a5a1522003c03307be0f4c02f803f08ea001c06585e707ba05cc1df8279008e086405580d501f6340410c803d017e049c075880f003103ae0ab872104fe1fcc0758036824f1c8426384c305120c4c07d87f3006e055c075c2431fee0c346fd40d586be0d84810857e808f001c1df817307be0f4c01f80cb0bce0f7401e80d5008e05ac05f8d011f1a3dfa06ac18f044a0d7c24840bf894a06d430f40478296179c19e840302d6203c22a403f817e017c00383dd0416173411c804f04f20cf41e98a2714be298c258803f04fa0be42368a60800f001c02383df1255011e0038a6900be071c1ee8a8b0b9a05744058266800f017c07580d5020a0354023815503822e141ee83b51b4e35746818e5306f63954290823b024e001a0aac0fb01ab055407f80d482ab017c5c281c102aa03ae19e80ea81ab100c0e08b85196605cc06a4155876a32ca075c239009e29a43bc8a5e81ab3dfc82040cb8196011c201805f01aa326c23a8239009e0cf41e98a5f02f2093a06ac0470196100c11280ea8197032c0c782270196011c201822501a904d60198ce30079032e13c805f008e100c64d8475144e0f7410585cd0472013c1ef8921067a0f4c52f8a63026a12c401f8c9f04fa0be40aa8a60808f100c0ac80ab01f609fc10c82790bce011c38090570511011e01b83df07ba091c5f18ee70b3e0cf47e68047019624820acc1c1170a05cc1ef840307ba364c71480fb1c5e41040ac8033007a07940ad8cef0d8a1e240da816e82b708ec29081b082b338841388263006e148412340bf87be248202fc05f07a602fa02fc109020601741ee805307be03e40ae8159067a04e475186090d223c3483c809700bd05661ee805307860424081805d01c207042e58505076a056402f815b1f0214b41804159970a0f741dd8cb31caa1dfc0a0833d1f99053e2588bbd1d5e39aa0a1c1430079030e0f680c282873cc41434141877605cc073839f163e14ec10b41358a1a045e13f8036820f138c01e401d803a2d52047c08f020e11dc0478545170a12a2083c103011e11cc083808f0a8a2e142344107811e15141178b85020611cc04281851b59023e0e680330502023a06dc9550401023e0e6803301b6023c13d803709520afc0e4409f84622faa047c275011e036c08b408f81b6023c082827b043209d401c803709de06141188d3517d60c643fd408f813e0f7410581cd011e00ca06dc1cd01770034019409f856602ec5c284a908ce2a8404f8775043a040c0e6805715da0f8c0bb40bb95420874081809f045a082c2268bd505760abc2338a69149e13bc07d8c7a813f027c3c040ad83ee209204fc1cd03e20ba2047c2c1010b09ec01b404b8a5a0ea417340378176) (ReplayFast.packedGroup 6 0xb411781f1007e09641128f57007220bc2cf84c5019a18a201fc03b01f6094c033403b807600bc019803d0432010c13c803f036a08c2021c037005e03ec0828041005e00ec10c8033007a30ac38186c90a4100fe0f18032807700dc01d8225005e00cc01e80fb09c62b3a01dc10501f60104017c05702e2021411d8185020a03ec13a8281001a0064081803b00c200bc5f5403b81f60fcc042403982fe430a017c473037a087451a806d04060724119801a805700e427740278126347a00dc03d05d201b400b801904f600dc4e588ef00360b0c10583dd0f42271a010c58f041a343c28481a1188a024407982408037083c4e540198042001c019803d003600641ef83dd0b322472010c01907be00840c183dd005e04aa010c01b00320f7c1ee808f004e09ec199803703260082013c019080600641ee8b8504f614840d3401b80320f7c1ee8b8508ee006c013827b006e142c1da85211caa041407f8cbb0116017413540278032006c2f5847707be2e14047802b055a09ec101803b067a050401f802680770f7c1ee803b008623cc84f833d11e1010e13d80370a0e0ed4092403b91f6010c4a0402b8ba6006c00c83dd007601740ae8779219a011413d820300560cf44e940458076057402e87790032023c022802b07ba0cf44ca404584f6006a01dc01b0032023c01d827b07ba00ac163403b8ba6006c23b801907ba080c01d82651d4e1afc29c82750425010e25982a68077006c017c27b00570b0c01b401b808a006400d8007007a00cc01585d7059a11dc1ef83dd00860adc01b8047065e09c479881e7043e14bc2b88049026214142a5802f0d9a12c432681c31eea062c01d40498a5e001c2eb82cd0df242240c58659007604dc2588308808f175c0b1812d0b262b7a021c00707be0f7402181b6808b006401e801b0056001c2eb847707be0f740af82bd0df216d40c5865d0d860a2c021832f0076096a021c3b5061500ae00385d708ee0f7c1ee80f505be1be432d865f03161b44307802b06fa010c11180448087001c01d817c80570f7411180ae8037001c2eb847700320f7c1ee801b01ea017416f80af0cb61b44111401b80322e1402e83b500ae006c1dd8141067a11f4385401b800e0f7c4238577038a427c19e81c28033006401580071eaa0064015801b007a00cc2cc800706ba2b7432d86d108ee1f74138869b076a0222015c01908ee2e14015803f82e2041413d80fb006e2fac03083f3053500ae13d80370036006423b808f00561e841568203007e026c02580fc807f037c0b2826f1a7209d40f3402b803211dc13d80370036023c0158275007e0ab44898133040618f447a403f811e006423b801b04f600dc5c2802b00ba09d41718171058600fc06281190092080c53a9009014d00fe047801908ee006c13d80370056057402e8779170a00dc161808f197232ac7ab88ed187d00ae015811103b6080c2e982c3055209740d282911abe09d427f82290a5e14e43b9402b818a0ab412a80df0539006e00c80b3003601b401c84ef05d205b423b8b85005609d4629815104f6026401b8649047e323a015c06d007213bc23b8219019e00dc13a809e803701b401c84ef011e031413a805d051a0a74149825f019e00da00cc02b016600ac019801b00320e8c10480e7007e06d414b839d163e0e642df853d01b500fe1d88b0c8057006c00c808f04061eba00dc019007a0ba4036801b00ea02f405b805500ba057404180a50c12183430c86a307fe16843698275031a01c200dc3b113ae09144a2805d02ba2ed413a8a3c8033006400d8475005600fc00d847500862f840b084ab09660d5410d805d009e0dcc17c807d0675010e00d8475011e0bd44eb8245096601740ae8a09014a18442ce85cd0c16182456286710c321a441918ec3087205441968b810d6a19bc035869707ae2af201fc1dd11f22dcc4a2402b803200f403682e8803701d405e80b7010601740b280ed01490066047801900ea03141018b4f000d0066047802b0032023c00d802b8056080c003836302c6091200dc08f0036080c4d082950bb2013c40582f91946264a00dc1f103ea07cc23a8007026a176c16f8b4f00362b7c52b865b0cbe091425682a5053e18bc307805d03523c8c021402b9342059414a401988ea00fc00c820313420a542ec900700ba202c35089930c5e00aa01fc5db05be2d3c179865b048a2abc317805d0057287c4aa401f84f609c401f8b4f03aa1a2c55085b11461001e023801f0032001c02f802b00a60ec41d28ee50d3a1a4402c820b1242298404b907880b3011c00f8019000e00ac0298ee50d3a1a441d283b1037601644cd8a4080b30d446808a608057011c003802b00a70ec4081402b808e001c01583b107b2298a015c047003e059402f817b000e08bc7728f4b076225ec0558a62803f011c00383b10471001e02f802b003e001c1f2404f80ba308a015c0b30055010e02e80a08057001c091801f008e05ec00c822f0472040c3f887f5009e07bc531857102a20cb40218053093600ac11c810321ae1a74348804f014604ec75c8351037634045208bab14c100ae19690d70d46183402c805b078e111c33d860700560b2202dc13b021e04341b9805b1f55014e00381030472011c86b86a30d86014c0a8832d009e42040cd84ad095e33c43fa87f11c3a))) (q (q (ReplayFast.packedGroup 5 0x1411d809d169e037201cc3dd0422006201ac011047600d401d8033000e0d7411d80391d9a0e8c0e587a50b5500ee0a387ca807308ec01e87cb0d92107a01ac011006308ec1ee87ca805b00140e58da6805308bc01f401f800a36b46c980011b3d00260028c5d1b2636546b58ccd1b1e35fc6c682ef09d602d40044011806e09ec00883a3006e09fc00c802907be007a014c03704fe00640088033007a0e8c0f181b50b2a0f7400f4015800a36b42c98dae802300dc023803704f6001401b801104fe006407d8007007a04040f18519036a07cc328801500520834060812080530f7c37381d4802b00146c98da706ee347a008c005006e005412b81e300221c2c0a98375216d005601b827b000a004c01b81e300220dfc63d803d006206d40fa85d1216e114c332866f002a051c2af83c30f2e1e0a00ac0050ba20dfc63d90b708a619a435b866d039a00542c780b90f05005601b867d000a067c33180351a3d0016002803304f6001405d800500660a0401b823d000a06140c382e9003206f40168653002a37d46478ce51c160bdc0ce86691b7a06cc0f88dda800b078c01c800504fe073411d90c300222e140214005807200140a3820b03c6005c10181b51f05001601b803903c600b45c2802901fe001410181b5009a107a002c03d006e2e140028015005a01b413a823d007601140378c8e808b00540ce81a31b7900ee01e85790fc20652014c0150ffe068c0144039803209fc00c81e30076080c0da81f5037200dc0a3800501c60f642af4029802a00b4124823d1891001600a824b0009009e041808700f1005600a8b85004e005401b822507e604540c04027844200560478039005a00a401b801500660b841718045004e000c0f481f90f29009e01b824907e602b40134045805200dc124824b002a00cc170803903ca00b41318277008a31ec021802702a600641d78bc3091e0dfc1428235035d00560148037007200b4101800700923ac400a840b0376051c12582b5056e018c49c4049805200e401b802d04921e5401384f30091009e0168026809303dc0a481e2805300a4023c27b006500a601c802d04a2094c0148bb1018e1eec7988b3e805300b47ab823b04a200a4314866b04a6098c1398c7b0086054c00c845306f610b2022c1f301b100fe3d7811a8077005c00c4039807200f401d803f002e189c13a8fe0807f00e401d803d027a00dc01f84f30fa9010e021819d05c9010e0168a58807f00b43ca403b807200dc01d822507e500ee01e813d007200dc0168249004f009c0d18112807309ec01e402f85020062016c02f0066078c01d827f003208ec017803d01f6) (ReplayFast.packedGroup 4 0x400283e3000500160038001800a000407d8101011e0414008823b00160a0413a800f001201845f581bd04063e1c3fd802313fe0082007c00b0502081c1998011002a0b0c0e4400b8016051c00583dd000200f401980fb02020414008823b050600b40208107001e13cc0a48b290411003e097841e801721140084001800200bc005400180020f8c000800b002208ec10382c1000701b401580a88003004411d80030052002c1408001001d002611d903100390006002858f011e03fc0a8832d003e008c6908d1500023462001c00b005200c4007858f01e20324047828104ea040c1718151006a00941eb832d03a23d5c069801f04da08dc03b8189039206f408e8003035605842ec83ff0406042c00481290d3a006c17b8619096619b40f58607004d003e014800b040e0a0413a8011047605440698521001d00c600582810052004404a8031006b00142c7800b011e0a0413a8151065a0824069801f0df63192018c207047610c4161850703b224cc5c689308053002c00883dd040e0a04081823b04ea023c21882c3055a076448882030c7a006a005c00b0166001e0088007056e0f8c105400b800a00d407f85d1002208ec01d803502060044018835d005208ec07f803d050600b4104884d15b2002c0774035802200d401c8019000e)) (q (ReplayFast.packedGroup 1 0xc112818f0e9a051c3b58013000a280c41c831b1089001611d8fe08007088401b4001802208ec00080190502005c059814701c5000604780110476) (ReplayFast.packedGroup 0 0x8225001a1d3400180e500022e1413c800d00a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24837 : (runProg 6 (evenMask 217) (s24837,get4 s24837 0) p24837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h42 h76 h82 h84 h88 h92 h94 h100 h102 h104 h106 h110
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u110 (R u104 (R u102 Z1952 102) 104) 110)
  have u98 := (R u110 (R u104 (R u102 Z1961 102) 104) 110)
  have u118 := (R u110 (R u104 (R u102 Z1964 102) 104) 110)
  have u70 := (R u110 (R u104 (R u102 Z1965 102) 104) 110)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24837 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4537,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1181,Z5541,Z1181,Z1181⟩,⟨(R Z2479 u40 40),(R Z6612 u101 101),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3375,Z7620,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z305 15),Z4798,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u92 (R u76 Z1439 76) 92),Z5747,(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R Z2695 u84 84),Z6784,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3684⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z5104,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1808,(R Z6031 u70 70),Z1808,Z1808⟩,⟨Z2969,(R Z7026 u70 70),Z2969,Z2969⟩,Z3996⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5370,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2189,(R Z6210 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3154 127),(R Z7218 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4584 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,Z5585,Z1235,Z1235⟩,⟨(R u113 Z2534 113),(R Z6684 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,(R Z7754 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4827,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u30 Z1502 30),(R Z5784 u100 100),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2775,(R Z6848 u101 101),Z2775,Z2775⟩,Z3760⟩,⟨⟨Z669,(R Z5138 u100 100),Z669,Z669⟩,⟨(R Z1843 u40 40),(R Z6079 u70 70),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z3014 u106 106),(R (R Z7051 u82 82) u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z4126⟩,⟨⟨(R u20 Z980 20),Z5413,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2241,(R Z6262 u101 101),Z2241,Z2241⟩,⟨(R u63 Z3234 63),(R Z7278 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4700,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u30 Z1295 30),(R Z5653 u100 100),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u49 Z2551 49),(R (R Z6729 u70 70) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3540,Z7790,Z3540,Z3540⟩⟩,⟨⟨(R u65 Z447 65),(R Z4866 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u30 Z1518 30),Z5869,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u127 Z2846 127),(R (R Z6891 u70 70) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3828⟩,⟨⟨(R u15 Z741 15),Z5182,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6120,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z3063 127),(R (R Z7129 u98 98) u101 101),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4168⟩,⟨⟨Z1064,Z5461,Z1064,Z1064⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6419 u101 101),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3258 127),(R Z7356 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4422⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4757,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1366 u28 28),(R Z5711 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2635 113),(R (R Z6756 u82 82) u101 101),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3619⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5082,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z5990 u98 98),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6941 u70 70),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3875⟩,⟨⟨(R u15 Z762 15),Z5336,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2131 u106 106),(R Z6163 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3111,Z7166,Z3111,Z3111⟩,Z4270⟩,⟨⟨(R u30 Z1096 30),Z5515,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R u110 Z2390 110),(R Z6560 u98 98),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3292 127),(R Z7450 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4542,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1216 88),(R Z5549 u100 100),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u49 Z2510 49),(R Z6627 u101 101),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3392,Z7626,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z320 15),Z4811,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u30 Z1454 30),Z5751,(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6809,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3710⟩,⟨⟨Z618,Z5112,Z618,Z618⟩,⟨(R Z1815 u100 100),(R (R Z6036 u70 70) u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u42 Z2979 42),(R (R Z7034 u70 70) u118 118),(R u42 Z2979 42),(R u42 Z2979 42)⟩,Z4006⟩,⟨⟨Z889,(R Z5378 u100 100),Z889,Z889⟩,⟨Z2212,(R Z6222 u82 82),Z2212,Z2212⟩,⟨(R u127 Z3165 127),(R Z7226 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4324⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1256,Z5600,Z1256,Z1256⟩,⟨(R u113 Z2538 113),(R Z6703 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,(R Z7760 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4845,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u30 Z1506 30),(R Z5788 u100 100),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2779 u38 38),Z6855,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3764⟩,⟨⟨(R Z693 u46 46),Z5145,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1894 u38 38),(R Z6084 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3018,Z7062,Z3018,Z3018⟩,Z4134⟩,⟨⟨(R (R (R u20 Z996 20) u24 24) u28 28),Z5417,(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R u42 Z2245 42),Z6274,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3242 63),(R (R Z7285 u82 82) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 Z1305 30),Z5662,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u49 Z2595 49),Z6735,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3559,(R Z7809 u101 101),Z3559,Z3559⟩⟩,⟨⟨Z459,Z4898,Z459,Z459⟩,⟨(R u30 Z1526 30),Z5891,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u127 Z2852 127),(R (R Z6901 u70 70) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3832⟩,⟨⟨(R u79 Z745 79),Z5190,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6135,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3092,(R (R Z7135 u98 98) u118 118),Z3092,Z3092⟩,Z4176⟩,⟨⟨Z1074,(R Z5470 u100 100),Z1074,Z1074⟩,⟨(R u110 Z2327 110),Z6438,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3263 127),Z7383,(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4440⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4763,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 Z1375 92),(R Z5715 u100 100),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2653,(R (R Z6762 u82 82) u118 118),Z2653,Z2653⟩,Z3635⟩,⟨⟨(R u79 Z550 79),Z5087,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5996,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2930 49),(R (R Z6992 u70 70) u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3883⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5340,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u42 Z2138 42),(R Z6170 u82 82),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u92 Z3116 92),(R Z7175 u82 82),(R u92 Z3116 92),(R u92 Z3116 92)⟩,Z4282⟩,⟨⟨(R Z1151 u24 24),Z5521,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6567 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3299 127),Z7480,(R u127 Z3299 127),(R u127 Z3299 127)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4548,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1223 88),Z5564,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u113 Z2526 113),Z6656,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,(R Z7736 u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z340 79),Z4815,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1492,(R Z5766 u100 100),Z1492,Z1492⟩,⟨(R u49 Z2712 49),Z6817,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3733⟩,⟨⟨(R u15 Z634 15),(R Z5117 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1822,(R Z6050 u70 70),Z1822,Z1822⟩,⟨Z2995,(R Z7038 u82 82),Z2995,Z2995⟩,Z4020⟩,⟨⟨Z935,Z5393,Z935,Z935⟩,⟨Z2219,(R Z6231 u82 82),Z2219,Z2219⟩,⟨(R u30 Z3192 30),(R (R Z7252 u82 82) u98 98),(R u30 Z3192 30),(R u30 Z3192 30)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4646,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1282,(R Z5613 u100 100),Z1282,Z1282⟩,⟨(R u49 Z2542 49),(R Z6713 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3512,(R Z7767 u98 98),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z414 1),Z4853,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1510 30),Z5834,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u63 Z2814 63),Z6873,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3774⟩,⟨⟨(R u15 Z727 15),(R Z5151 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2001 u40 40),(R (R Z6095 u70 70) u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3037 63),Z7081,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4142⟩,⟨⟨Z1046,(R Z5421 u100 100),Z1046,Z1046⟩,⟨(R u42 Z2253 42),Z6290,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u127 Z3249 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4400⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4726,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1317 92),(R Z5671 u100 100),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u49 Z2610 49),Z6743,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3579,(R Z7842 u118 118),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z488 76),Z4902,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5960,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6914 u70 70) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3860⟩,⟨⟨(R u79 Z749 79),Z5314,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2083,Z6147,Z2083,Z2083⟩,⟨(R Z3096 u28 28),Z7144,(R Z3096 u28 28),(R Z3096 u28 28)⟩,Z4184⟩,⟨⟨Z1082,Z5486,Z1082,Z1082⟩,⟨(R Z2347 u101 101),(R (R Z6539 u98 98) u101 101),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨(R u63 Z3268 63),Z7391,(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4464⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u101 101),Z4767,(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨(R u92 (R u76 Z1423 76) 92),Z5730,(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨Z2664,(R Z6769 u98 98),Z2664,Z2664⟩,Z3654⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z5094,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6012,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2946 113),(R (R (R Z6999 u70 70) u98 98) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3966⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5352,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u42 Z2145 42),(R Z6184 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3127 63),(R Z7183 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4300⟩,⟨⟨(R u88 Z1156 88),Z5529,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6584,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R Z7591 u98 98),Z3318,Z3318⟩,(R Z4513 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4568 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5581,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u113 Z2530 113),Z6672,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R (R Z7743 u98 98) u101 101),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z346 79),Z4822,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1496 u94 94),(R Z5779 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2750 u101 101) u118 118),(R Z6843 u98 98),(R (R Z2750 u101 101) u118 118),(R (R Z2750 u101 101) u118 118)⟩,Z3741⟩,⟨⟨(R u79 Z648 79),Z5134,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1832,(R Z6068 u70 70),Z1832,Z1832⟩,⟨Z3006,(R (R Z7045 u82 82) u101 101),Z3006,Z3006⟩,Z4040⟩,⟨⟨(R Z967 u84 84),Z5405,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2236,(R Z6254 u98 98),Z2236,Z2236⟩,⟨(R u110 Z3215 110),(R Z7260 u82 82),(R u110 Z3215 110),(R u110 Z3215 110)⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4684,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1287,Z5640,Z1287,Z1287⟩,⟨(R u49 Z2547 49),(R (R Z6721 u70 70) u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3524,Z7784,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z437 65),Z4857,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1514 30),Z5860,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u127 Z2834 127),(R Z6881 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3816⟩,⟨⟨(R u15 Z731 15),(R Z5156 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2013 104),(R Z6102 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3051 127),Z7102,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4148⟩,⟨⟨Z1053,Z5430,Z1053,Z1053⟩,⟨Z2274,Z6316,Z2274,Z2274⟩,⟨(R u127 Z3254 127),Z7326,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4410⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4753,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5704,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u113 Z2624 113),(R Z6749 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3614,(R Z7852 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z499 76),Z5076,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5968,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6922 u70 70) u98 98),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3864⟩,⟨⟨(R u79 Z753 79),Z5328,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2109,Z6152,Z2109,Z2109⟩,⟨(R u92 Z3106 92),(R Z7161 u118 118),(R u92 Z3106 92),(R u92 Z3106 92)⟩,Z4258⟩,⟨⟨Z1086,Z5506,Z1086,Z1086⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z6550 u98 98),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u63 Z3272 63),Z7417,(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4472⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4788,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u92 (R u76 Z1430 76) 92),Z5741,(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨Z2668,Z6776,Z2668,Z2668⟩,Z3668⟩,⟨⟨(R u76 Z604 76),Z5100,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1765,(R Z6024 u118 118),Z1765,Z1765⟩,⟨(R u113 Z2955 113),(R (R Z7007 u70 70) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3986⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5362,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 Z2152 42),(R Z6198 u82 82),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u63 Z3140 63),(R Z7197 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4308⟩,⟨⟨(R u88 Z1162 88),Z5536,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2475 u40 40) u46 46),(R Z6607 u101 101),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨Z3325,Z7600,Z3325,Z3325⟩,Z4522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4538,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1210 88),(R Z5545 u100 100),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u110 (R u104 Z2491 104) 110),(R Z6618 u101 101),(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,⟨Z3376,Z7622,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z308 15),Z4799,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u92 (R Z1442 u84 84) 92),Z5748,(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6790,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3686⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z5105 u100 100),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R Z1812 u100 100),(R Z6032 u70 70),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u42 Z2971 42),(R Z7028 u70 70),(R u42 Z2971 42),(R u42 Z2971 42)⟩,Z4000⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5371,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2191,(R Z6212 u82 82),Z2191,Z2191⟩,⟨(R u127 Z3162 127),(R Z7221 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4586 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1236,Z5586,Z1236,Z1236⟩,⟨(R u113 Z2535 113),Z6686,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,(R Z7756 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4834,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u30 Z1503 30),(R Z5785 u100 100),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2776 u38 38),Z6851,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3761⟩,⟨⟨Z671,Z5140,Z671,Z671⟩,⟨(R Z1844 u40 40),(R Z6080 u70 70),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z3015 u106 106),(R Z7052 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z4128⟩,⟨⟨(R u20 Z986 20),Z5414,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2242,(R Z6264 u101 101),Z2242,Z2242⟩,⟨(R u63 Z3235 63),(R Z7280 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4368⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4704,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1296,Z5659,Z1296,Z1296⟩,⟨(R u113 Z2569 113),(R Z6730 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3543,(R Z7794 u118 118),Z3543,Z3543⟩⟩,⟨⟨(R u65 Z449 65),(R Z4867 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1519 30),Z5870,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u127 Z2847 127),(R Z6898 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3829⟩,⟨⟨(R u79 Z742 79),Z5187,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2064 104),(R Z6130 u98 98),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3068,(R Z7131 u98 98),Z3068,Z3068⟩,Z4172⟩,⟨⟨Z1070,Z5462,Z1070,Z1070⟩,⟨Z2295,(R Z6420 u101 101),Z2295,Z2295⟩,⟨(R u127 Z3259 127),(R Z7357 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4424⟩⟩,⟨⟨⟨Z194,(R Z4758 u100 100),Z194,Z194⟩,⟨(R u92 Z1369 92),(R Z5712 u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2636 113),(R Z6758 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3620⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5084,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R Z5991 u98 98),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨Z2912,(R (R Z6944 u70 70) u118 118),Z2912,Z2912⟩,Z3880⟩,⟨⟨(R u15 Z766 15),Z5337,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2133 u106 106),(R Z6164 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u92 Z3112 92),Z7171,(R u92 Z3112 92),(R u92 Z3112 92)⟩,Z4272⟩,⟨⟨(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),Z5517,(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118)⟩,⟨(R u110 (R u102 Z2394 102) 110),(R (R Z6562 u98 98) u118 118),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u127 Z3294 127),(R (R Z7451 u98 98) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩,Z4500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4544,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1217 88),(R Z5550 u100 100),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u49 Z2518 49),(R Z6628 u101 101),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3394,(R Z7630 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z328 79),Z4812,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u30 Z1456 30),Z5752,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨Z2700,Z6812,Z2700,Z2700⟩,Z3718⟩,⟨⟨(R u15 Z622 15),Z5113,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1817,(R Z6038 u70 70),Z1817,Z1817⟩,⟨(R u42 Z2981 42),(R Z7035 u70 70),(R u42 Z2981 42),(R u42 Z2981 42)⟩,Z4008⟩,⟨⟨Z917,(R Z5379 u100 100),Z917,Z917⟩,⟨Z2214,(R (R Z6226 u82 82) u118 118),Z2214,Z2214⟩,⟨(R u127 Z3166 127),(R (R Z7248 u82 82) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4636,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1259,Z5604,Z1259,Z1259⟩,⟨(R u113 Z2539 113),Z6708,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3496,(R (R Z7761 u98 98) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4848,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u30 Z1507 30),Z5823,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2806,(R Z6860 u101 101),Z2806,Z2806⟩,Z3765⟩,⟨⟨(R u110 Z704 110),Z5146,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1896 u38 38),(R Z6090 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3023 63),Z7063,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4136⟩,⟨⟨Z1023,Z5418,Z1023,Z1023⟩,⟨Z2247,Z6276,Z2247,Z2247⟩,⟨(R u63 Z3244 63),(R Z7286 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩,Z4378⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1306 30),(R Z5668 u100 100),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u49 Z2596 49),(R Z6738 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3560,(R Z7835 u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u42 Z478 42),Z4899,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1553,(R Z5954 u70 70),Z1553,Z1553⟩,⟨Z2855,(R (R Z6902 u70 70) u82 82),Z2855,Z2855⟩,Z3854⟩,⟨⟨(R u79 Z746 79),Z5191,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6136,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z3093 u28 28),(R Z7136 u98 98),(R Z3093 u28 28),(R Z3093 u28 28)⟩,Z4178⟩,⟨⟨Z1075,(R Z5471 u100 100),Z1075,Z1075⟩,⟨(R u110 Z2328 110),Z6448,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3265 63),Z7385,(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4764,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1376 92),(R Z5716 u100 100),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u20 Z2654 20),(R Z6763 u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3639⟩,⟨⟨(R u79 Z551 79),Z5088,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5998 u101 101),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2932 49),(R (R Z6995 u70 70) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3885⟩,⟨⟨(R u79 Z786 79),Z5341,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u42 Z2139 42),(R Z6172 u82 82),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u92 Z3117 92),(R (R Z7178 u82 82) u98 98),(R u92 Z3117 92),(R u92 Z3117 92)⟩,Z4284⟩,⟨⟨(R Z1153 u24 24),(R Z5522 u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6568 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3300 127),(R Z7481 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1224 88),Z5565,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u113 Z2527 113),Z6662,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,(R Z7738 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z341 79),(R Z4816 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1493,(R Z5767 u100 100),Z1493,Z1493⟩,⟨(R u49 Z2719 49),(R Z6839 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3735⟩,⟨⟨(R u79 Z645 79),Z5123,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1826,(R (R Z6062 u70 70) u98 98),Z1826,Z1826⟩,⟨Z2998,(R Z7040 u82 82),Z2998,Z2998⟩,Z4028⟩,⟨⟨(R Z964 u84 84),Z5395,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2223,(R Z6232 u82 82),Z2223,Z2223⟩,⟨(R u30 Z3195 30),(R (R Z7254 u82 82) u98 98),(R u30 Z3195 30),(R u30 Z3195 30)⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4648,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1283,(R Z5614 u100 100),Z1283,Z1283⟩,⟨(R u49 Z2544 49),(R (R Z6714 u70 70) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3515,(R (R Z7768 u98 98) u118 118),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z415 1),Z4854,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 Z1511 30),Z5836,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u63 Z2815 63),Z6875,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3794⟩,⟨⟨(R u15 Z728 15),(R Z5153 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2002 u40 40),(R Z6098 u70 70),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3045 127),(R Z7097 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4144⟩,⟨⟨Z1048,Z5427,Z1048,Z1048⟩,⟨(R u42 Z2254 42),Z6292,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3250 127),(R Z7297 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4728,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1318 92),Z5683,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R u113 Z2621 113),Z6745,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3602,(R Z7846 u118 118),Z3602,Z3602⟩⟩,⟨⟨Z491,Z5073,Z491,Z491⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z6915 u70 70) u82 82) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3861⟩,⟨⟨(R u79 Z750 79),Z5315,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u42 Z2084 42),Z6148,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3097 u28 28),(R Z7151 u101 101),(R Z3097 u28 28),(R Z3097 u28 28)⟩,Z4186⟩,⟨⟨Z1083,Z5487,Z1083,Z1083⟩,⟨(R u110 (R u102 Z2376 102) 110),(R (R Z6540 u98 98) u101 101),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u63 Z3269 63),(R Z7395 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4466⟩⟩,⟨⟨⟨Z258,Z4785,Z258,Z258⟩,⟨(R u92 Z1424 92),Z5731,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u20 Z2665 20),Z6770,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3656⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z5096,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6018,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2947 113),(R (R Z7000 u70 70) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3970⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5353 u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u42 Z2146 42),(R (R Z6194 u82 82) u98 98),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3128 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4302⟩,⟨⟨(R u88 Z1158 88),Z5531,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6590,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,(R Z7592 u98 98),Z3320,Z3320⟩,(R Z4514 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4572 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5582,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u113 Z2531 113),Z6680,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R (R Z7745 u98 98) u101 101),Z3460,Z3460⟩⟩,⟨⟨Z349,Z4823,Z349,Z349⟩,⟨(R Z1497 u94 94),(R Z5780 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2755,(R Z6845 u98 98),Z2755,Z2755⟩,Z3756⟩,⟨⟨(R u79 Z656 79),Z5135,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1833,(R (R Z6070 u70 70) u101 101),Z1833,Z1833⟩,⟨Z3009,(R Z7047 u82 82),Z3009,Z3009⟩,Z4044⟩,⟨⟨Z969,Z5406,Z969,Z969⟩,⟨Z2237,(R Z6255 u98 98),Z2237,Z2237⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7262 u82 82),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,Z4360⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z4688,(R (R (R Z87 u70 70) u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨Z1288,Z5647,Z1288,Z1288⟩,⟨(R u49 Z2548 49),(R Z6722 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3525,Z7786,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z440 65),Z4858,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1515 30),Z5863,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u127 Z2837 127),Z6882,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3817⟩,⟨⟨(R u15 Z732 15),Z5167,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2029 u101 101),(R Z6103 u82 82),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u127 Z3056 127),Z7104,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4150 u100 100)⟩,⟨⟨Z1057,Z5452,Z1057,Z1057⟩,⟨(R u76 Z2275 76),(R Z6410 u98 98),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3255 127),Z7327,(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4412⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4754,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1341,Z5706,Z1341,Z1341⟩,⟨(R u113 Z2632 113),(R Z6751 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3616⟩,⟨⟨(R Z510 u106 106),Z5077,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5970,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u104 Z2902 104),(R Z6929 u70 70),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3866⟩,⟨⟨(R u79 Z757 79),Z5329,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2122,Z6158,Z2122,Z2122⟩,⟨(R u92 Z3107 92),Z7162,(R u92 Z3107 92),(R u92 Z3107 92)⟩,Z4262⟩,⟨⟨(R u30 Z1093 30),Z5509,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u110 Z2384 110),(R Z6552 u98 98),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3273 63),Z7420,(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4795,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u92 (R u76 Z1432 76) 92),Z5743,(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨Z2678,(R Z6777 u118 118),Z2678,Z2678⟩,Z3670⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z5101,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1770,Z6026,Z1770,Z1770⟩,⟨(R u113 Z2956 113),(R Z7008 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3988⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5363 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2156 42),(R Z6200 u82 82),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3151 127),(R Z7199 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4310⟩,⟨⟨Z1167,Z5538,Z1167,Z1167⟩,⟨(R (R Z2476 u40 40) u46 46),(R Z6608 u101 101),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3326,Z7602,Z3326,Z3326⟩,Z4524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4539,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1211 88),(R Z5547 u100 100),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u110 (R u104 Z2494 104) 110),(R Z6619 u101 101),(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨Z3378,Z7624,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z309 15),Z4802,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1447,Z5749,Z1447,Z1447⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6791 u118 118),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3701⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z5107,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R Z1813 u100 100),(R (R Z6034 u70 70) u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u42 Z2977 42),(R (R Z7029 u70 70) u118 118),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z4002⟩,⟨⟨(R u20 Z875 20),Z5372,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2209,(R Z6214 u82 82),Z2209,Z2209⟩,⟨(R u127 Z3163 127),(R Z7222 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4320⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4588 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1247,Z5594,Z1247,Z1247⟩,⟨(R u113 Z2536 113),Z6688,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3491,(R (R Z7757 u98 98) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4837,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u30 Z1504 30),(R Z5786 u100 100),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2777 u38 38),Z6853,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3762⟩,⟨⟨(R u30 Z685 30),Z5142,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R Z1892 u38 38),(R Z6082 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z3016 u106 106),Z7055,(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z4130⟩,⟨⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z5415,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R u42 Z2243 42),Z6270,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3238 63),(R Z7282 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4370⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1297,Z5660,Z1297,Z1297⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z6731 u82 82),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3553,Z7795,Z3553,Z3553⟩⟩,⟨⟨(R u65 Z450 65),Z4882,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1520 30),Z5871,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u127 Z2849 127),(R (R Z6899 u70 70) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3830⟩,⟨⟨(R u79 Z743 79),Z5188,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2066 104),(R Z6131 u98 98),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3071,(R Z7132 u98 98),Z3071,Z3071⟩,Z4173⟩,⟨⟨Z1071,Z5463,Z1071,Z1071⟩,⟨(R Z2318 u46 46),Z6430,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3260 127),(R Z7359 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4428⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4760,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u92 Z1370 92),(R Z5713 u100 100),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2645,(R Z6759 u82 82),Z2645,Z2645⟩,Z3632⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5085,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u88 Z1652 88),(R Z5992 u98 98),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2921 49),(R Z6968 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3881⟩,⟨⟨(R u15 Z767 15),Z5338,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2134 u106 106),Z6166,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u92 Z3113 92),(R Z7172 u118 118),(R u92 Z3113 92),(R u92 Z3113 92)⟩,(R Z4274 u100 100)⟩,⟨⟨Z1129,Z5519,Z1129,Z1129⟩,⟨(R u110 (R Z2397 u106 106) 110),(R (R Z6563 u98 98) u118 118),(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨(R u127 Z3295 127),Z7458,(R u127 Z3295 127),(R u127 Z3295 127)⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4545,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1218 88),Z5562,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u49 Z2524 49),Z6654,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,Z7631,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z331 79),Z4813,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1490,(R Z5763 u100 100),Z1490,Z1490⟩,⟨(R u49 Z2706 49),Z6813,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3719⟩,⟨⟨(R u15 Z631 15),Z5114,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1820,(R Z6040 u70 70),Z1820,Z1820⟩,⟨(R u42 Z2984 42),(R (R Z7036 u70 70) u118 118),(R u42 Z2984 42),(R u42 Z2984 42)⟩,(R Z4010 u100 100)⟩,⟨⟨(R u20 Z922 20),(R Z5380 u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2217,(R (R Z6228 u82 82) u118 118),Z2217,Z2217⟩,⟨Z3175,(R (R (R Z7249 u82 82) u98 98) u101 101),Z3175,Z3175⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4640,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1260,Z5605,Z1260,Z1260⟩,⟨(R u113 Z2540 113),(R Z6710 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3508,(R Z7762 u98 98),Z3508,Z3508⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4849 u100 100),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u30 Z1508 30),Z5828,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u63 Z2808 63),Z6869,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3771⟩,⟨⟨(R u110 Z710 110),Z5147,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1977,(R Z6091 u70 70),Z1977,Z1977⟩,⟨(R u63 Z3024 63),Z7065,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4138⟩,⟨⟨Z1025,Z5419,Z1025,Z1025⟩,⟨Z2248,Z6282,Z2248,Z2248⟩,⟨(R u63 Z3247 63),(R (R Z7290 u82 82) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4384 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4720,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1307 30),(R Z5669 u100 100),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u49 Z2597 49),Z6739,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3572,Z7836,Z3572,Z3572⟩⟩,⟨⟨(R Z480 u12 12),Z4900,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5955 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2859,(R (R (R Z6907 u70 70) u82 82) u98 98),Z2859,Z2859⟩,Z3858⟩,⟨⟨(R u79 Z747 79),Z5192,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2076 104),(R Z6139 u101 101),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z3094 u28 28),Z7140,(R Z3094 u28 28),(R Z3094 u28 28)⟩,Z4180⟩,⟨⟨Z1076,(R Z5472 u100 100),Z1076,Z1076⟩,⟨(R u110 Z2331 110),(R Z6536 u98 98),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3266 63),Z7387,(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4456⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1393,Z5728,Z1393,Z1393⟩,⟨Z2658,Z6764,Z2658,Z2658⟩,Z3641⟩,⟨⟨(R u79 Z556 79),Z5091,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6000 u101 101),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2940 113),(R (R Z6996 u70 70) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3886⟩,⟨⟨(R u79 Z787 79),Z5348,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u42 Z2140 42),(R Z6174 u82 82),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3118,(R (R Z7180 u82 82) u101 101),Z3118,Z3118⟩,Z4296⟩,⟨⟨(R Z1154 u24 24),Z5526,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6571 u101 101),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3316,(R Z7486 u118 118),Z3316,Z3316⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4552,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1228 88),Z5573,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u113 Z2528 113),Z6664,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,(R (R Z7739 u98 98) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z343 79),Z4818,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1494 u94 94),(R Z5775 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2739 113),(R (R Z6840 u98 98) u101 101),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3738⟩,⟨⟨(R u79 Z646 79),Z5127,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1827,(R (R Z6063 u70 70) u98 98),Z1827,Z1827⟩,⟨Z3002,(R (R Z7043 u82 82) u98 98),Z3002,Z3002⟩,Z4032⟩,⟨⟨(R Z965 u84 84),Z5396,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2229,Z6242,Z2229,Z2229⟩,⟨(R Z3198 u46 46),(R (R (R Z7255 u82 82) u98 98) u118 118),(R Z3198 u46 46),(R Z3198 u46 46)⟩,Z4352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4676,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1285,(R Z5615 u100 100),Z1285,Z1285⟩,⟨(R u49 Z2545 49),(R Z6715 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3517,(R Z7770 u101 101),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z426 1),Z4855,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u30 Z1512 30),Z5853,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u63 Z2823 63),(R Z6876 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3810⟩,⟨⟨(R u15 Z729 15),(R Z5154 u100 100),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u104 Z2009 104),(R Z6099 u70 70),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3049 127),Z7098,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4146⟩,⟨⟨Z1051,Z5428,Z1051,Z1051⟩,⟨(R u42 Z2256 42),(R Z6310 u98 98),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u127 Z3252 127),Z7304,(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4406⟩⟩,⟨⟨⟨Z139,Z4732,Z139,Z139⟩,⟨Z1324,Z5702,Z1324,Z1324⟩,⟨(R u113 Z2622 113),Z6747,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3604,Z7847,Z3604,Z3604⟩⟩,⟨⟨(R u76 Z496 76),Z5074,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5964 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6916 u70 70) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3862⟩,⟨⟨(R u79 Z751 79),Z5316,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u42 Z2089 42),Z6150,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3100,Z7158,Z3100,Z3100⟩,Z4188⟩,⟨⟨(R u30 Z1084 30),Z5503,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u110 Z2377 110),(R Z6546 u98 98),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3270 63),Z7396,(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4468⟩⟩,⟨⟨⟨Z261,Z4786,Z261,Z261⟩,⟨(R u92 (R u76 Z1426 76) 92),Z5739,(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨(R u20 Z2666 20),(R Z6771 u101 101),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3661⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z5098,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,⟨(R u42 Z1726 42),(R Z6022 u118 118),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u113 Z2952 113),(R Z7004 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3978⟩,⟨⟨(R u79 Z794 79),Z5359,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u42 Z2150 42),(R (R Z6195 u82 82) u98 98),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3136 63),(R Z7187 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4304⟩,⟨⟨(R u88 Z1159 88),(R Z5532 u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6595 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3321,(R Z7594 u98 98),Z3321,Z3321⟩,(R Z4515 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4576 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5583,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u113 Z2532 113),(R Z6682 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,(R (R (R Z7746 u98 98) u101 101) u118 118),Z3462,Z3462⟩⟩,⟨⟨Z353,Z4824,Z353,Z353⟩,⟨Z1499,(R Z5781 u100 100),Z1499,Z1499⟩,⟨Z2764,(R (R Z6846 u98 98) u118 118),Z2764,Z2764⟩,Z3758⟩,⟨⟨(R u79 Z658 79),Z5136,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1834,(R (R Z6071 u70 70) u101 101),Z1834,Z1834⟩,⟨(R Z3012 u106 106),(R Z7048 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4046⟩,⟨⟨(R u20 Z973 20),Z5409,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2238,(R Z6256 u98 98),Z2238,Z2238⟩,⟨(R u63 Z3232 63),(R Z7264 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4362⟩⟩,⟨⟨⟨Z88,Z4692,Z88,Z88⟩,⟨(R u30 Z1293 30),Z5648,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u49 Z2549 49),(R Z6726 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,Z7788,Z3536,Z3536⟩⟩,⟨⟨(R u65 Z441 65),(R Z4864 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u30 Z1516 30),Z5864,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u127 Z2840 127),(R (R Z6884 u70 70) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3823⟩,⟨⟨(R u15 Z735 15),Z5168,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6104 u82 82),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z3061 127),Z7106,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4152 u100 100)⟩,⟨⟨Z1058,(R Z5454 u100 100),Z1058,Z1058⟩,⟨(R u76 Z2278 76),(R Z6412 u98 98),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3256 127),Z7329,(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4418⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4755,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1363 u28 28),Z5707,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2633 113),(R (R Z6754 u82 82) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3617⟩,⟨⟨Z512,(R Z5078 u100 100),Z512,Z512⟩,⟨Z1606,Z5978,Z1606,Z1606⟩,⟨(R u88 Z2903 88),(R (R Z6930 u70 70) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3868⟩,⟨⟨(R u15 Z760 15),(R Z5330 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2125,Z6159,Z2125,Z2125⟩,⟨Z3109,Z7164,Z3109,Z3109⟩,Z4264⟩,⟨⟨(R u30 Z1094 30),Z5510,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R u110 (R u102 Z2388 102) 110),(R Z6558 u98 98),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u63 Z3274 63),Z7422,(R u63 Z3274 63),(R u63 Z3274 63)⟩,Z4484⟩⟩,⟨⟨⟨Z300,Z4796,Z300,Z300⟩,⟨(R u92 Z1433 92),Z5744,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2684,Z6778,Z2684,Z2684⟩,Z3680⟩,⟨⟨(R u76 Z606 76),Z5102,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1786,Z6028,Z1786,Z1786⟩,⟨(R u113 Z2958 113),(R (R Z7015 u70 70) u101 101),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3992⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5365,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u42 Z2159 42) u46 46),(R (R Z6202 u82 82) u101 101),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u127 Z3152 127),(R (R Z7200 u82 82) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4312⟩,⟨⟨Z1168,Z5539,Z1168,Z1168⟩,⟨(R Z2477 u46 46),(R Z6610 u101 101),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3352,Z7604,Z3352,Z3352⟩,Z4532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4540,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1212 88),(R Z5548 u100 100),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u104 Z2497 104),(R (R Z6623 u101 101) u118 118),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3380,(R Z7625 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z314 15),Z4809,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u30 Z1452 30),Z5750,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6808 u98 98),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3704⟩,⟨⟨(R u76 Z613 76),Z5111,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1814 u100 100),(R (R Z6035 u70 70) u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2978,(R Z7030 u70 70),Z2978,Z2978⟩,Z4004⟩,⟨⟨(R u20 Z879 20),(R Z5376 u100 100),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2211,(R Z6216 u82 82),Z2211,Z2211⟩,⟨(R u127 Z3164 127),(R Z7224 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4628,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1248,(R Z5598 u100 100),Z1248,Z1248⟩,⟨(R u113 Z2537 113),(R Z6702 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3493,(R Z7758 u98 98),Z3493,Z3493⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4838,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u30 Z1505 30),(R Z5787 u100 100),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R Z2778 u38 38),(R Z6854 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3763⟩,⟨⟨(R u30 Z688 30),Z5144,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1893 u38 38),(R Z6083 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z3017 u106 106),(R Z7058 u98 98),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z4132⟩,⟨⟨(R (R (R u20 Z995 20) u24 24) u28 28),Z5416,(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨(R u42 Z2244 42),Z6272,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u63 Z3241 63),(R Z7284 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4372⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4712,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1298,Z5661,Z1298,Z1298⟩,⟨Z2594,Z6732,Z2594,Z2594⟩,⟨Z3557,(R Z7807 u101 101),Z3557,Z3557⟩⟩,⟨⟨(R u65 Z452 65),Z4894,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u30 Z1523 30),Z5872,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u127 Z2850 127),(R Z6900 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3831⟩,⟨⟨(R u79 Z744 79),Z5189,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6132 u98 98),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z3085,(R Z7134 u98 98),Z3085,Z3085⟩,Z4174⟩,⟨⟨Z1072,(R Z5469 u100 100),Z1072,Z1072⟩,⟨(R Z2319 u46 46),Z6431,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3261 127),(R Z7361 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4432 u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4762,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1371 92),(R Z5714 u100 100),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2647,(R Z6761 u82 82),Z2647,Z2647⟩,Z3633⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5086,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1659,Z5994,Z1659,Z1659⟩,⟨(R u49 Z2927 49),(R Z6970 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3882⟩,⟨⟨(R u15 Z768 15),Z5339,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2135,Z6168,Z2135,Z2135⟩,⟨(R u92 Z3115 92),(R Z7173 u82 82),(R u92 Z3115 92),(R u92 Z3115 92)⟩,(R Z4276 u100 100)⟩,⟨⟨(R Z1150 u24 24),Z5520,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6566 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),Z7478,(R u127 Z3296 127),(R u127 Z3296 127)⟩,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1222 88),Z5563,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u113 Z2525 113),Z6655,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,(R Z7632 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z334 79),Z4814,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1491,(R Z5764 u100 100),Z1491,Z1491⟩,⟨(R u49 Z2707 49),Z6815,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3722⟩,⟨⟨(R u15 Z633 15),Z5116,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1821,(R Z6042 u70 70),Z1821,Z1821⟩,⟨Z2992,(R Z7037 u82 82),Z2992,Z2992⟩,(R Z4012 u100 100)⟩,⟨⟨Z934,(R Z5381 u100 100),Z934,Z934⟩,⟨Z2218,(R Z6230 u82 82),Z2218,Z2218⟩,⟨Z3177,(R (R Z7251 u82 82) u98 98),Z3177,Z3177⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1273,Z5606,Z1273,Z1273⟩,⟨Z2541,(R Z6711 u118 118),Z2541,Z2541⟩,⟨Z3510,(R (R Z7766 u98 98) u118 118),Z3510,Z3510⟩⟩,⟨⟨Z406,Z4851,Z406,Z406⟩,⟨(R u30 Z1509 30),Z5833,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u63 Z2811 63),Z6871,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3773⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5149 u100 100),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1989,(R (R Z6094 u70 70) u118 118),Z1989,Z1989⟩,⟨(R u63 Z3025 63),Z7067,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4140⟩,⟨⟨Z1045,Z5420,Z1045,Z1045⟩,⟨Z2250,(R Z6286 u118 118),Z2250,Z2250⟩,⟨(R u127 Z3248 127),(R Z7291 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4724,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1308,(R Z5670 u100 100),Z1308,Z1308⟩,⟨(R u49 Z2598 49),Z6742,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3575,Z7841,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z486 76),Z4901,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5956 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6912 u70 70) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3859⟩,⟨⟨(R u79 Z748 79),Z5313,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6140 u101 101),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z3095 u28 28),Z7142,(R Z3095 u28 28),(R Z3095 u28 28)⟩,Z4182⟩,⟨⟨(R u30 Z1081 30),Z5484,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2340,(R (R Z6538 u98 98) u101 101),Z2340,Z2340⟩,⟨(R u63 Z3267 63),Z7389,(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4460⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4766,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1421 92),Z5729,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u20 Z2660 20),Z6766,(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3642⟩,⟨⟨(R u79 Z557 79),(R Z5092 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6008,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2943 113),(R (R Z6998 u70 70) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3950⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5349,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u42 Z2144 42),(R Z6176 u82 82),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3124,(R Z7182 u82 82),Z3124,Z3124⟩,Z4298⟩,⟨⟨Z1155,Z5528,Z1155,Z1155⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6580,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R Z7588 u98 98),Z3317,Z3317⟩,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4560 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5576,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u113 Z2529 113),(R Z6667 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3420,(R Z7740 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z344 79),Z4820,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1495 u94 94),(R Z5777 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2744 113),(R Z6842 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3739⟩,⟨⟨(R u79 Z647 79),(R Z5128 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1828,(R Z6067 u70 70),Z1828,Z1828⟩,⟨Z3004,(R Z7044 u82 82),Z3004,Z3004⟩,Z4036⟩,⟨⟨(R Z966 u84 84),Z5404,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2230,Z6244,Z2230,Z2230⟩,⟨(R u110 Z3209 110),(R (R Z7256 u82 82) u98 98),(R u110 Z3209 110),(R u110 Z3209 110)⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4680,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1286,(R Z5616 u100 100),Z1286,Z1286⟩,⟨(R u49 Z2546 49),(R Z6716 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3521,Z7782,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z434 65),Z4856,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1513 30),Z5858,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u63 Z2826 63),Z6877,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3813⟩,⟨⟨(R u15 Z730 15),(R Z5155 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z2010 104),(R Z6100 u70 70),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3050 127),Z7101,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4147⟩,⟨⟨Z1052,Z5429,Z1052,Z1052⟩,⟨Z2259,(R Z6312 u98 98),Z2259,Z2259⟩,⟨(R u127 Z3253 127),Z7306,(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4408⟩⟩,⟨⟨⟨Z141,Z4752,Z141,Z141⟩,⟨(R u92 Z1330 92),Z5703,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u113 Z2623 113),(R Z6748 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3613,(R Z7848 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z497 76),Z5075,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5966,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u88 Z2892 88),(R Z6917 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3863⟩,⟨⟨(R u79 Z752 79),Z5327,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u42 Z2090 42),Z6151,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u92 Z3101 92),Z7160,(R u92 Z3101 92),(R u92 Z3101 92)⟩,Z4254⟩,⟨⟨(R u30 Z1085 30),Z5504,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z6548 u98 98),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u63 Z3271 63),(R Z7413 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4470⟩⟩,⟨⟨⟨Z268,Z4787,Z268,Z268⟩,⟨(R u92 Z1427 92),Z5740,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u20 Z2667 20),Z6774,(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3665⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z5099,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R Z1735 u38 38),(R Z6023 u118 118),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2953 113),(R Z7006 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3980⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5361,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2151 42),(R (R Z6196 u82 82) u98 98),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 Z3138 63),(R (R Z7192 u82 82) u98 98),(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4306⟩,⟨⟨(R u88 Z1161 88),Z5534,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,⟨Z3324,(R Z7596 u98 98),Z3324,Z3324⟩,(R Z4516 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4580 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5584,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u113 Z2533 113),(R Z6683 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3467,(R (R Z7747 u98 98) u101 101),Z3467,Z3467⟩⟩,⟨⟨(R Z374 u24 24),Z4825,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u30 Z1501 30),(R Z5783 u100 100),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2768,(R Z6847 u98 98),Z2768,Z2768⟩,Z3759⟩,⟨⟨(R u79 Z660 79),Z5137,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1838,(R Z6078 u70 70),Z1838,Z1838⟩,⟨Z3013,(R Z7050 u82 82),Z3013,Z3013⟩,Z4048⟩,⟨⟨(R u20 Z974 20),Z5412,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2240,Z6260,Z2240,Z2240⟩,⟨(R u63 Z3233 63),(R (R Z7269 u82 82) u101 101),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 Z1294 30),Z5650,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u49 Z2550 49),(R Z6728 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3539,(R Z7789 u118 118),Z3539,Z3539⟩⟩,⟨⟨(R u65 Z446 65),(R Z4865 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1517 30),Z5865,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u127 Z2841 127),(R Z6885 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3826⟩,⟨⟨(R u15 Z739 15),Z5179,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6106,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z3062 127),(R Z7128 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4160⟩,⟨⟨Z1059,Z5460,Z1059,Z1059⟩,⟨(R u76 Z2287 76),Z6416,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3257 127),Z7331,(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4420⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4756,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5709 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2634 113),(R Z6755 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3618⟩,⟨⟨(R u15 Z531 15),Z5080,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5980,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6936 u70 70) u98 98),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3874⟩,⟨⟨(R u15 Z761 15),Z5332,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2130 u106 106),Z6160,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u92 Z3110 92),(R Z7165 u118 118),(R u92 Z3110 92),(R u92 Z3110 92)⟩,Z4266⟩,⟨⟨Z1095,(R Z5511 u100 100),Z1095,Z1095⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z6559 u98 98),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u127 Z3291 127),(R Z7444 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩,Z4492⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4797,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u92 (R u76 Z1436 76) 92),Z5745,(R u92 (R u76 Z1436 76) 92),(R u92 (R u76 Z1436 76) 92)⟩,⟨(R Z2694 u100 100),(R Z6783 u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3683⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z5103,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1789,(R Z6030 u70 70),Z1789,Z1789⟩,⟨Z2965,(R Z7022 u70 70),Z2965,Z2965⟩,Z3994⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5369,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u42 Z2162 42) u46 46),(R (R Z6204 u82 82) u101 101),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u127 Z3153 127),(R (R Z7217 u82 82) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4314⟩,⟨⟨Z1171,Z5540,Z1171,Z1171⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6611 u101 101),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3372,Z7618,Z3372,Z3372⟩,Z4536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24837 ok24837)
