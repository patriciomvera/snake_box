import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38435 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 30239724216359) (lf 756683904919994384) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564253893) (lf 9298140903429819285568) (lf 14564253893) (lf 14564253893)) (node (lf 138554371817700) (lf 101166478721066) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11342585993) (lf 3416479) (lf 11342585993) (lf 11342585993)) (node (lf 1351139265865924620) (lf 9298140877041540218896) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 7583965201) (lf 1826896) (lf 7583965201) (lf 7583965201)) (node (lf 16712130775) (lf 127556905664586) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422773267) (lf 819744752848519196) (lf 3422773267) (lf 3422773267)) (node (lf 65424633258023) (lf 6862945485923151052828) (lf 65424633258023) (lf 65424633258023)) (node (lf 16644776150) (lf 9127297032) (lf 16644776150) (lf 16644776150)) (node (lf 114852675792889672658419772) (lf 1098979471933243440) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85835946946058649289785356) (lf 1116999922186387510) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 963862685006069800) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 107762072190996) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 972885277557686332) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3342673) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 702640712344371216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1135024762163740756) (lf 1663051) (lf 1663051)) (node (lf 62129454063665) (lf 13288128560) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887580933094851559428) (lf 878294295977984016) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4362477615) (lf 837761893560287256) (lf 4362477615) (lf 4362477615)) (node (lf 8929206034056095482002) (lf 107764957872176) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950812216) (lf 129757136912476) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5704458261) (lf 1135014318951071772) (lf 5704458261) (lf 5704458261)) (node (lf 1515577) (lf 837755300114546716) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 1062924286098276360) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 945864778902454320) (lf 1056891) (lf 1056891))) (node (node (lf 990879889489084556) (lf 1135009371618508858) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516155) (lf 837765193840148526) (lf 516155) (lf 516155)) (node (lf 7986798631) (lf 945837291111579668) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 9002920942854914785348) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 7895990169053459496976) (lf 101716168335497) (lf 101716168335497)) (node (lf 13624713357) (lf 1004423672310235144) (lf 13624713357) (lf 13624713357)) (node (lf 16577880275) (lf 127555295051826) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 107212048302096) (lf 9731956871) (lf 9731956871)) (node (lf 62126769446953) (lf 100061195714584) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327403610133) (lf 122609103142986) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303956185305) (lf 828755793683021866) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14429905047) (lf 1135014319756378152) (lf 14429905047) (lf 14429905047)) (node (lf 8120639513) (lf 963856089681149980) (lf 8120639513) (lf 8120639513)) (node (lf 138553297944732) (lf 91268860657676) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023663) (lf 1062964968028782640) (lf 2023663) (lf 2023663))) (node (node (lf 1826977) (lf 963883583041880142) (lf 1826977) (lf 1826977)) (node (lf 1153027620231119008) (lf 1116988373153480750) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282160193960349040680) (lf 8560172037099036901396) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359023) (lf 9002983996548232970314) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 837765199679471754) (lf 7896071233846752313360) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 61028331806795) (lf 1564720) (lf 61028331806795) (lf 61028331806795)) (node (lf 1135043461982863588) (lf 14764703804) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 44533509398537) (lf 107215269134360) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094107699) (lf 1117005965339246616) (lf 4094107699) (lf 4094107699)) (node (lf 8191327264458147414166) (lf 1062972122102333528) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599003) (lf 891810587452260400) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 1116999921649516590) (lf 6107389979) (lf 6107389979)) (node (lf 32439015923739) (lf 9297978760649094119464) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 765688905688498188) (lf 1925349) (lf 1925349)) (node (lf 1056833) (lf 891813885987225656) (lf 1056833) (lf 1056833))) (node (node (lf 2214797329) (lf 981902379597906006) (lf 2214797329) (lf 2214797329)) (node (lf 11953940565910645915652) (lf 8043645209526441345082) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 9003001981259928535060) (lf 16846266603) (lf 16846266603)) (lf 3506491)))) (node (node (node (node (lf 90119) (lf 3293511) (lf 90119) (lf 90119)) (node (lf 88859811120685952352403462) (lf 927820693310210064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564253833) (lf 981897974504915022) (lf 14564253833) (lf 14564253833)) (node (lf 7449731119) (lf 111062083518506) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 3539325) (lf 5033517067) (lf 5033517067)) (node (lf 61026049810471) (lf 756690501989793816) (lf 61026049810471) (lf 61026049810471)) (node (lf 63227757764691) (lf 14967046232) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577781975) (lf 15838576720) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 864780749122306076) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 9150341751067296202780) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978123) (lf 118756383326216) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245805) (lf 5369200688) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663780156267462668) (lf 878307492936286266) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 1134999473396285480) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 118757188632596) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 120952453726268) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 6420223621556246741008) (lf 57727649128487) (lf 57727649128487)) (node (lf 12175328513094792527882) (lf 136347495825492) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 111225898279995991998988336) (lf 14496235568) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 86321394720901) (lf 837759150552727568) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189333009) (lf 963862685005709336) (lf 26941189333009) (lf 26941189333009)) (node (lf 48933972369429) (lf 134153237332016) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775554793) (lf 134156257230956) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10470203538) (lf 837761900606865448) (lf 10470203538) (lf 10470203538)) (node (lf 8120639543) (lf 864776897878818844) (lf 8120639543) (lf 8120639543)) (node (lf 6241869853) (lf 828737103596027912) (lf 6241869853) (lf 6241869853)) (node (lf 1007735) (lf 1062958370958917680) (lf 1007735) (lf 1007735))) (node (node (lf 270359) (lf 107215269298240) (lf 270359) (lf 270359)) (node (lf 1564859) (lf 7896071250339426730030) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 1062930883168043028) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 8117513256112264724548) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1543577607) (lf 1543577607)) (node (lf 101166412513416) (lf 9297942718657935556624) (lf 101166412513416) (lf 101166412513416)) (node (lf 15906611397) (lf 1004413776973873164) (lf 15906611397) (lf 15906611397)) (node (lf 16309182643) (lf 12348686392) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 1135014318145765392) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 1135007169977434136) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1062972121162809418) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854497302812360920) (lf 990885382684278826) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 48929945329673) (lf 864786796906020910) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524279021593) (lf 1134992876326748188) (lf 66524279021593) (lf 66524279021593)) (node (lf 6241853521) (lf 101164465455116) (lf 6241853521) (lf 6241853521)) (node (lf 1958079) (lf 1062968266563715120) (lf 1958079) (lf 1958079))) (node (node (lf 1826971) (lf 113260637323342) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 864791191529979958) (lf 565315) (lf 565315)) (node (lf 16712016103) (lf 9002902902068126203924) (lf 16712016103) (lf 16712016103)) (node (lf 3326257) (lf 1062968266563715152) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13745036271621) (lf 3309941) (lf 13745036271621) (lf 13745036271621)) (node (lf 8633913991695749628042) (lf 9298023783451228373008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920481182758551566) (lf 12819300408) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 138554908754148) (lf 108864805060676) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 82209907429036952849072136) (lf 13086916632) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7852236851) (lf 7516880920) (lf 7852236851) (lf 7852236851)) (node (lf 1777753) (lf 6789032397843495747592) (lf 1777753) (lf 1777753)) (node (lf 16846250203) (lf 1044932977064558640) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 878304194132918326) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 837761897184313384) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 990868890009862156) (lf 1925351) (lf 1925351)) (node (lf 141304157634752) (lf 1044936275599523896) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 270353) (lf 1135024766928781398) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 981886979388637242) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 101166210285606) (lf 16040943787) (lf 16040943787)) (lf 3408193)))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1138821) (lf 1138821)) (node (lf 100616656707719) (lf 1116971880478343184) (lf 100616656707719) (lf 100616656707719)) (node (lf 15637979273) (lf 963883577471844430) (lf 15637979273) (lf 15637979273)) (node (lf 16040911023) (lf 120957688315946) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 927827290380009496) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 15571083368) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 127557442535506) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 107212853379100) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 7600842270470639566876) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696388745191309338) (lf 134149546344456) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141304224653533) (lf 127550328635440) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572230797) (lf 107214866645050) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362575901) (lf 981877085260431400) (lf 4362575901) (lf 4362575901)) (node (lf 15638241477) (lf 134150351650836) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 1062968266563715132) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061833) (lf 756683907872915472) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893197963) (lf 1135026961187209306) (lf 13893197963) (lf 13893197963)) (node (lf 7986913395) (lf 16375513136) (lf 7986913395) (lf 7986913395))) (node (node (lf 702640716170477700) (lf 864770297789153296) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695688721) (lf 1134999473395925016) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135158341) (lf 107764957872188) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775456441) (lf 91264834207782) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237015) (lf 92369916166184) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 7896134290838605381660) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369941) (lf 8117513223126915891208) (lf 8389369941) (lf 8389369941)) (node (lf 2105595) (lf 1044946171204288560) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 981891934036115520) (lf 188431) (lf 188431)) (node (lf 35738222010417) (lf 927837186387722286) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577781959) (lf 7748461254658811691028) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 9002983993249698086980) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468488) (lf 819734304535265296) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 129757137682628) (lf 1004423672578670604) (lf 129757137682628) (lf 129757137682628)) (node (lf 68727597867093) (lf 129754720993336) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7600842263877932630150) (lf 107213658325016) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 105558753935384) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106587207) (lf 122610042732624) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302006923448) (lf 828755793951522858) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 84628054144109948558278664) (lf 95668451049518) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 136902151184553) (lf 783718701655769128) (lf 136902151184553) (lf 136902151184553)) (node (lf 1585337443753263136) (lf 111060070252556) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 8658067569) (lf 1098999263142838320) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564815) (lf 1135020366734786638) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 9150512902146787754038) (lf 1614019) (lf 1614019)) (node (lf 136904835899561) (lf 945837291111841812) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359031) (lf 9002984000946279481426) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061028098951421958) (lf 3424633) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 4093992973) (lf 9298086833846011674640) (lf 4093992973) (lf 4093992973)) (node (lf 1071978770998051014) (lf 1826876) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147495) (lf 127556503011396) (lf 8121147495) (lf 8121147495))) (node (node (lf 720655664502898824) (lf 10939662360) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852204053) (lf 1117010363385823256) (lf 7852204053) (lf 7852204053)) (node (lf 8120901719) (lf 7748299118475156291592) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 891813885987192880) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 927848737836482614) (lf 14698111115) (lf 14698111115)) (node (lf 1126004372998078634) (lf 7896071247040891846696) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 9002956940865608237068) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 9002893914660080746552) (lf 3219847) (lf 3219847))) (node (node (lf 12953329809) (lf 1135026965952036954) (lf 12953329809) (lf 12953329809)) (node (lf 12027736546106338197510) (lf 9150512907644345892928) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 11140726822) (lf 1941613) (lf 1941613)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1138823) (lf 1138823)) (node (lf 6715398561535624495238) (lf 6715317483540607893520) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127556637982856) (lf 1135020364117442638) (lf 127556637982856) (lf 127556637982856)) (node (lf 62129856913457) (lf 11945787440) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624500363) (lf 107212047581200) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 1116978477548142616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089990970954113218) (lf 16376389748) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528305946681) (lf 127557845188696) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1220629) (lf 89620667564060) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 819740899725983772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 882780298319101960) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975708) (lf 945863679390810160) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506572181645) (lf 102265521045562) (lf 121506572181645) (lf 121506572181645)) (node (lf 1024061) (lf 9298275998224501112872) (lf 1024061) (lf 1024061)) (node (lf 1892455) (lf 882786895388868628) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 1062977062656868412) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 10920724719606218145800) (lf 6715398548333900709904) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 129207314800843) (lf 14966390792) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 108863597101106) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723147) (lf 107212048072720) (lf 5301723147) (lf 5301723147)) (node (lf 4362477585) (lf 1116988373152940056) (lf 4362477585) (lf 4362477585)) (node (lf 64327672078421) (lf 1099000917779185732) (lf 64327672078421) (lf 64327672078421)) (node (lf 141303956283577) (lf 1062940778772693030) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159251) (lf 981891932425502760) (lf 12282159251) (lf 12282159251)) (node (lf 4362543129) (lf 981870486714220572) (lf 4362543129) (lf 4362543129)) (node (lf 16980353243) (lf 666609713886167052) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 127550328799280) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 1135012670153392192) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288176160) (lf 95665028497454) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1908841) (lf 7305793440084505690132) (lf 1908841) (lf 1908841)) (node (lf 3391789) (lf 9002956972751445442630) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 3154468875) (lf 837748701165731856) (lf 3154468875) (lf 3154468875)) (node (lf 1062970471896088716) (lf 1004418175557320724) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8389566549) (lf 13556596796) (lf 8389566549) (lf 8389566549))) (node (node (lf 26939175854089) (lf 107214597963800) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089973376620322978) (lf 1135012667535654936) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311441748167) (lf 1004423677276291154) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615675) (lf 8117540263416377835562) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107194376) (lf 981891932828155950) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1116998273120780456) (lf 819747496795750440) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942183) (lf 120955675049996) (lf 942183) (lf 942183)) (node (lf 1056889) (lf 828760191998033970) (lf 1056889) (lf 1056889))) (node (node (lf 2214830105) (lf 10939662420) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 981884781841825846) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 8560235087493820203028) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 8707908156658962727000) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11342520455) (lf 3187075) (lf 11342520455) (lf 11342520455)) (node (lf 7315365937) (lf 1134986279256752144) (lf 7315365937) (lf 7315365937)) (node (lf 8781650092016033906830) (lf 14966898758) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798647) (lf 120959567364166) (lf 7986798647) (lf 7986798647))) (node (node (lf 87970662154376) (lf 138549404860440) (lf 87970662154376) (lf 87970662154376)) (node (lf 1387172460663029780) (lf 138546787516440) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 5973385241) (lf 93467615510536) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366077) (lf 972878680487821360) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537050976269) (lf 981891933365026870) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575931) (lf 927833887852838952) (lf 4362575931) (lf 4362575931)) (node (lf 1990819) (lf 9932505108) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 8117513249515194957880) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 138551552344176) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 1116998268757901376) (lf 13893165191) (lf 13893165191)) (node (lf 8389533805) (lf 127554489745446) (lf 8389533805) (lf 8389533805)) (lf 3227973))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 30239321546759) (lf 783705503086870544) (lf 30239321546759) (lf 30239321546759)) (node (lf 15637995717) (lf 1116998268758130752) (lf 15637995717) (lf 15637995717)) (node (lf 1957999) (lf 11408998442) (lf 1957999) (lf 1957999))) (node (node (lf 756683911430455428) (lf 3441021) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1351139265865973772) (lf 1116971880479064080) (lf 1351139265865973772) (lf 1351139265865973772)) (node (lf 1513271052884099088) (lf 14094426194) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130743) (lf 129755928952906) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 878301993364799516) (lf 5570453523) (lf 5570453523)) (node (lf 93694038668630720082395158) (lf 7084306414808068325404) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794139) (lf 107761266884616) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 107756703416368) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127537679366701088780) (lf 1135007172595253302) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107771) (lf 981877083783987240) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 108861583835156) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 1098986069003108412) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3162451) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 8043483056850111528976) (lf 1384489) (lf 1384489)) (node (lf 50033081278475) (lf 119854284357716) (lf 50033081278475) (lf 50033081278475)) (node (lf 111225898279995991999184976) (lf 13556596784) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 86321394720907) (lf 878297594512916496) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288719377) (lf 864783491727163416) (lf 3288719377) (lf 3288719377)) (node (lf 51133264076883) (lf 122609103093808) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643491687329514818043960) (lf 134155183489116) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5704491029) (lf 783718705078321192) (lf 5704491029) (lf 5704491029)) (node (lf 4362543159) (lf 9297996768450533867548) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 1098953083654111240) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 972886377069330480) (lf 1056887) (lf 1056887))) (node (node (lf 990878240020267148) (lf 1135014320964337722) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516151) (lf 837765195719196718) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 972858889278455828) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 1062957271447371844) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160359) (lf 8043564121643404345360) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906611403) (lf 1062972116733624328) (lf 15906611403) (lf 15906611403)) (node (lf 16577880243) (lf 129754318340146) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 1116982327450206224) (lf 11745239183) (lf 11745239183)) (node (lf 62125695639569) (lf 963870381587218456) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327672045637) (lf 1004418179181199434) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956185273) (lf 93462515286058) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 963870385950048390) (lf 819750800632234030) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953443865) (lf 981870488190664732) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827035) (lf 93467883945996) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 1098993765584617520) (lf 2023647) (lf 2023647))) (node (node (lf 1269911) (lf 981897979403911246) (lf 1269911) (lf 1269911)) (node (lf 140750441922720) (lf 1135002771931398190) (lf 140750441922720) (lf 140750441922720)) (node (lf 13282196222757368004648) (lf 9002893894868871446548) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3457327) (lf 9003002010946742485066) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944579064422562) (lf 8043645186436697161744) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 61028331806791) (lf 1826864) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135043461982863588) (lf 15570108476) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 82208726765350394861289480) (lf 113260637044760) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825623061) (lf 1135020364117164056) (lf 3825623061) (lf 3825623061)) (node (lf 9076798002144061571222) (lf 1099000919121363032) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980598971) (lf 97861903990832) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 1135002774548742190) (lf 10537361555) (lf 10537361555)) (node (lf 67623924949035) (lf 7084387486198430908456) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 828739301008605196) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 101160438956088) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346521) (lf 117658683834454) (lf 4362346521) (lf 4362346521)) (node (lf 11953940565910645915652) (lf 864793390553235514) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 9003056024455457079316) (lf 15906726091) (lf 15906726091)) (lf 3522875)))) (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 79170474541072) (lf 100617059377319) (lf 100617059377319)) (node (lf 15637995657) (lf 113257214541902) (lf 15637995657) (lf 15637995657)) (node (lf 16040943823) (lf 11409162282) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 783712100156669976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 47834460741651) (lf 14765514844) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577781943) (lf 16375513168) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 878307490923020316) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 9297915703657241051164) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398212635) (lf 120955406614536) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245789) (lf 115454224334896) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736230924) (lf 927843788759089210) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 532541) (lf 963862686750916648) (lf 532541) (lf 532541)) (node (lf 7852564549) (lf 120956211920916) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 129749620490300) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 6715371526736136437776) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328519691862294538) (lf 138546787516500) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 111225898279995991730552880) (lf 14764703792) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9731940485) (lf 878304191582781456) (lf 9731940485) (lf 9731940485)) (node (lf 62125695688745) (lf 981877083783626776) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995625029) (lf 1004410481391730744) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554777) (lf 828753594659766310) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10000416900) (lf 864783498371137576) (lf 10000416900) (lf 10000416900)) (node (lf 35737953558569) (lf 9150449837458353291292) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605909) (lf 74772159889416) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 1098987168514752560) (lf 1007727) (lf 1007727))) (node (node (lf 270351) (lf 963875884313002048) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 864786793483468846) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 1098959680723877908) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 8560235113882099269700) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 2617319431) (lf 2617319431)) (node (lf 127555698237606) (lf 7084369458605781860368) (lf 127555698237606) (lf 127555698237606)) (node (lf 14832672909) (lf 122604942393356) (lf 14832672909) (lf 14832672909)) (node (lf 9224480056519836713138) (lf 118759604551736) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 89620666875928) (lf 11745222791) (lf 11745222791)) (node (lf 3959873587) (lf 102260219002904) (lf 3959873587) (lf 3959873587)) (node (lf 102762089264516544363790356) (lf 1098989367538040895) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445854497302812360888) (lf 1044928579018031146) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 48932092846101) (lf 878307492130979886) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719529) (lf 7084333443002902364200) (lf 106115288719529) (lf 106115288719529)) (node (lf 1585337443753328720) (lf 9395732492) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 9445859000902036996286) (lf 1098997064119550000) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237135) (lf 113262784806990) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 9150449851752004452406) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 7748542319452104507412) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162419) (lf 1098997064119550032) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094042155) (lf 927820693713305616) (lf 4094042155) (lf 4094042155)) (node (lf 12322920481182758518798) (lf 14966784056) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 138555110105316) (lf 115461874925636) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 79724190736521) (lf 117658683621400) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852154901) (lf 136347495596056) (lf 7852154901) (lf 7852154901)) (node (lf 5973401685) (lf 630578718649188360) (lf 5973401685) (lf 5973401685)) (node (lf 16846250171) (lf 1062947375842476080) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 864791194952532022) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 9150422822457658785832) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 76971183144972) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 1062950674377441336) (lf 3162371) (lf 3162371))) (node (node (lf 532513) (lf 119857707090010) (lf 532513) (lf 532513)) (node (lf 56630687948871) (lf 1116994970223247418) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250187) (lf 11140562982) (lf 16846250187) (lf 16846250187)) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 1134986279256260624) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638143113) (lf 981897975981359182) (lf 15638143113) (lf 15638143113)) (node (lf 16040714415) (lf 127554758180906) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 85767544340504) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953375891) (lf 15839256684) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440295481) (lf 129756465823826) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161240211) (lf 963877533110681628) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 783712102706954268) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 747672308155727880) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527069) (lf 129749620326448) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88521223348365) (lf 963877535123947578) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389140541) (lf 9150566937645734903848) (lf 8389140541) (lf 8389140541)) (node (lf 16443613413) (lf 747678905225494548) (lf 16443613413) (lf 16443613413)) (node (lf 3473689) (lf 1098997064119550012) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1409392645) (lf 1409392645)) (node (lf 57728186064937) (lf 756683909751963664) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772377291) (lf 1135043453861691504) (lf 15772377291) (lf 15772377291)) (node (lf 7852679251) (lf 101167015591986) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 878307490117713936) (lf 1171471) (lf 1171471)) (node (lf 4362477609) (lf 864786790262095896) (lf 4362477609) (lf 4362477609)) (node (lf 46734814781461) (lf 14965932092) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 972868784883105830) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3691192343) (lf 107213658685480) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136297) (lf 8043708243428550230044) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241820701) (lf 9002956938666584981512) (lf 6241820701) (lf 6241820701)) (node (lf 2105591) (lf 1098989367538040880) (lf 2105591) (lf 2105591))) (node (node (lf 516119) (lf 105564055928896) (lf 516119) (lf 516119)) (node (lf 96716463925156082222497824) (lf 927837188266770478) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16577781927) (lf 9002839851673342902292) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 9003002007648207601732) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3228009) (lf 10134560903) (lf 10134560903)) (node (lf 127555698237576) (lf 9150404794865009737744) (lf 127555698237576) (lf 127555698237576)) (node (lf 120959836651660) (lf 1062972117002059788) (lf 120959836651660) (lf 120959836651660)) (node (lf 8389599349) (lf 134152767569976) (lf 8389599349) (lf 8389599349))) (node (node (lf 1187857) (lf 95668450738200) (lf 1187857) (lf 1187857)) (node (lf 133602945163411) (lf 963875879145439256) (lf 133602945163411) (lf 133602945163411)) (node (lf 12617969311018801217558) (lf 122610311200848) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9445854496202495295672) (lf 8707691958588081111082) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84628054252200188107210772) (lf 107214061338670) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 105565532897448) (lf 9150368779262130241576) (lf 105565532897448) (lf 105565532897448)) (node (lf 1585337443484827680) (lf 9395896332) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 1056893) (lf 1062977062656868400) (lf 1056893) (lf 1056893))) (node (node (lf 1826959) (lf 1135020368882270286) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 100063075008566) (lf 1630403) (lf 1630403)) (node (lf 15638241449) (lf 972858889278717972) (lf 15638241449) (lf 15638241449)) (node (lf 3424567) (lf 9003002015344788996178) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740061028098951421956) (lf 3449251) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 7315365931) (lf 981863889644453904) (lf 7315365931) (lf 7315365931)) (node (lf 999912930287337614) (lf 13154902084) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147479) (lf 129755526299716) (lf 8121147479) (lf 8121147479))) (node (node (lf 79724123619464) (lf 13087146008) (lf 79724123619464) (lf 79724123619464)) (node (lf 7852236821) (lf 1117012562409111576) (lf 7852236821) (lf 7852236821)) (node (lf 5973401625) (lf 7969660047360073564168) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084845) (lf 909828284765110320) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698373275) (lf 107214598209590) (lf 14698373275) (lf 14698373275)) (node (lf 1126004372998078618) (lf 864783494948585512) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925315) (lf 8117540246923703418892) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 1044936275599687736) (lf 3227907) (lf 3227907))) (node (node (lf 105563922071696) (lf 136350381572208) (lf 105563922071696) (lf 105563922071696)) (node (lf 12027736550504384708614) (lf 963875879145603136) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194667) (lf 115459861659686) (lf 7584194667) (lf 7584194667)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447522) (lf 6862891436130552741904) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1044953874094915720) (lf 981902372551442516) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 62129722695761) (lf 12348489776) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7453250302387237781643) (lf 734172510832263184) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 1134992876326060056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 981902380672499858) (lf 122606687223846) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66527500640313) (lf 129756868477016) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 46730922074131) (lf 107212853608476) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651925142) (lf 819740901605031964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 74772159791112) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606910172) (lf 972885277557686320) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 720662262378037388) (lf 107214866874426) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8389107741) (lf 7084369475098456277038) (lf 8389107741) (lf 8389107741)) (node (lf 7986815079) (lf 891794094777827348) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 8117459212916736180292) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786848227366) (lf 7084333429808762830864) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8634058124478159274122) (lf 1004413776705437704) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 11946033202) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723143) (lf 963877532305375248) (lf 5301723143) (lf 5301723143)) (node (lf 7583834161) (lf 1135002771930857496) (lf 7583834161) (lf 7583834161)) (node (lf 51133264076821) (lf 1004418178912763974) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641238745) (lf 828753596270444582) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429642899) (lf 92369916395560) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 85769423847452) (lf 8120705081) (lf 8120705081)) (node (lf 14832853149) (lf 7748299120674179547148) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 134148203872304) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 1135014321366990912) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268019740704) (lf 1116988373153251374) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500754985) (lf 7748515297854340235284) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440941) (lf 9003002008747719229510) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 837748703044780048) (lf 102816082649227) (lf 102816082649227)) (node (lf 129757137633420) (lf 12819152934) (lf 129757137633420) (lf 129757137633420)) (node (lf 112434676557187077582389332) (lf 655420) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 26939175837705) (lf 102265520603160) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089971177395601554) (lf 113255335444504) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311441748119) (lf 1062972121699680338) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255135803) (lf 9003001993354556440618) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 95668451278894) (lf 1269787) (lf 1269787)) (node (lf 136352328261800) (lf 7896026211044618059816) (lf 136352328261800) (lf 136352328261800)) (node (lf 942187) (lf 127552744914956) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 7969822200036403380274) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830097) (lf 13087146068) (lf 2214830097) (lf 2214830097)) (node (lf 1459221260487139394) (lf 1116992771199991862) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315742795) (lf 9002956945263654748180) (lf 7315742795) (lf 7315742795)) (lf 3359035))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315267597) (lf 963849492611383312) (lf 7315267597) (lf 7315267597)) (node (lf 7583965263) (lf 13557555274) (lf 7583965263) (lf 7583965263)) (node (lf 7986667575) (lf 129755660517446) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 138551552344088) (lf 1204243) (lf 1204243)) (node (lf 1387172460931514388) (lf 1135043453861691416) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 66526426865689) (lf 9127198728) (lf 66526426865689) (lf 66526426865689)) (node (lf 68727329235005) (lf 990893079265738800) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237020685) (lf 100066497790006) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362575931) (lf 927833889731887144) (lf 4362575931) (lf 4362575931)) (node (lf 1597603) (lf 97866467393556) (lf 1597603) (lf 1597603)) (node (lf 3178761) (lf 9002956965054864048184) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 1135043456478969976) (lf 1400995) (lf 1400995)) (node (lf 15503909063) (lf 1135012667535818816) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314408036) (lf 129753513033766) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260741))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 819734300642705424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277897) (lf 1135012667536048192) (lf 13356277897) (lf 13356277897)) (node (lf 7584211023) (lf 107763548586026) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1134986279256981520) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 14966997074) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 14496235600) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 837759151358033948) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 756690504942682140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 111059801817096) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 108856349261872) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 1135014320695902262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 92366493614120) (lf 4094124061) (lf 4094124061)) (node (lf 7047258181) (lf 9932767252) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 1062958370958917692) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335443) (lf 3277139) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 702640714223419408) (lf 31339370061863) (lf 31339370061863)) (node (lf 58829979607051) (lf 1117012562409111636) (lf 58829979607051) (lf 58829979607051)) (node (lf 111225898279995991999184944) (lf 655408) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 9731940491) (lf 819744752043212816) (lf 9731940491) (lf 9731940491)) (node (lf 7583703087) (lf 927833887449874456) (lf 7583703087) (lf 7583703087)) (node (lf 48933972369477) (lf 12818448432) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445145505848) (lf 129757942218856) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85771907383428) (lf 819747502097350696) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825655849) (lf 7600923335263932383260) (lf 3825655849) (lf 3825655849)) (node (lf 6241869909) (lf 801715505831755784) (lf 6241869909) (lf 6241869909)) (node (lf 1056879) (lf 990900775847247920) (lf 1056879) (lf 1056879))) (node (node (lf 990879889489035404) (lf 927847087293972544) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 516143) (lf 7600923345159537033262) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 990873288056373268) (lf 16040927463) (lf 16040927463)) (node (lf 3440927) (lf 1098986069003206724) (lf 3440927) (lf 3440927)))) (node (node (node (lf 882786900221427845) (lf 3514795) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 128104447402121) (lf 783705507516235792) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832722061) (lf 12818939916) (lf 14832722061) (lf 14832722061)) (node (lf 16846315731) (lf 134152364916786) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 1116999919636250640) (lf 13892722831) (lf 13892722831)) (node (lf 62126769446929) (lf 100063074762776) (lf 62126769446929) (lf 62126769446929)) (node (lf 51132995510293) (lf 1004421477716131914) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956054201) (lf 93463857463338) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48929945346057) (lf 878301994572759086) (lf 48929945346057) (lf 48929945346057)) (node (lf 66524816023593) (lf 9298140883638609985564) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 9395634188) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 990910671452045360) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 981897981551394894) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 7600923349557583544374) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860044840) (lf 7748524305053594992660) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178801) (lf 1062964968028782672) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (node (lf 1053937981793255562) (lf 864770300809052176) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12322920481182758551622) (lf 12819251250) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 138555110105330) (lf 15838576700) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 82209907356971112272592904) (lf 113262784528408) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7852204083) (lf 117653516222488) (lf 7852204083) (lf 7852204083)) (node (lf 9076798002144061472918) (lf 1062972122370768988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315739) (lf 972875381952888880) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 1135014320159031342) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 7600896320263237877800) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 76969840869388) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 945857082320977976) (lf 17249050817) (lf 17249050817))) (node (node (lf 270361) (lf 117660831318102) (lf 270361) (lf 270361)) (node (lf 1876165) (lf 9298023806540972556346) (lf 1876165) (lf 1876165)) (node (lf 15906726059) (lf 93469628776486) (lf 15906726059) (lf 15906726059)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 963849490866044944) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638143173) (lf 1117005965339295822) (lf 15638143173) (lf 15638143173)) (node (lf 16040943791) (lf 115460130095146) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 819740897712504856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102158438002440724053245970) (lf 14967079004) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 118761349382226) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 927831143905607708) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 6715398554930970476572) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072694859) (lf 127552476479496) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067180253) (lf 118753161871408) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 86322065875085) (lf 927848738104918074) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575901) (lf 9150548923247225389096) (lf 4362575901) (lf 4362575901)) (node (lf 15906709733) (lf 127553281785876) (lf 15906709733) (lf 15906709733)) (node (lf 3375385) (lf 1098993765584617532) (lf 3375385) (lf 3375385)))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 7084306408210998558736) (lf 57728185999399) (lf 57728185999399)) (node (lf 14698537163) (lf 1117010363386036310) (lf 14698537163) (lf 14698537163)) (node (lf 111225898279994892218925104) (lf 15570108464) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10537279629) (lf 864770297587589136) (lf 10537279629) (lf 10537279629)) (node (lf 35737416622097) (lf 92366493253656) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327672045651) (lf 972882535221231672) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554745) (lf 91263492030502) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85771907383428) (lf 878307491728326696) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558553) (lf 9298023790048298139676) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 1098953083654209544) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 972888576092618800) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 963877535526600768) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 9150449847353957941294) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 6789203541226405904404) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 9002956971651933814852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 4764803079) (lf 4764803079)) (node (lf 127554691580040) (lf 7600878292670588829712) (lf 127554691580040) (lf 127554691580040)) (node (lf 15906414733) (lf 1004418175020449804) (lf 15906414733) (lf 15906414733)) (node (lf 2007157) (lf 120958627840056) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 107212852920344) (lf 13892706439) (lf 13892706439)) (node (lf 92487031319406406267060242) (lf 1116994970222805016) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 102762974726248130400632852) (lf 1099000918181838922) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445854497302812229816) (lf 1098971775351783466) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48932092846089) (lf 927848737299611694) (lf 48932092846089) (lf 48932092846089)) (node (lf 136902151184567) (lf 7600842277067709333544) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585317652275527712) (lf 107761535320076) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 2105473) (lf 1044956066809086000) (lf 2105473) (lf 2105473))) (node (node (lf 1564823) (lf 1117005968225271886) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 7896134305132256542774) (lf 614467) (lf 614467)) (node (lf 15638257833) (lf 8117477200926966628372) (lf 15638257833) (lf 15638257833)) (node (lf 3375413) (lf 1099008059235991632) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740061023700435124228) (lf 3375481) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288686605) (lf 927820695592353808) (lf 3288686605) (lf 3288686605)) (node (lf 131405532717255) (lf 516156) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 118760409858116) (lf 2023543) (lf 2023543))) (node (node (lf 88520417976457) (lf 117660831105048) (lf 88520417976457) (lf 88520417976457)) (node (lf 4094107669) (lf 138546787287064) (lf 4094107669) (lf 4094107669)) (node (lf 66526426882133) (lf 81372987424776) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846119099) (lf 101159096746032) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 878307492667850806) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109979) (lf 7600923341861002149928) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 972854491232043020) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 7748515317645549535288) (lf 3187075) (lf 3187075))) (node (node (lf 10805813393) (lf 119859854573658) (lf 10805813393) (lf 10805813393)) (node (lf 47834057990151) (lf 927847081992372288) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 107763280150566) (lf 16846250155) (lf 16846250155)) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 6198808649475800924176) (lf 100617059360903) (lf 100617059360903)) (node (lf 127557845958852) (lf 9298140911126400680014) (lf 127557845958852) (lf 127557845958852)) (node (lf 1076488969238724782) (lf 129753781469226) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11476885643) (lf 107215269134371) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 981870486713761816) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605092909203) (lf 15839518828) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077785) (lf 134154512400466) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161436819) (lf 981874339434151964) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 783712104586002460) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 828737101985349640) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131228) (lf 134148203708464) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506840682645) (lf 981886984287633466) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311901) (lf 1116985074618597416) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676933) (lf 828743699055116308) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 1044956066809086012) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 9150341744470226436112) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698504331) (lf 1004379691844468744) (lf 14698504331) (lf 14698504331)) (node (lf 8255332435) (lf 11945869362) (lf 8255332435) (lf 8255332435))) (node (node (lf 3154255887) (lf 927831143100301328) (lf 3154255887) (lf 3154255887)) (node (lf 3288670225) (lf 95663149137944) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158293) (lf 1004418178778546244) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283625) (lf 990883183661023270) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838675991) (lf 963862690173468712) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136281) (lf 927827292662120476) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369885) (lf 9003001974662858768392) (lf 8389369885) (lf 8389369885)) (node (lf 2105583) (lf 118753162035248) (lf 2105583) (lf 2105583))) (node (node (lf 516111) (lf 107215269527616) (lf 516111) (lf 516111)) (node (lf 96718788228421268288241712) (lf 963865983540953134) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15503777959) (lf 972858889278554132) (lf 15503777959) (lf 15503777959)) (node (lf 3424553) (lf 9003056050843736145988) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 9297978747454954586128) (lf 1400875) (lf 1400875)) (node (lf 129755929673868) (lf 12819005460) (lf 129755929673868) (lf 129755929673868)) (node (lf 8121131109) (lf 13153894460) (lf 8121131109) (lf 8121131109))) (node (node (lf 26939175854093) (lf 107214061027352) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213598867) (lf 105560632983576) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104419557713788950) (lf 134155384815696) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056315) (lf 990885382684377130) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252196339615170568) (lf 963865988708352046) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136352328261814) (lf 7084369471799921393704) (lf 136352328261814) (lf 136352328261814)) (node (lf 843877) (lf 115458116829196) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 1099005860212703280) (lf 8658067521) (lf 8658067521))) (node (node (lf 8191210140627507527822) (lf 117660831105108) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 1116992771199762486) (lf 1663171) (lf 1663171)) (node (lf 16712016041) (lf 7969939277134040809492) (lf 16712016041) (lf 16712016041)) (node (lf 3473719) (lf 9003056058540317540434) (lf 3473719) (lf 3473719)))) (node (node (node (lf 92918464454791) (lf 3506553) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315218445) (lf 79172354080784) (lf 7315218445) (lf 7315218445)) (node (lf 1071978770998050958) (lf 14966882372) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147447) (lf 134153572876356) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970662170764) (lf 136350381572120) (lf 87970662170764) (lf 87970662170764)) (node (lf 1387172460931514418) (lf 1135026961187029016) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 66526426882073) (lf 8117233999950018412552) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926889558125) (lf 101160438923312) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1286173) (lf 963870386754863158) (lf 1286173) (lf 1286173)) (node (lf 1126004372998013082) (lf 9150449844055423057960) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925283) (lf 9003001976861882023948) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 1062950674377605176) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 136352529055856) (lf 319523) (lf 319523)) (node (lf 14430101703) (lf 981890277923520576) (lf 14430101703) (lf 14430101703)) (node (lf 8389501035) (lf 118758396592166) (lf 8389501035) (lf 8389501035)) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 7084252365015470014480) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127557845958792) (lf 117655261069396) (lf 127557845958792) (lf 127557845958792)) (node (lf 62129722695729) (lf 491568) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1155085) (lf 878287698908119056) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 783718697226534936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771729391762) (lf 882810541734133802) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950943320) (lf 134154915053656) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1946361877) (lf 1116982328255512604) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651826838) (lf 7084387479601361141788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 990866690986606600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054703836) (lf 990899676335603760) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8117288054694580748428) (lf 1116994973108994106) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107741) (lf 819750795330633774) (lf 8389107741) (lf 8389107741)) (node (lf 7047274567) (lf 909808493555744788) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 9002902928456405270596) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 89464347826477860678582280) (lf 7600842263873569800208) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14832722117) (lf 122604673957896) (lf 14832722117) (lf 14832722117)) (node (lf 16443662547) (lf 118759201898546) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 981891930814890000) (lf 5301985295) (lf 5301985295)) (node (lf 7583703057) (lf 864791188308672536) (lf 7583703057) (lf 7583703057)) (node (lf 64327403610181) (lf 1098987168514752575) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641238713) (lf 990883183661121574) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159239) (lf 107213658914856) (lf 12282159239) (lf 12282159239)) (node (lf 3825541145) (lf 1116978477548601372) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766813) (lf 7969660049559096819724) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 972892974139195440) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 113255335444547) (lf 1319055) (lf 1319055)) (node (lf 106115624272032) (lf 1135002771931168814) (lf 106115624272032) (lf 106115624272032)) (node (lf 66528037642281) (lf 7969876226739257507860) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 8117513259410799607882) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (node (lf 129204361715851) (lf 7600923328666862616592) (lf 129204361715851) (lf 129204361715851)) (node (lf 1695823) (lf 14966636582) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 14093533244) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44531361882121) (lf 107214866432024) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089973376418857106) (lf 963883575726948376) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 118211661586583) (lf 1099000918718709842) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599027) (lf 828760191729549360) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 107214061568046) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 819747498674798632) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 129751768203276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056881) (lf 990889780730888242) (lf 1056881) (lf 1056881))) (node (node (lf 4362346525) (lf 136352529055828) (lf 4362346525) (lf 4362346525)) (node (lf 1459212463387459588) (lf 1135007169977909302) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7181262891) (lf 8117540251321749930004) (lf 7181262891) (lf 7181262891)) (lf 3391803))) (node (node (node (lf 9731907717) (lf 3375485) (lf 9731907717) (lf 9731907717)) (node (lf 7315365901) (lf 9150548910053085855760) (lf 7315365901) (lf 7315365901)) (node (lf 5436465169) (lf 14966931530) (lf 5436465169) (lf 5436465169)) (node (lf 16712130803) (lf 134153707094086) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 878294296783290396) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 6420223628153316507676) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 97865662087176) (lf 8120901657) (lf 8120901657)) (node (lf 68726792364093) (lf 1044936275599491120) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569877) (lf 107214598438966) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 9150512894450206359592) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 101165002326036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 9003002001051137835064) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 1135043458626453624) (lf 1466531) (lf 1466531)) (node (lf 14430036103) (lf 963875880890449984) (lf 14430036103) (lf 14430036103)) (node (lf 16980484331) (lf 134151559610406) (lf 16980484331) (lf 16980484331)) (lf 3293509))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 548869) (lf 548869)) (node (lf 88859811120682653817520134) (lf 864770297587499024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143175) (lf 963883575726997582) (lf 15638143175) (lf 15638143175)) (node (lf 7584210991) (lf 108863060230186) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 3506557) (lf 5033271307) (lf 5033271307)) (node (lf 26941189349415) (lf 9298275985030361579536) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033618231379) (lf 14497079384) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 15570108496) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 878304192388087836) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 756690506821730332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978131) (lf 9127460872) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792886373586534460) (lf 111055640952880) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280076) (lf 864793393975787578) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 1116985074618368040) (lf 8389107771) (lf 8389107771)) (node (lf 7852630117) (lf 115458653700116) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 1062960569982206012) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 9150287701274697891856) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328519692063694914) (lf 1135026961187029076) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 111225344864161882050265136) (lf 14093533232) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10537246859) (lf 878301992559493136) (lf 10537246859) (lf 10537246859)) (node (lf 35737416622121) (lf 92364614205464) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327403610195) (lf 127556167467056) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955257345633878072) (lf 134155988795496) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85771907383428) (lf 878301994170105896) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825655833) (lf 864776895999770652) (lf 3825655833) (lf 3825655833)) (node (lf 8389369947) (lf 828737102253850632) (lf 8389369947) (lf 8389369947)) (node (lf 1056831) (lf 1044943972181000240) (lf 1056831) (lf 1056831))) (node (node (lf 270363) (lf 927848738507571264) (lf 270363) (lf 270363)) (node (lf 1581247) (lf 864786791604420654) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 1044916484390125588) (lf 16577798375) (lf 16577798375)) (node (lf 3473695) (lf 7969939303522319876164) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160329) (lf 9150368766067990708240) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906463885) (lf 14966423564) (lf 15906463885) (lf 15906463885)) (node (lf 16846315699) (lf 12348522552) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 1134996725959720976) (lf 11745222795) (lf 11745222795)) (node (lf 91882494649641645491159056) (lf 1116992771199516696) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 64327672045589) (lf 1004423676739420234) (lf 64327672045589) (lf 64327672045589)) (node (lf 136904835801273) (lf 972870983906361386) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 31337759285257) (lf 837765199141748782) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023577) (lf 1116978477548830748) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 97865930522636) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 1044953867785797680) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 113257214492707) (lf 1564827) (lf 1564827)) (node (lf 1597507) (lf 864791189650931766) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860028456) (lf 8117459186528457113620) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309873) (lf 1044953867785797712) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13745036271623) (lf 3277173) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053944578863022218) (lf 9150449830861283524624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12322785372643846045710) (lf 14966734898) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 136355885498596) (lf 16375513148) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 82209907429036952849072140) (lf 10939432984) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094058517) (lf 119852807913496) (lf 4094058517) (lf 4094058517)) (node (lf 9076798001593970114710) (lf 76974940848136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 990889780730806320) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 837769597188259894) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 837761895305265192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 882782497342357516) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 990893079265771576) (lf 17249018049) (lf 17249018049))) (node (node (lf 4362346513) (lf 1117010366271782998) (lf 4362346513) (lf 4362346513)) (node (lf 1613957) (lf 927843783457488954) (lf 1613957) (lf 1613957)) (node (lf 16040943819) (lf 11140464678) (lf 16040943819) (lf 16040943819)) (lf 3375425)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 79172353589264) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564237449) (lf 1135020364117213262) (lf 14564237449) (lf 14564237449)) (node (lf 16040911055) (lf 118758665027626) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 864776894657298456) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020455122562727954) (lf 15570821224) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 120960372670546) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 927848736091652124) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 7084333436405832597532) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696388745191374874) (lf 129751499767816) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141304224719085) (lf 120952453562416) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572230805) (lf 102265520816186) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389140541) (lf 9298122875837170237480) (lf 8389140541) (lf 8389140541)) (node (lf 16443580645) (lf 129752305074196) (lf 16443580645) (lf 16443580645)) (node (lf 3408153) (lf 990910671452045372) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 7600815242275805528080) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 1135024762163953750) (lf 15772278987) (lf 15772278987)) (node (lf 1990771) (lf 15838576688) (lf 1990771) (lf 1990771))) (node (node (lf 10537246853) (lf 864780748316999696) (lf 10537246853) (lf 10537246853)) (node (lf 62126769446959) (lf 1116985074618007576) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132995624981) (lf 1004421476508172344) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775456473) (lf 891803990382477350) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10470203524) (lf 927833893154439208) (lf 10470203524) (lf 10470203524)) (node (lf 66524816023607) (lf 927827290783072284) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 1062924286098538504) (lf 68725718605853) (lf 68725718605853)) (node (lf 14093889000144529899582) (lf 990902974870536240) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 221199) (lf 981890282822516800) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 9298023799943902789678) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 7231952420594004721684) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 8117540277710028996676) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468488) (lf 819734302656217104) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906611341) (lf 1004421473555382284) (lf 15906611341) (lf 15906611341)) (node (lf 68727597867123) (lf 127555697705016) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892968591) (lf 92369915805720) (lf 13892968591) (lf 13892968591)) (node (lf 102816619585683) (lf 927847081589604376) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 122609640030288) (lf 1761367) (lf 1761367)) (node (lf 9187586568371679461560) (lf 9002812842170206535722) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 84626873552489231146975240) (lf 95663149137955) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136901614297257) (lf 783718699776720936) (lf 136901614297257) (lf 136901614297257)) (node (lf 1585337443753328672) (lf 108861046964236) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 8658067577) (lf 1062970465587003440) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826967) (lf 1117005970372755534) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 927841586313281590) (lf 680003) (lf 680003)) (node (lf 16712016101) (lf 9002920916466635718676) (lf 16712016101) (lf 16712016101)) (node (lf 3424565) (lf 8117540285406610391122) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740061028098481635332) (lf 3408249) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315267627) (lf 9150512881256066826256) (lf 7315267627) (lf 7315267627)) (node (lf 113813078204559) (lf 1564732) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147507) (lf 120959433146436) (lf 8121147507) (lf 8121147507))) (node (node (lf 720655664502898824) (lf 119859854393368) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852236857) (lf 117655261069336) (lf 7852236857) (lf 7852236857)) (node (lf 48934106603545) (lf 666607514862911496) (lf 48934106603545) (lf 48934106603545)) (node (lf 9298289549712696230074) (lf 882806686598234160) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 927841589735833654) (lf 12550627467) (lf 12550627467)) (node (lf 855786745484361882) (lf 864783493069537320) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892515) (lf 8117513225325939146764) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 8117450199120411656248) (lf 3195139) (lf 3195139))) (node (node (lf 12953329821) (lf 1117012567442522202) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504854511682) (lf 927847083871420480) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 111061815083046) (lf 15772246187) (lf 15772246187)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 6420169578360718196752) (lf 127005875364007) (lf 127005875364007)) (node (lf 118760544960648) (lf 1117005965339525198) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129856913489) (lf 134151828045866) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13624369291) (lf 89619861536784) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260774) (lf 85769423388696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361344659) (lf 16376127604) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306077753) (lf 120960775323736) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 981891931620196380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 7084369465202851627036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 74770817613832) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975724) (lf 107757508788272) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 121506840682637) (lf 981891933633462330) (lf 121506840682637) (lf 121506840682637)) (node (lf 499741) (lf 1134999473396514856) (lf 499741) (lf 499741)) (node (lf 16443547845) (lf 81367887380500) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 1098999263142838332) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 9297915697060171284496) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772246155) (lf 12818907144) (lf 15772246155) (lf 15772246155)) (node (lf 7718199347) (lf 107764085456946) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 927848735286345744) (lf 5301739535) (lf 5301739535)) (node (lf 7583703081) (lf 95665028186136) (lf 7583703081) (lf 7583703081)) (node (lf 51133264076869) (lf 1062957277017636932) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956283609) (lf 1044926379994775590) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5838921751) (lf 963877533915988008) (lf 5838921751) (lf 5838921751)) (node (lf 4362543145) (lf 963856087936303132) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 81373255860236) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 120952453726256) (lf 2105567) (lf 2105567))) (node (node (lf 10551816850932691550222) (lf 1116999922857476160) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 96718788228421268288241696) (lf 981880382318870574) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266164902) (lf 1098959680723976212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375405) (lf 9002920943954426413126) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (node (lf 3959808043) (lf 7084387473004291375120) (lf 3959808043) (lf 3959808043)) (node (lf 129757137682572) (lf 14966489108) (lf 129757137682572) (lf 129757137682572)) (node (lf 8121131093) (lf 13288128572) (lf 8121131093) (lf 8121131093))) (node (node (lf 44531361898509) (lf 100066497314840) (lf 44531361898509) (lf 44531361898509)) (node (lf 837769598262853778) (lf 1116998268757737496) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12618104419557713690646) (lf 1004421478253002834) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8389615707) (lf 1062942977796046890) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252200188107210760) (lf 963877534318641198) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 136351858475176) (lf 7600878305864728363048) (lf 136351858475176) (lf 136351858475176)) (node (lf 876647) (lf 118756651761676) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 1099008059235991600) (lf 8658034801) (lf 8658034801))) (node (node (lf 1318945) (lf 119859854393428) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 963870383332311094) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425576) (lf 8117513229723985657876) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3506487) (lf 9003002018643323879512) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9731907719) (lf 3539321) (lf 9731907719) (lf 9731907719)) (node (lf 4094042125) (lf 1116971880478834704) (lf 4094042125) (lf 4094042125)) (node (lf 1071978770998018190) (lf 13289119814) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896951) (lf 115462009143366) (lf 7986896951) (lf 7986896951))) (node (node (lf 87970662170760) (lf 136352529055768) (lf 87970662170760) (lf 87970662170760)) (node (lf 11363716799950966112276) (lf 136347495825432) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8120901717) (lf 91268592222216) (lf 8120901717) (lf 8120901717)) (node (lf 68727329366109) (lf 945857082320945200) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237069837) (lf 963877534855512118) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227823600260169882) (lf 9298023796645367906344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 93468420816916) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 7969939296925250109496) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 138549404860528) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 105560633147456) (lf 15503843527) (lf 15503843527)) (node (lf 7584194661) (lf 120957419880486) (lf 7584194661) (lf 7584194661)) (lf 3195205)))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 7600761199080276983824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127557845942408) (lf 1117010363385823316) (lf 127557845942408) (lf 127557845942408)) (node (lf 62129722499121) (lf 13153894448) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1946296333) (lf 756694357259911184) (lf 1946296333) (lf 1946296333)) (node (lf 3288719401) (lf 819747494782369816) (lf 3288719401) (lf 3288719401)) (node (lf 1089990970752647314) (lf 105015708942384) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445950943288) (lf 127558113624156) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46731190542357) (lf 1116999920441557020) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 837755298235498524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 1044909887320358920) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609204256988) (lf 1098986069003108400) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 990879889489084564) (lf 1116999922454822970) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 532543) (lf 819750797209681966) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 81369229557780) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 8117477227315245695044) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 10920940896786848227336) (lf 783705505637187600) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 15906463941) (lf 1004418174752014344) (lf 15906463941) (lf 15906463941)) (node (lf 16443662515) (lf 120958225186866) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 89619862257680) (lf 9731956875) (lf 9731956875)) (node (lf 35737416572945) (lf 927841584031383576) (lf 35737416572945) (lf 35737416572945)) (node (lf 48933972254741) (lf 1099000917913403462) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641107641) (lf 8117540261217354580006) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14429642887) (lf 1116999921246863400) (lf 14429642887) (lf 14429642887)) (node (lf 8120639529) (lf 1134992876326518812) (lf 8120639529) (lf 8120639529)) (node (lf 16980353181) (lf 8117234002149041668108) (lf 16980353181) (lf 16980353181)) (node (lf 2056415) (lf 990907372917112880) (lf 2056415) (lf 2056415))) (node (node (lf 1564833) (lf 113262784577614) (lf 1564833) (lf 1564833)) (node (lf 140750441922744) (lf 963865985285799982) (lf 140750441922744) (lf 140750441922744)) (node (lf 13282196226605860044900) (lf 8117450179329202356244) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506477) (lf 9002956974950468698186) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (node (lf 129205167022219) (lf 864770298930003984) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535523139655) (lf 12819185706) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028069) (lf 14496235580) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 44533509398541) (lf 105564055535640) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929061901273685835922) (lf 113257214492696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571270) (lf 1004423677678944344) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599019) (lf 97860561813552) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 1116988376039227438) (lf 6107144219) (lf 6107144219)) (node (lf 33539064487979) (lf 9150404808059149271080) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 134149814779916) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 9003001997752602951730) (lf 8657969217) (lf 8657969217))) (node (node (lf 270365) (lf 138551552344148) (lf 270365) (lf 270365)) (node (lf 1459221259480481796) (lf 864793388674187322) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 9002983966861419020308) (lf 16040960235) (lf 16040960235)) (lf 3440955))) (node (node (node (lf 11342520453) (lf 3391869) (lf 11342520453) (lf 11342520453)) (node (lf 11068532865974057385996) (lf 981863891120898064) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 62127843434513) (lf 1564752) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130791) (lf 118760812511306) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 783715955829489692) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 6715371533333206204444) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885015) (lf 101164197019656) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658419804) (lf 1062950674377408560) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569869) (lf 1116992774085738550) (lf 51131384569869) (lf 51131384569869)) (node (lf 499771) (lf 9298086847040151207976) (lf 499771) (lf 499771)) (node (lf 1876069) (lf 9932603412) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 8707908139066776682552) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 702640708586242064) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 981890279399964736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 11408900138) (lf 16980484325) (lf 16980484325)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p38435 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12761eb849ca2270e4429990e6a22312d47d44fab899212d47d548338eb244242438833106a2234440883b105642740d484d4a21f1d6427b853321fe077c42381850f3f1fcc3cf510d830a09f40c150e783d6439a885c2b9057628ca884c1610db6441e243850ea20b1b8c1b850c1a18239ac6c084af1cdd440e3ac909d0d3a440641f887190e621c287fc1df0a66153a87ed0fd21fe2a8c1978a9ea1ff0d1c19a8b54a1fb0d241998345157943ee87d88d1068e24b287dc349068a238287cc5ab0bad43de02a803b010543d66e18fb109523eb2879cde11f6612cc7e950f18e661cec38a449d8c921272877c5450d120fec2724f8d8a8a4044867868909c936de6db8f8d09663e0a876cf1f1b5612cc7a1449d822a1272875c93f11ee01ac46250e9927e26dc1a188f6a1cf1d842a7905b201943961ea85ef0af9438e2b6801d043d0dce1d48372a1c3015404150df8216127a86ec017003a020a86dd0cb219d436601d812721af006c04150d5895212cc644840f18e939b686a84ab094639b286ace8d096e39aa869c5450a01434639a85df0e35433e02a821ea19b150c2a28498a19716cc2d7874aa1930ac45d650c784f209f46a250c587ae042c24e50c38dc60dca860d0c11b0e12ac6c550c1898a12cc74743c18eca0f0285fc3d7093942f62ce804d0b8601bc41cc8550eff20e43bf4fa59e563ccc22f8f3a9f3b3e747d0845f1f4942ee0fc85ab043542e605a828ca16f07b429f90b286eb0ea41ba50b587521b8c1ba50b382ce0682858c5ef0132099a857c74f0ca61c0a14dc3ad053542b61d381ef077908260fa804b041142ae2c285c2a1530a5c853c6110c1a15f21eec3c907b933a66748d1501ba358a674c0df01c233a2852c73b0e621b42699c3a90c7618fc1b847fd90721ff2698cd31098e12bc6994d319a6212d469a50a38ac2158c37750118b6a4042850c1230309427e2c685ab20e9427627b854ea1371d9438d50998c0e0e9415880b50515425e06180f4a12b1d941e143b98ea60e7c0f583930771424e30385f90c5142463aa83b6a11f1d742408550a11b07c41e1508b879216241ef5089a0ea1d8c3a5508787a6151c2a283fe8f971ac4361874a81f321e43e540f381f206f40795085818a03c2841c2271bd9128608a84a0860f0e8c18346d38da61fda82ac39f20a9420601883dea0c30f4c02d80cf07fd326e1e9854720c2326a83fc30d202141f627584f315d941ee014901305a60c6a83cc545202a00a40b181d48f8322343e05077907a1e664408798a06b13f481a50758dbe1b742be507383e241c606180f6843b07e410e501183f240421e2c3a70ece0d341e2506f874e0f12836c58f0d7a175a835c6e10a7a1c6a834c3d303e203dc02d80c507fd419e0f880f8a0cb181c155862aa0c7181c100828ca05b151c067902c88eb0f4c14d847520c301841ff505f83d6415482ec55120b71fbc421c845108541661d1832b20a9415e0f880f6a0ab07ac1dd5053807e409401450518db605841b2504f8c92045416d504d818607c4077504b8c7215f40d2c67f0ccd068e0d181b903491df62d1804f07e51b4e43d877c8d9f1b4c39986cea09320a4446878ca08f1db43fa5045816206340c981d490af21ac42b50438d1a050418d50418332049a1f1c58b006e13241f1503f8d1a0504271503d83be06dc2a787a1111a20ea81dc6a90d6a1d2a81cc795108a21d281bc1bd03760a6c3a0831ca06b0e8c099867506121a943e8888d10d904be370851c825304bc00981288d83023c05846af8d5e1b043a550338b56090c189805d043d40c68128124a05f15f430a863b0e954096083810503a91eb681287aca05b184c23a502b875a0a6238fc5470c2611e238ec71d0e621c7a801c1fd20054076003800320391ece2a384748ef31de43d9480d8f62202641c8808900321e4406476d8eda2002814c0050002167c10250279002409643c884ea047113474448259006203a3bac77510494086003800110a316741f847718ee2214280fc5c30ab2196a401c771100540762ed84288f5f21ec3d74295875a0a5280dc8790f594066085812ca02f21043c3c8610f0d405609d813f0051404e09e813900510f0e1d383c2a023018410f500f83de0f0a0dac1b5035e1b641b387050fb6223443e500d873e0ee2335c10905b501ee03a807b0051199633585630cc92d7e806833b06460cdc5af500da01a2f2c1928b74a01b0ca419f8b54a017402c806834106522af2806d00b17960c9c56b500b86760c8c19c8ac6a013351471782751bfd401e74d8e2904f6355a578c4f909ee13ac5784be1871640141bf852517c140161bf8bde9eff188430f8f7ea007042431f82daa00306ec0e181a09fff06f40e281a09ffb130c2558f7a9fe30c341aa4fed83f215ac168822085cb3fb41728ff09ff7392472d82e11c750b961728e669fdb3fb417782e11c893fe670d82ef1c613fde39c873102ce0dca172c2e51c693fd67f48ff3936a22cc158894a9fd33fa44ae82ad11813fc67f68e469fdf0424014857705b93fb672982e91c653e667cc861f0c363c427cccf130c423e627f5c339067623da7f4c2af058a228a7f3c05900ba07527f2c2af058a291a7f1c03f02593f8625284b71bad3f7e1e484bf07b9358613e827904e635827eec27304f237fa7edc1eb076d) (ReplayFast.packedGroup 6 0x3a2097c12f209e430a8e7c73d06e947360ae91cb8db20d9a8e4c5e504c5471e3aa91c5a01a1c148e1c8670fd1470612b8366a37f02b48cb51bd82d246128add15b0c5146ee2a9912f02ad45463ae9151211d46e62108468a367027c8d951b783fe09328dac29505361834133518d8a8a46328d9c2bd016a095c07390990f821e128d8c3b722b2055a8d7d013063946b629a916aa3571bb429051a9810241ca8b5c1df09020af404f908f22d621040d7878701cd469e09b84d6a34b12041629166a34740348b880e6a3431b9c0b582d506ed467e12d8294a33b2194314519b8f361e440a9519982e6147a3d1c7990f4522263cf8888a32f02040795195818a03da8c9c0550439464607a84470f65463e8a88550a31b1a343a5518b8b5608728c4c1690a3d461e0e280f08a231b5c2885185885a147a8b5c1df22d545d605681ed22e9460e216902ca30302b407a41b58db21c140da887d0f820a2a8bfc42d22fb05cc376851e8e4b0fd4239462d87ea11dc3a084e48c4f18b43928626a2f7077c2a8517983ba45de3af900ca2eb031407a5173875a151c816874b085e18e42be51718f121fba8b7c0c3205545b63b0900ca2d7423c8b4d077030d459e3b0905d201945960288082a2c71e1c074516190be18aa8afc6e10a3d21963f88864a2bb1e643c7515ba2aa154a8acc7950fdd441e0af86d7220d455e2a891559086218a8a9c61320550a36304828c909b219c42651518e0a453e433883ca29b423c8a5d01701d145261178e2ca28f1ff43d45145909220ea8a1c777107545060f7906ea27f014402981d4a27b16342eb5121836e212a88bc0e70c521e2c4325103807202c487dc019010543d62c690f8a1d30fd427250db816e03a285cce1f0b1638c2854c753213f14d42a7509d89623662849c85f0c51424608a864905b9420e007801b0259420604e80f288eb0eb423a5045807e411283dc3ab20f5407e2c1901e853307e414c48338ce620ca831c4f72205417e1d690a8a0b307e486d503783f244827c6c1f91f1940d67d390f49fdf420c70f4fdf8eb242727edc7512125326e155906291270e7c82f4891866a40d2447c1fd1fdd22360f7913491170acc88b4881a1f643a243fc3a5217121ee0fc909e90f30e7c84848738a8a326a435c3c9210121860df903690a30f2c42848458ec241621ddc39f07750a2e1d2828a87df0f2c1f743f387960fca184c3a30611081e0fa8206840b07d4102428d874a0a32214c3cd08510c2e1d1830a860b0e8c182430387460c0a166c1f7059920de1cf8fda876f0e7c1db43b5873e0ed21d9c39f07650f7e1e483de8fe700dc7ef43db87920f6a246c3cf09190fc61e583f08f4b1fcc3d247f18fe61fc23f1c7f30fc51f663f987d88f171fcc3c541b7908a06da3cec8450f39205e42288168fcb211441b4789908a1e223cac8450f2900363f2800c8f931f943e447838fca1e0a3c0c7e50f01217e430885e902b218440a47c390c21f0a3dec8610f79209e43988268f9f21cc3e7482d90e620b2433c88110fd20d644088348fbb22043ee47b991021ee2424c88d10911dde4468776905322344144813911a204a3edc88d0fb51f4644687d090b32164433481f90d6207a408c86b1021207643d881c8f5721e43d5476b90f21daa411c87910451cbe449872e909b223c397484b91221cba424c88b0e5d1576425855c8f5721242ae47a9909a15720dbc7a9036d1e9e3d381b68f4b1eac0db47a18f4a06da3bbc7a1036d00363bb800c8ee71dcc006476f8ede00323b5c76b00190d961d0836486cf0e841b3442b879a10aa213c3cd084d123e1e7848e9fc312fc7f0511983d64462882c3a9220904be2a1812e87830e9c1e050d18e7a4342867c1f9219d43960fd90e4a1870ea486150b7815a42da86fc3d721bd41fe2da907ea11f07a4847513b8ec2415288fc1f1212d128632484a087c70f241f15051874241423bec3cb0ef90a5e1d68296853b0eb414e44798a8e11e2130c1fb04c109960fd826484c707ec13145198a86146221dc3d5087519ae0fe866a88e7151c23944718a8e11c223bc54708ed0c661d58318863b0eac18e431f87560c7a24cc3d709310dde1d4837686e30ea41b8436f87520dba10fc1f9043d086e0fc821a844307e4110426783f6099a16bc1fd05ad0b6e0fe82da89370f5c24d421983f20862273c54509cd13962a284e489c71514271431787560c5a18dc3ab0635403e1d4900e85bf07f416f42d983fa0b6216ec1fd05b909a60fd826887ff0f4c1ff449f87ae127a26fc54509bd13862a284e0877f0e9c1df43bd874e0ef2290c5430a4114762a1851c8a37150c28d451f8a86147a871c3d3223d43361eb90cca16307ec858457b8af6438a89cc1ef212940fe2a2903ea09f07f482750438756410a819c1f9206544de2c78662a26b02b484b513381ee016410e513182a644be41f879190e61e4214cc219043e16bc14c512d852a032c06180828f471e8c0db512b8ad6198a3dac8730f6944a63eb882f908a20ba3e9c8730fa5449e0b3819a90d31ff443451258252448e0f783c2a243016488e821ca23f01842da83fea23b032c063802887c30f241f0511b8ada007410e51198ec2153a88bc2b5056e29927d3cfa7094e130425e8dba9f4f3e9c25a84b11b793e9e6ea84c91f4d4456370853d0e31)) (q (ReplayFast.packedGroup 6 0x4cee21f847718fe31ec22f8c6101ea188406f8a6ca66711042268c7f18f6324c2ed845f01122144995c82508514c9e1ec90bb18b64c9c99d8c8f07be1fdc3b89332a64f0f6485d8c5b26364cec6478c7718c230dc026823510d61ffc3c0806d01c231fa85dcc5b07560eb485d8243265631a49938c54a68718f485f532b8756316c1d685ab26554d060188c36a67f18f42be532785c64c9c632533d80620f84369806c8f5320243d4531787520eac1d68263262e098299dcc8f0b0a31ca99cc3a90756042416f5337a072054a99ac2c505622e9a999d31b18ee1674974822318c217043108c7ea66315c4331532f98aa0b9c637532d85c231ba995c2212653003c00d812aa64f0ea41d583ad264b0b6416b856b00360882991c5ef013209a28ebc5dd08511f5e8eb87d6a6431dd44034a7d94fa13cc508531f87560e9c1a94803817a06da3b7c8030edd4c76502832f140d4c6e1d583ad263316d40308220a62f15a400c8220a62b02242ee842aa627066c988c44b033d4c3e31e8660a61b300c19a8bc8a6170ea41d692fca6130ea41d691c8a60f18fc16c530587560e9c35f8354a60706647f153018e26199297fc63d0e2619a297ec08f04c14bee2ce804d07e54be62ce90aaa5ef136486252f58c6e040c24652f380764bc6085812aa5df1044976c40f0da144a633d8137259a44a426b52eb8c7a437a974c3ab075a4b9e02a8218a4c3181c93052c389ea4b0a972c38f10f14b8e1d086d910914b860fd81f9052d4b7e24a84e68c87191c32152dd8db21c1291fc5b90c3a48fc20d52538a4e1b5c3a981df23a20e6c929525f83d202dc92f8552a5b702b40f681a0a5b319cc09a875903ca054c3c68795105221d426b86a507d24b5e2dc8418a5ab05cc376851ca4ab1d4c92a52d3817e03040145171a2e20eea968c68b063d4b3e3a985270aa147fe0f4847d23fd4b3633d813706114b2e0f892c986a24aea963c29b236a1cd480751cd873a095c8e652c58a6a061a961c1350ce613523efc7d30fbd4b0655885f915594afe29a8b88a57b453c38352bb8ece41ba95cccff1c9e08d470d5053811e07ec82952b783be057c2949169a2d2153a953c335254d4ad619a81330cea0c22959cd5b04f638b2958cd4904f6386a0bfc17d02fe34f2957c5f90e0d4ab60a084e6a37707948dd4a9b8a4e2a6a955c1e502ad4aa633986a0a54f04cc95052a58ad2099a951c1630335043e089810f03a94a863ac81e509fa46ea94fc1e3071e1d5419c83b6a53b0ea40b381d4a537059c1ba529982d210cc28f529795f6149c57944d3838a0fa423784d3090a146a94ac53109f2439a949c75d0bf21b5c2938704a523082c14e521384ca182c9094c17815a03ca537ca6f150611f460b4a6f890211ec537528f8c26033c23b48698b160f7c434865aa51b1014201824ca49304dc924528b880a100c1295289a4b60b928b6c25706f61b6c0b0916d06ce1f763ee87e8a50f023c9415285810203da941c5e504c91ede303837b04ae09fc3db87bd0f821fb414581ab22ed4a061328093011e03d293fc1eb22d949f629f871aa4f7059c86152798646294a93bc63f23d149d631f8666a4e7079c84c875f0f821f9c1dd5271a48a05cc9058374a4df474480bd01701cd445e3ae81e9222d49b6065821505351e9e3d380e6a28700e405840d989e604d48a1855281ab05741d081db01b2060406a80db0f421e440a740d98f361e5c3c8877701b2053a935c5930cc5492e309924aa4d30a540e5831ea4cf06140d6814ea4cb04740ec8184a4c71b5c3825261856218a28cdd19b0315497e2348815902a210292ec2cb20a1495e29881e524ad496e08482d6a4b30504272525789f249562a79253a29e1c0a3ecc7d90e5d06d612b81b4a31f1d4c8c75251a23a0a6a927c3d707aa146a926c2cb1dbd492e067829aa49319ec1835247a05a42c48a95245886a05c428f52438cb2048c6f0515da2ba0602920c16d03a948fe03280e8a47b147c0e287b2a4770d2c83792398e661cd491751519112061a849c5f9057a12043a9908f22a2210439590929fb70a947ed5237846e18aa91ac03f016148ce0e2851ea46313e453b522d84160a5c14a8741245948be105829b245b072c18e5153819e454a915c7830ffd48a63958704a44f1dc43fb522580ca07fc2dc8250a44702b484251e18752478289fc03b227e00a2910c03b243f44fc041521da29e153a90dc42d08a548660e280f6a42f0e4490152158f221fac1dd52138bde1eca908c58f0ccd46163709184a41f0fe4239512f83be13e408f912f21fd459e0f59166a41b15842b88666a417099413085ef233148268588450a40f047c0c15205906a20f2901d00d030e48063ce87eea3ff02dc07351178c0a02dc88b51fd905220ec2a951fb842a0b3c01451f9814647de0549078a39705748e551f582c6059401451f382d607528e5c389239547c60f89094a3df05a40d047a78f0e1e9a8f6c167216947ae2a9912fa25e05628f4c5970ccd476e30380b5107621043e0878710be42648ed80e6a3cf1ccc39d871aa3cb095c76151e38d0a1d2a8f0c6e706e6190e321874aa3bf182414551dd83de42ca8edc2750c5147663f791d79086154a8eac5ed04d1474e05a8607222d474629a87530aa121fe420885f0f0e20ec3e082c3016a181c832887f045e) (q (ReplayFast.packedGroup 6 0x112c220844d19ca332466d93a0987716e464b8c95276230d49ce8c810b02317463d884f0eda4cbc22f8c47088231f261ac40f26be31742a18547187e4ec461a844d089611046218c41187630f430d845f0a0a304a9dacb7908f62e129cecc63273a08dc9da8c7498c7318c9d88c46a7b70bb4638539da79231aa631d3db0b72318c9ce8c9719294e766318c95006e31742c290d507c21fd4411880101fe4e742278c8ca73b111c63e8505091e156c9ce842698c74f2463153dd8eb24ada631d3dd18d608cc63153df981611f453a53dd98ba4f742c283db0fee1dc463d8c80a7bb43542558c57007e31ac646819918e204b4170810918cd4f5e0cc8128a6ef05ec9bb50d5a1aa4f5c63a84c919314f5e9eb93dba6be32129ebd0d5096631d286ad3d7081e43546448c8509824d7c64c53d798ba074c0e0854727b6112c21e844901e230e46238c7d192a4f5c64053dba7b632342578c84a7b74d7c64684c719314f6625d84af19ad4f5e06e845f0c3629b262ec5450a8e31729d3c109274d4f5635f8500a7a71fe49e8c8570bf54f3e12090cea797406c3bd53a7807e04aa917c5450a8e4e9a64bcc57276232449b08c85188e111c226844f18fa31d4646858509560f6c3fa8823192e319c9be922f27961cfc0e4928706e94f360478264a797400c186874703a60a6a917cc5720064df40fe93b1188e00fc64887470e7e073c39b81c103921d0c635831d18e241bc1ba85e5011e099463191fb245e08cc1d8892ca7931afc86953c78f02202a60acc090a6230529e2c30d05b14f0e97f8414a783054c913d159076d336e664850519b530c66188b4897d314145f4479f8f3e1cba855d22721554efe32b8c2aa77b007c09653bb803e004409553b9861a0862618c52918614ede0848124a76b103c61c53b3881e11529d8cc6304ee31c2651c45f271929fe651809d03a615140e08543198203d406f8a7ea7274e4c3fb53af880a31e29d6c03b21ae04aa9d5c59f009608bc1024a7f94ea29fc2438a7aa753179413353a78b3e167462ecc5d21c631e29d2c63f19154e8e0f587610776416c88c4c25a74630929cdd39b274714a459e53a188be30229cfc78d1052135a9cec45f19014e6e2a18c248a13142c2849120a73317943005397a2aa18a29cac549199d325e2828c96a7271dc42df537982120b723bac77526f14e46268845f0a8a151c9c7c4f9180d4e3602785a307e143362a285430936433400d856b210d4e2e88086a4a71304d40f284f30ea64e1e898854ea70b015c843538388f6308a9c0c543167e14a4613537f813217bc21d537d82124dee31f82dca6f31fec1ee537781ba288205dc019016102e605c80bb0ed54dd642c865aa6e721c435253718a7e04a28e1d1c30e014dae2a1936aa6df010c095536d821204aa57ac3c306a92a5654a85290a6a2bd29b5cae70a522a4a8efc0bd23bd2b762a2854715ba11ec57753698a8a2b929b3d3630aa145868b083baa6cb1d74240908f26c745543155161a2c21fb29b0c5450a864d729afc63d21994d76085849a89430f5c250535b8ea61c1a9accb3f26af149c59c53558dda05cc1ba51c58eaa1b5c8e2535383f2092a9a8c5310ca23f7c54dd1010d412a5654d8a94a69f489c2e051878372461a53ec4fd14f94d2e0278204a64f16ac9934cfd99fa0bac67653458dc2146299dc2351c614cce0b48520a65b021c996532f8b3a01341f8532d8bb610a262dc59d18b54c86247932110a14c9e186821ea60b0c3416d4097812e02641ba52ad8d1a4ab297fc3ff00ae107a901c8770d4145b62c7863d0d76199a80ec1dd2405325e0818637091d322e3898c838b2619a2037c14900dd31ce2c992fe98cb1afc3324c55877621de3f88876988b3154632932f18aa31cc622901d18de31a463283ab074e0ba464b9305190e320c64582cb06f22f1a645cc7318de0ba464b9305190e320c6455041a15621543fe83da991731bc1d483a707162f7a641c03f094a12dc6418c8b0216410285dc561266140769968c6498ff104c1254c5587520eac92d82d90c7e325c62a82f318dd316e0268c5a98f7167430d85c098bf167462f4c7780da20e42e048318f4a20c49614c5f8c42170262dc45f07e12ece2268418904b0a848b64599810e10a2003c007188a4c9c13d8c608913117c80e88252041001e0038bb3000242ec62d931b191e31dc9a08c7326664c5c62f4007a64e2ecc00190bb18b64c6c1d583ad25d201541118221191e31dc2cc800718e6110463f8c7b0bb6117c9a584291022214a003cc5b25d2318499390bb191e18742c083ab075a015411085990ad64c6c63b82231766001c0008005006e31542e0884f10aa1dc43b687fd07e60f6c26790c519061224255855d1916176c2228c7aa64f2ecc85d8c5b2636323c63b8c930b3a4c9c9a784472682161463d8c7f25d2117c1118c61204218843b6884f0b814c9e5d98c9318b64c6c63b90bb191e1d240e881bf188a00d499d8c7297674c9c9a28bb3269f31cc2268c92976731843a490bb268a4c9c62d931b03a20eb41d38c8f18ee31cc30e844108ee31fc63d845f17660a845f7534d85460ae45d5534b8b02170430e861b19494d262ce85c0a68b4d146228c93269209d462f5349a62e316a9a3c45f14d94d1699390bb18b64c6c3a481d1037e323c63b8c73188a) (ReplayFast.packedGroup 6 0x50b688c905b106d47663b091d9106d502e41c806ca6e707c4837519b8db645128ccc11d25b146562b0855f20e6465430a5147803e02c22e8c11d03b2466a1f1c5610e7a1cd48cc940b07c60efc13c826f281e398c7238e030b1e023c38b8e6704ca0a446f58225228e4dcca1685d1285150b613c826f1c061584a07808f04ca0a446f582250c26163c733873d0e6a1c5c5cb8b7b0dee39842228e591cb6117c72b85cf080e508c34c8e5ea6e71cd41df8b730ba2509a8a3c279285d442e105831c87c70f8c2c787d984f2398a1f1c27907c51bd633a86a48de719d49b946318cea1f621f1c73d0e6a1c5c1908e631cce503c2e983e28beb00c4a1643e384de380c2b0808f04ca0a446f5873528620f8c1e1912303e2450c6808227146616860708e5a87c71cd4a1883e3172e0acc60243e38e6a50c41378e030ac2023c13282911bd607d4309827b0b2239541e48c6d0afe180c2fa86f50dee1bcc73084451cb250d4159910b160e07741db87ef0fce1e74424818b0c6216848a383e2a86b2dcc5f782271a02396c22f840b1cad50ce15c82b516e550c615d82bd0bf20adc51b908d16ed50be30f8e5aa85b01b4369886aa8174664a05858f1d49502e8cc940b0ba63a92a0bc0c30529502e39e87350e2e3994a0b940f0e6a0adc885940aa8572104311c85f0c4550a619d833915ed509e60286531805509615d82a51759508e5ca82bb16e950863108e88a83f0a4430a541d83da03daa03c04b27564f2e9e5806ca80707b40cd52f7826a46ea8ccc5630ac215fc39e8735280618848cc8223280e503c13c826f1c06023c13282850c260a446f590291caa165c22584410e2e399c7308e590dee30ac60c84b9098e12b422f8e5f1afe397497b8e56a80f088c31085610afe3994135940f1c2a023c1328285052237ec81483e51ce540a62cf9028a333500ca0e82790c4215842bf940f04de380ca03808f1bd609942cf8229050a466472a90298b82213c42a901b0ffa40a41ef5199a81e112c2209198a83b188439a8e6504d6503c70a94071bf608a48858397160d506ea0c82b3180a0e745945419972e0e4c5b9541787320e5c1c58b4922463012a0ad04f09c5504e01a934fa69e0f7aa08c59f0b81503ea07827904ee3572a07cd4b04f63992a03c5610abe501aa06c39d160d502e15d82bd28120f0c0f88a37073a28528ccc73d0e6a1c6c7308e650c3a09bc701808f198a09941488deb0452442c5cb8b070a5e46645c8540996ee0e7458154078522087400c8264a80b08a46f854039d1209e472d510b815a442c8918b7328030af45164475a0c211d28f5c1e523d503660f280d8a3f707f48fd51d38562474a8edc2bd23b5468e0f391a2a0f715dc83d53f38d0a4fca625c52518954ffe01a83dea6a31d3c9a8525f88fa497a959d2b31d494abe3a892aea22f11fc88b52c583be4b1292bc75324ad49c637692708f6f0abc3db52438a6e490a419c4f1106541669749058a7f70a8c9fd539d8b4a4e72476c1df11d933660f48cd8988314a46204add89e22b7263dc58118f5200e1d28802a4e70b1493951ad873a46b28d2c1e92349441e296910699370e9464d48918eb22242920c13d248133261c88cc8a5bf1a1496f52998a764a628e8c1df23a1461629c9184a37b14ec8de48378ec220da9fec1b9038a03d29fdc29f113d4fe62c2886aa7ef4ae41198d0ca7eb46d413053f38af215dc80a802907fa13929f8c431019211ca92cc68d24b1169e2d285a70e954d4627b9350a7df19d418353ed811e022c81553eb8aa2205423553e9889a03ca9f3c1690a394f9621d8450a7c31b949f053e3838606ec0ce53e182d2124429d851ca743179c21d539d8bbe16342be53958a76127a9c8c7490e82151409f84e526ef016c0ea524184220c72911c0652572485e11882371c5947f605b847d08cd44266c482e71c794356095819ca02f190c16e4ce58a8e03140ea4ce183c6054a66fc1f907a616d483a48ed8a52153a475c8eb11da15f261ec4f11879279e27989e699b7336c091811d15a1336e5478121164d182e305857c99b30ac405a8481202e423a669c1df0ec2485a449c761112533462fc87510c51332615d9178998f02dc23f860508d53316047826699831cd439e871498c71d8c3644c538a864902628c1ed2445313e302936496632cc423d8b409883057c6204c4b89d64424902854c9893077c0c24c4383d211f49674c4183be061a61ec759255130ee88c82c11827211c3f8913a95bb1d640f291fd258529fe1758c668eff1dfc6098a7f2762313a53fcc1326be29fc9d88c4c94ff30ec62e8c1314fe13449d88c51087a3124625939115b930ee60993b10a92312a609ca7f26be31742258c13088215142a3844d1876334c66c8cc719ca186c22f8c1189a2304261dcc3b19b64e542a284d10946141460e861b198130ee9ca85450a8613442518c1a982729fc225844126be1dfc62e85430a8e331466f8cd70a0a11346708cd10c36117c6094c35807604aa53fc77f18ba0fa42dc84148eff318c63a939d18ba151c61a804d187643540178a7f0b02320463d861b10aa302c3bf847d00d929fe61d8c35081e4d7c64090d5023231740e981c1039230f40788c4108be29fc21e819d087e314c9bb8ce494ff3124661847b14fd31062a38a6b01ba311a61ec5430a8e)))) (q (q (ReplayFast.packedGroup 6 0x209c4099523082a019430183e908d63f2c0d886972541548e0328b7515464a9c5aa807708121404956848516de47e4581912f023e14cc34b84cca3f307b48fc80f4a9f30794a7c519fa12244748cf8028a89f04ec24f5199835e01941f1858d0b261cd43a082bb057a46649a686130eba297423d944f299e1b2c1a786c90642292c2748bff140d513e15e82bb269a184c52e8065140e11ec3ae934d057a0aec27e92a71496082c125832123d60484a6950d5803e059486a5199810206ba5ffc133237506be5ff81af2332513ca0080c307c60acc2ca858d0b2603dc20f81ed09d22c1c1c89521290317fca4055218e6a1d0419094ab0d96508a5ffc1af289e50041f1858d0b261cd43a08bff0d961b2419080f30bfe02b456a84ff180a2ca45fe8bf70a6a047c9c44bff835e4664a27940101860f8c39e942301e603dc2ff80ad089e111c04e8ad503723014594851f09fa0e745ff41af857606baa04c1c3063d06be15b9199289e500430983e30f3e184c5b680c30b2a163430180f301ee106420f809d03ae07b41f484e92a162c0c41d883d10261e6423581af0bfe2ddca0492c4aa3f147c28c816d217d54761c9951b8bfe2a12a8cca5105722f22a8bc38b23b141763b0905d106d54566018ad50eb25432a89c11d22b954468ac8ce0aa1f19cc26b550d83ca1f5aa85c75d0aa554260998152aa0f1d742a5515d83b245740a9544fa3320f8c309858d049a16542c987350e82513c2c6824d04160d5412951f98ace15948fc544f8d92106427f90e28faf4ad427e87d6a333516c9a685610abe185406283e30b2a1634129824d0642540c20f841901ee13a41fc83f503da08841a7944f2a0e0a845e08b1523322efaa83cc0317fa4664594544f854a0aeca279424aa0b0e5c5945503aa060a9415d8ab2aa072b541508ab6aa0313cc60e54ffa8164d22a7ec0ab202553ee8f591bb026604845e354f98eba50ac2a954f7875e0d52a7ac3f50c29489e0f1811d071a489c0aa54f3a0260c6ca78c11103a953be23d92a6a9db1d8471c54eb82e605ac24f503989fa1d640ab90390d4153a60a0831ca95f1cf439a871aa697168c9a5487983ba0e5443c515183da03d2443c15f22a2498a3cfc2bb295d069e39a908c831704740a741898312069c0c5469f8ca61d443cd879d10e2221c85787070e521a7a0acc79f258905560ac81a902a9499e0ed853523a2538441f883d01b61e443cc9266a9cf06b40c242f785920bdaa72c7352245538e29a91d1229e4abaa70c53523a241dc0c5469f8c3a1a7aa6fc2b7057a2852a6ed0e320c20a52a6dc5210a8153662798c2ca9af530415e94b89cfb425c73e54d581321152a69c2bb057a297aa68d4a9299f0aec15e8a66a99b05ac03d54cb864e2d52a64c0990875531e11982251bf153163ad8e38a9872f041518a82a98353041a08329140953065298327142152fe51a82bd172952f655694bb86822e52a5cd4b906820ca456254b997b60c9c57b54b7857a0adc51854b59d160bc46c254b3946611ec517534da69a0aec15e82a514753dfea5982bb054a3dfaa59d4b105420cec5e054b195aa0d046014f7fa84a0d045594f759efe3dd430e8f72a95f11ec5b64bffa7ba2ffaa56d4ab05660d2456a54ab955a0d1c5b9549980ba087aa40cb73160e52645cb5479955a2dcc1968b5ca85f08c41128cf6a847508c15982b7180546c6a3c94809cfb50bc07a4e3983c646c26c1ce7d1b060bac71c549da93a39caa52caf1294952a654182b91805529e848831ea94b51b461454a380a6139aa50caad172a13d45c55465955a13e45c25433a8ca0af415282b714515006a19888b05765002a4fce8904f6354aa4ec26f1c09526e29c8714a93314d4a16545ba8b6525e15d82a5056e2d2aa4acad709f22fe2a49c17306ed516ea2d8b7305422d42a48c0610439523e67b82291a19523635f835aa9171b4c039543f80ba50faa44cd09044e37d2a43c149141d521674d826f1c1d520e1058354a90338541368d5ca8ff195c53a543d818e50f2a3ecb85056a29d2a3dc59f27561eb42e0547984f609bc6a14cfd99fa3442a3bc2b928eb11f45f754739d1209bc7055471826a04cc5eb546f89ee29d2a35d46b28db13f427b8ae8a8d72bdc27c8c28a7ef13a46018bf703d21d642a9883f0f9e4fdc56a546983ca519a9dfc653277d519e33a9350902b0ae45f78c0303d202dc23e875908d620542a95465a8ca28cc14f8a44a8cb0a8c15a8b50a8c7283c1518ab6a8c307942a6883f0f22054c08e8b4728ae2c6aa2fca5128af0794a2b545d85462f045cf945d156d4d369a68a6505422912a2ec1e928af13f433a81330eb2515aa2dc2b3053e2eaaa19d433111628caa2cc4f71415515e2a9883f28a71e443e9887128a551563ae8553107e1e440a9812114ed501e0179406a8a74fbc0a982eb0d4151463bd806ca89f2c3c8cc8ba89f930b2c9f74fc79f8e18747e453f78242195c17d5223a4464fdaa26c74f0ca61a82a25c0df1aad512674c82291be9511e02a8053063d51163ac81e509fa154a05dc00f0175510e1758e3aa8831ec4404877ca87f0c4c10f51d983d64762a10d4210c3e50faa10d4211d4950fe30e8e86a87b023c14a543b823a50e68988552a86f04840a954358aa60484898543182a606b40c040ef839603baa17c0c50c29) (q (ReplayFast.packedGroup 6 0xd2c3508675140928b627e87590aa528a6898854c9427284c51482b3053e28ea514ca1314520a845164a13856a0ae41518b4a87c7050418f41afa43a4d6a0a7c735035e42340a78a13035e0f8c2c68593141e518c15a8aad298a54f457b94b9158a19d450781e90bfe2be49a88ae8953b0adc1528a9c942706bc96c8a1303e24652509c2bd054a0f8c2c9858d035e4b64a62814f1422280c3098735141211ec89189ff236e17fc50951b7872e46da95ec53523a20e6c95e51b5a87a46d296cd3c7029e4ad615b82bd140146de32994e2a33354dc5834f83972e0ad45424ecf823a048459d47c59b0a18846c64795a80e50e20a7d3c7035e0f8c2c685930e6a4b640a79433298a1634a1987c52972530c2c985630ac23e0c8cc8a4514a204cc3ca9523201e44e416c8a5b04c63b3a3cac4fd03ca17c408e839702a61e54a8d519983ca0a8c0708b9f026619d42ff90390ca62f0a7c1d4b928ba530a3e2d427148e0c9c27e94572332188403291b71121053e7c1861325b24f1c0d783e30b1a164c39a8741029e1b2c36484ff298a0c8427494710f8a2e4453d8a75024217fc542853127112e4615a87c788fa2dea3e2c1e50f8a0ad453a812128721d4ca8d47c583ca2e1409094390ea617fc5cb414f87c606bc9e392d90c263e0c142873529722e44111814f224629bc5418b47023a0e5c93385ff1865053e0f283af0b2a16342c9857f0eb213f40a782c714a21f143e381330cea406c3fe85ff150a194c9a886a120720f6c4368fb50fa24eac95a414fa24613f40f285f123d6038423e8bcf166a04cc08e83970bfe053c3ca8c18a3d713f43ac945716360e5c8f54b91835e4f1c96c86131f06079439a835720de06e40f78b909f0706bc30987351f060f0a8f5c1e50aa620f43cc811d287247ac0d680db03013e0e0d781ef03ae0f8c2c9858d1f06531411192d9278e17c415e94d71f9229bc23d85ff09fa293450f8a71026604741cb879502a53f263ae86031f92289c529811d026648c4a1c4fc98eba515c27e8a19149a154ca7c811d072e20ec41e943923d6204c3cc81b1035a04d42358181005a3f227c1d2d9278e06bc1f1858d0b261cd43a08f8320de0c841ab86c909fe13a415b81e528fe0484a5b4f83a5b24f1c0d783e30b1a164c39a874103ae07bc7c194df0d961b2427f811d064213a415b947faa6a1d7423d8553107e1e440a98133026a2d6a96cd3c7035e1cd496c943328bf0d2c1df52d987c6164c2c681af25b24f1c309953b03ae06e40f7953d1f062e465c8945f278e06bc0f7953707c6164c15a839728fe399a5c8c73d0c0628cc5ca8b7b160e0e5c04f875909fa11f408e92b70aa6497c5c8883d0842147c3cc8523031154f61a5820b04953e0e0d793c707c616542c985f10afe54cc15b953508f617fc7c152d98e6a1d041a686ca9f071d740f794df023a075c301834109fa154ca7c91eb107e20ec032879110264b640a981b108d64bec3b687f510d60af41cb8a370ca63e0aa9dc1af2a731cd41e15537856a2892a9ac2bd145d54ce15b94bea0ef41dc2a755318eb22e528cac081232945760ae915caa5f510c310951d9b1a547475354439d16510c6c253c7834e06ba5c6c4f317193f2602692fb278e01b25d1d52f05462e7c7e48ba2aa5f294452d8fc982663f223cac6530e9e1e3c3ca886710ea54b638087290d4154ae5ca945f856a2a0a767ca8504ae0b2c3298ecea8bb5174a2f55259a9209b47005523944a0a8c58a552180ae11caa8ec2eb1c81531639a874106a21b2a523c2a5057a291aa13c2a5057a28e2a0cd4412695467e32b90f2a33304cc3ab92a7255618843ca88750de906be8cc919f035e2ab48fcc2b315a906bea13919f233206bc03283e30b1a164c39a874123f21b2c36484ff064213a41598b8b0ec204d4a0c8e38a90307b48c051f9a84e467ca0081af00ee516c061919900ca0f8c2c685930e920acca11952109fa531409a8b8b23f22c1c1c89480a98b13f4a6294198bfe5062a7dcb85225e2c1aa13c1af233e5004a2d80c323320f8c032858d0b261cd43a081e5284e1b2c36484ff064213a45fe8bf7026a4aac3c8883f0bfe3014a76c7530a62153aa13c1e500ca508ca5694ed17fa04d433990390bfe509aa76c7590e9201dc03291f917ee44bc594519fa33206bc040919f27ef283c15c8ad4a33f06bc040934d0c26466403283e30b1a164c39a8741233e1b2c1a786c909fe0c84274947127ee0e2ca7653f794ca51dca9194faa33f06bc040919907c61d04a5493f72852078c15c8081269a01fc03c80650ace1594a8e8131026604d45288a7b04160c7ca9284e3022a467aa8ec2b909fa5474a625525881202042c98a752a4a294433a93512a3554969a6820b02820c7c95681150242195c61a8d90a7ef46640d7808100ca0f8c2c68a6503c24d343098bef016e52a4a9286030e8251dc27e87592376154c40a8131026a21041f48bfd0f0e1394072827727ed54a61a3832d17b5549e13b8d56aa4b0c8419a824b04162f22a91c7530bfe3012824d04902ad4bde29a83952859466615d91992802516c0618613035e01941f1858d0b261cd43a082b715461e7ca91875d0d961b2427f832109d24bdc5b85523856e2a8c5ba84fd056e2dd43ab8aa316da16542c685930be21d24301879f03ca53e4a85883f1076) (ReplayFast.packedGroup 6 0x51b433a87592b1220fc43886a10cae2ba232ac1e90eb20c8430984fd0caa11f45e78675026622b6aa68c0a8cab0c84a2b80fda3d644e45ee82fb17a502e61f683210c260af405c8a6f1422294c918813303ca515205cc75d057a0aec1f6865504460c841998613050a180c5268a07149622b452e88b103ca13f409994ef08f628b43eb9439009620fc41d802f0fa6546c409806d27de5064235877b01fa02e2526c75d057a0fb432a822306420ccc30987cf141211eca2c8a0506421cd45268a0d2a3620fc2a981d70785293650286750c2628241118321050a180c2678a4d1696195c5054a4d90ea210c2a981ab035255423e7c4fd03ca1d7415e86130f9e11ec535955914991f3e27e81e5057a184c5169457107e293c438865705f61a8c52a861d22723f221f6c655286a53443a08655066650d410582230642184c30182f927ee0bde3ac874103ca13f41f68a65071620dc3f587cf05ee29ec339813515bb553453a42f7828229d418f865702420bda1f6c4fd03ca1d6430986030e820ae440a947707d228b441f88712a962ff4a9d8bf685f31d6431782bb057a281c4568a5d1162079427e847b145a20fc41d882d0f9e21c440982f914c219cc09a8add2a5a54ec1f642f98282297c18f865702420b2417c54df89fa1d6430982850c060ad4ac494df2aae2d72a6fc4fd0eb22e4415a9589016e2d7441d950d1026555232ac321084a1954954ca0f056a2ab232ac321084a1954a3e519996f60ad45364655aa5613f43ac940105f604847c1913923320e5c29994e6884b184c15b9535256a11eca6f947c87db135c95492a1287203fc3bd83eb07da1954017882301721eac3b5848f084a11a2a6fd52b03ca28b441e879909fa500417d8f832272537c1cb8533145152de470833512d90cce19994b70102053ca9b90a701861d04aa383d107a6140420b554787a60f5caa384e6a96f184c0a78735296e564c85395912ae6565415e897d066a23caacac8a7066a2262ab9c6132ae556464fa82bd118955ceac8897d118223ccab989caab230af445388b72b222262ac9c1fb03f20a540de95952b2e41bc1909592ab2f565c45f82b91365565e15d82bd115d56564f982bd1185564eac989c9117e25ecab988f0ab270af445a88a5112e564623d9456a96f1d04a1a8881214e52dc4da82b9118152de15d82bd1165519ea3389b5056624f2a33c2b7057624b2934c8a1057a24f2440c1fb03f207f49344333829e557c39a87412b260ccca9b9373214e508c1eb83d307a22204a33959709ee105428094b709ce56440989594ab2f23cc15b88d0ab2b19d43ac81e52a99519e49982b713b50cceac9814f2abe184c39a8741280241bc0dd83332b22559418e94b7214e438c28083d121ba106a199d52b28ce0cd419992b51559564e0a7955f06ae52dc28095932a6e429c1e983d10829564e0a78357296e1404a3e952b15e2199c32b8e9ca8cf053ca3e952b28ce4ad447888f3214d519e3ac940103ca04cca3391311f0644e4a99d4df233154aea99952aab235644853897d056e249aac8c97b056e2492a5bc741028252dc95683d3214e07e40fe831ea96f1834308874107ae54fc85381f9063d3e0e7c182b7057a28da17dc1e50ea613e4298854f107e1f3c1cc81210cb20beaa3ed4b728f9563e079844d083d56368ac929eab1707741c683b6ab1307a423e8552ab0f15ac2b88614a32b04cc33a919482c702b429f92db02ca058c03d9186ab0b46fca2d55838c7e430aac0c31b063204f410e557f82de0992abec7532add55ee3a9811d0a6a539aabcc1cb01ed48960e580f4a4070d1c94f8653240544060f28a2d22024892abbd51b2831489627e8759244955d60dc83c2aae711f4a2b48898a6e2222ab8c74f03be558293ec73d0e6a49f2850c15d07024282ab7c1e509f204842989386aadb0fd426f556b89fa55829a8c1e526a155a62ef8600aacf1d5cab0555982665562ab2c1f903fa0c62ab1c5e9279955861cd9560a9cf07642a7883f107a1e443cc94e702a5558629a8653215f42bc2a74a2983ca04740c281ad1451557e2d285d6aabb0204129555b86964dca305c60f0c15556633a954caaaf546c41f5555a83211aaaa9c74f0ca21a82aa8c87510da205c3e8846b28320c22aa5c1412a964ab2aa7c3392783078c9e0551b90e2546c32692a8aa9b048432b9194aa97192418f543b82660794193943aa78304741c693c0aa93082c18f941705a23312aa3c1bb01ed55161eb83d309bd1e56a8687950de9550e22780f2aa83101c126553f83fa0f5c324857ca86b0d2c91d820b10c14a9e0f29434a44b543495392250de92a6e32b8a9aaa3719ec09b873d0e8220b43e9951aaa7b0bcc74e513189f2079408f913121fd54ee27c813515ba4aa425a9438aa6f07ec0fc9416aa5b0794516883f105a1e4427e8673026a135c950815307da00bc0365523a02a1392a8dc4d524921214164864aa9f318f433346a7a27204a2351c6a70e461a8aa62c169093d51fe29c851ea15f20fc41e887110ce1a8439490aea89f1394a2784dea8c7024c13248898e0622240c2521da43a4b72a2ec6532a59509e08e8b04a80b50147435133a32644caa03c235044e37e29e3d40f279a385299bca030542281a96cc11f031146de0b4853b0a3d14f629e9188a32b4cdc3504b4b8642))) (q (ReplayFast.packedGroup 6 0x21864308ab305460a945074ab38172218450182bd156d294e99b82a305722aca430c0b901aa4d34a6186318c62109415180d523e22182527d19b11d92936062928490c344e4512834102c629d2318c861084a035405c86309493194c3ac90ae8c631d6439a908d05460e9439a8603144a2a14a19834103de403c8378a5b06961b645d1863114a1218621281a710c1290e294815f207928b604e918691230f5c96a89f090c30d04151816309fa1d640f2956114f110962129139017207943ac84fd11220d044308b0d0cea04ccaa68b1290c3109405c88910e6a47c489c945f10c1224605c80d5084a2244a5c8622912347c41a0873528be058c3ac9139072e224415a8a3e884b1cd48468424945313f4abd44258682109250bc1330cea0794329945701c240e2456c53520ee4b12212c0d5017210945e18bb928d22e7a212c0b90e6a1094a2f912310c3285c15a8afc884b02e40ba8861023e195c212486183b22ef43ac956a8c472ee40b1c7590c45035605c88ad1efe02e445682a50576218406a8a29161e0aec152894b1292058ca2d4a2985760a9405c88ad175a0aec15287570c462e9a456c861017247c406a4891969e0bdc57e48618172035439a8861211a509243ac5e904c5218605c80d5054a0aec4308baf1efe516c04082a505761d5c07980ad161e0e7417b8ba690c3069c06aca4706820af4152934d01aa44e450b8757147e188e27e81e50a660bdc08f90ff226209dc41e81ad0f32060a06ac4fd03ca0af41528a490c460d043ab82bd054a1cf4ab38a17237a290c29380d50a9d188e15282bd14924d3439a8603147a218423d83210c4641bc0f78a1690c30a9415e8a4909fa07943ab8a3d08f60354a85484d826a19cc32ac4fb0682553210ac74f0429109609486651b210cce08e812116310bee27d954c842b076427d811f0ca2465207ec6d7109902e63068741066602e406182fb042a2bdc07e8ad505662ab4040842501ee2b140f6832f28da2a5c1c8942d0a662ba210ac2fb0172030c199860d0e8203f410a8c0328461d84040865517b654a409980f703da2d1c8988c28902b103c22847958f2a09e41358ed28f2b3b441378f6a87db09bc701421581fa0bec05c83330e7a1d1c39a8215010201dc03e94ad06b60fb482c94170af215dc306873d102a02943ca8cc4902b391c13b8d488f2b00a416a849182d60dca1f6c5790e8241ec05280c301ea5494148886085f34ac4728421589fa1d6407e82fb0172030c199860d0e7a1d0410a842501ee03cca5c8355037207b404e8253049216e40ff889117922c6c1c593c125ee4f74a388bdd09222f6210ac0fd05f602e406183330af2053c3a0955f06b6488c5b982f916ba03dc07988610156029410a907a85f702e415b82bb07da0bec55791a915ad0bee1f680b9066618343a082fb2846195480587948f3f1cf439a8717089e1c623cac2bb05f60fb43a0860d066602e4a118655179602040618795283a2caa3cac1330eba0aec8988bf885f71cd405c937307da205439a937306421d7415b955b05f644e4584907300ca44bc5c342fb856e2e6417d8b8687db0fb4456900b0f29188e2fc875d073a4744a7188410d2e188a248c4910a7214723cac0b901860aec1f68795115a184c567847b056e2a8c0408abd0f3e0aec3ae81df10ea289e27b8ad090eb19d42a9883f10e21a8432b8ad08f3f5074547479587da1d7415d82b70172030c30984fd115a1e54310847b0f3e2f1404083350dea03dc43a81ed10862c9487f8bec8f2b22b41f6900b01720a1430980d3056e0aec1f688ad0f2a030c51342f7a26206b417b4a2783ca28b441e879909fa0d54880928503da2c5c1cb8b17145214cc5e340d5907a219c41f8871073203523cac1e5145a20fc43884fd0eba2db45aa90fd29de04cc3ca48ad87da02e439a9373102b46a41ab43ed85760adc05c83330c1a1d041f681a70caa2a8a3e7c531154d0fb605c83330c1a1d041f686558102109606180f701e606ecaa443ed81fa0adc309835b0f3e0d0472442f7823e443a07ec735211a02e206ac5f928b902e639a80b901aa03f41df94a881fb035405c873501fa283c15c83bf15a903f617b80d5066603f44459519066a205453282f9866a13f40f2875911620e2c3f5883681fb0bdc3ac80d501720ccc39a906f03de03f45288a25066a04cc8988a7481fb13f40f287590c26535c17c80fd0cea04cc880847d115903f65e7847d01f90be630994df23310bde06a80b906660bdc50782b505722ab4a1a8ad485ef0be4a00820b06820bda17cc735077d035605c8735056e0af406a94cf297e41bca1a81ef144e284452981330eba53048988a7681ab0af415d80b90e6a03541df8a0681ab035415e82bb0172184c17c940114ba292c23d833522010be606a94d701aa0adc3e740d5857a0aec06a92b5286a281a06ac2b70666184c301874101aa5004105834105f10356a1a8341084902e619986130e7a1cd419083ed01721954a548a6f15062f6c57b813322462d1c1cb811d01aa499c5f58c33078606e4861863f0e32148c61484f928c119561f6865506a920563ac8613050a180c15c81e928ee2b54a8a8a2d09fa20fcabb88148cab1d6405c83ed064219545078a5103ca13f433a813315b922c6099867528a5195605c83ed0642184c32a8ac515be) (q (ReplayFast.packedGroup 6 0x55fe2e79074aaf31d8c38a557787ea4a3a34ec757090255ac41f884110e2217c34e95738e5a18aaab5c1e90902154aab3c347227501ce32e8c6280e31a04272400180e6000403852278672489aab0cf4b1ea212dc78f4fe5855a3f92aadce1b2ab338b41168de6aaaf178c21d55558b621d2aaa8d2e10052447402a829a853b07e414e554d83ce523aa80c3d507a21162998c59326621802a69c3d507a215cc2b2860108a1517631e84989f6b517415c8fb4a8bb517452f500587164012a2ec2bb14e93ed6a698bf69bc7378c7da5459aa025174a2c54cda99a3c747a884c91b49552e2628f18aa93157c2b48600aa8f3c7479f84b31b49529e2f08600a33b050492c903f2922529a3bfc77f19210ed63af919d076954ee2c685690bc21f2c2eb54ff809a18742c0823529fd4d9e3ae81df26cd54661e99518aa6b0a4484e552d8eba1d4c60255298a6614945a1482583d62092419c525106540268d89008a83f17a4a0f55238d1a552a29ec6e10a7953a634694e8a92316d4a4852df82764b7a94cc6e9253148fe30d923ea2e7184c8b954a380ae528aa8dc42513b954662d6857caa2b1d642a7550da66a1a6434d8f5493cf54344f388f4aa1b13f427888ea884b13f421255079ac23992a80d459097a12fc6d554fd8f6a1faaa4ac9e513da121c4ed4d619ac252546a54b0d961a40faa7ad4051c4953be23d8c0d09fa2b6a2d2c5a50c29539e1fa9258a06b40d47d384bf094a376aa71cb270a522fd2a6fd0b108a53b9e7a88ee705d63692a6bc15721db45641d9509d80aa51827eacd4104e237926f1cfd50966378a84bd09728c13dce7b9909d21d9533e551912f16dd5336a668dab09863662a66c4c7098a3c7a153c2a705822ee29cbc75d272e541aa60c5af0435219643293c097fb13cc5fe5157a2ae2ba42758aeea2af13e4a8051498eba455c3144df99bf245225c6c4fd17194cde99b93c0a97f13cc5c5542b8eba50ac2a854b795e252b655384fd170d52a69568500a83f16bca0f549584ea09f4701486590ca4bdaa47d177266f219499b51d78112475aa45c4a909763f4aa3bc4c10972129c6eb546d9c2e38142588e0ca80f35149e5cd7902f638aa9d5d3ab005a012c9e54df9a80e523a6d9cb4f16de0abc5c24db18b163a9a6d7c8f109e6278a49ac8cf09e624d2686cdaf1b6612c46d84cf79bf2343467b822d19fd37e6a368237045637e2a36cde9045e393aa34c5890b0a3a92a30c5af04393deea3084c909663deaa30cf71096a3db2a2fc61b1a4151767a584c91b45516678f8f1b098236628a4ccfb2292379a7b9d0ed096a132478c4ebb9a02398c1178dea8d4716f43514d299ee63aec1178d28a8ab0cbc55f5453852218c2a18cd89028e392aa12c86b0062522a87ec1fd21f9508e2c585f4a19319248644fdd9c3a3f7471753f78bd218528cdc3351789465619a9194944f525427e8a268d471d6c35183baa333466c8cc53ef9bae12c46df4bcb95aa2f2c5944c4982be14a462453c18ebe0eea8cdd19b068e52da99bc75f0c51427684e8da0a2ab455431353359df23d1c34b8f4aa63b1d748ad530d83d61d842a9905b24fd4bde3af8624983f307c2798aeaa58b10b423952b58ebe18944329176a4f313f427b8424a4cf0294a7e5257a20a55fc861441b87a60f4420d523187a60f4420b5199a33223da912c5ad29e948769f781ad06c921de32884f70a624952351c8770d45486643b944ca40342449564207809e081a8f5c30d04a5427e3a784fd213d28a61a08a28a1df43bc2be4b9b87ea139a51ccb9b147146fe1c083831659286e1c6837914350ab699a8bf7055a2ee25cfc1eb0aa52e6e5cd82c5173d43f687e8028a193045424f4b9b97362f2251cca4b14722942533ca67263a300e1a383351495299e93c8a6697370ac45cd4bbf8ea64faa5cfc2ad173d28e61578a389753076408e943094832ea46018a4097532ea415882ad17f92ea65d482c5177d3f9651f8a5f055e29d2601ca61055e29ea5e0d1bf1fca300c1568bc09fcb3f9486451bf95063f94533406387f2018a8ded06f03760c728cdd4b7065e23628ccc9b7065a2602887c3550495440629a921ca1fb1d243a3810d29e142be0b794cca11b0c6c120831ea0ef1d6c1db503d8252045a7f5c4fd09e22bba7ecc4d908313f262d683fe9f8f18fc16d4f7f818a11ca76ccb2117c60e045944ed38182018a75fcac5065e2b52724d52926192fb602e80d497d73f1c310861f1fb12f760f581df03ca2a3a5ecced9050e3afa5e7c5e904d103be0dd80ee96ab157c5aa4bcb823e2fda5e1c6570ca62bb25d7d24120f52eb6aa2952297573fac4db834111c12c8e1bc838d071e2c8a5d1c1bb2af12d562b08614969716242fa418183ba0e34ac5920103012c861c68379164103563a4873d0e8e1cd406a4b258e921d1c045c08d01160752572c04101612186007801101a118c62f4826481ab432c11040b981aa02e439a8861211a540a212c4f115c9058e0dc921881ab109414f80d50172058ca2d86311729058e59284250542035405c8b4b18063dfc594816317ed2d2e0d38860964b46fc4304b0d828254fc18f4afd9cb609ac7054623838a0dda10ac3350429109643080b901aa188c58a8bc1084a5612311c0d501722f042128623068e2eaa56ec1bb24492ace36c838724ad) (ReplayFast.packedGroup 6 0x1a7e0c38a0b226a2a4c34ec39722d510960c38a0b226a2a4c57482bd235a2bb43b287bf0d3e2a9c2de87c322d6313c8aa838515b617c456586e30e2e55dc32684250d391f0e57487bf030e282c89a8a93235a2bb43b282bd013e148c2948ae72bfa1b842f8871a8f7f061c5058ae9226a2a4c182809f156a1eee8d98cd91596148c294927115cd1a7e34f85f1030e282c5749135152646b45768765072e45ac29185292bf22b9a34fc18714162ba489a8a930eae0af4182809f03b6445c8e98adb156a033c30994350536454c56081ff04aa19d41cb832904fe1eec3df87d30f120c240d880e6860b061c505848115d108e6371909a830f08e4575818704aa07c489a83a7060a030ca0b902b02522ba439a80b920de1a7c55383570b7a0c346bc8e2d1c321d1c383c2eb1c611a7e18281f1030e0954061902b0e6a41bca0b824120e50c168f8913515260e5c55a8ae9054a08e4575866517863c52141d549227908e634f8ae925962a9c89a8a930736061c12a81f1074e17e415b958506420d345608305110a1ef4141809d04722ad40619417209a015414c4239840208e2182cac106422a9c15b85f90ea244d4549839b2c16061c12a81f1074e4b74382926315961ca436a8ae70a8605cc1bb82c9209e58048d58ab504020c143ea87c3051a10b456d4239856e17e4441887d110a1ed43e087bd04720a34141806515b60274842418783e2061c1e291f115d619948f88aed0ca61c1c55a81f115d217e41528f571d9a17949404707a3e22bb40c381f1286a0f1457586650ca62a9cafd8ae8830f061c34fd1f115d9061eb058ae90ea22b040f8913515260e9c47388e9073a17e4b0282b7054a2a9c55a92cb01862bac05c867506520bd4329829b159607fc34f870711061f4c18481a9035a4da40c390af1459582e89a8535152558160f896052c131d9c1e156078ca63c52b02caeb0de2194c3328e30a67b161499e5369826204dc9b481d4a26b44d457596038ece448ab00c0c3282e40ac0ea8611293157fe2af856b0cd1424e1cc9092abfb445c8c18adaa2ab12048aa908ea26b1a4489c8aed03de1994329839915d23c5415e82a5141644d455a55fb856e38c217ac38305e9577e3b395deabf31b8438d47478e7a1d1c39a85a720d957de1a686830da14d8e15886070eba55ac2409362abeb1d74ab5848123b546ce0ed91b28a2b145424c4d0d9ef63432af9d0c925594b0e24392c2a42b078c90a55f18e82427418e522ba4560282af7c4532aae116a6d8c5851b6157b602b91f509ba0752acdc29b28b5562e2b485610bad53c62b685650bad4e9e2b785670bad0a760fd829ca61740fc8084cb7a4b25244a744cb1875604e4a788ca18d060c6a351c2c10d45327665883a9193a42c49858454993b32c465b8ca104de3272658cca119624c241358c9c90a313f43f58871105a1e441a381eb10561d64a8781352b2a30f48ac92ab0b060134428521d813a116a859c755057617e4acd83b4835f1d4c0d747cd8c66123a17ac32905961b6432990b30f9a0bd2859c7d10fb6487241ac53503be4952415d56b20b6562a391d27b02ce42cc9d3819e8e4306ec837450f8d02137a26ac7230e42121c26a850f106a20aaaf5c3ad0c221d2a942c1f1250945a60ef9168abaf14e4332417182e2575aadec0392b7957a63b386d0abcf410caf2d0c9207d578e0f883bcabc310b41fa9232abbf0d348a055dd8dd215f421c851ea7cf18ec31e93e6abb705cc3768372abb31a0427f90e8abab0fd4aea55d387aa574aae2c3d50b265712aebc16d0051575627084df03961d0423b55d3885e15f2ae8c47108e61d040e584e6a46711c4239873d2465573e0568452a35705cc8d555cd8a721462374c6e50dd215f2ae5c44701e557260628476a77b00449de55c78386138aae2c5e30af9570e40f8804a2a3028c8a8480f903a203a215c801085557060cc9234ab7f03b467255bd812200a2addc08f005120860368781104156e60858028a1df0f441f290eeab6f207c42955b58eca0efa215c5db085556ce016806cab631814299847b26cd56be29a839523494c8e3ae8550a0bb07ac82e487590ea4c8c3d94a4d83e22932ad6c65d0cbe182aa24c3ab0d061d2a7f3cfe7044138dea248e289b0336041758e36ab57190c16c55a9ab52277c32b89fcab53196432989dcab4f01ac67e55a58c8a19043a555a38d0a1d2c32284e69cd712b473555a189623a3aacfc6bd24214c862d5821ea543207c3fc50278c7618e43a54caf83b60e7404f81868dff1b5c29586fe995b0e4c806475b86f6403231ac373022e1bb43738498851b02f41464617995e32b40ea45078ec207ac1dd87eb10e219cc35287ef1086154c3ad8135204e0d1c339876103d60e7c23d86210c2e4e8c1dd87eb0fce1e44416884919c2543c96186350a0e03fc0269320a04f0d1c3b081eb25424aac310921490a31fac3f7882d1086543cac49349204e2142acec67f0cfa15f2acdc72b0e0145661a19158ab33181423f8628ab2b19cc27a86a4ab271a041fa9591a1d2072c23b558b858a4f028acc06b057e4aac8ac913a8eb704d4339875b07761fac3c8882d10e2338496184b50d41543e09a84f52a1d56163b39372aaff1724abf544f8dc21b7439d84ff18c6197ca2783fb20e955ae3ae956a98ab1d6419d8c551879))))) (q (q (q (ReplayFast.packedGroup 6 0x129425b8e8f0216362a13dc27b0fee37ec3b894108c3b0034202840908460f6c215ce7304f23952211c7f70ff21dc442b85c10b8e155c2cf86911bea37ec34a85fb1bfa1bc43324003801a108c6c685850c3a18846ae827b24420f6c00684231b1a18746ae827b0b0a188474884b7000635646fb8c8f20520a1c70840039b1a3a4425e84bf094a18746ae800d08461614310827b2442422c00194051a82357c6aa8d370b3e2b1c97585c11aa2140c215884ea80b363474884bf1aba323c13793031aed48863fb877104de17042cf8d41191e37926aec4230c3a18846c68585001a37ec2cf85c110aa1ff49ff8d5d191e385414390288c3b108c6c68e890b0a003430e8df10b3e170442a87fd04de382c64793ff1aa53a46205840917d6108c6c68e9b0b0a0034204827b1bea355c8148287191e383a720c5b10d020ffa6f7cc8f29a936362028e73080a09eca4e84051a9a323e0fd805707a600e4add49d9941e0c9c1a0833914a22a0c53286832bd1108e2058ea500ae0f4c13792b31c2600e44ec400d880a10242058223244238dca0295732bfa5814b05800d0845276604781fb0051108e30f840b00ae0f4c4ec947d00fa00a405292b284070ffc2b4843a801b007c07d801308161014ab98c8f006e501491095fd28d2102471b96052c02582c1ed87f7103a1ffc0fa861f0792088c02b808301a6120c22e915728d604ec155811509260f8c6118bd30402080c5dc800d0186108c14d93a11bdd323e20584052ae6501491095fd28d2102471b96052c160f6c3fa8823191e324430f822300ae0f4c6c6803b010657b4748960d0212390497a84cf22ad58366c689d9024e00a49699150abdb00ec1e9810b203227648ab81ed25a657b2b05c4a5097e3a449798d8cac0b08a4b00c40b244257f413c8deaabfb3a941148dfaa4771a0c18f42ab8d02138a153c2a7174e0aac5fb5221a47608a420582232bfa4884709826b1cc5488601c840b191e324402b83d303f64a1c04790ab005205ac910816b2bf20a6c861814f05aa429aafed23b0452102cafdcd5b04ee398aafcc29b029e55a291dcdeb081650142048e3704ee57e2910c1bd0186488491d86c0abf335042a4844f1bed56e68d58540a4931794924559981da020aab9cded045239c26f7ce81045237baaa8c2291ab54da60de829aa52f0f4c1fd813b252d4c2e2c29028a52f138c24a857ca503133c24652718b0a167c9a74e4f9bd208a4727525d8c7a5712568c18715a149269d4826301260a6a91dc44f033d478e9f695509d333a143108e98a3a708cc74c51cb88fa2b7a8dfd091208546e627a81352092543a8d9c0c3053544362798552a18f077c2948550a1571794662504da81e431c71743e38d1a0f8a76ed0ab27f12c8e1fa95c88fbf0e0c165925d0fbe4922579d30b21c520e641c85c2959b165c3344ac78c7a144c24f488d84160a6a443c52f110d21d613080c910e922162b085710cd11ef659191bf16391ca631e866886171fbc40b847f0c0a02dc8dc80b708fe1fbc3f6878910be039cacc809d0be2115a0a1caf706162bdc0a191f122190c2e15e8a10850315148f14189818652020a1caf7221a2bec3a98edd075a23dc47a91b31422030c0f8829b2056062414086d50db21b5c5668af304b6150c0b981d502862a640ef85350a9e03d407b8039202a2bc4575414380ba07c406183ad077a0dcc189810d06ae050c12091f720990a060f88afb0e520c2c1cc8edd018640ac12a87530a6a1c1444280f50f7a02741404189a36628440c4830b911a2a620c4c83d10ce20ec3ed883f0fa63b748d98a11018640ac12a8afb0ea614d48e5839b159a1ca4931870515e605cc0c4830a8e5317e457b430b9dba030c14d81ff03e20eb439486d715e6150c0ea813106162b1c91d8aaf056e2bda0c4cafb236628441cd8535107a1e648e98189013a447a8e9c83d10ce0bac9578af6a3670af457b51558c860b7a886c2bb15ad426e09494cc9dbb2bdc3098ae10e7a180c3ae847b0172426c57d910d0a4614d494b8a9902d2462496d8421142202dc234881910261e2c42d91ff0c52027437e81a11dba07bc56b510da1362bec05c8af70c262b8423d87350c06443489ac5f9229144360ef81eb1532448c56b509b81722bdc3098ae108f6180c886909b0be245240f481eb142247c456b509ba13649f454c510da1362a6439e873511ee23d4291871b0e32164c8538aeb27ce1494579509ba13614cc575509b83be02e457b861315c211ec3ae86032292154441e87990be21cf439a871b0a722bcc575815f0246443276ec61315c22bdc23d860303d6459ca478edd0be2148ca574edd95f614c45754ecd82821a34821831f04160d6a627d02502552f0e93d83730dce19a2516cec11dba0d7c77648e7818a18b41fa80ef082e11047bf48839c922bda3eac03b2b711efe3ab87eb0fda21c442f95730d491eee1d181330f491a7e25d84b91b55061e0c38ae8884b1ca41b24187830e282c89a8a93013e109455a84810f7510960c38a0b226a2a4c21291ad15d910962128aeb0ece44d454983a711ce23a434f85230a522b9c2a186e10f7e1c5432f865d214e1d2c340959d0f8710cca8f47bfa26a2a4c34f852915ce1b842a1818714160af404f842515d61d9c1d388e711d217c42fe85ff222e567456d86130e95) (ReplayFast.packedGroup 6 0x3962059421011a050c00680e5155a07943ca8b5d06420fa4032861d171613cc436461d811a050c00680e50f2a015c001840906a615140098083074e07c430e8b9527ca043ca3280eb200d1876348835681cb023420283e900ca020430e8a1715de2adc5298a0f07ea02d41a88adf15ee182423e81e90eb211ac9f588190a461e2c90e80e4942f18740408795011a050c001801f00260c8481b805713b20e9c1a88a41227207bc5e08a7b185a2f5c50b8c2e97830f4c1fa80d120f1290604689d906a2102404081430006007ca61914309fa401a51cc1211fc92766040934c8c3b02043ca808d06420fa4032861d06a2294c51c81e510da13bc7f2486d8cf604d482491a68c3b133c3ca808d02860c84205840524420fa4032861d15ee2b1433994a5234e1d64414886d000a1a9230ec4cf026a07948dc8bdb0cf6529430e4795811a050c001832108120fa40328e390f2a02041a5834f14822f0452991b903c607845324795881202340a180031c72003419083e900ca2ab43ca8b8b03ca27648dc8b949c730f8c5f5c115207d276609c868313b20c7c09a8115207e2e2a4ecc139064201941a6868316e60c7c3b082cf1c720de45b44795955a04e43ca8115207e52fa3cac31f07c61a0ca50414384825242046c9d9028602049a6840b0286092c105808d25d63dd2046c1430816092c10592a9011a51aa0a1c40902860fd43ca8af32022410c08a9491011a276481b805707a64244a00807d0052096c05c916e8f2b050c04689d90816102402b800d000653a4009808316be50147ba8b951cfe361a0a1c08d13b240dc205840900ae0f4c0a1800d0006092c009801f0f2a46bc2d883ff2496516a3cacb5f280a3dd4a504143811a2764205840902861e545f58e4b23a652ac5ca4795811a102ca1094a482870234205879504164aa49758f751fd653640a152eb811a276480552a9811a2764204900b1c951e56040808d13b210245e08a53148213d431bc3411c9502360468637010227647da4637a81e18dc2058409080a1b3c046807f0102508497581ff0efe4c6c81489d9206e015c1e9934d04164fb4014914323ea4aa43b1935307ea04ec9f28493282211440cb81d5051e108c3ca5411910a10ea9a9c5b521c611d48c1844528ba4302954c6cf03fe1dfc2da931b20521b44813868121c611d48c184450932430231bc08d00fe102c20492eb2052429481b805707a604a409591f5003e042c084810527ca32848719319019e1ecc8a985ef06e6099a046c9d925524bac80894910816102436781ff0efe40a402b8083018645bc04681ed196218da046d2eb2922015c04180c301194bae205824b081240a44ec959b0816276412580030026015c04180c328b50236046903783f20094001408d8812102c814808d206e4bac9a98409081640a404689d92b3550165f594791c954f9609d82aaa6a7102c204902913b20f4ca489011205617bca00826700fa47ec8098ca0a5d710242059029011a40dc4ec935325d54e7e36887630cd14d4e2da959aa5d7102420590290f662764acd805707fe10241e9901115e6410c08a8029255301f4a005037880a0f4c008801f000616d4a48903727da535481551738c7a127a814c7410e6a1b42046c40b08121b3c12581ff0efe16d498d89d9010207cc9a990a5080a0f4c814808d0ec6024436884370e821a0c3408475263140a6205824b0b6a4d4c20490a50d9e0f4c8148561110a1d8c36886830d024c648b990e2a44351a473985811ce1024632e865f0af9023600f92210122022c04684510a82148426e9342a443116c22a84350a8140a6205824b0b6a4d4c040807f0812101402b83d3005240a42be959d00e62ebc910931923064aa2814c3d300ae01fc205935300521024367824b13b20204202865f20524882954c5412286116a910c3d321c61a0480a84e3092615049f25029a14a0f4c1fa902908a240b42a0931902da404c290849d194140a636781ff0efe07cc236846f085a32c42a0931908b63a46360902a93b32764541c767077d27668148e910812102cada90ad284227645418c33073248824ecd2a913b251bc7255221a0523a44204840b25522bdc5a38c332986078408e809f29c250d4537922107ea5292954c24b255251ac72552a9a972082c1518341156d488620494b91c9540a674880572052000c0098082a05310242059011205240e63b395f6a0533a44814803920724aa491094bb05f1488619e82f8a073102ca10502980ae020a748c3a707a601f404081f126e61ccc39a87370eca1d9c74881f929224044061911f22de4fb4a798c8e9d2301f420583d3001a000c00f8025235e5084747c08100ca361c5ca8b9716ba079433a8133066a194c81c4e7f89f62e12211c423064e0c8c56a4e6d94ea2e1415f8bf69bfb0b0c1628b6e9b1b0fd481f845b08aa144ca644d5d8e6a45ba5e4c10f0c6f323c07a461da73e055a215c54108b5108e562833917910f266e184b91b7d09ee13282610bda0dca002c003001a1014204861d0856001413d93fe800b10ac21183df006e35740028e9b1b1e12940858e92800b00dc00283c9094a18dc0858d8b84f235fa6c3c081155918de6c393d71aa90f261e48df51aae36242cf810b021217047468e3d109e18dc3d585db088a39fa6aecd5d1b123a5c0858e6c9abb)) (q (ReplayFast.packedGroup 6 0x17c438c88e92bbe26a419c83d307ae4ab44ea8683004e088c7278723033e26449bd81c303920de418f94492236180c30989db137e0b0423d83b49c9f04d40f688b909e64562722c34d077d37be1a68683063606ec1e24dd38c8a12626c6d5271cbd361e808924a9b030d241a28ad89a7b0df443b4c8f991e36441748d7a991f0b9c1798e44985f1c44386874a985b110c3d94bfd8b26285a5ecc1f107892f5e95084829793398c1148dea96a3569424f4b0d8a6a077c8c74aefa98e393a006d5511a8100166c08e748007000ca2d800315de47c4a194003801a2bbc3b1800500061024205805707a6492c7208c6300e6164c3848b0d23e20f0c04181bd03820054af58a16961b000c204840b001a015c002924b2802030c5e4829a95df00145868aef16a250025e5c33929952f263a087350bbe40a47e486c90b2620641a94b518006030cafc4b0da8b62bbe00680050006102420583a70ece2c345a88aee97170f4c1fd933f05552bbea1995492bf22bbc8304b5196a2000a586c003161a2d46aa49384961b015c00181f1001a1d9c5868b8b074e2a745a84b8b8e8216c41ff80c523212d46001800d08121d9c20580e50d912c36001800d074e10243b3840b0a8a2bbe34086c90b26180454ec5df0bc21d2a006c005001a000c204805707a62a745868aef00fa4ff456e893b16a22e2c1d381f101ea33949698bc91c722f5a5e4c005001a2a745778b511d1d2e2e002800d153a2dcc1ad8a9d000a003403283e9172a2bbc55681e5068e46e45c58b5129d23a3a5a8c409000a00345778a9d00fa2c340328b51177f2f24a2d4b51955a07945ca893b07d20f4c0f8876526e603d4a5d835725a646e471c8b8a95df2c3454e8005001a10245568b95146613f45774b0d80ae00e4041800501d62f2ca2d8a9d000a0034204800301d62f2c94391f1172e2ab45ca8b51015a113c27e8b070a6a2f6254ec005177e2c3454e4bcb81720a6a514c39b14512a76002800d0812102c54e82a516a613f474c4bbfa8662f2c0028bbf0eca2f8e05c8bda977f0014925800d07d22efc5cc8b7f146e12046638813107651145584bbf800a492c00683e917c628d45378b7d0c0a02dc0f48bbf0a622e1a5f1c00524961024006800301720a5c2f286010b260af4a3e8a2f09ee194423d8fca97b74da41e14bd7aa920ffa5e5c005292e2f26a008b0d817246ca40cc3fb0f8b1a345864005800a500420587c500ae0014041803921ee000c2da908720224c6c20491390eca57dc5e48bcb2a5e20625e5c7650e1256d418a80b90e952f263b2830d077d1f1600290f70006102c3e28bcb0be23e0c15a8399155a07945e44bcb8be2283c54281e507322f26a3e81af8cb213e40d747c5857a0adc50087c5024251f25e0c5930e512e462408a22964b0a3c8f993a895df512c7424a418582297a50bd0a70afa179481541af8a6206ba439c4f729592066002940128d6001487b840910323624436cecf02462a5a40cd46b000a43dc2048a75030e2cec08e8dd301be34f223ac2d30c9500161e9805703f24c6c2da908700fa0204808949101860014046d1f503da075407a80a320250016094800500060204808807d0812102c02b808d08ea1a0c3ecc7630da111d602b840b0812000c03e8081000a0234a4890110b6a421c0fc83d3017245bc23a8029275205ac8fd90c288eb4044a4885b504b602649238475237e2bca046d011292207e41e987d90d9e02e48b7808d208640fc32481150052096c16e47d9a9220974072c5930c0102368b785b5210e07e41e990e308ea491c04c844723f600a480993fd0c690016001808129220974061901100ae16d4843931b03f2102420583d320fe50fc18a8005003e02348b793a902d607540f680e5025218d230ec5130a81039602b85b5210e0204a1f949101864c6c0028003003e0f4c205840903f2404418a825d011a45bc9d4816b03aa07b407681f1080a039212ec5df0bca45ba072c01f07ea404481f84932aae0c540fc92970b2603942a0845281cb318c1ad40058102404418a949100fa015c2da908703f2000c204840b07a600a412e808d22de4fb404c8475223e0012046c7350172053cab480910d9100162048081202240fca4883d300ae01f40fc80290b6a0c840619087263601948b7825b179207b400282b305761d84a7d8aac800b001415b875d299e2c0a002c3d316522b545f1838517962fdc00284f91b6900160149151024d000e02b80050c3a527c01c80830c3a51cca4f8c8f000a03941d6808d0812030c076800303fe16d4a1f887303aa043c0b58795a48e2bca30ec00501ca0eb404690370816102402b83d30c3a01f406180030b6a50fc3ca83f50c26491c3d99153013200a40b595bf223e401c95986210fb20acc5fe8ad48fb352fc6c3479581ca187406180030b6a0234002943f00fa40dc202805707a61e540148def22de46c40768b2484bb0974306916e8f2b001420480e50c3a030c0018af321c6015c2da9087011a4f3c1d68405021e03b48048d8d0bde1152001c0e5206e102402b800324960a6c3a08fc90c1a053c94b461d800a015c30e878b8072020a30ec40908160014a00808d200e4acc310861d0b6a4f3c1a6952b294a51bc1fa8b908c3b0394006924b02871f1c5194005811a0904202840b2842488400287d91d49) (q (ReplayFast.packedGroup 6 0x198c2de86531ea90bee450891b124e0c841a8891f119a19d43ab81e102660bec488492792361d7449395b51241249e4668133064e55bc488484da40e019c08d884d124e23344c090ac862b0c5410f49818aee159446c834d11f623dc3318399127f194c733493791f6424c4794927909a44e44664913919a577c46c484d91422134489898121ba24dc49f834d124d24fe3ee88fd00d60cf467f4937a272247a489c84d1142078429183d307ae249c95694352272244c47e8341026a13d403581570f2220fca8a4927a272240a426c8a10aee159449f86910cc63414329884d286a0e6478a82bd12f921361a0869121ba2134493835700d633fa426c74f03c20f4c1eb92ad1a5a01ac49b884d126534b632983991a5934161a081e11f960f4c1ea83d713a6261405b92ad286a27a486e8941026a13d403582b502ae46e4682879308be458a49fc93f130350d4481898121d707bc964493f9142437449f806b21d64a8447e493fa4ca23f449f92a1abbe249a932c2b519f51e8e09983a30f464992934c741052d497e3008454a49f23bc8d588dca47f0f441ea8454a43b0e74443520780ce046c45081750046005c058809f1f9646c46a951f38f46481a450c8c1114222740ef8fcb116e148c3ae847b0aa220f43cc921d11560e5c1eb83d5235622f40af81df0a4647ca90ec1df0a4605741c291f3830a22e408f8898a33f17e496e48a7914e4ab445d48a19f9622dc29183d507ae228445383a32c0623143ac86751182181423d91bf1076212436a9333117a1b5c29f88c8914307bc45083c5118922861e983d7255a22ec33984f10eb250d44508fcb116e0cfc460847b0b7a4e2c2a5411b80ce046c8cf91f3114e39163b38e44a3e723048cf91f31132228409983310ece1d748918899113a44c445c51f3a33e474e3b38351077d46fea228898a33f46fc45c88c50aee009c2b283d1002e0f5c333812b233d46fe45c857b8a66149444e88251179046e033857b0235393e3ac875d13e91f7e0f792ba8fbb07bc1e0457b8af644e48e9882503de15dc013801d0aca15b400b87dd043e0f1433091be8fbb008c96381c503de009c00b87dc8af747cc190864d2272474c4128027004615cc1e8801707a60f5cad48767069a403c095857b04ce4b1c14b81cb0e82139c72794cd1322275c4b989df0fbe27528f9d13903de41bc3b395a8a3a707bc89c92c92b5215dc2b2913903de4b243308825004e005c8dfc12b237e0f441eb90c1057a276a8dfc3d107aa0f5ca668f331ea23d0c28289d6a36311f424089caa31f0cd4a2b515192064ab448950878e620f0a83cc52913e1393e15a926898870f541eb9344925b181498e48958eca55d486148898a6a149c48b47d78a6a14c4488476b89fe132e340954489170f4c1eb86750ce625b495689ac883720944d843eb813a11521e3c27d04f247fa08dc02307a2005c1ea80b108a501a609186591111019e4598067057a26d2033ce4f136a3f2c4d388b3050a310c3ae81e900ca24b4302847f112a0f1c1e883d50fae1a442ea841b09d213fc2a9915b24be26b447089a9107e20ec42085f100ce01a441388130f0e217c66391ff0c560fac04e80870b02170c76e8459109e148c3b5811b0916132a3ebc9b70eba07a4302847f016e0f441e983d711c2511427e883b1082456c409878710be331c315923f0a02133c95694190fae25b2621cfcb134e26d44599079188626ea83cc8b3136a3f2c4d39037136211fc05b90789c9f3f2c4d389b50c0a22cc23f80b707a20f4c1619151210e26ec3a88e4f231e03a43c4886325ae18aa727c2231c9d469e1c492dca32340dc4d850879166088c72789b51f96269c23f80b7210d463e0f088e0a2a3088c86e5087858640dc4d8907983d203a43c38841211e412629289a8a06f0f541eb86e12b993fae29d88249f97184c7e54fe593121b5c8d589b0988702dc23f81e901d21e1c420908f1886474429189b1104a242a7e5c3d307aa033c23c4e99838606ec0cf4e4f91662384035892c904b05a492747a7876a24423a6c3d307aa180c3028479137d0ed672783b502d2275c0b38991038a1e9c4d48e990ec202743a68825137e11f415c837b234520961e983d508f2184c41289528f4f0ed40e280ad11721d340b389910742056c4ed848103d2027415e87a71eea061a3a6c3d307aa02d405b874c9d1f13f42798e8f13ba1a044ea4f7587a60f5c099813510a13a6605688b89d1f13a4279954513a91c7e067871e9cff3fdc8914e4f87a20f54229485192e64ab44ea474d937e1c7c4a943b5876a277c1cc874c8fbb04ac0cf474d876a277c92789d70a4e39821dac5770aca0f4c1ea83b513ba199c3ee86e30e321d3439a876513b626a41c582bb216e11c419d81eb106e22e418589be8fbb15dc01382dd0aca15dc1da866713ba009c00b83d307ae23a40958341033e075c0f781ed191e0b944d488b906aa41dc956885113a90ed692789d70aee009c00b83b512e60b6c93d8991059623a40958327033e07bc4d48379106e1f7482843b58aee009c72782dd0dc6009c00b812b0769393eaef89a907a60f5c95689d5004e005c474812b033e06ec7278ca1069e24ca1dac6830ec6068c01387190e360ed4499834f1cfe067c0dd831d1942082c9bd9287253539fe0e1816726f632821dac7630e36) (ReplayFast.packedGroup 6 0x181c314c9711f96251226ac4cb2ad620ec0f486751092181430384d500ce0cbc41544d587a60f541eb95d11299122e302860912b90fae4ee83d107aa27d472788ad13de14944cf884110be135424589610c52231466c83eb24c118a6245896109aa267c420885f10761f0445689ef13ea22cc72784cb0836273c7fa862923be17c42fc827304ea27f495b811b123d3fd62458961054a27d2245c99f1c9e27d445984d51082217c033848b057618a2245c9f5133e211c3f880670bf227f42458cc9123d122e29f848a89ab27d424084d4933f277445689ef0a4a393c4fa84cb2ad6152c26ac8c508f6106c4e7448b915a27d4265802307a2122cab588c508361352245c48b1082217c2f889f51166393c2b285730c02267c462841b139e11ec31482bb1359267e24082bd0c5122b64568feb123d22b681b89fd07ae0f548d5899f1c9e132c1e881df0712057488088ad07d717c41f54db988be36e26e8c753072644648a792629b730f441e98dc9096236e26e2c3d307aa0f5c6e58dd108be3712624c11d1891304e6098b9e9fe70794a1c4fe58fba01a27d3c75911d93e2e19095b49f0f1d949b94f859132106c4724bab86421f745d54e8f8c0e181446a8fcb11c926ee1e983d70ce626ea6fad5251c35377e0f495f49abb0e3c19d88369a5b04d46704d058aee15942b9856d07a60f5c339867511d64ab446c4cfd8186223243cc34710f12bbe1ea83d7249d25c61e983d712e24ab44e048a787a60f5c45341a787a60f5c09a8133034d28a63ac84cb07a60f5c3508c3d137719d40d3494587a60f5c4a292ad12ad26de1e983d70ce619d48a84835899620d492a81e5119926b689c8068935312a47d44989894636ea4c0c4bd1e3123de16282b100ce2352265c9ad09d226a42658989130223da4dac2c50562019c4ab49b19f96254a4d6c4eb1d1e23a24d4c5770aca15cc2b689d509f223aa4d3c0b308e5262627c8e8e930313dc474496d8c0e272a4a5c2b9013e40724a0d4851c5124e60e4874a85930b2401380171cbe04ac88449379c5208946fa49278d060c62485c06712a523f60b3836e91c3149c9c448b38c0e18144e78fcb12c1222682383e0909b1cec39886cc8ba3141498a42078b46081a2a8c3d107ae3e9c7d88ddf09663f4217dc73b0e2d069e4c292ad13d1039e577955a80d3039c03489bb00ce252c1d283d107aa106c4d380bd0aa217443c2890b03be23f417d8455135a02740d389a923e623823c2d03700460f4429f84d5815a57ba17dc5d105f620ec26a45d180d226ec01180e7083640dc4d883d10a4614a444495ee89ab238427981350aa201a44dd90371362153c26a89a885f7039c20d855100ce252c4d380bd074a0bec3bb455180d226ec81b89b101ce056c0af890b0a7e4b6a20dc3d307aa3dfa073c0691376106c62189b10aa202740338ff5136a252c45980b5004615cc0f4893719b2039c294878512161f0484c826504ae17422a8c41b0aa117468f689888aa326d403489bb188654044d885f12092174220dc8b3126e07a44da875d00ce252c29191db211d01a6426855100d2242c29185270835213642685f107a20f5449b8927116524de24089b48aa31d4c033894b127222cc05a81e90aa221043c38941013a24da4a0c84d0be248fa49cc84d0be20f441ea8927924e115249bcff301cd249e0348889815a242a426c84d136906d61c381b4909b15942b986f107a20f54034890b109a148c2e880ad24bd2136034890b104a26c429385d100d2242c1e883d52b9d1746033894b0c0e22cc7fa81e909024522245c3d107aa114217dc13511c1069e1e983d7255a25b409988e080d30bec03489b70e9e122c033894b074a0f541eb81df0a6a069c2a7883b1086212c9718fe485f7019c4a583d307aa180c3048471134d069e27e88e080d3077c3a983d507ae26a40d391ab131205741c486d900d1069e4d489b1034e1dac4d641a78a6a077c3a984eb220e48142a7406785f6019c42681a7121626ec1cd8fcb134e15942b983d307aa26d430085f91f0a3e1c22f8f8a834f46a40138017024a15dc2b2801d0186069c14d856d043e2f6433183d307ae4ab41ea893723560f4444485d109d240d4a8d4889911241e449045d1926e069c00e80c3053615b410f8bd9223e0274a7885650ae618041eb83d52356393c4a09421124e0e5c2e892b713dd17469ee9169127223bc0d6833f0ba125064fc89f511e628a448d493783e2008c2b982671aba0f0a426c06723e2464417d890b0a52077c4268fcb134e019c47ec5f107a20f4c4da860508f650ac8a485b928ce22860408418909b26a491f809d05f6242c29981df1f96269c1e883d508a214e44d8884d18821e6441e89b508f64c8a426c2fb072e242a17dc18900cd046e1e883d5015a14fc22c406780ce046c903884d05f623f429f856503de22842bb85730c0214ec4a08669057a148c1e883d7212624dc4ef81991ee525064fc893d13da276c1cc92c903d21b5c43b89f4926f07bc29182bd21262504964904d2b523c5247ec8a10aee14fc17e802705b6148c2bb85650cd2005c111802721ba24dc09595a685f7228448d8fcb121e11fc2bb82fd004e0b6c00e856d05f6087c47e82c3064a3bd447e8017004e15b446690dd024a01ac6fc906d19f9249e49088fd123615dc2b2891f29e2)))) (q (q (ReplayFast.packedGroup 6 0xfac25984630a460f441e983d508be32f46e4819908aa17c4230847b13d91186230850d090e122c4dd8759228a1b6a245c3d307ae1d3c37f887d109219d423d89e5255a25f21bec37d29a614ecad485770aca19841e883d71f5a0f541e98f9d08c7122c24383eb08c60c164e98971060a2392231c3d307aa0f5c20d95d108c622ea245c3d307aa0f5c4e2841b2ba222f4231c48129290df607e85770aca19841f583d107a60f541eb837d08c6122c26a8651124222442968fa91f36121c22f89e92ba2274a26ac3d107ae3ecc7d68505122e14dc448448b8aee159433081a907d60f444d189970ca214ac7d944638aee159433081a907d60f441e983d507ae46ac91989a3131a19447ce437d8aee159433083eb004e0f4400b83d706fa3eb43288921024e23ec08f8dba86fb15dc2b2866103520f441e983d507ae0df47ce8541235626341dbc41b074322ac240899a842b0f4c1ea83d7099e57444b889d3121e0854472437d81fa15dc2b2866103520fac013801707a60f541eb8651096a268c8d589f1090e27a4ae889d3024e36e207ec5770aca19841e883d501fa56a47d040fd8aee159433083d507ae0e84ad48fbf09560df429d85770aca19841ea95a907420f5c7df84ab06fa12cc6e7819907a63edc66584cb1f820f4422a85f107d60f4c1ea83d70a024ab4ae883b707d61d3c07e88d912f2079437f914f1fbd03f61f5874f035219d418288e515de118c07e86fe860b19d418243b7899623ec4c2875903ca46521d0c027002e0f541eb83a1096213240938dca874315dc2b28661004e005c1ea83d71f7e12cc0938dce86fb0f441ea83d71f3e3ef42588fc286cf1d642a5432f87a60f5c4c992ad12d10b7e39d871884d30d1435141a9876e1b6431483eb035224443eb8651070620d20d4c1a9104a0edc1f5826913ae149c1b382f512e509a641283eb076e15dc2b284d50cc20d7401380230ae61944298837d06ce019c16f82691ebe3b6c1af8f96860b0cd49a841a98a460fac1db874f0db20e84265853b06ce06a430c8973065e1d340338069137e254c304884b1086153c2a581e5060906a6291853b03520fac1db865109162acc682448b8a46122c328874f0db20e84424887d070e1c0a245c37d00ce0f4c1ea83d72ba2122c4b6894c86fb1b640f58d3c865f0df4197942c83530edc1f5836703521a4c17a897683530fac1db874f0db20e84265861913ae27544b9874d02c226fc0d487ef109618244a9806706fa200a1b3c3eb076e1d3c36c83a109960f4c1eb92ad0e5e18644eb89d502c21d344df81a90fc21fbc425860912a6019c1be8837068a0d9c190893304aa48b20d4c843105e1f942a7854b0a2206a422f84d68e9b132c7e5841b12a622e44ed956b0c0e4512397c3b707d619441e983d7255a0bf43a786d90d2627840b0838710ee1c0c0f5887d00ce1f6c8e089448d270edc1f58383106619cc328874f0db221dc38181e903d621f445e806725c6106c4ac860913890ede31484d507d60f4c1eb89df12420edc95689e910663fac4f843b7876e135431489210d260fac4dd89df07421d6439789f10a4a1b6c41d88490e9a274c7e587ba8e9b18244b2837b00cd0ede26a862912423fac1db472f89aa18a47f58920876f13544c2862912420fac4f8874d076e25943ad81610d2626ec1d0872f0fc647021dbc9bb1f96019c4e9832f10a21f9c1db81e311f5214634983a1109218144fc4803865e20da3ddc75b12c91b6e7ef81e511f51a4e1ea83d70daa1b6c99989f08c5313541f584cb0d26277c299875903be18a23adc60713f11d363ab89f88d2705d43eb869311d21a4c30c838907d61d3c36c815d07421d6c4a9806710f2252c3f388b91092030c3a689da8eb73dd40ec815d239a1f843ce8803195e1bce4df841b11711a4e1e8838907d619442bb856509aa19841eb802702ea005c0938db689ab40dc26a40d987a60f5c06c87bb22a118661f583d307ae214226ac3eb07a60f541eb8e4f09aa276c4f688330a4a2794956897d0c321a4c033895d0c1257444e5469389960cbc1bd942c8c330f4c1eb883313ca4ab44be86750db614941d084cb07aa293c424891b10763f7c0f495d10f0a230226ace4f099613544eb8619138a3f2c20d89591bbe22f230cc4cb0c32245c0ef85330c5343fc41e87992141186623d89ad0576132c5cf88470fe207ac3ad44d59c9e0fac26584d50c52106c34986050c0e26fc4a688330a4a019c4b8832f22324e8c41f86190de51a4e72783eb07a60f5c34988a110a319cc33a885091430e842658a4f122214fc1da46939c9e1354314869308f6106c36d83a107d6132c292854b107620f442487990f0a26dc0ef90a08f4b0f441e988a08d27106c1d083eb099626fc41989710cea293c3c2890e8c531b6c1d083eb07a60f541eb88b9106622ec45386750c52212441d91bf08f6574445b46298c0a181c45b8fcb114513560b086db07420fac26581e9090255ac41d84d50ce6312c31444d5899655ac41d83eb07a60f5c26a89d5255a25cc33a86299092181430389b1137d1356265956b1076149426a89b50c5219d442486050c0e27047e589568c53132cab5883b03d222b442493650d2620ac6ef806712891356265956b108e20ec0f483d307ae135445688490cda139c09887a5016a02dc31448ad8c0a) (q (ReplayFast.packedGroup 6 0xf4c5ec937305b61b1c35f8d83000a54746fc804d2679049e00b832e81fb132c7428017802e007424083b511720fac07e4017803a11ec1e983d51efe0ed407e89bf0a46149400b89c481fb00741e983d508f612047c2812701fa22e47bf89be824f270420d88ba81fb00743ae80e90996079409a8121270d005e1eb83d5188620941e99233235600742bb80270aca005c096866901fa11ec4df890f2486274a07ec5770aca19a400b8027025a0b74a21401d803a008c1da8157035203a44be89e513b623cc09b82c92afa01a44fc835101f9007601181570baa06a400e856d13b623cc093830500ce01a4110835104950c1646081a912fa0ed44f2813701d2132c7f487611f9646c4953412782ae02040934157835203a42658305127a0c244be83b513ca23cc09b81e502ae1e343e892cd040225741598066861306a44be893d060a03a426583b513ca23cc33d813725561e343c887d10fd60c24100895d108a019a1f5c5230af50c16032893d060a049e47984cb2462008c0f283b5035251c44ed841b01d2009c1e8801707a60f5c20c86bb0d8e3dec6868153024e1e443c2883f29da27e2182c8f300d623020d4c02303520d3c1a6946706090ede3b08c12874303a4265815702a60484499806b11710cbe07484cb2a2d0c1601181a9069a01a41e983d7255a23cc4f28135059303a426589db0242544489d41a987a60f5c95689e511e604d4164893d035203a426589db0ec2456489888c1123607b48c080230396030c88d8214859306a41e983d7255a03a426588f313ca078c09a830500ca02040ab88c10f220ae43f5913a8353008c034876700ce06a488d8721042906a60d485d5004506a6129802300d21d9c0d4868308261b2c2bb856501fa19a20d4c4cb01d20b247ad8577004e0b741e983d7255a132c0748f7707aa46aca4a40e981d20cbc0d440e98352008c2ea83d107a603a420c430580460f4c1e885d5083103a60328305113223cc0f484cb07a60f543ae956b11ee120442083a10f0e23944d380e8835306a418284cb11a22264479956b090207a447b875d108221fc42f88d51f9623941d08605246d06a60d48305066e23420d4c321035201a21dac76b00450e8605b847d229656221bec80123ad0d9e39e8718860b0ce4182432f804617543d243058642008c5418068842b1a0c18e41db8ea6153a0d4d585004503f6ada806880470fac01180fd068e085207ec3d707aa06a48d581db004607941f58759099603f448889b7060a2a6c7ef40fd83b603f4197853f0f4d0cbe0d480fd24f6132c2bb80270aca005c1e983d70cce04ac16d94a90aa106a60ed802303ca0fac07e81a9099626444838367206e265c2928fdf107e1e44a1b802301fa0fac19083471fc9076e1f58759004603f40d484cb03b6264487f9037107e265c416836722620cd4961832e86cf008c0d48133026a0cba0edc3d707aa46ac1f5802303b60d1c1b383eb00460d1c26589d70a520e44a1641db87ae0f548d583eb0eb2008c2658067042a0d9c0ed89d71eea254c52180b5017a1bca1b3c3eb0eb2008c26583d107a60f5c87f883f10e244c4897813100ca48c428084e70cda4b5c352421581fa3e2c034402380460fac10a85b90f4a23442de88f2842b23a41f5802301fa106c3c288cd03be40dc1828d050cae418a011c1a911ba03f410a80230ae647b4132806709960d9c44c82b917564e8a1b3c0fd042a14fc1da81a90a4a2bba10ac0fd206e085418289d70a522442182c5250a66245a10ac0fd206e0fac10a830509961d647ef90ff03d22272182c3eb0996275c7d38910842b23a41828215090e06a45774305907e21c41f5875901fa132c2bb85650ae615b41e983d70609085641f887101fa0fac26585770aca15cc2b683d307ae08543ac830591d6341495683050d420c84ada9198860b23a432b83ea842b133c28084cb07ae3a3207ec4cb07d603f410a83050a620d9c42387f1107e21c4ad481a90aee009c1ea83d71aba01a41be82db074225a48d5897924a639fc48143a18cea0ca4aa9437d87a60f5c95682150aee159433084cb004e005c280812b0aa10c16ad4821501fa06a41f584cb07aa0f5c4d191ab13e214941b3883f10e228a41a088fa842b06a41f583d507ae18644c889df23561d3c4eb86d703b608543a689be842b076c4ef83d707aa06a44c891ab13ae1b5c1f5874f0c3203f4265852706ce20ec42387f1109218244a98d5d00cd076e1cf83a5121503f60d483eb07aa0f5c07e86191322277c8d5874f13ae1b5c10a81db137d08567e5874d074a254a0edc47b13b503f61be82150966076c230830501fa15dc2b286610352009c00b83d307aa0f5c2a091ab076e263422f81271b9108560ed8461060a03f42bb85650cc206a41e983d507ae3ee422f8541235626347bf83a083b70c141f5865112420f5c1ea81a9134646ac4f8815f06fa13242588027002e076c0938dc483b724841e983d5042a274c4f48fcb1efe11cc4b288c901660e940ed88fb034e20c2230c30506fa15dc2b28661004e0f4400b83d708c2118c255812721e5118e013801707ae3f4c26281271bb51186013801707ae130c25884c9024e375a182d4d32b5203f42bb85650cc20fac26583d307aa0f5c2308fd11f72117c28084cf2ba20c12230c53b06fa03f42bb85650cc2) (ReplayFast.packedGroup 6 0x4dc0fd82a51fb90bd609b81fd0ace15d40fd835f06320e0c17a897b061623f44b386010bf20e1c12b8ed686170e0c17a835f063224042b380210aea07ec00a860101620e74a8342f585ea15e40fe856705ca2a0c33142f586be0d442b385790cc607f401281fb002a0bd4647812511fa0a7217ac35f07060d442b385790cc60bd409b830b056207f40fd83a111fa581c0fe924d13390e860128015024a399c329891d04ea23d2185c30b127e230a17ac8bf026e02d40fe81fb11e227cc0f082f51332009c47e836f13d624640ad852f07361e8a1c1c35f0632231c4c1838313ed0c660fe81f906960c621c1c8f923a627ec19a848128ad0d8e0f791ee86bf04dc2b3857503f64fec3008fdc86bb0d34493430b83fa07ec1c1839b115223f444d42ff8b7a18aa161c37f072e241214ec39906fe2682139c1fd03f20f8c2bc85670aea15bc49389e682eb1cd40de906e826f05d409b953707a60c2c23e88be826f0b0c0ba813703f207eca9b92e1052a227c3a08735117e06f444088a504e641bc9648321112e515c4614273915e0aec7124137858605d40fe81f903f64b8414a87410e7a07144408377026e24ec49482ff124904de0ba82c3026e09cc9708741110207ec0fc8295037a1cd41ae897b12d61d7483792c90642235c4bf94451076204c663829d06be0b0c0fc94191be10d7ea22883f10e213f461e813505d63fca14ec1fd05390d760ba813703fa4b8439e81fb03f20a540e2837706ba26cc17f898686bb07f4970873d03f607e414a81c506ee06f439a906f25920c840fe835d13e60bfc4ce435d83fa515c47888db05ff0b2c14ec2bd1dc509ce9708741110207ec0fc8295037a1cd41d089a5125e25bc83792c90642238ca2b89cc826f07a40698175074207e40fd876104e604dc162835d07aa49fc14e92e1052a1d0430180b311020bfc4b7435d82ea09cc09b82c503fa07ec771835f1d8904de1ae83af06160ed405b81e903f207ec97082950e82180c39e81c5039622044bd8137065a23c209bc761073e20dc82e91d90fde148c274881708d611a41f4842109ca147c4f189eb0cf604dc284427382ea09cc0fe81f903f64b8414a873d0c462662185c3a1139109ce3b081e9074207f4162827322ce49fc14e898b004e270c2948527121a49ec4e8429d8a460b14185427387420a744c581fb06c6445c1398e0a86c707ec1388e0a85ff0e8c0fe81f903f60b143af81e71dc63b14758836106c60bfc1809120858705d41d0953705860f4c45f847d13910b0e0fe817525c21cf40fd81f9052a07141bb8741110254dc1118015225a38941eb82c3115222941658e3a87af07f445f899912f60f5c47843eb91be13cc4d543d7859601ac69243d382ea0e8424083d287ab46948b383d388f622d21e8c9b9070e261a1dac9b306f6266214ec1fd03f60dbc1b881c50e7a0a721d0c0cf0c260a72197c5670aea18040fd9008851707ec70e81859a9609b47014175830a05d44a4895b057638720c2c175071625220bac17512860614145894703fa0b2c71a417591a606140ba828b128e15e40fe856703f207ec1f18955065e0c841a6895f0ce613d41d089630cc61b643a7944d10de219c3808e1704de38c21d0c8d303fa07e41f18955065e0d344af84f5064204d40c2828b128e00940fd8015227223fc092811d1aee35e4136915c865f07f40fc831986320c5c399872086131d442fc870082eb05d40c2c28b128e0e041c1818512c505d60ba89630ca6257c197835106110cbe0ba89630ca6257c145894703fa159c2ba81f9124e250c165895b0c0217e4721430992460a2c4a381fd069a250c16583091c3105d60ba8185a27223fa0bac8d3030a257c0ba828b128e07f40128015068204740928d7d1af60b2c6bc89430696248c184c2b712b506160c2811d11a506164a8828b128e0574469830903b214cc0c243098f2e1f6c3cd87d30516251c0ae8175004a0054469812506120c841a6894302660b2c2128306861307f40fc892712860c9c165811d1b590c163a8919e85930dbc0dc908706e10a2e0fe81fb11fa44144b188ff0736009400a88d3024a09d608e8d7e804f05cc01341b389fa29220d5c7590de906a62d58245219d069e1b9836f0bda4f320abc16711fa0dd4323873105b60d2c8a0412d83d611ec3028016824f13cc696411b8d561adc3a540fd8aae4f4a074ce290952389a06ccda30d3e3692034c7410e6a1b22033c67f0b6d009e0fe81fb0dda0dda011c5350e0900767368dfd148228c200bc75f22c1001600b801d099600143ae802703be2334011854b0a462094477852511d1008e002802703be06ac26580e9002e545c0348023003a019c46a8ddf11324b2c468883b0f82326c4894027800a007426580e9002e545c03388d51bbe2264152875d1d1e542c8ad883b107a17c42fc87c10f3223ec20d811b206e239446688ef23be0e5c13a8c40800b03f400b801d01d2132c093806700d20794a85883f107620f442088470f221f043cc885f0eba00140d881ad036604cc09a88ad128a0a946ef8fdb0516456c45381a704e609d42f88ba902360362002c4cb003a005c0f2950b01d2008ca1c8121000a4b2c00b801d1172476c4a9400583ca132c07480172872048408c91bb003a542c41f87910742446c069806500461d9c2bb802707a2))) (q (ReplayFast.packedGroup 6 0x103c61f8ccf01e231342208cc308be100465d40f183a607042a1809d02f60374078852514451cfe45885230e7e1cdc2a285430a8e1c5445a9557087e007c24d88b3115633742558cb8915712b445548b1914e22dc4589380916f14942a185330a622d1245ac8a7116622d445b88bb0a5b22e429688bc916f333425688b6917b150c2a38533166522ee22f88bb095a128c2558cbf19c6100465c48b799864d8445b48bb917612e426188b726c2335c65d8401196922ee66e90cd197d22e62a185470a4a2cca45ac8b5199e4d8466a88b7898e315a45ac4ad19a922ce45385230e7e1cdc4588719270122c645385430a6a4d5a457c5d50cc922b635d90d29157130c65a48a98d8e0d6a453c8a7115232cc45585310a4a1cdc0e0854307160f0c60048ab8382229c4548cb30e6e22ac293838b07862fea455c5430732309a454c8a70a46072496d8547115214942938c0f08fa29e2454c5430a8e22a423e8c14915329cc2988a80914f148c0e081c903421cfc39b871b089a31d429181c10392067c39f87370e32068438d9361088e22ac64088a7115a12ac45485430a8e4e0c60448ada6c2151466b86bb0a0122ae2a48c80915331f42828c84914f1cfc39b8119192e1c62452c5930ccd228e4518c56901b07ac40648a394fe3262450c04b009a317244fc49f0c7a1b7438c489d9faa37aa011c751073a17e4011489b8bfa17fc381489989e611ec9c74897802243ea448c039243d22064408ab509fa2eea440c4f709f22ae2439c873170e13e4557487d806e0f72246c0ff096612323ddc7bb0276138243dc69507b61fec3fb88590ee2407a43cc09f24dd21de370949a90df0f8c1aa48519bba3f846df484b885a115a315c75d0c5521260998135040d211608e8d9e906f163c334483599061b24419c58d0c0120c693c8af1183d017e02f9376905f173c2e4856e90571d748bd482582e61bb496a849d06e5203615d948e8573027c15c91a2825f05cc0974803813217bc13247e59cce0bac71a47e3819a00a23f0c63d29d6430a3ebc48103d245323eac04d01c2502c62f47d18b1e18f435e86668f77137c92c868505b51ea63d483f08f4f4b5422291aa8f4b1d0439a86ca89df048419c84ef026a54441d947a3814a03c23a3c63d09b216d403090e328ba05c43a345c780864bc2103d441040d17162e385550b8901be017806e8b5b16b4aaa4797901a4d2a3c2c33b24324b92002c005142d0236002808c8ed700145fe4091800a02423adc00524a11d3e00287d48e9b0014ade4747800a5772374c0050dd105c600281708e5f00148fb4721800a47d2383c0052afd1c16002944e8e070014ace4701800a46ba37fc0052b591bce00290fc8db7001493346d9800a42ba305c0050c151a8e002939c8d4300149694693800a414a33dc005214d19ce00291fa8cc3001489f4629800a417a311c00510f5186600290888c130014825457d800a41d22bdc005205d15de00290128ae7001480a407b800a01ea014c005005115be002857c8adb13e4a1b4565948e530a2a8ce0b04da354a2a5d3fd013514be002807d23c603d2295c7071c311456195850c8a230c9419e88d68a1b235c27989748a13078ca6b42c38586115226bc51d2bdd071e0e3893889ab07f40fc923a876b077c1da44cb818a30b2245c03507b9118e3a4874688c307ac415442589fe564a1b0c57906c10c2e2bc830a88371d845cf43d78c8a14521eac6e128fd01ce33e807287a71d84a9643d1800a0a1409b911c876b1d4c88043a3865222c21d0c3212a190d863438bae85ef1d6417b435f8eaa480a197c39b2af50c663a992bc86171a1c83d43058982522a180c1d9213d018e066806285eb454ca6e42c388b614ec21d42a19bce386c1158cfa853b3c2c2558f02804f009c1d0428ba7fa4b6a144c0c50f6505661008d12804f05640139139071607f40fd8027220a0dfc4c3415983fa07ec013910505860e82013c28902b2009c1af81370516095c185890485170d840fd8e0285130d8418c81370512095c0fd8361053a565c76142898ace15d43008137053a009c4c382a103f63f720acc027053a04dc0fd8289130e0a841808137053a009c1448987054205641b0835f1e1e14ec4ca81eb23890a260fd8361026e095c7014159804e0d8414e813703f605644848905054247920acc02706c20d7c14e813702b2261c8e687db10fa0c144d9415982b20d847304159826e0a840fd8fdd06c2113c145402783fa07ec1b78167004e0d7c0ac8535051105660fe81fb06de059c197809d026e0564150835f0eaa056c1b886d506c2407417a83018be23f7217ad1c703c6232a144c527122905661b081f9065e05646f5836103f6380c09b81fb050e3f720acc1fd03f60dbc0b3809d053a24241af8027135e14bc17a896b02b60dc436a8361026e0e940fc844f1eba3b5475e830105121d4c0ac436186be0a740fe81fb07260e741e888fd121104061b0810105990e8609b81f903f6387470182871bd50e0e40891d686bb07ac0f288de861714dc4c7429f83fa07e41ae429d853a159c2ba860106150a7614e85670aea180409b81fb12760a7c7ee42f583fa07e40fd837106de1ceca04429d8ace0bd40f8857903fa07ec96583c30e62198c1b8829d06be0c641d0435f8ace15d4300830b13ed0c66056828a8617) (q (ReplayFast.packedGroup 6 0x384c129824b0d361a5c31080790442383c70b908d08124df47038d7708be05f459a40759276578c03a9287232e516a49dc0750bca4a1c13b8933269a0efcada87670c0215942c685931ab61a5c6af407580ea24e6a198479abc6516a03ad04d011e09849e685692ac624cc13c8803127224f4af18075049211e401f893a88f309e4741904d076224fc060821100c211e473d8e8908be2fc45e28335159d24fe0138029044205ac16781a680eb023c13093cd004e00e403a86d91286069a49ed04d011e4f3413089391266009c49e893f228600e40b381a700f2250e12f900a927f24f4826808f04c24f342b48279192624cc01382491a1e24fc52981471b1e48d401f818d034e23dc12f88b6927f41340478279192606ec0de8889127524f6826808f04f224cc856923512770bb46c7493992722a0c9a64939a09a24cc2ea95e3004e094c07680eb00f6508446184229267391c135827904ee380472892871a9124be0848028844b391c1128231046637ac68081cf1cc51bf637b86fd1e2924a602895208e53165c3944927924e048409189fe924f282c08e8a209247354c6ac85491aad24861788e30923f1ba4484425f859e097c01441d182e214720dfc1bf03a203d228cc6e90a31220e7248ebf110524765f8832d17a124369588efe8ab7215c4024503a0122434858448f8ab6176424785030875246e2b984e0923302940144917886e00a248ac6150c85244e3a287390d9924461e583cf1e41243e2a88e24921b4b549bf490b8c860b6a484c5eb0875241e374851e920b05c421a809a9207386c1768d789203051c118942491ff04e408b48fba88a416cab3416f84b605bc8e7902a91f3194429b935a91ef017402c81d491eb0454324930491e716142ce92f9056e16fa478c05300ee014444448ef831a0752475c4e3027604aa474c03b0e95239647288e91bb6130c6dd48e9895612b46e148e5a7de3782471c6e30e31237e04a81d48317077419c818a91bb07bc89348db83aa1c843a546238b1a188ca5348d98d0213fc368414b8d1a05048ce8e3900521a840b781d481e303c40a5814d029235f20a5ccff029633b2078d4311a11017e078805e91af03c490f489181e222422d6c0f10b59046e078811a91ab03c4ad548d381e22c92468c0f1153923360788b50919703c4617408d81e20232464c0f1189d1abe07886ae918f03c48aa48c581e257aa461c0f11961230607895a2917f03c480b408b81e2022a45ec0f12b4922e60789026916f03c47f348b381e254ea458c0f12891169e07885a68c8703c432148ad81e24a72349c0f10d25043e078810e8cc303c433048a181e24782444c0f1208920e607890ca904303c482c47cb81e21f2a30cc0f10c311dfe078903a8af703c42bd474b81e240c23a1c0f120491cfe078874a83ab03c40ea46418642485c9118cfa8a8f13ac56945458a8a13e42798b808a8b2a9c2758aa88a0f117c02688210905134607881f90e121c3c2fe90cb0add12a62b58641063e42348c944298aae10a21f0c55b0ab210a400483f083a70d1c28341cf80aa09148c541c98d7619920e0c5630bad03c60e788ad10724f24644874318ce18fc458873f03a632143bf8c9101e2323464583e1023231c40788c8d0a8a07040e4854708964c4c9d78c4709a232040bc8b3087c332542c08c8527923224254922f18ea222401b83e1270a1fdc2af877124ea3204348861b0b7d22266428c79192a31d41998589006e222241ccc39107222b40e7854527aa322241cc8b1192222b43bf822f0e8603c46468c670e7e18fc08c8c8b1072160464a483999222284917854518ae01bc93c8838916322b40e787430d7a163c93a8c66915b3264638874301e232341798c6718ae04249d89303188d229e1219326914704249b741d3890a4d7c9b081d28efb007c13341cf839e31aa3a1cc7105ce1cfe0788c8d18ae4ec49eb8c468e6f28e452944f1941a13c450846178baa402a0e7c1cf0e7d09f601d93b6839f0c840e781190c2d073e1908743039e1cdc18d80f1191a315c08493a518e24c0c64a827d188d1cde19087370c2d1cfe64c82ef18e11cde8018c6705c231c230bcc6b27b6315a2a1c0ad269914b601d8124894315a48c9433389a21df20e9c5430a8a228c2508c8481e322cc39f93c901e21cfc0e9877f03fe1d0c0e7831d114e22dc09483270666315a078c73f03a61dfc0ff8743039e0c7445984e9192248bc29680f1114e15142a38cab0b0a140445b869102520f6c62b87f7066604743b88b2f0b8616fc3ae847b045e2ffa0e9c73f115a150c07888a70e6e070445e906f29c6185c0e948ab8b9a15ba30bc8b90baa22aa0e9c1d324221cfa0e9c8bd0e7e22c40e981cf0a8a07040e4865d117e0cec4188616917f03c4453939a917b1cfc2c786bd117222ac12192750e86073c18f873703822bd245cc2230e7e163c45c80f1114e1cdc0e0854320de538c19b8c6a9177163c908856b0bad22e635e86670e7e15ac83648b781e2229c9b548b58c36455a455c0f1114e150c455452d8a5a22ce6408549191122ae5828529170514b6869873f081e10343bf81ff01e2229c35f812918ae093c67b9427154d03c607884af114e04a462b40f18e7e4d7c45380f1196a131429640f18e7e4d7c45380f10a5b04a462c40f18e7e229c296935f27b2) (ReplayFast.packedGroup 6 0x51bc5a5837d1cbd049600594330baa159405c8075269a17342e9824304460e9c0808027128e061457e812504d6379467c804b01c2081c3b2857d089e17f438c8225917215ba103c1850c02113485d86752846385a092cd011bd6380c0708287148a280c23d84fd147a397c223840708e104060058075048e04941358279020208940f891f107861b0cac58283278d04960058075048e040411281f123e20f0c36182832b16503c73293cd07d904060058075048e50ca07cc8972505002e07c800b281e01d4a10812502c6040413582791c2a343c7528e8910064f340478261046a3a0c2b881a7040e0934a2d91f1172e02b4a06420781a60c3419a866b1cf6363c0178506820303e409281631746002ca10940f00ea009c6378e631a023994080826f1c064f3404782610ad2069c19a824d1bd6516c32a81f120d202ac72a83c300be097c200873328290496005942100ea4d34a19824d06a20d2c05c9319020209ac13c8e151a1e3a2473d880301c23a0c23893468203002c7318d011cca396c72b80e104de53fc7018489128903e6112800b281e508407c808101da000c1e187352b92040413582791c2a3a2473d8803040e3a0cafe89388203000c0059421281e399472d826f1c06200c103855117922dea07cc00b28420894a07803900ea009ca19822304820d441a580790aca03e413582791c2a3a946fd8e89279a023c13086c10ae207bc73f8721054619ac9888e7281f3002ca078e631cca37ac2c0826f03ea167c70185c110064f34360884f10a639642ec85610ae244e442b83cd0cc617ec3d5864f1ccd002e44e826d250e049457e8163001607c48f883c32a921cc43b38447089e113428f841f0cea106483484d9266203e41358e131c22385ca3686210df630aa07cce631cb2398472e86210a0a12ac611400b84da4a1c57e800b04d6384c3108125113a516c126854301561134052841900c216d449f8ed880172274a2d824d1cc6340411a826d250e2bf43108e03013a049406980750642150c226841f0cea1064274858500624fe498c94250bea0e1c3fa82fd061a002c024855901f238d408082cd2a26095c58a489d84da4a1c0928027010203b403b80eb00fa000c57e945b074e47c4aa480ad089e11340528447232619d40148743113a09ac7098e111bca35dc310817d04522c1a44ece631c06396472b8bc91275154672c845f1cad0e1e2c2934e84db57ec092826d01e506160c2826b04ee350a136c081000624cc0f891f107865524398873523261a5c9fe95c9017e4a0c2a8889d06ea18841148b6916f62e5c1c38e5b1a96395c136845f1c0625164018e588ceb39541358e048cab012c2cf8235006216144a24125a69a01d432a81250cea25441a5894c92a352445d941258caa049433ac24d28650496092827704d6350c9418019269a01d4a1989470696157c1104655a69a0494135807512a24a1ca198e131c16088c1a8834b048237942b287970547167c3108585261617041518855141e29443fe81e50eb204cc33a865507b5254613b826b1a864a0c00f88970696251c2b1859305b6357c1748d468f2f1134702412580ea398c09292871c064d3472d862128660d2c3cb824d129b4c645d9494b889a39523cbc2230482111c6f58e59050e4c2c72a84051cae1e5c65149498b0a504a092cd4b04da380c2f282632506007c0088075269a50cc1a589470ac6164c16d8e671c6a39fc09282eb1afd251e2f282632506007ca19939906a20d2c05c83a70eca242c44a4945a8f61704151940a9273117c5bd469783e203d219ac30d26310a96025859f18ed08964ec945a840f00e402a833480eb01d41038697127225141299197250e399468088031cb2034c1128e5b0c3e0a94203840d1cae39540188506928b1a5caf189338102516a34bc20700ea24cca19869704a6174c2ea934d215a56d49cc940f279a023c2b892351afe198c178c2f11ccd1a5ea19820700fe1a5c2e9934d215a56d43609399281d1a5ea19807900fe081c03a89331cc6092c19a940f269a0efcada8767273215942c986971ccd0cd69e6808f0ad224fc13042079272081c040825300ea34040698e0304da352c1378e65044a396c15284071cae01342238e5908be0cd41bec40d1ca90cd6018806d06fa1dea152c0751a02578c49989471cbd081e03a8e0304da352c1378e651272089449989450baa4d3405c8565215a0ef41df95b5037206f4398844f089a111c3d98e5b1cc2147c72a8e59152a0cd41038d0101c200c40a68e5f080e395c22f8507054a28f2103c1cf0826102c6f58e5f040e395a4a2c0751c0609b46a5826f1cca24e411289331cc6094c2238e59128a397c9a6869b077e1d9c2b24945881e102472a8e571cb624ee2c28c5f08be0df442744798c8615ba03ac93b08f201d42ea955c80eb11e449d95e304d601d413b8d4304f2385449983b1128a02e40408e0b1292101c70395c9088e382422f8ba5054a2fba4a4ccf91c1e251e0a69502928b11e4aae893a88f311e449d493d8b0a117c81083de927750cc111827704d601d46a182791c2a24cc9a690ad077a0efcada81b9037606f439987310e6a1d9caa4844f088e0dd42b28e0b0f66384428f8e09152a0cd449d893d19f2051c6bb8943a77a48d249ec40b039e104c7038de51c1e081e27a82069277)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec42678809194605dc6a843cda81e00342c681850bca1804111888b227243620dbc00904ee3504a07800d0b1a06142f2860100160a143b6901b19464d2c6a88223036d040e1d68102801b002413b8d53001a339c0708d5b0c42503c3d68599079a353432a8d408f5b339c6a98d5b1a9e106421f8d5108be4cbc3b9d5c309050f36005800904ee354c0068ce701c2356c11a8621281e16646a683cd08ba1dae5eb93f88d3307fc5198a7b04a6082c190912914a1166613b840107b3112449143cda1c6354c1ec841f09d213fc26c8d55028729d45198a0f14de12c4259820b03ca1d648ca8a50801b002413b83cd1a9e356c6a9940f00160a142cc8d4d0b0a050c6a0800d26961eb462f45999aa6103c6ab84490a9235620a1c055030a002c00482771ab60f346a7928f1aa6503c0a18585004e088c03f8c5f109e21543b687fd127a354404c95572162110c01481730dda4b541b984930939050e31081430c42002413b940f056a29b422f8d5121ee110c69b81a31ab205f4a9943cd801209dc0c2940f0016000c1118d5b1aa6188414284051a9a0f349858d40879b10240018d5b1aa618842f28027051e0a442da820b04820eb40818d490d9e52e2081c5930ed60df430040099a96396c06f8103001237aca07800b050a0f34680804b044e095cad98e550ef6100c21f876d1cae15449c643cda81e040c0c2800b0012396c6f5924b050a102c72b804f0b460f349a587b1101207721e6c2b70446352c06f940f020616340058009249606142f2860114da15440dbd0b108860f32081c0091bd62f24005924b1a96503c731859f050a396c31080df1292395449c93ab1a0100260db8d0100121a6472d8d4b005a036ca0781850016395c947804d020601b43bd87810eda20043ff81dd0aae15549ff8e55087e39642a8859883bb395c1f983f1099e05dc2a841039cae01341e58d4b005a036ca0781850bca163401385ab0ade002c14883ad04460adc1188e472066077432188bd118238d472e817703ee040c72c8551010e120c40f87728d33396ca0781850012002c148828f080e397c34c87b30a92110c7304699880e397ca0781850bca163401385ab0ade002c14883ad21c6188c30083ed05fa12241be824329a2399c34c8e4683bb163436190f8836f002412280030352104c6a58e5b01be002c9478185281e49640bb8551145e0adc53641778132555c8588443104900260058d4b281e24cc68080091caa00b406d8e63046a396c3108449087e398472c80498a0e395c20080478a92397a004cd011cc60a146368e5b0b0a00b406d82350c424ffca1285f50ffe1fdc0048049008e1e0c3e4877101420b1c2e281dd068e13f483b942d0fde05dc0db49339a96503c00589331caa398c72d862101be10fc8168939880a396c21f855114d924ce7318185281e002c6a58e5b0b0a0a1431080df27fe1ffc3fb87c90ee220742418933269217141638e570d220ebc001820b0482299c723493388ba088c11980031c8e154444b95572162110c0b986ed0a3a23d41b9489d8de60dca3e8c039048a438202ec08f1112064c02e86928eb742b421142a3804e00e48a182a30eb51e5e04790ab0bca0eb4013803900aa00a40b5837305aa04342b788d3041e56622a1c0270a8519ce05585ff00520b542b7464f8156113433990110831176604790ab0522030c1d68027007203b4297816b11a615dc0869499218655222b2c0b90d7a1e7a2a1d5f9053617fc05c867b0cba1e7a244c7030c310b36166876506a22f8a1f6c60119be15bc3b28280879b5004166876517b6118c471437d8e1e22e217ed401227a1f2cada42cd877a56d40de95f8854704240cf4287875a450ca0081ef1121081e2d581a9048a500489e834d2b6904968b794170203053c05c8075aad216bc037c0910f3d002e0928101001601d413681f107861b0c103940f050e09ac13c8e1510064f3404782611d0615c4ac58223048601ba143c207281e01d4005826d024a07c41e186c302023404732826f1c06200c9e6808f04c239642b8958b0446090c1a58deb0096340406981631cb6069c30f866b169635fc72a802f0806141c72b420780ea002c136812503e20f0c36191f101a604042c68283050e4e64111824304d633e46f2804b040d09b60928101001601d4a2d8223048617548cb82a3059a09ac13c8e1510064f3404782611d0615c4037cd0f1bf6012c0138e891746058c0d3826d1ce60104201840d1cf63b4c74d8ca30052202c084878100de363a166c2a31cca09bc701812528b6002c8cb93cd0bda200c04781011a0201d41218deb0096175405c822301a6396c144861f1696150c72a8403089615449058e612a52302a151c12528b6002c8cb928702020a1c1358cf901a601d43cb945b04864a1c6f2804b044600c403687810ffe113c2fa83dd1c22162c2558e170fa23832143c1250016465c94380750486088c06981011a0237ac70182871296095e0258031040b01b43bd878120361ffc102855510d50496005934d020201d4a198223048617541a58125281e095c13582791a1e38546fd93cd011e09840258571054639cc744826d81c209b2151c0410d8207bc73f8167089619ac0cf426d8bea162c9088ea884af049400594330baa159403a8243044604046808deb1cca012c72d80e10c3e) (ReplayFast.packedGroup 6 0x1fcc3698000829f28941c8839d070a29945428a5b2b6a229c44a400d84f23a240708ea5284208d49fc8a250ffe0e4400641039a02396c72a8d7f1cca03842c4861f1202289472381030b56090c453906d0fc9040e72d8d0101c239547318125046a047ca1240b98202002400583ad00ea4fb422680b9051e42ac0bb8447016240b4227816700ba067c0a781ef0206106420f90e309b2081a0bbc009007e053c00980b90bca002c1478075089a04040138447089e40b40bb81038bca002c147800900ea11341d680270b1a16ac311939902060bf438c820b0eca081c8278c8e840f43047da4177875a106420f85b521c6040c26c90c128fa3ed412983ed0ac64c14647414f9afe396c0808d0101c200240058075089a395405c85e5051e0eb4013844f1cc21314092858d0b56188c9cc810305fa399c121858b1202391a092ce5b1a020384731862114e902e6004800b00ea4fb4226810115fa40ac33a8447038a06f405c80b107a2113c0cf810b0a36053c1358e0919f238440928e0c829f340472c8e611cba049607084ab0a0a29ca05cc00b0012454c2268675020200fc05c826b19f2038401f8d77015e113c708817d098a288205cc4471c0635fc05c844f1cc102e672c84c510fa1fd440091d70ba2154472e90e309b2011a03ac027029e02e42ef80748203002401c800b004e0404a1e8125018601dc8da802902d608a2092c00900160404a1e924b024a09e4135828500de05dc7448dfb040e088c1198e73048a102c73d9419030a133c74185ef216210ec2228824848b3a94a10930a846710142208e7b1d06061622f81848453009c8da829b0e7a053c1b982d50cf5081e004800b287a450ca00913907323e0a0bbc00b001204941358279020250f40379143050a009c22385e521561134227854302ce06f40e580cb05260a1c151819f04463fdc86183731cfe1d3c45093990e763ed42bf858d063e092c1aa8691106a10240bb82072696168c3d8901b1012213c11485c31d0d08a66518c5f1d01081e6f68df7095637ca0bbce791cd212ac73b406f804e385414b814f0172177c308806e8203049413c80090072002c1d6802700aa05dc06180ed0102000c9478101011e17640148e891cf6043c0ee8e8308be081415d82b728422a945b6841303523a6c92c8e45171908165bd82b317de47c41cc8c188203002c0bb812504f209ac00480271c2a45bc12e810080df01bcab4417780aa049413c80090072002c1d681770d820a3c14887d10f160174107820b048242b4102942108463942102c0090d8242b40058027088e17948168103036e0ec421182bd14ba11eca5a41b79afa0bcc7294177824a09e413580090072002c0138e1515fa05dc8708e13041e082c12086211c0206dc9f6875b228506de3a08735029e02e42ef956901221b2a092c009024a39941378e03011e00e40058027036e081406180ed00ee46d414d802902d61cf444e4205836e37ac00481251cca09bc701808f1cb6002c1429143040a398c208840b0826395472b8e5f0b12081c11185d5048e4d2ca0c90ad0f6253443fe84ed07b5081e004914300160eb4a0092c703de071444842058c3e1604114859f0b824c2c4278e55203610149a58e56836f00240928e6504de380c0478e5b0c3e00e400583ad004e01541478029036e398c205841303521f449478e571cbe49642bb80ed18a6043c9bf8e5d0aa230420dbc0090072009c0928e6504de380c04780550052002c1478e5b0c3e0eb42c081b701a603b4040810f000639749478e57079e16740ee8e590aa2176c4e3848310361db440083e10f55077604785ef21621e9c21d41b780120494732826f1c06023c02a800b1cb6187c8a1878b041609043ad8e46824b396c004800b050a0494731840b1cae111c72c8551030a05dc6f541859946202c4028779103e4d2c15a82b7090505de2c680090072002c01385ab0c4601540d482450f2e4384061825d22de001430080a50aca0c2a092c1251cb618842dc8285179237ac985894a824b009c0bb825d0102176409241779cb600e4870824102ee0efc1de90ad0e6a06f47484177807243841208e4704161884211400d8f920b1a004d40f001a002400580c315ba03cc34b81850102104420584131b1a06dc13b8d4d0b1a030c2f280270c0205dc14d8bbf0e821cd4308867b01221b341a98d5f063e12f41689004836f4a3c0618e5b1caa395c2c685e5004e180437881771bd60a6c5df804f0b46184433d8691012207743178e67100e162c25e937482ef0eb414885ab091243e2006c00b001203cc04095fb018603d40f68697001a352c6a9862102ee0e441598b0682ef54146a5400d801203ccafd940f04ee396c0068e55081e397c22485491cc1003600480f30102000c13b8e570b3a396c310800b018603d40f686970b0a25249ff82b304661fdc56a8b290ee223cc17b8bf68013002413b940f001a05dc6a6840d07b105de00482771aa605dc67380e10062002413b800b050a06dc6a0804b044e08120dbd40f001a16340c285e50c02002413b800b075a009c14782910b56188c244810305fa357c111820b0486162ca128d492b6a300ca684177801a002413b800b0816104c6a7928f001209dc6ab8d53281e00342c681850bca002c3008207036e1fd43f98d37079a3504142934b2832)) (q (ReplayFast.packedGroup 6 0x6f41ee43e1aa3e12621eed4630ad222da1ecc26f0e7d0f3e20c841f09fe3f221e6c76311610ec641c821e86ef413c3dd435f898a239218ac8e5099243ca17ec5e10dce15ba140c2810d1215ba17bc5271ba10b362b88266857b0af4163cad109e62fca15ec4f90a8d06be0f281ae8577491c87142b783ca281a15ac0910f490ace8d083770dda1262151c47b14d50a5e08790be850f4a3c9bf42798c3a115213bc4bf098212ec7d9426f8d161a1c2b7426b94fa13c212bc1710a3d09163b18285026e1ab44628090846b17ac39f42338dc605da118c6ad0d721cfa114c0ab0051081e2ff8184840b492414b41a78bca15ba0c2c285026e0eb42f2829100b905f61aa81778d661b1439f414f812603420a1cfe11f1e13146da4125804e1b641ba4103a7a2214a080c7030d9501be0378d6a81b7023c03ac1a704c101be06f80db1a5501b62d9831480bb122430040498ec61c5a023c21f0e4215dc0ea400d838a06f40cf400b8e761cc4365400984660e4c1c88b3e8003002c0048001001a11342208101050a011c6808e651bd6396472d82270c3e061472b84031cc61604a3d40478896113414282791bf63a0c8118ea1030a040a006c001001a04040058285008e09e46808e551bd6012c11385a11695011e7398d0f1bf6089c12b80e11d110036000810100160a140068d011caa37ac72d80e1044e095a006c009089e002c000800d0be20404135806f0bca42ac2a181c5037a0a4c023819f009209342e6858d27320b34861953f040d0126a00953317b60e743b28f82808f150c0de90ab001a50f401f923507a21c8c08493991cfe16341269400801b030c2a14001801a034c0808009015602b40b18001089a11042258049081a017413c8e5b008e398202ec14f1d110126080942100ea340472d8e631cb2398411a806d20320174017804880db398472c806d1cb901d6a10810104f23a246878ea51d063a8411a8075203201740178507020739ec2a4812480eb3a847418e9300db146c282952918450006005800d020241cc06980750206050c02e806d1a02396c7328e550c3e16244808e47048622a472f8001029247e2036c00b020241cc06982791a1e39cc0368e9b0002052415982b715a901b6005800904f2034c0808d0f02ee3a2483980ad080e39ec036822305660adc1028b2908be05f41144143820601d4005800d020241cc00480a5015a02ac06980270286340472d8e651caa00c4845826f0c3e1fd43fb8e0310462074241845d0462105c72f806121c600a4267810b0212397471a84a525e908c622e84070aa240640ee414384f2343c739803102ee050c20b8e9b00c2438c01484cf021604247498e43094a1dd497a414384f2101c73d806d044608c44548e5080db013401885f500da15542c5877b1d521db435d83f3099e1402081c075001a034c08094210832107c910814300ba040c6808e5b1caa398c018886b046a1dac1c387f508ba156441190e3099e13642468e5c820701d40a1805d0012003405280270156040420c8061005203ec9109421001641cc0b180ad01a609e40818e891a1e39cc7528115006221ac11a876b1d260e1c3fa845d09661564411928121c5050e004800d014a009c055810108320184014841f09d201d49109421001641cc0b180ad01a60a1408481031a02399472a8e63006221ac11a83870ffe1fdc3fc94250aae166c3e4877110ae17ec163835f0b89040e910810100160a1413c8d0f1ce63a9443582350ffe1f240a182c721862c8203ac00d001604040618009015a058c013825d00ea40ac8558103025202e2119cbfb073a2c9a0a1d41b04460b1c1c983911691040e85580a5075a009c2c685ab0c464e6424490f906e6083433940b9888e40b48398163174602940558419083e0184871802909b213fc08b864f1fe2094a02ecd8b1b1d0106047805d2469003605c81010012002c1d6800d008209ac13c8e891c2a343c14786c100ba363c081844108963a0c7508233081a050a119c02f1d1203847529421046a29d428384bb1cf604962008e9a8207040405c804104f2343c00583ad001209ac70a828f001a1b0402e8d8f005e3a240708e73020605dc09282b700023a6c2038e7b009a17d403685550ef61e043b687ff07e20f7422f84c504533a0c2228ea082ef3a24816928f088a101c0a7cea10287152474d41258b561b0402e8d8f01c2023c53681251cf6117c74185ef216210ec22281dd02ce1bb474c81d506e607bca9f85d32801049620394871d35040e7398e891a1e038475294212442106420f82350faa1dac274869908ba136427f81431d25010600680b90202002400583ad004e340472d8e6501c209bc30f8e03051e1b0402e8d7f00820f94220844b14ea40b473084c7097629b42578e671cbe15443a38e5c80830404680800b075a002405c8e6504de380c147805d1afe00bc0478e5b0c3e03841428e550b12422c48087ff1c8e1f240208243206650040f79123115a1d9cac582668083395472d8d0101c2398c20f8125046a13a4262942d058d003605c81010012002c142800f007e0104057810304d609e47448e151a1e363c73980e1001a16ac0a782bb056e000474d84071cf601342fa858b02ee4a3c2bf8ea903ba18f487241779d1240b4741845f145e287c52e8243073a56d453840018292) (q (ReplayFast.packedGroup 6 0x264c4e9c3f513a320c4714499394de264c3e34983881652444c1902d139f0e8453749939c6e38b434a8e309307015c041803b0816114ca48907f205a29bc3e3895318e60bac4c98982939b0eac34188d0939714ac6bc49c98ad209748c949c78ec6040248bc7630e310f661d583d88acb1d8c2b247c99b0e4a3a0bccd7302f237722c4ceff1ac63bbc77a8efd1de2162430d87c891ff0c5c47f891686570cac407498d807a01544c68082938b3bfc77a861b1df9270e20595c886570af42a28343065627062758ac2854f0a9c6d949bf8d0201c45d68add112d26ee39d87310d9126e630d8e2e936f139426f813b158d26d635086969367225c041805127e9192e3a0873d0c96182a495c803201107062b581c0865b2a945ab832d16d9203e407892b178e0cc456849b1a80e1a7a49fce1f1c4e12cc6bc451587d6135428a89348973558425c8f1b09863d12163c763127d08fe2a282c722ae08fc0f594fd278112e625e84b91e3926be71b87c71e6903a60748d78935b2c1459d94f5135a38da34fcb3709e62a4a260c69f01b213047a849ad91322a4a4d5d3df09024e8c52f49a78ac618024d2c5451c5101b63b1805500da433c2da92e710421b2494786e30dc21c3420784532bde42c44c58896934710fc4ae49a190e638a24cfc7c7296e3cd21d0c3a1266a3bf434a8f00933b5714229499b975a20c44af4999966a11f45124389960e2e5c1c48b688f8f52cc3e384812965265e3058476932b19ec14d40339ace00cc6cc49938b7a51aa4c8c0351a89263e439946b0b7a29ba4c6cadd1f1a20c24c5d2e900aa4b9c061829881133c9c75b80891e711d3e3a78ede81133b2c0448f30930f004c86b4985a92216d417a42eb9e963b941758da293073d546d382eb1dd11876202861c92ff0d348de497d86ae25ee073887280834c5c020425f83f6097a478c01911e113462ff84d085730e4415c456d83ca15b2002c027000925e60008cd29153091c45443dd851e0f723d1c0bf0f451c16383870492ef000466849758002444a314c0270c5109fe000827e82df077c85440c7818e05ba471c76511c525ce03f807912e3009c01443b980020ee241cc1ff107125be5c5807092db059c5e1496b872642ca31ac16b0c692066162954c89eb206492c41d389ea074a4b4c68d2339259e0f58c549167177c4594965800238b24b1d02d2921258680795b8832f110c48f84d68323065c0c8889092bf3c8c7638f351e5a02247594955900e25522d0d043042e54fa068c0d103a90f2625b85a084ef257c13b83c892bf3ebc7d884c71b7925767108e231bce38940448dfe86673ae479483331e81168625e85a092b720c477c495985d238fa4abc337067a2b62327c31b2aca15da18bc64f03f20c5a2a5c0290d42152a1afc4af06be3eb24aacb8716de0d1c553495388122bca1a2c34506862b82380d5650e0125461a08bf8929b0cec19c8aea929704440ea480f901e2a9a495c34306562b02492c925064624aa4a4d1091cbd251e2b984e2862b43cc18a911111c90ed634087d885030a0439f438987120ed24a2ce1b19fe089c6f4493f8e061594384873e927b23dc10e40a9814602a4014493ba91238a249bc9371c9524e67fc89339dda24846cb4923804e02422abc13f0aad240637193a891e722e490848e1a9221062460c6e10e7d229e1a183b689534324254849e9143470c806489d9c8e398c11b8d0082970eac0a5422b800e31a41158c369073001c41c488b87c6524495644ef83c613ba1c2cbdf070a2c9a43ecec31e123ab478280891e0d05c60b8851a90d74afc5824855806a48ac245485386ea05ac48583708ffb1bb43fe484f875615dc01481d502220c7a41ac1332af9209675a8f371d923cbc0448f24903f2fcc5688bfb11c22fd240ec0ad230e0fca40dcae70a4e2bb2407cb6f065a2d62405cb8f09e62ac2404c5330a622c2a36dc641257103be36d80ee900f0cf419b833f15ad1ff685f85208a1304d428447f9875207523f9cfef1a311f967608ef51d563bcc0448ef08fab14945a247d18002379a3e4d3ff0b3a4e4a152c22f05491ef62af912a8f632f5c84547ad8906203c21345dd9d663c8c2ee8f2c8ee700047ee45dd9946117c3b940898bba022422f932b1945098e2f682628ed71dac3de479788be4cb440784828f1700045538aa322262a223c0caa306762aba3bdcab106822e623bcc00119f51dd6821900a8ed70e441ce838517c91d6e5d980f28e9f3c541758d968e8f0e2c1cb839916591cbe0008e2484e3000438b872f04e237fa397c0011a891c5e0008e1c8dd7000470d46d98002413470e46d38002387a34cc00118c119d60008e288ce700dc6bc407b81da01ea32ac5e30f65193e137831a8c47200c229461f84de0c7a30ed259106117d69f9929725bd176655184f316e1174637586e7105d17062c685588b67169c83645a38eae1a9203dc0eb0e8601ea2d0c2771bc1166e14882488b3330c429a85271685162e3a087350d9915fe622810e8aeb0b54014456797d6410a2b2c7030d91156646886008aaf028c39745558dda524a2a8c5932731151e2ff85fd04dd150e2ba85670c01141e5158327140113c621887b2836707940d944ed9d9e21b457444c98a021072246c34b04a51116126931908310fce0f6819c87db20e445b43dda62e) (ReplayFast.packedGroup 6 0x1b62101c41504064f0c28b85ac811338b44dc85bf0b3e379a036c41506b60d4c1d5806d011105d645c95c481af035c3bb40899c6e110c2a48e2a80db009c2da907f00da11b44e595c50d7222e2036c5b5004e2bcc92e89ca8017022420980011c4a002c03683212bc605d2283c9211af105d6005806d06420224204817507df1f1c19f8a8314dd05d6239817508e101b67128089081e1154005806d0d2e447c05f898e80db022420784551c3601b404484090016141c3e3406d930e0fbc044840f08a61afc85c8c3500160d343b384091c3e26441ef87f50eda14340368e1d13be14ae1798e308a1b42e470f83df0fea1db41d3850d13be14ac827896105ad1436410873d1216272a1f7c089081e114c204800b0a024c0426783ef0a0f11cc23881bd2a710fbe85c8a6f1c5a387c2de85bb13220f7c9ef87f50cae1db47958fa507dd0ec608482e482030ba471d400b80020224209800b2766022207acf73093a272a005c089081e143407a876307620c8440387a500160f3441085fd0bfe55644928100876303d4283850d0762022456e81bf00ee30d409481091c3625760f686b306a60c7c84b88cb05150ec670d85070112102428693fd28061afc70f899121720f7c3fa876d1c4a0d4c4e5830d13be38741c58cda81eb141c56e850d01120ec4190895d08123dfc61a8129021207b465080f501864b9c073832d1ff525764ae897d8b26275a4aec507011210247bf850d09fe0ec41908add1c4a1ff47b9849d19420cb4aac9549219d1ff64f093b48763141c28686eb06a60ec4044803b15ba135435981bf00ee30d40948109011a0c7c061870daa92464a1d8c5070a1a022427f81bf0dd61b1435f840915ba0d4c35984530e1a3dcc1eb849d063e0ec4138470d837e1b1435988d10c02158c229807d09fe01dc56e84d50d7e4ff4386801f0ffa045c18682cf2752401443e47fd822a272a386c6a1011a15043fe854ba00a3872283c50d0112102428387630a961c34403c71308a51c361908e250f4a002c3658471116219fc3e390cf2ab1152e044854b0d7e386a2a5c089275a389420484ff130e225c27484530a4614e424d8f7313ba26aa283c54b0e1a2f047128321275a022420487810f8e11cc238928f039657c421184810a0d1e0649f89e08e1b14340448409275a152c19084ff130e1e9471284710f8e27847b990bf0b5715c44d3454b8dd6261c044850d09fe4eb435f86c506a6273422985230812225c2748e250c02158c85f8f73135611c49479283213a2572286c47906b61baa23cc8070f020ce41a08b7487d70f341a94089800202221d8c0552a6a097645883b08113022436c4185826e135428a89350a1a08041a98eaa811309740c2859501122b742a5840500e23dfc20893fd037e0fac01384792b0e55a422483d509320a2c094940701d226b223cc185080a10442a58089037e165412e83eb00ce01742f2827087d707e44e4909d058e180212ec1850b2a022412e81bf0a961044013860100e619ec1634185800238a422a854b011206140ebc1f12c1106162d5854b0b920224229858d0be22b7438680710b72061430185df1cfa075cab48713057a162c190886522ad06160448add0a9616ac2dc870d00e217c41ae85c90b1a06fc0c285fd09110d7609b835d0a2a0fac6d7860710c906162a581850d0625f20c2c185011216ac2a585c915ba06fc23c897d86a616ac2a580890b1a1c3456e8071030a18042f2832b0fc911e62c68215063e1b0c459847892f7009c30c470d881616ae20a845508a6152c04493fd0b56132c8ba873d00d21c4c63994da8b5702242a58057030a01f42d5870d25fe15a40df84531f92232c2af8600865b108c23d832c8e1b114c56e82ab18e61b3c03486c918c646cc3b38353029607b44c945ab8e820a2472041858e1a073c2d5854b0b9e11540c282708e1b105402a81f90a96022456e81bf202252442da807d08161a0c061902d2786138c046870d03f206fc02a807d20225244061808d15ba102c81685b527861a0c2718bd908aa114c63986cf18c60c343a3874e8e1b042c296454b8002152c38687111c511c362a58e290c3a26322a5c45508a61c34044854b0cea10544bd911f00ae01f441881f112fa052e0a581fd07c525ee1ad897a8a97105402a81f901124044a4885b500fa447c81692ff06b6254c2b38ecd0052152c12d909081130004044490f941e11ec504408981121b62388c4110c3a25f2044c711080a00f444b89870822020c02a8051125202242ca803d0106014402a8411112e009c487860100e626544c7d28304e1243e01e808300aa10142f289a2811316540138089250626549f988311c6e267a044c089121e263c33a47118e2211524f1c5ed0bd208c24c1d39904e11c4671293ad1306105444b871093c30cdc19e8ad093bf366c6ce8ca31b251c46229870d0b1a114c34c89dd0e221aa435a87130ab12776238928f0c6209c2388d45927be3884711845f090229aa386c283227a1c3438889db8d32169a4c1c453130627662c9871313af221430049d58f8e2bcc07349839306015c041802b08a6225c4ea845d205a4a0c85c86d307be1fd44008e2323ae37fa4eac40b0d9e015c041803b130e39043648c630ece55241a993c3207e272c324939513271d1c70e49839c4a114c980840b1306)))) (q (q (ReplayFast.packedGroup 6 0x10ec367847f8b2611d60488600887711e44ad442ba80200cc3e38e1b067a0cdc5038ad508fe2b3a199c4791c350bae2a48efa846b275422d8ac71271065e01387c713aa039c2da925d0d9e273a046c765118100de001928f142500ce019803703e2582404640fbab0e22e2050c5e7046900ce0008987006e02341a6800b014211743e492e701f61afc207840909fe0bac216849b1ee6061c01990b91396387c16b83df11ba1fd43b68173023a366c9c68d9282e72cec2408a2081f700dc046834d01421f24973898700164eb407d86bd0816173c20890b9139600cc16b904f085e387c1ef87f50eda05cc7148333100635820b9c44311c6180207dc037011a0d3405087c9001602149d68037011a0d340508987004e1d9c1d3800b082a11b41fb890b085e10b44e582311172248c37795c51cfe10aa050c987112e00dc046834d0ece0e9c00584750d8e1afc20780fb186a10ec05093df004e272c716890b05ae0b6c827861b2b0e18440b98563032e38ba23ac037011a0d349d684750d7a102c20894591396061c9ef904f0f7622647144475801600dc0468767069a4eb44c3802708ea101401e843f010626fc02a89af256626e48ab4475882a015c72086c91f8e10de6bc8e1905ce3872046c001011a102c209835724b2104c4e84203a0da1d9438485a6811b00dc101808d02ef031434b408d930e080c046840906ae002c216850102821a340bb42eb930e00ec296808300a2539423b4203811a10241ab80370016080c3e3807d0a021a5c05f911f15ba0baa101c00b040600dc04683570a021a5c05f911f00fa2b7420482eb8d1a139c1758493022a10ec25083e285d7009c4da4203811a102420783570016261c2808a6f02821a342738203158e18f4452845a840738b42de93df0cae38c2046c08d1341025e1fa94b70ce902361ab8097011a274c04bc03706ae002c04b84150c3a10fc803409786ae015c04b807d223e07c4a48814b106238da04bce2914de51ac2de8e2c811b1054947803d0c3a38dc02a909d2b92020a01bc00106a60d6c01b8add09aa01f403b80970b9e102c341808c806f025c20588a908220d6c35e85b9006e0c8410187c7251e4eb4a2c8b4f16de2e145538a310c0e49cc0f182551ac2219204bc001012d080e0018a13251e1f1a04bc03706b60d4c3418321001601941758add00ee01f426a809722ea10c4aec8029040613a435f840f081257249478129213a0c7c08a82cf1ee62d9c5b78aa717020de4284420385d62b741ad80972bb200dc4d2409786b60bac1a980370016025c35f840f09fe4ed4101801f086a30d424d8f728407103c35f86c504060284094853b0515028605094cc812f0d6c175803706a62b7400580970d7210dc00f84351c5215148b982aa886f2b7426a807d00ee002c0148203134a0fce24982aa812f0d4c1ad82eb15ba135403e8077006e002c4dd806907e600a404c916f134a025c4b443f386b60bac56e8037134a01c41558405021651649da42eb86b600dc00589870f8e10b417586bf081e13fc9d6849b1ee609e2175c00b06b60d4c01b87c7004e0eac17586b907e649644d243f388da0fdc1fa88b92b8a151480342eb80d20bac20a8477007a4592175c057080a020c01d945904f32e142408a30806f00041ad80370b9e102c1a9868304f22b7403b807d09aa023604695c9251e4fc430581cf00520b4e169831e811b002c1ad835315ba135403e80770b921af4361868307560bac00f80bf086e0264046882f07e614b418689ca87e70eaca0b8915063d0bae2e485cf0d0600a4101891f086620bc24b847484f30d6c1a980371152261c35e8321186a102c92c84110b720194a2c823f847e38a201bc001006d080e48493a1116105de94784a909cd022696d8128806f00dc005843f0db1021621f892a80db007c161403780160d6c1a983ab00da03ec01b8add27fa02140448129186a07b400f8ce50585022635f90b90d2200cc04440fb8bce17ac0bb408586b601b435f8353006e2b7426a807d00ee13fc34183ab0d22002c0428129186a023408480c3063e25743864085a172034c22194cd139612746a28e1f09161fd43fd882310b2021401480fb1c6238ac71386330f9a149c32d4085810a4f2c42a40a18a263dca01bc35b00da13fc20486bf0d220d4c0058897275a00cc85c8037088602264e58e1f061a02241ef4037a17253344e5830d093a387c716891107be1fd47108e311af2379c713876d104616749c681f501fe18cc22e848f0f5500ce0198037006a34e2036c06d00fa2b7420a805706b60d4c341800b014230d4084810b02520c7c8ba895281430d4c1ad8add09aa4ff420a868301421ae4175845b04f20c7c286863f0d7210541d58029059e38e4101842d08da0fdc21782311246428c2b7427988b62b7426a93fd075641fca4880c3011a09e400f8431158e2bca13cc4d50052045c289945d07ea09e448493a107990bae26a86830756178c2c9896f05d60c7c31f95c52a3216b416394a685d716d487195c508da22e2050c35b0d220d4c85c94590142272c1868d451c3e122c044c7f70ee20222050d45906b60d4c26a80d308860fcc1758e371a8a387c01a848b0ffe1e0c28b8029010a501c05045179c7226c2175d07f05d61524773450d81324022036c41500ae002c041803b00da) (q (ReplayFast.packedGroup 6 0x7e418583a700061284076807709aa41bc7c3873309ba4b9c86781750abe15ac331893889bb000c07580ed00720294014810d0c9d135618583a70006128407580ed00ee0ccc2078405007213541ab430b80020c2a254cf351e8e3d2430d85dc86170d6c1858b5f1c350c2e1ad83150006128407580ed00ee0ccc207840500724964052830b052e12a226ac1f90626022c0ea8029022612a692c80d30882112c22688311e6a3d1c7a48f231e5a3cf47a2861b0bb6117c28287ac8943000419984a1081e000c01c808300a201540298897004e10148a181ef2246110445687331366266a250d4010666103c1ad80030072020c02a80e7088221cc49489ae866712a419984a106ae578a250c001094112a619983570952225c00190ad228512a6a0084a188f20ccc1ab8e1a893757cc280448b950a11f460c443b8a5635e2199c0010876122caf18332891710ec24583328877000421d447f8e8623a401380a88877009c001835b091603ac0768077013a10ec2bf835f08fd125e03b843a8917000c01c8027112e020c8a1857700a2448c0f788ad0e66511c84894a308ff20c42808e28887710ec001417581d603b41d6869302e910ee01c8918886b15cc271840909cd0436086894a886326e4a7a442b89ba136c20a43ef8c363bfa1afd03f08124ab21aec0ad000508b611687c6862b0eac5af8c9e85f300e40c6819311ad0bae0fc831311b50a663a287390da10a2e18a88e5098e0d7a11ac6e30b4d073e2798bb4837f2a7c1918aa2832f0cf45e541858b262344384860082ef36642558da082eb262ca0b4097a2fa4242042cfc70c7e01f6088810d0ff20b62036c8d90a8900de97c859f1d5d00ce301933680171d8c36540038e5e00040018405082200cc01b8175001605dcae484790e821cd4976400b82ea00dc56e81bf000600cc005806d223e0212036c41108f2065c02a840f07ca40a436790a504ba1d8c334856b0c7e32848674037800600f420284110066020c207805500a2039c71487110f8e40a423b40038006104c0008033006e01b40bb8e1b1506261c03e85072b6a199203ed0ad0a5901b6019803702ea578c01983ee806f000401b806d000600cc0ba8479037e2b749fe8ce503da002c204928f2b9204a42f3860f213a1e94af880e7124a10b421d809708b501b6001803702ea01b4019845b00fa30d4094801f021214fc1728885058501f623c87fd09fe2b7401985070d56073c196831b093a24fa036c47915ba4ff40df8033001613fc221819700da0a2c094406d83f2110c3fe807d00ee53342c9806d030a007c0e7832d042e0c2cae241cf867a0cdc567847b15a9065e26a8478830b009c0618029086a026424d916f282e19ec14c863f11fd05d60198e1a806f000c4c38033081210ac01b928f006a30d427f8691001605d42c4842d09361e0449f827882eb261c2048035186a009c2f18e1b0a0e01b404b860f00cd025e23f850680db4ba48c9856b09a2320a01ac4790dd5000e000800300662a0c0198003006a01b4205928f001624ac0e0840b004e1a8c23b81bd077901b601a8003001601b404b90390f9224aa04bc41513a600d2036c003001600d420a802707ee11b41d3803300da1d9c0ba86ce80db105402b8003001600d42378697010600ec1fa8033012e01b422188311e8a3c6c6d184c513c101b620a83f512b500d600180332bc6000c1d380330016009c44b89870f8e00d4205806d08b64eb449c8ac711761d9c354850f014220bc31f8def1c360c9419e89e11382401a036c0270bc6110c2c6955700da1d9c417870320de1b34372863d0372135a036c7c714de43e419f82eb126d00d63e389870066002c20a80e7032e43dc11a400380da00d4001928f28b500d617c848b00da031456e862d037e4ff467281ed01a600cc005843106ba10bc216845b006a102c2e4928f0876073c0c29006806b117420a803507ee10ec28a8e28887702442a040359dde358c77f8efd006a186c3d84431891601b40628add0c5a00cc21d42f9891601f403b81bf15ba4ff40368ce503da00cc00582f90006009cae484150d461d0439a860f038210c4366925d005218fc81e42f98016178c245806d037e00cc17c835d0b26180423ac5930cba009c417860b058d0d76367858b13850be623c849680db00042458add037e00cc005807700fa12841ae82f908b611d420585cf0b9201c403686b50d520284284900680db002c1ae806d0bde4022036c48b006601f41ae82f9095204ac03681288a1314542b7832b2012026418544a9a8b21ff223ac4150d9e39043ec847515e6135223acac70a26007ca08435d8916128403b8add0066002c2f885e3092e110c25485b9081616342e480710a1211d41ae86748a1312e43fe44a9882a1b3c72087d90952438c26ac0e7042a0cb2254cbc10555125e24b8ef8894300cc00584791df2243424bc44305d5122e019842b006e122c24b840b251e401c70d84790b92173c013800b085e116c381856f275a24e431f89b72b020caa24bc48b085600dc019841507ea125c7148545066e0af224bcef91dfa22d477f448f9df23bbc25f8d94891710ac019848b0016178c013858d006e386c23c85c908ea00dc2058e1b08f2261c44b80271226162c23b81c5037a1984283448b801600cc2158037082a0fdc1fa85e3004e) (ReplayFast.packedGroup 6 0xe9c28688cf155a11f432e87dd0a27024430c8aa715120f4c301853326cd11f6115850d155a0e9c19286b50d52173c558855908f9143628685118fba04a4078450d845651941d383250d52173c35a855909f208ac284cb8908fb0e642fc8f6a864b08ac19287670a0d0f4e240847b14022a94217829e864b244c2c585c90b9e16e411583d3119e2ab45518761071607ac1928ab108fa18621e9c22b07a61d8c283c6cd08fb1a042a243d38456079427c94650b162dbc1e980010b720e2c0968325101610945bf4325800244ec3f6885f0fd2219c2fc849f10ca1524914422b845619d214fc60b051108ae37586410a0e1aa42e485cf0b7208ac1d386eb00020c9419e829f0a222b1423e865d0fba186430589e1151a56c455f447d958a1d9c1d380010ab21424564429f8dd60cf4283822b074e0004139829f0fba27840948def093a03a214fc29f0d52173c3b383a7000215642868def0c7e19ec305851315f22adc56f80bd2b0a283c0f4847d10f241bc0f78a968a2b23dc8c545138b721d9c000851315762b8c3ae847b20ca216c3e0828d03fe25fa289c0010a1114361d385cf053e172426e450784561d9c375884d0b161b343b388b10a2219f44178325067a2b1428387dd151a0e5cac28a0522d6148c2fe95788a0f0c943b388b1067a2b145649585140a46b43ef8a8c84571bac320850704561bac19b8325067a2af413982bc8a1317e471745078b1621343758001066e0c9419e8abd079a255c1cc8e1c8a0b000489d87e910ce0e4c4b58549255d09ce2e7827329d232dc8218567207e16849bd860d0ba21dfa26ec6b50d52186445c883689ab450454444a180020e2c873430987320c244bb449f800217e431343098e560c2224bc0011df112462488327258112465ae85f916c1123e0619462891700045588aad154a2a8c2fc81eb0c0a4ad223fc11106e910c672f82ef1d39104e08682dc87df0b6c82793e48793182c238435d890228d2195c5330a621f5218acfe1062a12ec4c443159fc226a4428414382863e0203bc077103509de1e4827680ef13cc03b42f9a51e57ba11fc02704b600a42bb8634845b122c23d848114e106a627f807080bb16342e4805c832311ec49641758c0e1814588416ba0fa308209cc4f31835043e387870907b1039e3098fc881070fdcae940779842149c60d4053a05a438a028c3ef1df9001e48784812395000e34c8027000e014400184110072014c0dd80ed112e020c8a1816b00020be40c8805500ee1af410a84d480ef000c02980ed00a2225c8a180390106015417c8007000205ac2058413037601c420885b900ca516411f8321042a203a029c00700a2000c20584130072039c03b86b50d7a1aa48378053092e007c08688c3175a06a40008139021e111c3b94139803e4fd42e88490821f1f94195895e80a7001c02880770d6a1af483786a90006104401c88970106450c00082f90322014c02a831d09a901de00180e70072043c03b8139014a00a4086814b8002272a087c00301ce001c2098051082200e444b8083228605ac00082f900a622b4a2c854a80a3001c00181c100a2043c07688972286000417c81ef24220d6c49c410f800e07049088001000600e400393a7021e029402880e700ee00a408687431395043e003800300a2070420584130072225c4c380832286000446b805302d2127c27089d081cf0714075889080a30e9c1d683ab28b60d6418a40078006001c0ba80ed2c12000402840578d06213a028c175021e015c202840f00a2039c4d286cf0d02143c3ec872880a3015c2078007000603b403b810f00720d4c0a5844d1c5201444b24057800e01dc001809d00ae311409cc0eb01da11fa02bc22d02ea001c00180eb01da01dc087803901ce015c09c84e9014a25c44618e1b032e1e2a09cc10f045a039c20a8e2502722692116c175000e000c07580ed00ee043c01c83530d060294013884e82970f8c0a58e3903fa50f40144139a9d20fd49da832d091d015e1ae800680a315142189156800f000c01c808300a2015c087817502d6500409c840f094213744788749000e329c64f8ca508ee08b226ec0030072020c029821502d6500444b9143013a31140c884d59c36387c4078d790953131471544a182ea05ac09c83530d7e000c01c808300a205aca00889700a60eac444843b88763872199cb6f04f20eda0b5c8970006580c8a14139800605d401c80832802015c0298071082a113471491570e5e26e4716410f82ea000c01c8055010603b4b04800102ea000c01c8055010603ac07692e903f2043c20784ff081204e4973898b219e4a3c047855f0ad215ac0148267052e04340b587a703ba02b4175845121861502175d0c3273104e609c8003007201542504139800600e402a808301d603b497486bf06a60c3417589ca821f05d4001803900aa020c07580ed25d204e420a83330d9e40a4852859704ba1d8c25492e7131614bc9cc810f27ca38a419589c522ad12a60ba80550666000c01c84a1810603ac07681f911862462199c00300720154041817502720d4c20a9259089a38a415e915707160c2e7cc872e827303ac076805525d200e4808949106160c4c09c90290a5d0c2ea4881f901160754014816b02261e520bac001066605d420780030942034c2028441089a1c4425441758002))) (q (ReplayFast.packedGroup 6 0x1b9e9de9019128d13c601480c909e1198e3318a64894f129c4c0406780ce25ea286d46b0f16289a040c08100050b2616483750dce0b6a17cc40705f101be037850c8bdf17bc1ab4227844e341a3d8c1bb09cd1eb6332852a8f571404a9183548f4f17441b945b38e121c3c2d94795806221a23c5c1eb266d0b4613782d12812430a3c1cea7267634423c0c41f09d21064332850107ea13643e38a6f045a55c428bc173133216f428b477d95fe2c14585883515110cbe1978a008ef720244354097a55a025c24d474fa1c6093239cc7c721c637e2388cb990a6a2c221b8c3711ee51c3678c8f1f095a3c72029c05308311bbe08783588dd3551c257954a8dcb387470c82e91c611b46126834f263103ee07d866686f30de458046cb88e611c406694608d9343149ae856b120d034647b831301a11a5e1a7868e8d27068ca6680090e9d03c678b8f391a3603c4758468f90de1402169c20b05a519f6105824c8cd308841a7821c833707140de819a85a749a41694629849a0d3c45b44a389463c621e8c24d06b50db69dd812b0aee042418f42d38c520a540e582d307a1071e187831106da071c0ea466388f6120452e4661845a194c537417582ea4c72064c0c90fc5191e16891048c8b0bcc9bc810086cf1cd41b342df8e660b7a0a1c3150285190623d8a1e8c3b181c3028b4c8c2b14842714611897a21a2080c1011cb515fe2bf903e8bdf14041f1857f255916a62d4841e8bd7169c89e45e7a4b619ac323929a86db07541b684128bbb15dc18f45d989b20f4a2dfc2d9029516ee3708dd28acf16ec2b385be8b5344f42d484168b7f39ac73a45bb9d46568473745898e6616222d0d03f10610dc69aa90c906e20dbc32294ea8b3b0edc5b745898e761d04140457fa1924d54848452d8a5a39822b3c4c309563a52297c52f05b2561c46a452f86ea214c0e29587064904060808e8a8a5b2564751452b9cbe3a741748e3c8a431cec3a08745050101f603e82da868b16b42b742f39cb63a2c1798d84867f0d145f88349067d08de11b8e9e8a2f378c7d58dd909623702289c5ed06d61df446345118dd2148206fc0df06760c8c5ea432980020c2206fcbc706522fe2037c06f01be0384675450d9aca3c2406e8d168a13024c46f45078026451a282c109117d1376575833b15a113561c99294893f1d54450432f946e0cbc50a44919e2a3c4c37b8f0e891707a40ed43df87320e2c5bb438788de114207ec3df01fa0e1a23ec1e903be27fa218c32315850f4e45e8498867f0d14567433d8896107a192c10d05b50c662188e4a86133fe470e42f78e7e169c30a42a18156246214cc2a1285e2512139c26f063908ae39f85ad0d1d07360dd83c0837f49b401441af87ce02ac0224197857652420a6c96321c5048e0008cac80db048c036814d0dd60cf419f8af6829b01b409186eb067a11e40a687dd1f0e0cfc54c8397142245ac29989e0829b01b409186eb067a0cfc57d85f900021b6c1418e2e824701b40a694bd00da053423c8123032e2abc0d787dd15120e5c72f41af8ef60e642fc86531f264cc47c8419780da053423c81230682065c3ee8b09072e04740948db4832f0d043bd83990bf206bc5c3414d892e048e036887281e3167c76e406d80da03c48529029045605340df83cd032e1f7409481cd154e2a241cb81231b6907361e68511032d06fe0a6806d01e21b3c11581cd04e62ab45518ab10bf2128417b85230a6a2aac0df93e7151109ce19c8b7316ee17e41cc8272839b03c4367829920521d9c45c81bf959a107a0a6c0011df201b611580f10d9e01b432681bf029a07345568aa315620e2c1dc87e90fda219c42f92af0a920c220e6c33909f22dba036c76300d906fe07886cf0c9a08ac0df85050456519427c80f1045614244be86ce837f03c4115814d8ece01b2078c1cd029a321c2e485cf045603c40cb86832aca06fc35a83250cba186404886a306310c96643855907a6000419c8b73064a2dda0dfc1cd029a10c20cbc197037d0f4e5518ab10f9e1282139c1af16dd03c60e6814d190e00042e485cf0b7208ac21886a904e61f7409480f1119e2ab45448aa70c3256c437f8aa484e708ac0a681cd04e610c2192c5f91e9109ce64386a90b9e1d9c2ac85c904e6559426e86a92aca321c2e787670ab237bc31f882f063317a44a0427389223a6a0e6c497029b08ac0e68319029a09cc5518323153e0eac1e94273832e0ce41d582730bb105362dc884d0b160534551832307162a7c1e6848b29ce15120a6c197029a0ce42ec8b7329ce2db423d8d0686331d9c1d381cd000217242e785b904560c643ee85070d5219742a2946504e60c944678512864b0c9c27c8b5886331d9c1d381cd0b9e16e411583250c9a1aa42ac847d155a2ac42a28319090211ec50088e715490c662fc831909a911f60a683d30922343a1e9c2730a890c963b3884d0b161b34458867d0d0224d4405870307320c9455683d3093e218c42e884310ce47449498a8925322aaa192c32709e62d6a0e6c325000216e4115847d0a1a1514a3281cd09f2233c551812d154a1bfc21241cd8b722dbc498812d0e0e2de437f95d9039a1dfa286c47d064a1934115850d0a0b2ab4551850515611436115946509f211f4192822b171213e4326850516dd11f619286a9000217242e785b90456) (q (ReplayFast.packedGroup 6 0x114c2f1808d1ffe068c27883a703de44e40d08743106605941d544f1828240047ff808d0be20ca41908675106218b400082fd85fa29bc27b82a285fb289ca35850d0c0a0bf427c84f715c10a8e9ef84810545135e7ff88c9034512f68e488e3273112d62c688aa89370dac27843ab92e6107a17ecadb11f630320c3c6c90ac643120a0c08d05fa113c3978675000211241118309109e0d2c0a0853f0252061a0a0c00104e2179485c81411066387c71684bd0d2a1f3c43d859f07323ab217ec2fd06aa0234224884f075617f42ff84f508ff20c433a43ab85fa0d5404686750e5e050441894e70cc10bf60be808d0a7e552417e858d075620d21d8c099036d0c660db93b705c90bf69cc802705fa0c621d5c443205a112404695490b564f0c40781b70cd60b9217ec2fd106206dc2bf928885fb0bf494d439b8b9a10642da824c86ff0d1c8cd436b87f21e2a1b1c453080211c21afd0111bf10c961bd8b1e85f30d9cab442db85b214dc11642d9933212043208998840b54a429985251721067e69f8d75096a35ba0abc29b040a07148614141800238c2002d5490b560012068ca670902220a04bcc7f0491023604b82d906ae055c1d380270282113c06885070a021a340cf85ff06ce1d940468719113e15f41fd92ac833f140406881410a0e3f8c04b9103089a113c141841907ea136414582f3045a19840b9839b1ccd03460a08447012e0b641ab8157074e009c05780a703de15dc280868d033e06349b6836d02561b2c06888d311fa44e42d5886f0c89067e28080af089a113c0cf81670e4242ac1fe85ef21ea01544444141812e0b641ab8157074e009c0a0850102521a3417c82db0bfe0d9c3b2808d0e3215f41fd849b02950b6e17c81410252025c16c835705060b6c200843f10c50be604b82d906ae140434681410252055c1d3844905f217fc29c88cb2abe14040a582f3061a4324405835f0f8e29bc28b83971d750be6224828305b704a4179832100061e020a0c09705b20d5c0ab83a703de14040a0868d05b6068c7ff836327761d0c9b782f9173657ba17cd0df0b561d9444f42db8d1a050429f853b0b560b6c86f8b9b10de1cba16dc1ef11ba4a8c16e814a85b3055c856817d825206da0abc09706b65004184412f8e42068204cc3b10255025e04b809908921134200936f0b8e14040949001020e139c95681a10e761d043a281ef02fa1ff204cc097013204a2065c39707160dfc58e4099813244e404b812f0326029c0c6803f02ae026409780970326029c01f853f06ce032c39190aa819747b417288352512223c0659290825f026489c80990a7e3ffc1b38097025e0d54138888d0c4504be29f900105be0b94084883522164a242f3812f04b60be44b982528133025c04c812882af009c1aa83ab0aee055c280936d25e21a3440d869682af0d54105936d0d1d026604b8099014e00fc0ab85ab004e0b6c1a5866b02021404978857305b20fd443742db8326063401f84e906aa4db497888208133055c2d5809704e202641a5866b277639fc9d4409984e2179441981570b56025c1aa82db08a642c404c880302ce082c28086972aee04241b58c351fb2135a16dc53b0a024eec86f928306be19f216cc4e704fb1ccc891418f87160dfc1cc8be482af16ac04b82e5021219ac99c818f02ae09f47f1825308a606562f1883282af025c17285ab0cd64ce40c793790212055c3b48501186a1a342e0825282af50d40ab928723b9063e08481290a0204ac0c781950a76203c0a081d51016218204bc3250892100421f82d906ce1ff40a5809706aa0e9c3b288e311a90b6619285010b2a16acab494a7273221943fe834b02960b6c23f82d890cb1da43fe835507564632192c865074e06dc1a5832510f20d9c3b288e311aa052a444c1a3015e067c39083fd083121e62d5832510ca06dc1a582f310e600040c34873874e07bc0cf81c502ce104c0a543258a0221940db834b064a1c960008e25030f052c8278f73030e05cc08e8d78864b113c22183a70a7e066c0f785ab0e4a0c94a21886f845a1984435c00107323c52432c865036e0d5419084e910d6111c0a580971fe21024aa0486b8002068ca66940702e6545c593486580021404712886b10ca3872435ce25089e110c29f819b0e4a38741cc822c90cb0e5c1c5950509022872431c14b012f025c280485d820a139a42dc409080e094a42acffd1ee1214e858827090a3179492b91c8909f090c120841e906f144c39f4835a69a0c22411c5e52392518c192925688fb079423e411185b60b6408890b485270a4ca3142e985d23862410c3ab05ca14ac28086971d9a1a340a0881b97360342407c20b29d10bc633d902a836f06dc177c2ef05e235fa177c2ef05da36420dbc1b71c8d14863998520901714041fa849a9013238467b480780061b6a031c079042204f403147ff85fa0dd23fec40d081e094a2bfc57f2085084e2e68213049d1fe672f953d1b111fd61fd84de8c1f0fdc30784708c930eac18888d08983192408a87f481b3130406c8f4b098e3d12365d02d29221b2a3fac0c90fcb182c3d940d588e211cc02c80d48fc73fc44e547d99bba3f5c25a8fce8d934d740b486c88b0736c473a85831ce11f56120909c8f9f161482047cd86aa1a5c90085008f17032423b44b38966389a1d4c3a905ad) (ReplayFast.packedGroup 6 0x139a101c63f022106162948978820f21449cc40f58e761cc40c2408d83d6080a029c1cb022e0322022cfef1a0500de013804500a6091c1208037011a03d4083841507f625f42fe8090820f164c99892750cce1c3c17e40f5811a000401b804500a601fc123802701321a040348425086a516411f408d806e01140298241081213fc07a803709fe023207ac593266249d4333870f0d1e18e431e83a880cf49641bb4037808a0aec1a880370002019a02dc69900b5019e7148333057900de02282bb00a601fc120824708121acc35f8001006e389403380f502524bc429f856680cf0a8c94793f1250617fc63082710f3e019a01bc04500a6090415d834f06a2000435f84090d22091c70f85ab0b0601fc1118e2505a24a3c9f88973250600dc17a936d020e0dbc0c78e1c85eb0dc42df403787b61fdc4b28771006e1f3a168c2a3045a196443542bb80a60aec204847e8577011402982470a021052119c85104e1014e02282d100a6039e2ea841f09fe10641a7824d0da24c6c15d806101ce08ca029c04505a2175420c841f09fe1acc36286bf069e0d44190824d0da2014c17a931b00c2438c0738443088e10b441b85d900021a4c08c856706890b4602280270132164c998870f0626213c168866724ea0bf62b8863d07c618540dd8af485a302649988027008a0c4c20f841726020f642c98667000218f42b8884f0be20c841aa82fd05a10f6699887090e1e0e9c1a5913907b218fc41883df825225221ecc6a304550c4e04c93310e121c3c2c980270a02199c93a85710c7218f41ef835506263b3491283d887bf02642c985010cce18f431c93310e1e4c040009139075204a41fa8e2505460b64aa3839705390f7600087e304990aee121841905761112168cf1b1e1a3d1479e82d109564012189c7ab0a020d5418984e687530f0c3d88500868b207c199c38b1c390cbe1fa83c8856f198c240947480a71114029824c840707a415b4197804e00a41ee80b081e30ea448540458006080c02286c30b921ac435e858d0d8e1a4401381970de203c4a0085fd0ade18bc1978c9d190e32a49a08610865f080c02286c70d22163435e86b10d86065c013870701e250042e485fd0ade105c31786f10e7e0cbc25c8333054609e423686cb0fe633ec3ca8e3086673cec78b87951a350cbe10180450d861ac40cb93710406011407894010d7a42e401386c70d621b0c0cb86f10b9216343489459263e22cc2b7862f1c3e0f6c3fd88590cb638c2078c203004e011435e86b10d86065c38380f1025214fc48b40f1869a03c20cbc58d0ab20e9c1d6934d18c1016e4688344808b080c02286bf0006107a022c0030406016c20f841909d213fc1978353008a04a40cb8321066614fc23141979bf2065c83f927a808b0c84022833307be12740a543df80023dca199c00106650d7e8028eba865f016c3538203069a016c078d1390e49016e001805a80df130c2558f4280b7016c20c940107bd01160228df880b7080c20f86c5224a080c1a6841f0d8a13fc27484190d220d7c037901100b61f24a1994cd04f203c2037c34d064201ba02dd5490e720ffc078805b2bf250ca037d123089e0cbc03783970ef90d7e20c8203069a0d7a231c763122e44546e9856687bf118c1ef8e1c88c737e483f86e48407000c2f380990b26009c2d4958b08c6080c37745a98bce16a4353835a8b53106404c85e70e2616a42c986670a0218f41fa80011c4a430415145e7a66202622bfc63310d108fe1518e24808b0c34a488061029a26140cb823f088e01121b5c39707322c2a141c68b1189080e1d382030505003e007801b06d515dea2a8ace8a4b08b432882a285eb0e6c17a84188a2f024438188c4844320e4110450d880211ca27bcf0f1f1218847ca44f583ce45c407142f585ea1112278c12b25e2217221ad3bb25e210d226bcf3f09623d420a7c28f029d12f627c8a88846f08dc68542db85b60a8a1f9c5d50d9d0f763908116876306dc9bc82e486ff0dfc48e41b3868206ca06ac71f01a90c5627483148757009c4ca4165893a0592066c0cd241d0d6634487f482471d54091432b82760fca179c1c507b90a4e2f4829285df07f449741a783f6069a05cc44d0171011e0fc80468567158c2fa427787961ea20dac0010369059608982b2825f0cac9ac4099811a0264001812f089a16a2097c08d004e05942ca844907ce10fc13b812f000219d4397827110624e6425e82df205a1b9c06c82a284ef0264046800300da0c842f8835928020eaa0b2c08d0132000c2d4414186b601b2097c3a703de135a04cc099028202342f88129036e0bcc3fc814b025e0d2c418904f00021eec06c84f0825f06dc17787f906aa000417e409982ca11340a081a3011a0f9c01385c70256006c084812f03de02641aa903f09ed026604c81a282cb05940a0808d0be20ec42838fe304ee06dc1a5872484ef06dc17787f906aa09dc7da82fc8763059404685f1015e0ec48919139215a1ccc2d5834b09ea4bc433588eb09ef20c429544f58be202340a08165076244e42d58872876302bc1d8832106aa00041d5ce2905fb20c4a7382fc82cb05941d58329069604a439243ab86520d54046884f02ca050422980270cea0eac1238415025220c413b82f309e30fd415143ab8bc6107c2c684b510660b4442941658282))))) (q (q (q (ReplayFast.packedGroup 6 0x15f4468871a821b070c0dd81cb021a0c3c85a82d680430084264407b8d3201ea159c571056503e603080f88b4f152c89944d5800213522bac1fb0b850b060f182c0892b1cc424a455f8102107a289c08111cd076e29881da8a1b0d3c001414f80b2053a178c0810f4507e610f856b03f2157c1788218816300fc05881930d3223ba284c62904a50db6111880881fb160407e4015802a0db2264c01912090ace2bc82b28983009c3d344b583fa130224ac73d0a25043e2c9810e875b1abc03642eb885a0a22148c0912af1076e0f284f903b50a062848264849f010c80c419f8ba622aa05cc19f017210a42578d70817312b42638d3a812f12b467840618102025c8f880970bfe14342f2848f01724c24030824f03f606fc03680f703720924106820f034e465c855808f015615d486141bf81ce0d4a05cc09701ee06e407981fb0bfe093c94390ab011e02ac3cf82eb059e06fa04bc5e510660184319939880c3000414083ad049e17940fd8089011e02045d1806101ce025c42d8253041a16342ea84b5015614040148495047d01860fd8281075a132404490ab011e113404081630dc6169c05585b105221a2c20c80b900c20bbc175468b8d5e43d22d8c2810112093c264879f2365169e2ff84c9899238ac2a8c44f011113269cc85950a46132485594de899317944198281075a132412781fb010203cc31680810ef637e409480b88a1b4a1c07944c983120a069438088849f02042a8870f0e120a0412785930bca07ec98485a70ade02440e0837d0c7e166c42842818b264e6412791f10e1e1c2435e85930bca07ec98485b30b4e090c2b791970c7e18e405280ab0bba0d52127c593273207ec12780f3250e42ac0b195830cf5093e2c99399049e1c3c38493090bca07ec1be873f0502069c2d884c88757030c1d5424f83f6164c3b185e50e12145c048883901024a1c0838265003e3f1c127834f0a19093e127850c836b1d440da4689925611520c5c1e3071a43b40c5467d8bf2303a25bc2a30a6208b21d4c3050fb1021e043802d01ba0ea4a2844918d5e1f2c0364429800236aa1f8c04d0ede4bea0cec1c5037a06721d4c8010eda013422f842907e10a5e31e8296838f15cc11f405f8052017c2b99391038d0dde24883a906ed12c615b8393045912ae25588551ef912ae2558f7909623dba255cffd095a3db2251c4ab09463c6a255c4ab096e3cf2335c1990e39198e8f394af0c311986399873b0e82179a28fc51f21bd196e22680368b831d2439a87410b81194632884c5097e3d12328cda3096e369224dc02709361f1a322d16714bd024e0498293022a1f2a321c471052611ca320cbbd1856377c53c46158c2a2a8a319c595083d18b607382528c4747c41ad407d8c8601f20dac6070bf206d2310c60508f6203230acb7316da07940c845898b12137a308c593294e55a41189330890756dc24145f58d06002a2f7c0ad0a19179e39f811b241a18222ecc4e92bce20c226ec4dd129a25422e1c67b179d0bee39982fa89b7009c26d40e383ce038a26bc6e30e3501be386806f09ad16fe12580028b53099c13085690bd20eb430c4557804e155c800459d8446201a2ccc6bf24e9071e27284e10e661cec28f88cc80fb071c03e458784a601b2113c2271c49160e32686ce8adb07c42a5c0c30a95159e09983270ad90b0616083430775139e001806c874f0fcc0364089a32e1432012c02503e20e9c46481c509ce02222a5c00301ed146e3ae95308a1b000c07944e7a7ae000c83342f7874e4b2c33280e6804b00fc01d80f2802b0054012812a8143028417b44db8e0e0122259c8b3106503ee5aa80fa88c7090400143e38e7e0c4446a4041851e010211ac56f046a33121eec53f03450aee22482f880a70714029417f8a7e1c720bdc0ad0251039e8cb80ad0252039a08ac5ed04c9039e07385d501ce04548cb858d0486113c22682f902c646cc94385cd057605ec1a591f10b5616fa0bdc14b21220a2c000854a822b465c07380270486029405585cd174605ec0bf81f10786415c39986a107ba105c8348947022a052a1eec40309ca11fa0bfc0ad0e2e1d1c38e853907ba1fe20bdcba302c602ac05280270486101c769802902f607c41e190730e661404273811501b61dca0bdc3550f9a0b3c347417982f605fc0bc417b9b6a35b40bd8f8e87bb13a41aa83dd1061039e07380f287bb57941f1416781b6059c97e40e7815a0f7423184b301cd118e23183dc89671134225871c88c709348f88ff102951116047921287bb052c1ee81f106960f0c8399057049a058c398932505e60dd21eec14b07ba1d1c1268ba311ea3fc4155841f089a0c2c8ab87f887bb0f7435986c5069e052c2598445049a08342318613079d12ce0b1904f0e8e1134220844b0616146c2cc8e60867b0cf4079446daa924e6415d4463906e45ba21ac30d00f90256187809503a90f561ea9549120d0f6e0008d9687b33f64280429789b60a5a1d4c6fb0dfa3d5a1bbcf4f0df23d421b8c5870b023d521b7d40b0b850da635d88ba844f089c6f84345a73e1b3a112c5970d72278c11243338b924fdc3e543138966387a17ed5f32085040e2c0861b020631ea17ad3b50b390b460fc806100510b36220850c8577009c3ff4237846e3932123c0270afa245a04ac09506d20b34209423f8a42) (ReplayFast.packedGroup 6 0x1fbc42187b50ebe09a43df85a30dea193405f872d0cde19c431285f10bee17cc6608b23060a07d411e89bc83eb07d42ae87af244e082411d41f583ea08ea112c3af044904b61af80fb075e06244aa8137030202040008bbb025a08962808140825b0204abb8c0d025a11ec2dc83b7112613a4612841f083a1b841f383fd248a08921afc52301f60ebc0c480810282060407d83af031225542748c3a864b01d407b418181f604dc0c48bb9030230ac1c980c315d2520417bcecf0d2906be04081ae827702042728417037604fc09d83e705e200a20c0c0c3010200041d7818117a6520417b84e906a601b217bcae902660d0c3b08ecf0aed06065748343000244ec3f58871105a1d8404081810cda1a0c34688311852307428086a52a1e16e4113c3e9083906065748343000244ec3f587b501020ebc0c084e928d6455c92c81d318c61c141e683fb0b72173c30687c503fe08ea0c0cae906861d84061948103022cea112c029092607420e9c65d0cbe19ec03686bd0d5a08c41a9859b0dc6085c1af418981f604dc0e9818900020bdc113822504860c9435f855e864b082ca7b4225844e0bdc1078597064a0eb433d856f044a4832192c597044e0bdc105820f075e0c948b7822506a90c9631d8571044e0bdc10583af0e6a184ca0f83550a2e25f43b942f7844e0204126858f0d7a49d406191b30e7a465c8da816306e5089e17b832105e6082c113418981f6074c0408001031204a41c580e712650bce19c832315810ad61c88324852b0ad42444227818646cc179829483a700040e9822701672ad407d8339010203ec5dc875f156a078c1dd87eb0f2202cc5da813509e6049c9d181190a462074aa78b12816703ec5dc875f156a078c1dd87ed10be1fbc40b8843010204dc27f84c90abe144c1f483fd07ce2ec4302847b08d625dc449846501662ef4291842129021c1412b8b13218e2eda0e9c0fb17721d7c55a81e317760d1c040800107761fbc421888103a608f45da8bb1018a31441fa92c516263e9c5db4227844e03ec55a833900020bde1c58eec844f03ec04083af026e090c07386bd241a163c93a835503af2e8c30f40fb95a216dc34b81d717760d041138515010203ec3328bbd05ee194c0008f0081f702047c3876501ce190c52680fa8a2b16dc8f8822703ae1994040862c844f1a5c5a7822703ae2eec5dc85bd12c9089e0018697169e2ee42db81f101ee058c0628515176211ec11341d783ae16da34bc5b703e2020483845cda77e30a22dbcba703122c9c094859199b6140e1cb83da895b000489a436586ca173435e8591080612b226fd0090502140a256c0270db217f42b786390c7a137c23f43658b661b6216bd1e70b6e0b5a17fc4ad05fe51dc214415da0a20d940ae8b38812f34c4214809719e912b617f87d9085212b46ea469582520f6a0dfc699037d043634c810c85af1a6416b42978d320a5a330c6990cc1017e34c805e8d271a64464462d8d3218b2331c6990cc5179e34c85e68c231a6430844b38d3212ca2c4c6990b11028634c80a08aaf1a642ab40e78d32039a11ac69904690f8e34c83e2812b1a6404a407d8d3201f207dc69901f5089634c82248d1f1a6449e468b8d3220da327c699104517ae34c85ea8b671a642d9452f8d3214ba284c6990a11141634c850487a71a641e946438d3223ca24ac6990929145634c851484571a6411544138d32104a2acc6990ab111d634c847481eb1a6407a46338d32278a12ec69904b9017634c805c858f1a6416343ed8d320fb2118c69904610df634c837c89131a6424440478d32011a2d6c6990b59046e34c811a8c531a6446a46198d32232a045c6990115175e34c88b88b971a6445b45c38d3222ca2cfc69919c9166e34c86188b0b1a643bf457b8d3215ea27ec6990e95134634c873e83ab1a640ea44c5858a1204986418582be0612261c253039322bc0e4806c825f04bc29485330a6a309a13dc4c504f5124634c84d0875b19ec8b743499a42051c6d443338d32124203dc07b00050bf60ec950885e702042cd41ad8d3202040df4181823a553c91381ad00ca42040c042ed826a1d84279954e8027004c167864e85c329dc2408c288107020c3f242a58446000c6fc42938d32163435a86a90b962344048855885034a3c401864284f7130c214427781024fa2130c043276d097e34c828083570b841768d7a8183010c01f845a817f2cf45498b0506922cec2de8757164e0b043f588712b2a2cdc27e847b03562cbc1ad8b1907ea031496282fc81271a8c3d2404f809e09da03ac69904f61dcc24780c301d6031414980bf022a0a9404980c30ee602fc06081c500e903060618773091e02fc17982610182097a049c57101260922152c6990ac215a42eb83330759024e049921101cd097e055825e84f71dcc24785690186000407580bf037a07147128e2f1c5a186c2c0827b054a169c8f582f2854b03ac67d8e2d018202fc0698de7054a02ac01782ef1af115de90a8ce086ff0dfc2bb8ae086df0e0452b404b809600c42c2859f06dd16c623b82d8899313fc20e40c9819211ca1d4c22f24e10cc60008f10860b2ba456d812d15a10bfe1d48305098e12bc7e84287a162200caed8286847b11eca2242018662080411e40878eae0bfa026c04d010d0c3e8788c628207176c08142d78ade)) (q (ReplayFast.packedGroup 6 0x1d8c32f86ad09ae16a43b9415782ae14fc36c877303261c8c9044157a77614fc01385c700861ff4945891b0cea20c43b185d50166479c97641458ce6387a0a0c5850c8504f68f693bb2505042e11986d880af042c29f8057025a1c7416f80990baa002a09dc1bd29060a6a085c13b02160f7209dc0fb02fd042e0bf810b025a112422682710132245c9dd8900821704b401b40578652015c29f836680af44e41ad876302160d4c1e686e30a0a05fc34180570376064c18f82710466085c103405782fe17fc89c835b0ec6042c1a983cd0dc614140bf86830c3204b401382470276055c18f8233039604f401f80a700ad04ee10b81398cb608ca023c28f008d042e21d812d2272500207dc12d0cb502fe37481772a8d02ce03685d50b0d02a62528f0a810f042c01f9019004e06340c980a90d4204fc0ea40778b261c3c2fe85ad0add013e07a956902364cc2019c36f14390076153801d050a002200bc00100662ad40278ab500660c8400b87dd16260474038c1290a05005e00b876700660c848a08b13177a2ee400491ad147d013e19c8ba68067002451f80b300662c4c55a8129108900ce00b80332c062e9a019cab5001228fc0f0838b07661fb442f80330be2013c5da8071176218845dc4071817e005c3408009147e04dc5dc807110322ef430187630e0a1342027cab5001228fc1c584f3098a2ee2019cab5001228fc0f0838b07661fbc42180bf0836073c0048a3f156a07841c583b30fde210c05f841b010e148c3f6885f102e1e243f38017026e1a04019804f177201c45de87630dc61c5437f84d080e3005c4bb86030849013e00b84ff017e148c3b0839f001228fc55a81e1176202dc8ff90db057202740a28b130eee013c03b8071176e0fa428591fc809f002451f80bf0ec22ec405b82b9162606ec0e593e301821a4a019c009147e2ad40f0838b07661fbc42180bf0836021c29188170f121f9c1cf8ba10066013c5d880b723fe436c04e81450eee05845db900100ed013e00b84ff0d02002451f8ab503c20e2c1d987eb0fa6253c22e94e721d20fd45ce8bb90262019c1658eeb060e0c0c77085f70be619e433b804e817f002451f80b389022ee2043c009147e0e2c8d28bb880ef4a6400b8009147e04dc27f93e100e2576487783e91762116421091fc80672ad4589812904e9008ea4882a48043112401b4017802e2e9c5dc8009147e008444084608043005c5d3833b1775005e5dc8bbb156a0d040048a3f110255ac420885f107e21c424080011776005c5a785bd010e1cb42d14017956a2eec77a834b231e2e72007c5b9054900260c480fb026e00245a7800f1712005c1c8837b160a42dc5b34017970a2a9c0f1800122ee1fbc42180810fda217c0078b890ebe030ca408b05002e2de49da8605047a18842a990c70c562e1c2f884e90a8a2e0c2dc87630e0a21dc03680730cbe19ec1184017818652045829577230615144768b82801f2a9c0f18b850ebe1bc41c981230bf218840108b788013003c07d818103d61d7c04080b30fde210c0048391002e008455a8bbd06022e8c0b78bbb2bb2073a010c7e910ce55dc03b816b2526460c09c8ae6802f03ec0c0800900020e4400780b30fda217c3f488670fde210c09b80bf1cb6030c1c8875f010211ec33e8c0f15b6008c0b792930a6a469c39584e929de22646048be725ee0cac340813b0b720ff420f83e70052029412d80208013003c07d8181006602fc0618017001102fe5de8bb1072617e43104033801e060404080fb018a00cca0e8b12806702cc0f5875f2aee00cc03b40b38ebe0b041dc8aec80ef1fbc421854f018652048c1812e806704b434f4009818600cc0598001001255dc05f839322ce4c341758076817f2bb40b588a680130024310812d165d02ce06186030c26005c004880d006717e4a408b3e80130ebc0968008802f11eca408b2e801f06040408189026e02fc096800f002e1c1c199847b00662c4c3098b2e80670604007847b031202fc00b8081026e1c1c19986030b9e16e43b180fb03d600041c89179256a1fbc2f8879d00662ad45d886ff10ee31245db40338ec619ec309865d15b6312443b8c08802f005c007812d017e03ec09b818108f600cc059928f205a184c1fb842f012212242ff83e50e3a157c29184e9094102ce6038b2f05da2b6a019c0010165005e05f813701f606240408001075e13fc3408c6303a602ca007c0bf0ec603ec09b8189030207ac0408001066e003c3408705006613442f88016801f02fc0408189026e050400787070665003e00785f101f604dc0c480bf066e020400083af01660edc44984e90a46074c18741418302003c2f880fb017e0cdc0f58001002f180c00b85b90e7a1d043b180fb000204dc0598893118a18342918290801f03ec0c48001030204dc0f580bf066e4f043f6885f0ec61a443788081075e4cdc31381410c0616e4062828908ee0fdc00783d3085e024424485ff07ca34bc7e28fcd1f4600c42bf400f818a11dc1fb800f05121d8c04086e1087222c412e8091035a34a20a0c1eb0ebe4f0499b87ef0c0a210c603910d15b500ce3b184ff0d021c1403684d1064200ca096c081182d02fe0408c1701f60ebc0c48081017e13a40a040bf81f60624000808103020ebc4aa81eb22761fac43887ed10be04b411285bd06be) (q (ReplayFast.packedGroup 6 0x1524397419b861613b20a5c2c70c01019e23180350296019c226817b0345019e0a5841100ce103c202830b03363a640d491570ce9066e208830b00ce1014207819a8297104401a8067081e101404084490616000c1a8825b0296066e979819a84b71ca40cdc50f22ae397a0a5c3db087601a439b829b0896066a033c405081e00f40a5936d00ce20c493b87f8829700f42078405004e052c97993bb0252246c127c831048f00d43d6414b881e1014013814b0b2e4834a7c858910622522122c2d9023e001a11ec3db1c8e0b8c71a4235806a04a2119c035049d08962cb94f8844304a401a8c6484371c4c14993308273533486f806e81ab17fc01380d50272086c1e44139a51e035431f8138843710fc01b40d5ab6a17f410b865d01a9085e2ff81a58bfa009c305856f034a011206ad28f269a1c4c14085ff0c7e34cc10b84732466072c18b80d510fa2f84412421785024a3c9a6870f0e2617fc21f84471a6618f401a8037042e41bc0658f0f1dda0a7426e42178c7e00dc0dd8317042e402c6fa4217806e56d2022c709008905ee0bd80370b2a4e64138865b02f705ec044420f8baa17d2106c2d907220ada104c12919b603c2103c53f0e2605f2063c0c7100907f64938cdb058a13b20fcc411081a01b2089c113298907d65bf8b65036a2d320f1c2b50709074e07a870f0bae01da0e7c3eb06b506e62c6825282d70a8c27d8a6e822b175403640f180023652063c5db1022215c21385270bf5011638784d08043316c22f83831009006e000876704460f0c89181bd00360084152802b21064ef410f92a503f100ae0b5843a8043006c54180010d7a3874718843b24b60ba200dc767078606e401380f1003617441ba401b8446000454180f100361af43b39123004200ac08a4021800203c40e78a830d7a1d9c89185e9004218c4015d3bd0875008654180f10d8e1d9c1e181b90e7a0dcc11180010036387435e81f12246009c063802100562b9436c402ba09e088c001893b1c621a4402284a7105e18bc16a8029005621a437c8e2e8043163401082f8839f2a0c35e87672246420c21d411580061d9c1998bdb0229006e54186b10ece0f0c0dc93210032006c16494530d161302078c767078606e411182a501e2086c10c85690032006c13282c881e32a0c11182a520221d9c1e181b90006000406381d3043e006c164945301e2073a0e9ca8304460a948088767078606f400180010b5e20e48158495039f107435f86e4834f00d433241979b022ac41a38b7683132b3c1938bc4830317fc2fe829482ef039c1244125818a030c2bd41118ca2366425d8f1a821b17741a940ed89b21462075c4330a3102560479142810b0214581838116c502161c6837880b747c402d858f0cbe025202dc05b010a18fc37193c507560b7400f91d50ee50256040807c810b05dc02d863f0e360204acf8599067901f67f883d080b701f40dc863f03fa1c3c384806102220dd4188830d07c6016c35191f1011203b4092407da3e218fc0fe8181010a1c3c384806100fa14bc0868311061a192402d84d10b4a02540ea808901d60496126948d0839025603081c5082603dc0928002810b18fc3b98085091e18cc3334085812a02120c0c3ab018610d20bbc76324e901f60fe860b018a01f20abc42f079104f654c833b151d04de537833b056d03ee27485a081a30af419c82f309d610c202bc285026e19ea008c01121a900d689c80d1000600d4036835b00ae03ec371813d046103ee068812d22725004712913901a2000c01a806d06b61d8c07d812d00ae1ab409e84d102ae491c131877282af01b435e80270f8e107438290e3054904f607d927c806b000489c805701a2523401a80fb0ec604f429f84d6827b44e407d876320d638745f0853f1c5503ee02b87090e1e1c4c0688027227203ec0d1900102ae0d4c1ad83cd139a09140489329027a51849be92d082af015c38980fb0346034400185930e121c3c013806d0bce4eec2ef81570a2e263a0abc0d1227200d207dc0d1227203ec01a80d1000603ec03680570b261c2438780270cba1aac35d844d00b6106209dc7090e1e17aa087c0bf01be3bec5168ef317d23bda074c24b04a6015411040d180ae03a42c98713025a009c06881a3200209c42f2813b0c7e400c08481a7021e09bc9b785af006e0c7209dc0e90bca49ec9dd826681a3015c07487090e1e04b489c81570276064c0c6817707da1134013872f006e1bac125829301a104ee09d817780ae03a40968027089a151c05380af006e05da0bfc63f086d05de3808361092104ee02b813b23da00040b5d307086d055e09d91ed00ae03a4389812d02d604ec02b80e90b2600fc169815682d7164c0138e99001a40ac8da867b041a029c057863d0c7e065a0abc0572272055c1aa816082af164c384870f004e17f428b413b80ae03a42c987090e1e009c89c92872156179428b927b0c7e069c11a820f0506443a074c1570a7e03a409d808f034504ee053900881d31dcc09d800102ae49f402b80272272099c85885690ac215c436f920d0c6614f42cd8763023622c434084991c36000471482bd01d20bca09dc53f24fa015c89c91ed09ae1c8c36c808f0ec64834132813b2472058680586ea82af14fc93e805722724eec0ab8161241a1dcc133826502761c8a0b0c057004e) (ReplayFast.packedGroup 6 0x17404089c7052a03d42d6875a803b00d40118f8700ba0074064402f87ce0acc877401d8aa21404013802f003a0184022840102520a2c26e4061804e140401180db0ee9007600e802f004e008c2a885010bfa17fc030904301b6011420083fb095615bc32381e300023bb206dc05d01020f6406d90c8803b0174040801d27d20f6200ec0230aa2140401783671646009c274805d0102011420084ab00120a1498c8cf704a20072022c5fd0bfe01740408419047e113456e402f8046154428085fd0bfe009c29084cf00ba020403080450252199c31e863f1a66032c82183db20163d9c7b48d271eca3d64768802f095e03fc0fb8009050a096491282c71ec1019e27f86ce8047008c0f8810f0102019c073800100ba41cc044844f089a1064a48909b02c638945d182a50201008e0409543004617fc040806701ce0c8402e83670112111c22682890abe10640e784e900021b8436e8cdf027237e400e410f806a008e040806701ce17bc2a88023000238aa086cb85160a2e245538b830eae076490e41018b3e4ed206dc595089a10fc22480da8047150c02e80810a4604bc01184190b2a113421f80dba30e0f52011c12f0102019c073805d00c21dec06d90730045036e00093550ed63872033c0db0d7e019c308802700b61c24387859300ba02042fe8277083216b403b81d30c7214040929225250a08ba06dc05d01930204ac7406780ba0204ac7861100b6020435f8067092218f41ad83570a0241cc44540678c22020435f802700b6164c2fe81d706ad017601380c900ba1af433280db00b647c41aa80c9010217f4077806680bb032404080e70b8620cc064808101ce036c2e1802700ba1e7c04440db8c46032604480c9015a02ac18c40c98112111c0648f87004e1544030870f006a1c244ed81410252113486886a3000202440d780a5038218f431f8d3306c24d1408740c981021634064816308d903262e08833019216ac1d840c98bc215c42c2926a81870b7c2a882fa814f04fc56e82f10451028e510852914e5020e0418996812701542f1808b1066105420c82c1011600dc0db408b887e015623880550b2a0aea02ac027006e0154049809880ab158c2d5820705f100f64c38897007a01540144087800210ea03dd0bf093a18d2033c2430ba6187a023c0352bfd00960439603032600fc0518087004a1ac401f819300ce022c2e4932906a6005433480470b4e0b2a012c067010e00fc9b68025004e064c03d867f0146022c05385b50219029e001841c8147072c349407b804a021c013803f00f6029c97882aa80f701ec0c9818d00ce00fc9b6802501461a3c15285450a55028e012807b010e01a40c9818d00ce000c06481d5287e0a6a03dc19300ce000c0438025007e00d4aff86bd0d5a4bc4349932906a623ac00a8669051e261420e4067810e00940cc8193007e4bc434993bb02564f9405180352bfe1af403d80c30cb6019c20a83872785019e01f936d0b2e019c4b6818e8187021c0c9803f0d26028c01a95ff0d7a0094978812b27ca030c064d0610839030e0438193014600d4aff86bd031a142203dc027031a064c03d80c30a11028e012803f26da0664051852b0a9214b2051c03f26da0402043c03f25e200fc9b68025010e0d5407d8246810f009401f936d049e00fc13e88ea804b00942808199031a4b6c01280870d7e19ac01f936d004e0664051844108020f940c380c90002389425b852c8147021c0cc84510d8e00fc9b6819301461a4c99480db08120a1c3b940db88320e6c237825a8147064c043819908a21afc33586c7007e000400183771c4a1064116846f0d25021e0cc818d25b6196a012c221004e06640c68193007e4db406d82c5010e028c03d81d501ce030c012888b037d036e0c6803f26da0a0c06d82cb8cb61dca141c65b006a08840cc800106ee55dc1168e24814f029c2b9422f9d9a0d52018c03119f507ee3b18282834707ec0d1420f869e083a025c22f00950b2601883a8858b06ec16242b38d0a0aca009c01f0025007600e82f4858f0f2c1f8418b8672062a162c1cb0aad0a5e0e58296858304a401a803b05824db44be82e48583103c01b42af8b5655244ce41b58f661cf48c440cd858a0b1c1578b95058e2e641628b09073a1d4c38881df058217e41ae847b03e22df4178854b01020314842844516a6027405581b5110e2dac5c982eb085a155406686f2858f0b1458482c70a662e1a163cb95058a2c24163869d14690b1e28d8b95058a2c240ef82c9108e20ac163854e85931fc466491f116e90b165ca8001025a0d7471242af972a2e645ba8b09072a1c44ad78a35058a2d4c15790e722ce0b1e27494b708f6144c5be42c5972a2c245ba8b990e220e5400090e722ce52dc23d957716f90b061ce81df0a6a17e4256872b16190af619280f284ff0e4404f827e85731cec0a082fa854f128c79f8f45094a3c7214ed42929610a4e5a38347152d0a4654c833916550a0e32f851684eb1d8c44d84d084df114c22a82070a8109a60948265806a2212131c6ab0d6e156212ecdf90936389212dc4ff07fd06a61bf847b1105068e319809083375244a6084768213066c78640c988e20324084864a83373bb434d8f1080cf1044033812907b6068c224819a83471044033840f03460f6a0bfc00102fd068e27684f70cea)))) (q (q (ReplayFast.packedGroup 6 0x66574805f14ea07a40a8878d0f1e1e4c3c887990f0e02b40008018815b20fc414805f14ea07a40398c2300c230ac01a8b3b11da14a40af87270a9a035c0c14073907e017c53a81e9230610b400b83a5016a1e840ad9185185605bc2458b3b0a4606d4af0923309a63072034c12909da03c202fc05500d207b4056805f02d214ec0d0406997ee2cec1c882f715d1017e0008bf715d2308c0968b3b072249fc3f7879d189101560f8800900a7020415e402389d20794a359157004600d4029812d0545014e34085d52bb255b4394842a804717541f9806906a20d3c0d68023084a0a8a011c3f306420d445fb85d5006a30ac97287ef102e210c1a781ad14ea0e3c4dd8069259e41746118523084a46dc1959245181610844b980b7044e119a007ca7500d60d0c15f81e722761fac3f787b50f1200640118b3b001e456402980351855003e53a806b09d251ac8ab84252bb2539cabb8bed17a6005c007820080a70d0c53a82bf03ce01ac89d87ef0f120064029809d044604c409a8c1d2bb251ac9d180031a2a148c29380111096308a011c023068629d415f81e700aa1e1c3f6838d0765015653a82bf00d6038c0d8818a80a701ac1a182bf0ec213d40d880b5016e456400b8c0b28d6455c30984248047027c53a401994ea302c15190da80231cbc0118009087e165401380190022015422483e700be16aca53861102f60f8417f82a3012640b40418053066a4a3202fc055004600242ca8027003217f402f834f06a2175401a80730aca043409481f30002193c080409b81aa022a02fc055002211fa02ac023080213a40088009087e006402f8055054614040008321069e0d44003808d056e04841c583b309de1fac3c88153026651c423d8bcc80bf4f54008c023001210fc2ca802701fe004402f84012ba2001c53782a302420f9c32b809b0cca198401a84f10a060b6204dc429046a05ea02fc0ff0046002421f8595004e017c08882a308920f9c17f817b11d617f4290405f8012196c07f903f0022008c2ca8665089200d40948355000203b2008c0ff0046002421f8595004e13fc9f2850f05560d641fa81c30376072c151844907ce113402f801109fa026c17f81a3273103fe0118009087e165400c85c7024a0d4407f86110c7a00d408340ff8046049427f80090892000421f811101fe0a8a092c0230b8e002421f8225022229bc15186570852048400340ff8046036411980fe82230fd402a4107804e0cbc3978007041a0b64151811f07b5040621d84370406184207cc5e504bd006600c872e8043006c1a940198012008c0008019081a100c25984490b66022c15180350201006601080090002008c2ca8027089a0f9c224827101f24a0c0838019003e4ee4152825d0f8e182c31f82f880430024011843f205a008422480011c56044401a820d1c39044681684b68043002400080230b2a10fc81687c70892001415282a3081e100471580212732053ca0f80350a6616c2010c00119f625947118e21004237fa087c0cb0dc61d1a086c70903f5042e094892701e1016610c80590335036e3a68814800b001406d834d06a2002401184490002006c71287c704f203fc01a85fd08ea040609480d881ff05ec30880d881b7001406d85ff004611342248035025200240008e25004619d441880ed01b20a8c1fa808a81db389401a800924ea501c44a810b248e0b6206dc0050012008c224933102f6000406c8e2505460b8404983f524f219d2002c3bd000a07bc094400589ce06f4ada81b7006e164c99880f5000a1d9c81c80e881931a8c81440a98ca2044478e40378baa4cc4013821b006e56d405480c901b61a8c000863d017e137470d40db8baa4cc438786428193175411a9330815317540049331006e56d4201800101aa389409b86ea806f00dc011405d970a2ab4054805d16ba04cc193957c80bb2ab40548b8503b6211c3f8929f16e620f43cc853100ba28cc1cc81b301920334aef8b06819314dc04f92d881532e5c01a8b07155a0e5c17b40618a4e122a02ec05d16e607c40018009057901765c28aad0672017429985ef160d017655684f900024e8a022d45f1a3d00de35e840d266211341b24023801200da00ecf0d01523c0a004c05d01020024011825280130074011805d010217c4036800109d2018439e94a70b2a00242918443089e132c022853b0dda03242b6876b113a439c30a40c98a4601b4274800106da0e240fa861d08f64e5a022c12d04dd002600e8061294e16540408023008a4cc42d5805d0be2002402e8081003a0184a5385950832008c03680450a020ff41ec85432b96114c055817080c30204011806d008a00742a185ab00ba01842ca84190aa2032406d84470156547c1fe825681b70174040918707b21472064c55100ba020403085950046007402293310b5617c4004d5cb00110186040802300da011400e85430b56552430085e304ee018402e808108320324076951e81930174040844f230e0f64288406180ba020413b801d0c02178c0118045266216ac2f89543001300040408453013a02b409c8009050a0db408680cc808b00740118081008a01b4030859304c50186011812d02f9011601180810372020402e875b003a150c2d586010bc60a7c0118081008a0174033874e808b25f400ec01d004e1d8c2fe85ff0046) (q (ReplayFast.packedGroup 6 0x29405580d701ce004c2af82d10d7e012403e811680930024040802901ce035c2af86bf07b101163a3810f0e3500a6004805506b6000402a89930102058c00080551c3a002400880cb0092016c861401381021062005c4ed0d290026096800900160114375804b00261ccc3a080c30d0e1a3415c91e9018d004eaf1804b00e20024009871d0a72137409485d912ea1642009c081004e03bc18d80132216490400080092bc618fc8f486890156029401482cf01963872025c0090026009c04086830baa083c920865f00960a542cd80610cc60f3c2f4844b2011012e00980810425002e022804b2bc6009c375872f00e6402c211800b0ec6197423d80b90cbe23642998053031200041c880d121cd014e06280828097004caf186170dd50116031869100a61174025801304460114198806b00da1cba031c0632bc60582031c00900a6004c07080c5004e020403180750ba603bc041857104e60c5c7f688750ee501d602586eb00ea1cbcaf18f99053901d6025833100a6117400982230e5e1a447cc806b8e5e034c24185c480a7012c397805300d6002409483db1f3213b2036c0091f3101ae009808101e602ac0528361008a44dc19440538096004caf186eb0e5e06a42ea80090616108a025d5e30e8d01162ea80138026020403680590651004e04080f30012004c0f8805280270024040807501ee1cbc2ce8013001202ac2f7805d010201b4274800103760114028832d009632849da93b701360d240a3861b1b4d012e02e872f019a11ec0358aa4802700242ce805d00021cbc009847900a1004e04080c500da0b3420c83f907ee0294055804b043a087c16892470d06004a025c6910102034c025406b868e01aa06acf531eaa1bdc7a640c78a02157a05cc2f315a20c9c5e3400b8186002a04dca8912ea2a8a04bce2d1bce38bc70f861b24e1012602487468123031c62d40438012010a045c30b001901fe0138257231202ea033c009058101362fe8037004e1c2401a8713001203540338419009a01fc03c872f0116001c16c82a3023e140a045d019277a250c0e895ee80cf0024021872e806f009c384870f006e276c048813a809b000c20c404380860044026840d03f2100c2ea809b01150136021804d01361004021804d01361014008806d0022010c026928b0135013602687350e82010c0088067081e4bb4045ca6f000e05ac24b83472b6a0ada033c01104a61b6c3e3404d81da228c0218449089a10fc02687b3000200d4a0382d8809b03b402185fd0892113421f80270b2a07140e5819d22be43240268405081e11c4270814b05b220c40bc404d8bfa009c008804d0ad60df40c08098809b0044013856f0c1e0a8c003824501e2013412982b706861f1a026c1bd00220f02021c97d087e1654224804d089a55a403387b3033a010c9b680ec80cf0a8c11684b70cb23a8a026c44d08920134201808a809b11242ca94a72ad210fc026812f247a0b6a026c595087e112422680ed04c255a40088ea307ce0134151811106c61b3c4188e96809b113422485ab0b2a529cab4843f002201341b184b505fd01362928a6f0d9e019c207840107c2091404b82371b8e02e40268dcc811710fc00881f90822022c151822d05b2088c2ea853714de14946ba8d351f7601347e140ed802203b407f823512f903fe00882e481db08f40d580f105ce38ca071ced90e5e0adc2408a1a816f02dc1264049821e0122070c61319f9035e02f80e680971f443bc86d300962592060c5ed217618cc08d84c300d902de040817700be0922056c0b505621f5a007c763001d006e54180110d7a136c1a88001069a1d9c00d912306d63872053c025025101ce0398a8f06462a32039c339064e2c5a038c13d06820a42035c33f16d9018637f859a80bf0164030805f0d7a163c93a83de80d315c4217832e80c3009c35e80590b1e4844332920d0c1218f407d883106aa138c0dd909480bf1af40d340598d7601a42c7802706d2101c02c805f0ae24fc48b6803700c203040e3850080c31aec03493710cc9017e0ab819e80b301641b480370ee5016602f8369006e10340308455011e0164ae080698d76163c0bf866680c3017c35d95d726fd017e8b6840d06d2101c01b845108b60a040ee4059880e1aec2c78667241a14042bc863d25be08fc0dd80a68033016400c8a210252249c281401983de006402cc001001a008e2408e24803343ac1e2801b1461003e2c586cd109a09d4878400d801a2cec0388ae91d9e0036397805f14ea00d4615801917ee0a8c574800f00b2003402e8c1d004655dc15693a30a4602da006c05f14ea0a8c00c8bf7006a30ac09a84f300c20164955812701c204649d185230a4e0034611842d0369018602f8a750f1a1e44414883f00e60184611405997ee0ce4574401980be02b402c90eb06a20a8c00c806880b3017402f8a7515d201ac00080030546035c68a834d17a61f2400b805902b1035e06b8c2900be0a8c00c89e100b900665748767064241bc0dd95d9183a04d48ab91410baa13b4193801917a6019424640d78d2202b65748c2900be29d406b803528d60a8c59d84ed02520d0407880ad17a60d2c02e800300d633bc67982a90a0255dc00b40ad95d20d043ac805f14ea07841d1813305fa1e6c056878c81af30ac2e6866510d502de29395e11845) (ReplayFast.packedGroup 6 0xe5c54b8a8b152207a42a6875d015a33649b180b505624fac43f802d217a160498e401b872e006c01a801909f20e2c547401b89d2197432f804d0e82006401a801b068a0d4403384bd0cba197c026801b09d240e402b8741068a0d44a6082a480cf0e04026801b09d240e432e865f00ae1d041a283512982006403383ef00e60a9403740738fc2571c861406f89f22a82033c04d003613a481c865d0cbe015c3a0834506a253041528544809b1c2c118804d0ec60efa026c38b0e161d8c11888b1006a0e5c0398208803300d400c806700ee148c026876300de006411888b1006a02e4104810b234a003203bc04d00eb00143b1871a80df0014026876300de148c38d406f8032197432f8001001a0344037807501fe45ac096407580de0064006803501364694593406f803200d4033c39707162c9a027c6810f86034a026c04d0fb61f9c3718019006a04a45ee804f001a0ad43af83db026a4032026c0190dc21b8c36a80350252013c15a83db01e601340ae82e300ce3d8c240800c80cf00d4371804f056a1c2402f808a809f04a4071404d9596047458f4045a18a01ea01bc1bb052d00a60008d78804f00d4134866504ce3b0cb01818e802f121c014400f81960d1c0034005801e0004002801700220c2200ec6db01ed005e2c9804e801f00441038001029e00d400284e9002e003c013872f020200dc240805b003a051c250401d806a10b48c295e1268a05b49a1801c806f00441038035165200dc326804d02960fd45a38967168100de02a814f0022533400e813300ce13fc1498ce8804f00d400b8001020e389200bc0112b6a000401a80371c4a00140998447013a0044103814f09d2005c4ba94cd017e009c09240178be2003407f8481019240b40c2801701061edc8bf807c806f0044ada800509d217c40ef8001006e00340c88011040e053c01a8023010202941c890e708a610b405140378022081c01a84e90a6625d46b4809f001e011408f81291b49009e0a58098803b01bca66935d0266486a007c0112b6900160008e250086003c07f8005004e00d42d5813b006e14ec03a945921be007203ac0350b56322a01bc0350b56552415384b90152044c07a80ef0a3d009e712800f01fe010c0138447089e043c15384b9015245cc07a803f00fd009e712800f01fe0044013858d006e081c4c140379c4a010c22984b90bc600dc0ca40279c4a001408081df027204940218415004e0a9c25c80f50c7a01dc09e4027802217c42918207021a048c3f4886711f24d6c2c180ca801f38940218011001e009c0468099097204bc1d0858d00ea16ac0498195294e0fd41f040758022003c01380991c4a010c04684b9025e0e842c685b9000a003406485f1006a17f408381df00ea0e441fa8111256a180cac840998b264cc431e81a4811b003c008808c804f003c0088027011b081c9988098804f575400780051c4a010c00882a7025e003401383a10b1a032403a8107006a55242d5876901261704a5381510456156483080fb0cda02343c2812a80eb16e400680110be2077c66483910fd24ad43dc8607002e492c8a990f504aa082c13f80df00ea125a064c4810101009e0978011266200d42fe8037020e0e5c084400f800a389402185f1004e0324153800d090202040f5800f0c9a164c0a580e52a9202240758393093e1b5c041400f8022003a064c011040e110c2d580c908e227640a986ce804f00140088027040e110c2d5902d019210943d98499217e06f40e5853b01f205943b58716804f0044013800f8d9e003c049815388160e9a013c59301ea052c072863d0bc6009c1f041518c0255a432a414f808638920a5c65d042d04c6a57813081c7336c1c283da80130024071407f801201fa034c0090489009e0138068828f002410240c9804e032209fc00908f9036e01380da82170024085401980120062007c027001d04f601382ae805f009c01740a38012028a049c009012500f60048027007904ee00484b0827300241064137801205aa09ac00903f902560048094826700244a140eb804e03aa019c009006504c601382d680ef009c03b412f80120b82058c009016104b6004864482570024320412780122b92020c00900810236004808c824b002415b41178012053a04cc0090131001e00480068223009c290410f8012141a05dc00901750436004822c820f00240b9410180120b6207fc009054503de00487c681e7002449340ef804e4972076c02721dd039e013872081c3009c38340d7804e1c12069c0270e050346013860a819b00248a140cb801229ba063c0270af9031600486c08187009c2b940b7801228ea055c00914b902960048a6a813700245104089801229e2041c00914e502060048a5e80fb002452c4075801209aa038c00914c901b60048a3680d7002452a406380122a1a030c0091495016e0048a1c80ab00245124053801227fa025c009143101260048a84808b002450340298012298200ac00914d1004e5318009825a0022005c683002900260948009010200a4073800b03e241cc965834b23e2058c05b87bd0b95002e0448009010200a406b80e70022004c22580490d720114185800a80930024040802901ae01f400980090112020401480b702c62e8c01380e7044a0d5408b82110541004e0048089010200a405b81631746))) (q (ReplayFast.packedGroup 6 0x1e00180011c5e00242fc801300b20074006400380261b643b98003012a09949e640038006088c00087730db2025401c80130016001c02f8463003200440a2801a8033000471780090bf219d4a358675000e1b6401c8773012a000c005808f000238bc00485f9069e455c15983ef086d001e36c8773012a000c0008e2f001217e437590ad000e082c2114007a496001c712400b800238bc00485f900261b643b98015002e010437590ad0cca002c211400980261b643b9808f04aa005400080090072000c04a807900320bbc073801702ce19940138041098216fa00cc6d90012000c11180011c5e006422084050822388c7128e210206259200cc009000600041118013028a006402f84630037025c71240198002240c70e400980260054004805f0391002600c80150002003c00b86eb215a1674129819700122ac200cc0011c5e00544b28029003619d467d814900322be200ec0130db2004401487730002005400f801d0952387a00ec0370c7a023c00e856104ce3f64022401f8052000418940138db20004043801306110046000840f00b20042007c00f0db1007601b863d261e13fc9a183d7008a007c2ba811a802b005401a84ed01e600040114015846a00a2004c009006a00540118c32802b0c843ef8009006a0ce40118c048013001401a804900c6007400a8025011213e40108339092e01449d1840d00b2002413d8eee804300d400e801500420eda012c03500921d7400e8015064241543f58791004a01b41a7806b0ace0222012c01d006a01243ae8015064241543f788430fd61ed40f280051c5e009427c8088804b0c84a85861b047607fc15286c71c51007601a801c804300d419c8014803b07bc8758767078a41bc010806c80370004008c0110b3a006c0028e2f1c4a017430d89648037094c008c0111c5e389400d801d19f6387c71680310c360b246f38025044641fc00b8436804b38b470f8017002238bc30d80fd0de2319421d401d8832006e0088e2f1c4a100400d86bf19f6009400e80dd013a005c0088e2f1c421e5c711843d280e199401a8054804b10047128cfb002238bc6a28e2d1c42112c22080250b0238ac711845f0121007630d8e2c8037004436c802d1c5a112c7128309002238bc30d801b1a46347400b8cef098e003200dc02b1c4a0c240088e2f0c36006c225844106e21004006801d006600bc7928017098e366a019cf2f002e131c6ce402f8c36176c62d855b0bf50076799878302063caa00dc02b089611047128309002238bc1b880d50c360074200801b001a19647d28f3301223d42016c40f0057112c712802b01b200340128e2c8057029c1844025808626e200ecd230dee347200dcf2b0dee3c92004c001000a002400286d88013005c7128309007e04cc0c98693215a04641328009019e4f343b940178022005a00cc61b1c49005e36c8013804a003e01f80c50ee5001e375800706720d0409287df01950026092801301e20f6c00780090275004e00c82210026005c20f841d26de04a49dd932904d20414017804707fd006600b801900274eec001803b00f225c408280130442103c00b8005025209a416180b10ee6045c125401380ca001c08c801b064204a400180350cca0434009835102aa5634092401b800604a400d90eb0036002407f810d024a1354003401b800e04dc31b80ca8033094c00e40178026016433a401381fe13e400340098012017c02c80170229002600480130032001411c9039046a0004015401980121afc5414009800a004c3b1871b002e002435f82530db6000401a86e3010a3872004c235002e004c00c865f006a001400d86e3018e00b400086d90152110420e83f701ae38940a680091d7603da016c65f0036005c1268cdf0839006e0098074802f00d40098017000a103c22d810f0176036a00bc0130cba197c3b18005002e1d0439e80d100ae006c81492ef0142114200dc013002e197432f8057003200d4094801b005a09b4054402d8cba197c02b87d50a1a00d409480d100ca00642028353044609b4712800700d204040928d931b3621240c5401b86a2000a00bc0050026197432f87630036005c01684050262090401e402d8ec6006c00b850d04621b8c31480350252004c00c80d70b76050c18a910880371d8c0708140802f000c32e865f068a1a0c85280350ec6005c07493ed0199005e01a81290026197432f8345076a429400c8017000202a200bc005080a013c22b945d09bd004e0008013003200d409483db10da389409483db090203ca009c019005a048400d8035025204fc009801700020e5c019832701e21afc6d140338cba197c02680d1006a040400080570a46153441d88410f821e1c0258b35162a2c6c14681ff0065012e0ba8ddf078e2c42019c34d039a085200bc013005a00d400d865d0cbe013402b80d10a460e5c0808001002e2ca46ef8b0e802700b400d865d0cbe013402b80d10c06148c00c80350c9a012c009805b0202000400bc3391125004e09f8121071a01c40928033016e02ac3ae854d287602f441f883b00c24fac413881307d213342348485084246ac95680170025012e01680350032006c32e865f009a03442918397027e04042a6883f0f22159c722804a805b00d4016839700a500b600d865d0cbe013402b80d10c06148c01a8691000e) (q (ReplayFast.packedGroup 2 0x471780090bf21b643b9808f0006003c0938029000e19d400684bf1c3d000e001801500261b643b9800b279a558c060400b8006000471780090bf2004c3b986d9002a002c00b804109860a6402e400b8db202bc00180011c5e00242fc80130ee6023c003867528d6455c05980c30566017c31980ed083d) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38435 : (runProg 6 (evenMask 217) (s38435,get4 s38435 0) p38435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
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
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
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
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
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
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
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
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h18 h22 h26 h48 h76 h82 h86 h88 h90 h94 h100 h102 h104 h106 h120
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s38435 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z922,(R Z4734 u76 76),Z922,Z922⟩,⟨(R u100 Z1846 100),Z5746,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7190 u18 18) u82 82),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u100 Z186 100),Z3875,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u22 (R Z1101 u18 18) 22),Z4897,(R u22 (R Z1101 u18 18) 22),(R u22 (R Z1101 u18 18) 22)⟩,⟨(R u48 Z2050 48),(R (R (R Z6208 u18 18) u82 82) u104 104),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z3050 127),(R (R Z7269 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4138,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1356,Z5061,Z1356,Z1356⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z6753 u18 18) u82 82) u94 94),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3199,(R Z7511 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z692,Z4464,Z692,Z692⟩,⟨(R u26 Z1506 26),(R Z5292 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2542 49),(R (R Z7043 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3359,(R Z7692 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R Z4761 u106 106),Z969,Z969⟩,⟨Z1871,(R Z5842 u106 106),Z1871,Z1871⟩,⟨Z2878,(R (R (R Z7206 u18 18) u82 82) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R Z269 u38 38),Z3984,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u22 Z1184 22),(R Z4925 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2135,(R Z6362 u88 88),Z2135,Z2135⟩,⟨Z3094,(R (R Z7288 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u26 Z475 26),Z4188,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1394,(R Z5135 u120 120),Z1394,Z1394⟩,⟨Z2347,(R Z6804 u88 88),Z2347,Z2347⟩,⟨(R u63 Z3232 63),(R Z7533 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4510,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5447 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2609 49),(R Z7089 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,Z7747,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,Z4807,Z1004,Z1004⟩,⟨(R u102 Z1957 102),Z6016,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2952 113),(R (R Z7224 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4040 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1200,(R (R Z4984 u76 76) u106 106),Z1200,Z1200⟩,⟨Z2152,(R Z6604 u104 104),Z2152,Z2152⟩,⟨Z3114,(R Z7399 u88 88),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z557 79),Z4252,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1410 26),(R Z5180 u120 120),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6901 u18 18) u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3257 127),(R Z7555 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4628,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1655 u94 94),(R Z5506 u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2670 u36 36),Z7134,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3536,Z7811,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),Z4853,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1980,(R (R (R Z6178 u18 18) u82 82) u88 88),Z1980,Z1980⟩,⟨(R Z3012 u106 106),(R (R (R Z7244 u18 18) u82 82) u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z372,(R Z4080 u76 76),Z372,Z372⟩,⟨(R u26 Z1289 26),(R Z5034 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2237,Z6684,Z2237,Z2237⟩,⟨(R u127 Z3153 127),(R Z7492 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4364,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1464,Z5246,Z1464,Z1464⟩,⟨(R u113 Z2526 113),(R Z6932 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7634 u94 94),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4676,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1736 u36 36),Z5658,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2731 113),Z7169,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z943,(R Z4743 u76 76),Z943,Z943⟩,⟨(R u100 Z1853 100),(R Z5818 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2826 63),(R (R Z7194 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3879,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1142,(R Z4904 u76 76),Z1142,Z1142⟩,⟨Z2086,(R (R Z6216 u18 18) u82 82),Z2086,Z2086⟩,⟨(R u127 Z3061 127),(R (R (R Z7276 u18 18) u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4146,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,Z5071,Z1366,Z1366⟩,⟨Z2303,(R (R Z6759 u18 18) u82 82),Z2303,Z2303⟩,⟨Z3208,(R (R (R Z7515 u88 88) u94 94) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z696,Z4472,Z696,Z696⟩,⟨Z1510,(R Z5297 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2547 49),(R (R Z7048 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,(R (R Z7714 u94 94) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z977,Z4769,Z977,Z977⟩,⟨(R Z1894 u38 38),(R (R Z5850 u106 106) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2883,(R (R (R Z7210 u18 18) u82 82) u88 88),Z2883,Z2883⟩⟩,⟨⟨Z284,Z4002,Z284,Z284⟩,⟨Z1188,(R Z4931 u76 76),Z1188,Z1188⟩,⟨Z2140,(R Z6398 u88 88),Z2140,Z2140⟩,⟨Z3099,(R (R Z7292 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4206,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1398 26),(R Z5145 u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u48 Z2352 48),(R Z6822 u104 104),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3237 63),(R Z7537 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4528 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5458,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),(R Z7093 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3465,Z7755,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4812,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1967 102),Z6072,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2958 113),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4048,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1235,(R Z4990 u76 76),Z1235,Z1235⟩,⟨Z2156,Z6624,Z2156,Z2156⟩,⟨Z3118,(R Z7407 u88 88),Z3118,Z3118⟩⟩,⟨⟨Z580,Z4326,Z580,Z580⟩,⟨Z1414,(R Z5191 u120 120),Z1414,Z1414⟩,⟨(R u48 Z2465 48),(R (R Z6905 u18 18) u82 82),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u127 Z3261 127),(R Z7559 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4638 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5605 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2681 100),Z7144,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3551,(R Z7825 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z152,Z3848,Z152,Z152⟩,⟨Z1075,Z4858,Z1075,Z1075⟩,⟨(R Z2001 u47 47),(R (R Z6186 u18 18) u82 82),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7248 u18 18) u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z378,(R (R Z4096 u76 76) u106 106),Z378,Z378⟩,⟨(R u26 Z1295 26),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2242,Z6719,Z2242,Z2242⟩,⟨(R u127 Z3164 127),(R Z7498 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4424,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,(R Z5255 u120 120),Z1490,Z1490⟩,⟨(R u113 Z2530 113),(R Z6955 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7640 u94 94),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4692,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1765,(R Z5688 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z951,(R Z4749 u76 76),Z951,Z951⟩,⟨(R u100 Z1860 100),(R Z5825 u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2850 127),(R (R Z7198 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,(R Z4913 u76 76),Z1168,Z1168⟩,⟨Z2121,(R (R Z6224 u18 18) u82 82),Z2121,Z2121⟩,⟨Z3071,(R (R Z7280 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),(R Z4164 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,Z5094,Z1371,Z1371⟩,⟨(R Z2319 u47 47),(R (R Z6763 u18 18) u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3217,(R (R Z7519 u88 88) u94 94),Z3217,Z3217⟩⟩,⟨⟨Z706,(R Z4488 u106 106),Z706,Z706⟩,⟨(R u22 Z1514 22),(R Z5304 u120 120),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2570 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3434,(R Z7725 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z987,(R Z4777 u106 106),Z987,Z987⟩,⟨(R u102 Z1901 102),(R Z5867 u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2914 49),(R (R (R Z7214 u18 18) u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z294 u86 86),Z4007,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1192,(R Z4936 u76 76),Z1192,Z1192⟩,⟨Z2144,(R Z6494 u94 94),Z2144,Z2144⟩,⟨Z3106,(R (R Z7313 u88 88) u104 104),Z3106,Z3106⟩⟩,⟨⟨Z512,(R Z4226 u106 106),Z512,Z512⟩,⟨Z1402,Z5166,Z1402,Z1402⟩,⟨(R u48 Z2360 48),Z6870,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3248 127),(R Z7543 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4536,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1617,(R Z5481 u106 106),Z1617,Z1617⟩,⟨(R u113 Z2634 113),Z7112,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,Z7762,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1021 u88 88),(R Z4835 u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6088,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2977,(R (R Z7236 u18 18) u82 82),Z2977,Z2977⟩⟩,⟨⟨Z349,(R Z4056 u76 76),Z349,Z349⟩,⟨Z1274,(R (R Z5005 u76 76) u106 106),Z1274,Z1274⟩,⟨Z2191,(R Z6636 u104 104),Z2191,Z2191⟩,⟨Z3122,(R Z7423 u94 94),Z3122,Z3122⟩⟩,⟨⟨Z587,(R Z4342 u106 106),Z587,Z587⟩,⟨Z1438,(R Z5219 u120 120),Z1438,Z1438⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6909 u18 18) u82 82),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u63 Z3266 63),(R Z7563 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4646,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5630,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2688,(R Z7152 u104 104),Z2688,Z2688⟩,⟨Z3572,Z7836,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3860,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u22 Z1084 22),Z4882,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2024 u104 104),(R (R (R Z6192 u18 18) u82 82) u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3023 63),(R (R Z7254 u18 18) u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4110 u76 76) u120 120),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1304 26),(R Z5045 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u48 Z2248 48),Z6742,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3177,(R Z7503 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),Z4440,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1495 u94 94),Z5262,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2534 113),Z7026,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,Z7651,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z792 79),Z4708,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1788 u36 36),Z5730,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,(R (R (R Z7181 u18 18) u82 82) u104 104),Z2753,Z2753⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z964,Z4755,Z964,Z964⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5836 u120 120),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2866,(R (R (R Z7202 u18 18) u82 82) u88 88),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z239 65),(R Z3976 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),(R Z4919 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2130 u106 106),(R (R Z6232 u18 18) u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3087,(R (R Z7284 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨Z459,(R Z4178 u120 120),Z459,Z459⟩,⟨Z1389,(R Z5120 u106 106),Z1389,Z1389⟩,⟨Z2342,(R Z6796 u88 88),Z2342,Z2342⟩,⟨(R Z3226 u94 94),(R Z7525 u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z715,(R Z4502 u120 120),Z715,Z715⟩,⟨(R u26 (R u22 Z1518 22) 26),Z5312,(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨Z2594,(R Z7085 u88 88),Z2594,Z2594⟩,⟨Z3452,(R Z7730 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z991 u18 18),Z4800,(R Z991 u18 18),(R Z991 u18 18)⟩,⟨Z1911,(R (R Z5964 u18 18) u82 82),Z1911,Z1911⟩,⟨(R u113 Z2940 113),(R (R Z7218 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4024 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u22 Z1196 22),(R Z4964 u76 76),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2148,Z6568,Z2148,Z2148⟩,⟨Z3110,(R Z7318 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z550 79),Z4236,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1406 26),(R Z5173 u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u102 Z2382 102),(R Z6887 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3252 127),(R (R Z7549 u88 88) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4550,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1630,(R (R Z5491 u106 106) u120 120),Z1630,Z1630⟩,⟨Z2647,Z7128,Z2647,Z2647⟩,⟨Z3528,Z7786,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1026 22),(R Z4842 u106 106),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u102 Z1975 102),Z6148,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u26 Z2984 26),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z359,(R Z4072 u76 76),Z359,Z359⟩,⟨(R Z1283 u90 90),(R Z5011 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2217,Z6660,Z2217,Z2217⟩,⟨(R u63 Z3128 63),Z7479,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z591,Z4352,Z591,Z591⟩,⟨(R Z1445 u76 76),(R Z5240 u106 106),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2515 49),(R (R Z6913 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7567 u94 94),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4662 u106 106) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,(R Z5644 u120 120),Z1712,Z1712⟩,⟨Z2700,Z7160,Z2700,Z2700⟩,⟨Z3579,Z7846,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3866,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u22 Z1091 22),(R Z4888 u106 106),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2029,(R (R Z6200 u18 18) u82 82),Z2029,Z2029⟩,⟨(R u63 Z3036 63),(R (R Z7261 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4118 u76 76),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 (R Z1312 u18 18) 26),(R (R Z5055 u76 76) u120 120),(R u26 (R Z1312 u18 18) 26),(R u26 (R Z1312 u18 18) 26)⟩,⟨(R u48 Z2255 48),(R (R Z6749 u18 18) u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3195,(R Z7507 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z688,Z4452,Z688,Z688⟩,⟨(R u26 Z1501 26),(R Z5285 u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2538 113),(R (R (R Z7039 u18 18) u82 82) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3328,Z7674,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4728 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1798 100),(R Z5736 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u22 Z2768 22),(R (R Z7185 u18 18) u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z925,(R Z4736 u76 76),Z925,Z925⟩,⟨(R u100 Z1847 100),(R Z5750 u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2806,(R (R (R Z7191 u18 18) u82 82) u94 94),Z2806,Z2806⟩⟩,⟨⟨(R Z188 u76 76),Z3876,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 (R Z1102 u18 18) 22),(R Z4901 u120 120),(R u22 (R Z1102 u18 18) 22),(R u22 (R Z1102 u18 18) 22)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z6210 u18 18) u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3051 127),(R (R Z7270 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4140,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1362,Z5062,Z1362,Z1362⟩,⟨Z2295,(R (R Z6754 u18 18) u82 82),Z2295,Z2295⟩,⟨Z3200,(R (R Z7512 u88 88) u94 94),Z3200,Z3200⟩⟩,⟨⟨Z693,Z4466,Z693,Z693⟩,⟨(R u26 Z1507 26),(R Z5293 u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2543 49),(R (R Z7044 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R Z7696 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z4763,Z970,Z970⟩,⟨Z1886,(R (R Z5844 u106 106) u120 120),Z1886,Z1886⟩,⟨Z2880,(R (R (R Z7207 u18 18) u82 82) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z275,Z3992,Z275,Z275⟩,⟨(R u22 Z1185 22),(R Z4926 u76 76),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2137,(R Z6372 u88 88),Z2137,Z2137⟩,⟨Z3095,(R (R Z7289 u18 18) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u26 Z478 26),Z4194,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1395 26),Z5137,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2348,(R Z6805 u88 88),Z2348,Z2348⟩,⟨(R u63 Z3233 63),(R Z7534 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4512,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5451 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R Z7090 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R Z7752 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,Z4808,Z1005,Z1005⟩,⟨(R u102 Z1958 102),Z6024,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2953 113),(R (R Z7225 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4042,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1201,(R Z4985 u76 76),Z1201,Z1201⟩,⟨Z2153,Z6608,Z2153,Z2153⟩,⟨Z3115,(R (R Z7400 u88 88) u94 94),Z3115,Z3115⟩⟩,⟨⟨(R Z562 u76 76),Z4318,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1411,(R Z5184 u120 120),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6902 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7556 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4630,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5507 u120 120),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2671 u36 36),Z7136,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3540,Z7814,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z139,Z3831,Z139,Z139⟩,⟨(R Z1071 u86 86),Z4854,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1983,(R (R (R Z6180 u18 18) u82 82) u88 88),Z1983,Z1983⟩,⟨(R Z3013 u90 90),(R (R (R Z7245 u18 18) u82 82) u94 94),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z374,(R Z4090 u76 76),Z374,Z374⟩,⟨(R u26 Z1291 26),(R Z5035 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2238,Z6688,Z2238,Z2238⟩,⟨(R u127 Z3154 127),(R (R Z7494 u88 88) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4366,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1465,Z5247,Z1465,Z1465⟩,⟨(R u113 Z2527 113),(R Z6947 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),(R (R Z7636 u94 94) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4682 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1737 u38 38),(R Z5660 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2732 113),Z7171,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z948,(R (R Z4744 u76 76) u106 106),Z948,Z948⟩,⟨(R u100 Z1854 100),(R (R Z5820 u106 106) u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2846 127),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1153,(R Z4906 u76 76),Z1153,Z1153⟩,⟨Z2087,(R (R Z6218 u18 18) u82 82),Z2087,Z2087⟩,⟨(R u127 Z3062 127),(R (R (R Z7277 u18 18) u82 82) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4148,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1367,Z5072,Z1367,Z1367⟩,⟨Z2304,(R (R Z6760 u18 18) u82 82),Z2304,Z2304⟩,⟨Z3209,(R (R Z7516 u88 88) u94 94),Z3209,Z3209⟩⟩,⟨⟨Z697,Z4482,Z697,Z697⟩,⟨(R u26 (R u22 Z1511 22) 26),(R Z5300 u120 120),(R u26 (R u22 Z1511 22) 26),(R u26 (R u22 Z1511 22) 26)⟩,⟨(R u49 Z2549 49),(R (R Z7049 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3399,(R (R Z7716 u94 94) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨Z978,Z4771,Z978,Z978⟩,⟨(R Z1896 u38 38),(R (R Z5851 u106 106) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2884,(R (R (R Z7211 u18 18) u82 82) u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u102 Z286 102),Z4004,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1189,(R Z4932 u76 76),Z1189,Z1189⟩,⟨Z2141,Z6456,Z2141,Z2141⟩,⟨Z3100,(R Z7308 u88 88),Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4210,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1399,Z5146,Z1399,Z1399⟩,⟨Z2354,(R (R Z6832 u94 94) u104 104),Z2354,Z2354⟩,⟨(R u63 Z3238 63),(R Z7538 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4530,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5461 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),(R Z7094 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3467,Z7756,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4827,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1968 102),(R Z6076 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2961,(R (R Z7233 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),(R Z4050 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1236 26),(R (R Z4995 u76 76) u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2158,Z6625,Z2158,Z2158⟩,⟨Z3119,(R Z7408 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z581,Z4328,Z581,Z581⟩,⟨Z1425,Z5211,Z1425,Z1425⟩,⟨(R u48 (R Z2475 u47 47) 48),(R (R (R Z6906 u18 18) u82 82) u94 94),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u127 Z3263 127),(R Z7560 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4640 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5606,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2682,Z7146,Z2682,Z2682⟩,⟨Z3553,(R Z7826 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z158,Z3854,Z158,Z158⟩,⟨(R u22 Z1078 22),(R Z4876 u106 106),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R Z2002 u47 47),(R (R Z6188 u18 18) u82 82),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7251 u18 18) u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z380,(R Z4098 u76 76),Z380,Z380⟩,⟨(R u26 Z1298 26),(R (R Z5040 u76 76) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u48 Z2243 48),(R Z6720 u94 94),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3165 127),(R Z7499 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4426,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1491,Z5256,Z1491,Z1491⟩,⟨(R u113 Z2531 113),(R (R Z6985 u94 94) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R Z7641 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4698 u120 120),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1782,(R Z5705 u120 120),Z1782,Z1782⟩,⟨(R u113 Z2743 113),(R (R (R Z7177 u18 18) u82 82) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,(R Z4750 u76 76),Z952,Z952⟩,⟨(R u100 Z1864 100),(R Z5829 u120 120),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u127 Z2852 127),(R (R Z7199 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1171,(R (R Z4914 u76 76) u106 106),Z1171,Z1171⟩,⟨Z2122,(R (R Z6226 u18 18) u82 82),Z2122,Z2122⟩,⟨Z3080,(R (R Z7281 u18 18) u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z450 65),Z4168,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,(R Z5095 u106 106),Z1375,Z1375⟩,⟨Z2326,(R Z6765 u88 88),Z2326,Z2326⟩,⟨Z3220,(R (R Z7520 u88 88) u94 94),Z3220,Z3220⟩⟩,⟨⟨Z708,Z4492,Z708,Z708⟩,⟨(R u22 Z1515 22),Z5305,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2572 113),(R Z7054 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3436,(R Z7726 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,(R Z4781 u120 120),Z988,Z988⟩,⟨(R u102 Z1905 102),(R Z5872 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2920 49),(R (R Z7215 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,Z4008,Z300,Z300⟩,⟨(R u22 Z1193 22),(R Z4955 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2145,(R (R Z6508 u94 94) u104 104),Z2145,Z2145⟩,⟨Z3107,(R Z7315 u88 88),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z518 15),(R Z4228 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1403,Z5167,Z1403,Z1403⟩,⟨(R u48 Z2361 48),Z6873,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3249 127),(R Z7545 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4542 u120 120),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1627,(R Z5485 u120 120),Z1627,Z1627⟩,⟨(R u113 Z2635 113),Z7117,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,Z7765,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4836,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6096,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u26 Z2978 26),(R (R Z7237 u18 18) u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z353,(R Z4062 u76 76),Z353,Z353⟩,⟨Z1277,(R Z5006 u76 76),Z1277,Z1277⟩,⟨(R Z2211 u47 47),(R Z6640 u104 104),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3123,Z7432,Z3123,Z3123⟩⟩,⟨⟨Z588,(R Z4344 u106 106),Z588,Z588⟩,⟨(R (R Z1441 u76 76) u90 90),Z5220,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7564 u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4648,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5635 u106 106) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2689 100),(R Z7153 u104 104),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3575,Z7839,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3861,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u22 Z1085 22),(R Z4884 u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2025 u104 104),(R (R Z6194 u18 18) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3024 63),(R (R Z7255 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4112 u76 76) u120 120),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1307 26),(R Z5049 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u48 Z2249 48),Z6743,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3182,(R Z7504 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z660 79),(R Z4444 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1496 u94 94),(R Z5265 u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2535 113),Z7027,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3321,(R Z7670 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4722 u120 120),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1789 u36 36),(R Z5732 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u22 Z2757 22),(R (R Z7182 u18 18) u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z965,Z4756,Z965,Z965⟩,⟨(R u100 Z1868 100),(R Z5838 u106 106),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2871,(R (R (R Z7203 u18 18) u82 82) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z244,Z3978,Z244,Z244⟩,⟨(R Z1180 u88 88),(R Z4920 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2131 u106 106),(R Z6268 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3091,(R (R Z7285 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z463,(R Z4180 u120 120),Z463,Z463⟩,⟨Z1390,(R Z5124 u120 120),Z1390,Z1390⟩,⟨Z2343,(R (R Z6799 u88 88) u104 104),Z2343,Z2343⟩,⟨(R Z3227 u94 94),(R Z7526 u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4504 u120 120),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u26 Z1519 26),Z5432,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2596 49),(R Z7086 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3454,Z7737,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z992 u18 18),Z4802,(R Z992 u18 18),(R Z992 u18 18)⟩,⟨Z1923,Z6000,Z1923,Z1923⟩,⟨(R u113 Z2943 113),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4028,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u22 Z1197 22),(R Z4965 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2149,Z6580,Z2149,Z2149⟩,⟨Z3111,(R Z7336 u104 104),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z551 79),(R Z4242 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1407 26),(R (R Z5175 u106 106) u120 120),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u102 Z2383 102),Z6895,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3253 127),(R (R Z7551 u88 88) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4552,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1631,(R Z5492 u106 106),Z1631,Z1631⟩,⟨Z2656,Z7131,Z2656,Z2656⟩,⟨Z3530,Z7793,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,(R Z4846 u120 120),Z1063,Z1063⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z6170 u18 18) u82 82),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2986,(R (R (R (R Z7241 u18 18) u82 82) u94 94) u104 104),Z2986,Z2986⟩⟩,⟨⟨Z365,(R Z4074 u76 76),Z365,Z365⟩,⟨(R Z1285 u90 90),(R (R Z5029 u76 76) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2219,Z6668,Z2219,Z2219⟩,⟨(R u63 Z3140 63),Z7485,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,(R Z4358 u120 120),Z618,Z618⟩,⟨(R (R Z1446 u76 76) u90 90),Z5241,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2518 49),(R (R Z6914 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),Z7573,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4664 u106 106) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5650 u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),Z7162,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3589⟩⟩,⟨⟨⟨Z179,Z3868,Z179,Z179⟩,⟨(R u22 Z1092 22),(R Z4891 u120 120),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u48 Z2038 48),(R (R Z6202 u18 18) u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u63 Z3037 63),(R (R Z7263 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R Z4120 u76 76),Z406,Z406⟩,⟨(R u26 (R Z1314 u18 18) 26),(R Z5056 u76 76),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2258,(R (R (R Z6750 u18 18) u82 82) u88 88),Z2258,Z2258⟩,⟨Z3196,(R Z7508 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z689,(R Z4458 u120 120),Z689,Z689⟩,⟨(R u22 Z1502 22),(R Z5289 u120 120),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2539 113),(R (R Z7040 u18 18) u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3351,Z7677,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4730,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1799 100),(R Z5737 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2774 u38 38),(R (R Z7186 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,(R Z4738 u76 76),Z940,Z940⟩,⟨(R u100 Z1848 100),(R Z5751 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2814 63),(R (R Z7192 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,Z3877,Z194,Z194⟩,⟨Z1129,(R Z4902 u120 120),Z1129,Z1129⟩,⟨Z2083,(R (R Z6212 u18 18) u82 82),Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R (R (R Z7273 u18 18) u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1363,(R Z5066 u106 106),Z1363,Z1363⟩,⟨Z2300,(R (R Z6756 u18 18) u82 82),Z2300,Z2300⟩,⟨Z3201,(R (R Z7513 u88 88) u94 94),Z3201,Z3201⟩⟩,⟨⟨Z694,Z4468,Z694,Z694⟩,⟨(R u22 Z1508 22),(R (R Z5295 u106 106) u120 120),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2544 49),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R Z7703 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,(R Z4765 u120 120),Z975,Z975⟩,⟨Z1891,(R Z5845 u106 106),Z1891,Z1891⟩,⟨Z2881,(R (R (R (R Z7208 u18 18) u82 82) u88 88) u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u102 Z277 102),Z3998,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u22 Z1186 22),(R Z4929 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2138,(R (R Z6374 u88 88) u104 104),Z2138,Z2138⟩,⟨Z3096,(R (R Z7290 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4202,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1396 26),Z5140,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u48 Z2349 48),(R Z6811 u104 104),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 Z3234 63),(R Z7535 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4522,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5456,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),(R Z7091 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3463,(R Z7753 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3763,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1006,(R Z4810 u120 120),Z1006,Z1006⟩,⟨(R u102 Z1959 102),(R (R Z6034 u18 18) u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2955 113),(R (R Z7226 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4044,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1202,(R (R Z4988 u76 76) u120 120),Z1202,Z1202⟩,⟨Z2154,Z6612,Z2154,Z2154⟩,⟨Z3116,(R (R Z7404 u88 88) u104 104),Z3116,Z3116⟩⟩,⟨⟨Z574,Z4320,Z574,Z574⟩,⟨Z1412,Z5186,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6903 u18 18) u82 82) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R Z7557 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4632,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),Z5600,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2672 u36 36),Z7139,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3545,(R Z7821 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,⟨(R Z1072 u86 86),(R Z4856 u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1998 u47 47),(R (R Z6182 u18 18) u82 82),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R (R Z7246 u18 18) u82 82) u94 94),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z375,(R Z4092 u76 76),Z375,Z375⟩,⟨(R u26 Z1292 26),(R (R Z5036 u76 76) u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2240,Z6696,Z2240,Z2240⟩,⟨(R u127 Z3162 127),(R Z7496 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4368,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,Z5250,Z1470,Z1470⟩,⟨(R u113 Z2528 113),(R (R Z6948 u88 88) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),(R Z7637 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4684 u120 120),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5662,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2733 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z949,(R Z4745 u76 76),Z949,Z949⟩,⟨(R u100 Z1858 100),(R Z5821 u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u127 Z2847 127),(R (R Z7196 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1154,(R Z4908 u76 76),Z1154,Z1154⟩,⟨Z2107,(R (R Z6220 u18 18) u82 82),Z2107,Z2107⟩,⟨(R u127 Z3063 127),(R (R Z7278 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z5089,Z1369,Z1369⟩,⟨Z2312,(R (R Z6761 u18 18) u82 82),Z2312,Z2312⟩,⟨Z3211,(R (R Z7517 u88 88) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z702,Z4484,Z702,Z702⟩,⟨(R u26 Z1512 26),Z5301,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2568 113),(R (R Z7050 u18 18) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3432,(R Z7722 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,Z4773,Z979,Z979⟩,⟨(R u102 Z1899 102),(R Z5860 u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2885,(R (R (R Z7212 u18 18) u82 82) u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u102 Z288 102),Z4005,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1190,(R (R Z4934 u76 76) u120 120),Z1190,Z1190⟩,⟨Z2142,Z6474,Z2142,Z2142⟩,⟨Z3101,(R (R Z7309 u88 88) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4212,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1400,Z5147,Z1400,Z1400⟩,⟨Z2355,(R Z6838 u94 94),Z2355,Z2355⟩,⟨(R u63 Z3241 63),(R Z7541 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4532,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5462,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z7095,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,Z7758,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4830,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1969 102),Z6080,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2965,(R (R Z7234 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),(R Z4052 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1261,(R Z5000 u76 76),Z1261,Z1261⟩,⟨Z2159,Z6628,Z2159,Z2159⟩,⟨Z3120,(R Z7410 u88 88),Z3120,Z3120⟩⟩,⟨⟨Z585,Z4340,Z585,Z585⟩,⟨Z1427,Z5214,Z1427,Z1427⟩,⟨(R u48 (R Z2476 u47 47) 48),(R (R Z6907 u18 18) u82 82),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3264,(R Z7561 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z752 79),Z4642,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5626,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2683 100),Z7148,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3563,(R Z7832 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3858,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u22 Z1079 22),(R Z4880 u120 120),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2015,(R (R (R Z6189 u18 18) u82 82) u94 94),Z2015,Z2015⟩,⟨Z3018,(R (R Z7252 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z390,(R Z4100 u76 76),Z390,Z390⟩,⟨(R u26 Z1300 26),(R (R Z5041 u76 76) u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2245,(R (R Z6731 u18 18) u82 82),Z2245,Z2245⟩,⟨(R u127 Z3166 127),(R (R Z7501 u88 88) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4428,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1492,Z5260,Z1492,Z1492⟩,⟨(R u113 Z2532 113),(R Z6987 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,Z7646,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z786 79),(R Z4700 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1783,(R Z5725 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2744 113),(R (R Z7178 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,Z4751,Z960,Z960⟩,⟨(R (R u100 Z1865 100) u104 104),Z5831,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R Z2855 u120 120),(R (R Z7200 u18 18) u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3930,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R Z4916 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2125,(R (R Z6228 u18 18) u82 82),Z2125,Z2125⟩,⟨Z3085,(R (R Z7282 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z452 65),Z4170,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,(R Z5099 u120 120),Z1376,Z1376⟩,⟨Z2327,(R Z6794 u88 88),Z2327,Z2327⟩,⟨Z3224,(R (R Z7521 u88 88) u94 94),Z3224,Z3224⟩⟩,⟨⟨Z710,Z4494,Z710,Z710⟩,⟨Z1516,(R Z5310 u120 120),Z1516,Z1516⟩,⟨(R u113 Z2573 113),(R Z7083 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3437,(R Z7727 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,Z4782,Z989,Z989⟩,⟨(R u102 Z1906 102),Z5956,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2929 49),(R (R (R Z7216 u18 18) u82 82) u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4018,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1194 22),(R (R Z4959 u76 76) u106 106),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2146,Z6548,Z2146,Z2146⟩,⟨Z3108,(R Z7316 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z519 15),Z4230,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1404,(R Z5169 u120 120),Z1404,Z1404⟩,⟨(R u48 Z2364 48),Z6880,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3250 127),(R (R Z7547 u88 88) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4544 u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1628,(R Z5488 u106 106),Z1628,Z1628⟩,⟨(R u113 Z2636 113),(R Z7123 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3510,Z7767,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,Z4837,Z1023,Z1023⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6102 u18 18) u82 82),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u26 Z2980 26),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z356,(R Z4064 u76 76),Z356,Z356⟩,⟨Z1280,(R (R Z5009 u76 76) u120 120),Z1280,Z1280⟩,⟨(R Z2212 u47 47),(R Z6652 u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3124,(R Z7440 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z589,Z4346,Z589,Z589⟩,⟨(R (R Z1443 u76 76) u90 90),Z5236,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2509 49),(R (R Z6911 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),(R Z7565 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4652 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5636 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2693 100),Z7158,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3577,Z7841,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z173,Z3863,Z173,Z173⟩,⟨(R u22 Z1086 22),(R (R Z4886 u106 106) u120 120),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2027 u104 104),(R (R Z6196 u18 18) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3025 63),(R (R Z7256 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4114 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 (R Z1310 u18 18) 26),(R Z5050 u76 76),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2252,Z6744,Z2252,Z2252⟩,⟨Z3188,(R (R Z7505 u88 88) u104 104),Z3188,Z3188⟩⟩,⟨⟨Z671,Z4446,Z671,Z671⟩,⟨(R Z1497 u94 94),Z5266,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2536 113),Z7033,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,(R Z7671 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4724 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1796 100),(R Z5733 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u22 Z2762 22),(R (R Z7183 u18 18) u82 82),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,Z4757,Z966,Z966⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z5840 u106 106) u120 120),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2872,(R (R (R (R Z7204 u18 18) u82 82) u88 88) u94 94),Z2872,Z2872⟩⟩,⟨⟨Z247,Z3980,Z247,Z247⟩,⟨Z1181,(R Z4922 u76 76),Z1181,Z1181⟩,⟨(R Z2133 u106 106),Z6310,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3092,(R (R Z7286 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u26 Z471 26),Z4182,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1392,Z5127,Z1392,Z1392⟩,⟨Z2344,(R Z6802 u88 88),Z2344,Z2344⟩,⟨(R Z3228 u94 94),(R Z7527 u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z719,Z4506,Z719,Z719⟩,⟨(R u22 Z1520 22),(R Z5436 u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2597 49),(R Z7087 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,Z7740,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z995,Z4805,Z995,Z995⟩,⟨(R u102 Z1955 102),(R Z6004 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2946 113),(R (R Z7222 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4032,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1198 22),(R Z4980 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2150,Z6597,Z2150,Z2150⟩,⟨Z3112,(R Z7349 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z555 79),(R Z4244 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1408 26),(R Z5176 u106 106),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2384,Z6896,Z2384,Z2384⟩,⟨(R u127 Z3254 127),(R Z7552 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4623 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5493 u106 106),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2665,Z7132,Z2665,Z2665⟩,⟨Z3531,Z7804,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,Z4851,Z1065,Z1065⟩,⟨Z1977,(R (R Z6172 u18 18) u82 82),Z1977,Z1977⟩,⟨Z2992,(R (R (R Z7242 u18 18) u82 82) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z366,(R Z4076 u76 76),Z366,Z366⟩,⟨(R Z1286 u90 90),(R Z5030 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2230,Z6672,Z2230,Z2230⟩,⟨(R u127 Z3151 127),(R Z7489 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4360 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1447,(R Z5244 u120 120),Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R (R Z6915 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7584 u94 94),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4668 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5651 u120 120),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2719 49),Z7163,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3873,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u22 Z1096 22),Z4892,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u48 Z2039 48),(R (R Z6204 u18 18) u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z3045 127),(R (R Z7264 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4124,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,Z5058,Z1341,Z1341⟩,⟨(R u48 Z2261 48),(R (R Z6751 u18 18) u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3197,(R Z7509 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z690,(R Z4460 u120 120),Z690,Z690⟩,⟨Z1504,Z5290,Z1504,Z1504⟩,⟨(R u113 Z2540 113),(R (R Z7041 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,Z7684,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4732,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1800 100),(R Z5740 u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 Z2787 102),(R (R Z7187 u18 18) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z941,(R Z4740 u76 76),Z941,Z941⟩,⟨(R u100 Z1852 100),(R Z5817 u106 106),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u63 Z2815 63),(R (R Z7193 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3878,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1130,Z4903,Z1130,Z1130⟩,⟨Z2084,(R (R Z6214 u18 18) u82 82),Z2084,Z2084⟩,⟨(R u127 Z3057 127),(R (R (R Z7275 u18 18) u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4144,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,(R Z5070 u120 120),Z1364,Z1364⟩,⟨Z2301,(R (R (R Z6757 u18 18) u82 82) u104 104),Z2301,Z2301⟩,⟨Z3203,(R (R Z7514 u88 88) u94 94),Z3203,Z3203⟩⟩,⟨⟨Z695,Z4470,Z695,Z695⟩,⟨(R u22 Z1509 22),(R Z5296 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2546 49),(R (R Z7047 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,(R Z7710 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z4766,Z976,Z976⟩,⟨(R Z1892 u38 38),(R Z5846 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2882,(R (R (R Z7209 u18 18) u82 82) u88 88),Z2882,Z2882⟩⟩,⟨⟨(R u102 Z282 102),Z4000,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1187,(R (R Z4930 u76 76) u106 106),Z1187,Z1187⟩,⟨Z2139,(R Z6390 u88 88),Z2139,Z2139⟩,⟨Z3097,(R (R Z7291 u18 18) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4204,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u26 Z1397 26),(R Z5141 u106 106),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u48 Z2351 48),(R Z6818 u94 94),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3236 63),(R Z7536 u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4524,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5457 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),(R Z7092 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3464,Z7754,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1016,Z4811,Z1016,Z1016⟩,⟨(R u102 Z1960 102),(R (R Z6036 u18 18) u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2956 113),(R (R (R Z7227 u18 18) u82 82) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4046,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1207,(R Z4989 u76 76),Z1207,Z1207⟩,⟨Z2155,Z6616,Z2155,Z2155⟩,⟨Z3117,(R Z7406 u88 88),Z3117,Z3117⟩⟩,⟨⟨Z579,Z4322,Z579,Z579⟩,⟨Z1413,(R Z5190 u120 120),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6904 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7558 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4637 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1659,(R Z5601 u106 106),Z1659,Z1659⟩,⟨(R Z2673 u36 36),Z7141,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3550,(R Z7824 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z146,Z3847,Z146,Z146⟩,⟨(R Z1074 u86 86),Z4857,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1999 u47 47),(R (R Z6184 u18 18) u82 82),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R (R Z7247 u18 18) u82 82) u94 94),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z377,(R (R Z4094 u76 76) u106 106),Z377,Z377⟩,⟨(R u26 Z1294 26),(R (R Z5037 u76 76) u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2241,(R (R Z6714 u18 18) u82 82),Z2241,Z2241⟩,⟨(R u127 Z3163 127),(R Z7497 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4422,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,(R Z5251 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2529 113),(R Z6949 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3297 127),(R Z7639 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4686,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5680 u106 106),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2738 113),(R (R (R Z7174 u18 18) u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z950,(R (R Z4748 u76 76) u120 120),Z950,Z950⟩,⟨(R u100 Z1859 100),(R Z5822 u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u127 Z2849 127),(R (R Z7197 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,(R Z4910 u76 76),Z1167,Z1167⟩,⟨Z2108,(R (R Z6222 u18 18) u82 82),Z2108,Z2108⟩,⟨Z3068,(R (R Z7279 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,Z5091,Z1370,Z1370⟩,⟨(R Z2318 u47 47),(R (R Z6762 u18 18) u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3214,(R (R Z7518 u88 88) u94 94),Z3214,Z3214⟩⟩,⟨⟨Z704,(R Z4486 u106 106),Z704,Z704⟩,⟨(R u26 Z1513 26),Z5302,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2569 113),(R (R Z7051 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3433,(R Z7723 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z4776,Z980,Z980⟩,⟨(R u102 Z1900 102),(R Z5861 u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2912,(R (R (R Z7213 u18 18) u82 82) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u102 Z291 102),Z4006,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1191,(R Z4935 u76 76),Z1191,Z1191⟩,⟨Z2143,Z6476,Z2143,Z2143⟩,⟨Z3105,(R Z7311 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4222,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1401,(R Z5165 u106 106),Z1401,Z1401⟩,⟨Z2358,(R Z6867 u104 104),Z2358,Z2358⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7542 u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4534,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨(R u113 Z2633 113),Z7108,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,Z7759,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1020 u82 82),(R Z4831 u106 106),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u102 Z1970 102),Z6084,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2966,(R (R Z7235 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z346 79),(R Z4054 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1273,(R Z5004 u76 76),Z1273,Z1273⟩,⟨Z2189,(R Z6632 u104 104),Z2189,Z2189⟩,⟨Z3121,Z7422,Z3121,Z3121⟩⟩,⟨⟨Z586,(R Z4341 u106 106),Z586,Z586⟩,⟨Z1429,(R Z5215 u106 106),Z1429,Z1429⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6908 u18 18) u82 82),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3265 63),(R Z7562 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4644,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5629 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2687 100),Z7151,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3566,Z7833,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3859,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u22 Z1080 22),Z4881,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2016,(R (R (R Z6190 u18 18) u82 82) u94 94),Z2016,Z2016⟩,⟨(R u63 Z3019 63),(R (R Z7253 u18 18) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4104 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1301 26),(R (R Z5044 u76 76) u120 120),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2246,(R Z6734 u88 88),Z2246,Z2246⟩,⟨Z3175,(R Z7502 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),Z4438,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1494 u94 94),(R Z5261 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2533 113),Z7023,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3319,Z7648,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z787 79),Z4704,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1786 u36 36),(R Z5729 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),(R (R Z7180 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,Z4753,Z961,Z961⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5835 u120 120),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2865,(R (R Z7201 u18 18) u82 82),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z238 65),(R Z3974 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),(R (R Z4918 u76 76) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2128,(R (R Z6230 u18 18) u82 82),Z2128,Z2128⟩,⟨Z3086,(R (R Z7283 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z455,Z4172,Z455,Z455⟩,⟨Z1388,Z5116,Z1388,Z1388⟩,⟨Z2329,(R (R Z6795 u88 88) u94 94),Z2329,Z2329⟩,⟨(R Z3225 u94 94),(R (R Z7524 u88 88) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z712,Z4496,Z712,Z712⟩,⟨(R u26 (R u22 Z1517 22) 26),(R Z5311 u120 120),(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨(R u113 Z2575 113),(R (R Z7084 u88 88) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3451,(R Z7729 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,Z4783,Z990,Z990⟩,⟨(R u102 Z1907 102),(R (R Z5962 u18 18) u82 82),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2932 49),(R (R Z7217 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4020,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1195 22),(R (R Z4963 u76 76) u120 120),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2147,Z6562,Z2147,Z2147⟩,⟨Z3109,(R Z7317 u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z531 15),Z4232,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1405 26),(R Z5172 u106 106),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2367,(R (R Z6884 u18 18) u82 82),Z2367,Z2367⟩,⟨(R u127 Z3251 127),(R (R Z7548 u88 88) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4548,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1629,(R Z5489 u106 106),Z1629,Z1629⟩,⟨Z2645,(R Z7127 u94 94),Z2645,Z2645⟩,⟨Z3527,Z7775,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1025 22),Z4838,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6104 u18 18) u82 82),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u26 Z2981 26),(R (R (R Z7239 u18 18) u82 82) u94 94),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z357,(R Z4070 u76 76),Z357,Z357⟩,⟨(R Z1282 u90 90),(R Z5010 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2214 u47 47),Z6656,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3127 63),(R Z7442 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z590,Z4348,Z590,Z590⟩,⟨(R (R Z1444 u76 76) u90 90),Z5239,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),(R (R Z6912 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R Z7566 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z758,(R Z4656 u106 106),Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5640 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2695 u120 120),Z7159,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3578,Z7845,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3864,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u22 Z1090 22),(R Z4887 u106 106),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R Z2028 u104 104),(R (R Z6198 u18 18) u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3031 63),(R (R Z7259 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4116 u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1311 26),(R (R Z5054 u76 76) u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u48 Z2254 48),(R (R Z6748 u18 18) u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3194,(R Z7506 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z680,Z4448,Z680,Z680⟩,⟨Z1499,Z5267,Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R (R Z7038 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,Z7673,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4726 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1797 100),(R (R Z5735 u106 106) u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u22 Z2766 22),(R (R Z7184 u18 18) u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,Z4760,Z967,Z967⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5841 u106 106),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2875,(R (R (R Z7205 u18 18) u82 82) u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u22 Z261 22),Z3982,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1183 22),(R Z4924 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R Z2134 u106 106),(R Z6354 u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3093,(R (R Z7287 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z472,Z4184,Z472,Z472⟩,⟨Z1393,(R Z5131 u106 106),Z1393,Z1393⟩,⟨Z2345,(R Z6803 u88 88),Z2345,Z2345⟩,⟨(R Z3229 u94 94),(R Z7530 u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z720 u94 94),Z4508,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5440 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),(R (R Z7088 u88 88) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,Z7744,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z996 u18 18),(R Z4806 u106 106),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R u102 Z1956 102),Z6008,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2947 113),(R (R Z7223 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4038 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1199,(R Z4983 u76 76),Z1199,Z1199⟩,⟨Z2151,Z6600,Z2151,Z2151⟩,⟨Z3113,Z7388,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z556 79),Z4248,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1409 26),(R Z5177 u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u102 Z2394 102),Z6897,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3255 127),(R Z7553 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4624 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5496 u120 120),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R Z2668 u36 36),Z7133,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3533,Z7807,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1069,(R Z4852 u106 106),Z1069,Z1069⟩,⟨Z1978,(R (R Z6174 u18 18) u82 82),Z1978,Z1978⟩,⟨Z3002,(R (R (R Z7243 u18 18) u82 82) u94 94),Z3002,Z3002⟩⟩,⟨⟨Z369,(R Z4078 u76 76),Z369,Z369⟩,⟨Z1287,(R (R Z5033 u76 76) u120 120),Z1287,Z1287⟩,⟨Z2236,Z6676,Z2236,Z2236⟩,⟨(R u127 Z3152 127),(R (R Z7490 u88 88) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4362,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1452,Z5245,Z1452,Z1452⟩,⟨(R u113 Z2525 113),(R (R Z6916 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),Z7629,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4672 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5656 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2727 113),Z7166,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3874,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u22 Z1100 22),(R Z4895 u120 120),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2040,(R (R (R Z6206 u18 18) u82 82) u104 104),Z2040,Z2040⟩,⟨(R u127 Z3049 127),(R (R Z7267 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4130,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,Z5060,Z1355,Z1355⟩,⟨(R u100 Z2276 100),(R (R Z6752 u18 18) u82 82),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3198,(R Z7510 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z691,Z4462,Z691,Z691⟩,⟨(R u26 (R u22 Z1505 22) 26),Z5291,(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨Z2541,(R (R (R Z7042 u18 18) u82 82) u94 94),Z2541,Z2541⟩,⟨Z3357,Z7685,Z3357,Z3357⟩⟩,⟨⟨Z917,(R Z4733 u76 76),Z917,Z917⟩,⟨Z1817,(R Z5744 u120 120),Z1817,Z1817⟩,⟨(R u102 Z2796 102),(R (R (R Z7188 u18 18) u82 82) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38435 ok38435)
