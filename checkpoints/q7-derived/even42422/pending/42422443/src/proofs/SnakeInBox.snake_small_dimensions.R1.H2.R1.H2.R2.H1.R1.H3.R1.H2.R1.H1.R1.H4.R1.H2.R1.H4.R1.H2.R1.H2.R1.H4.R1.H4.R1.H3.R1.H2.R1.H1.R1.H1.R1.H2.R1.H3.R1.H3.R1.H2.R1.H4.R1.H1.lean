import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s29697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 9002947964452679057476) (lf 57349)) (node (lf 319523) (lf 136350717116456) (lf 319523) (lf 319523)) (node (lf 680003) (lf 860280998322323492) (lf 680003) (lf 680003)) (node (lf 1076488969238724782) (lf 8707800028486463782924) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 92918464454789) (lf 92369916264488) (lf 92918464454789) (lf 92918464454789)) (node (lf 129204361715851) (lf 116561118134336) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092566125297806) (lf 1004417078058942514) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905775554745) (lf 7674755343157132083220) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88520417976457) (lf 113262784806990) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325524299813) (lf 102262098051124) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798001593970114710) (lf 666607514862911496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067577) (lf 891803990382477350) (lf 8658067577) (lf 8658067577))) (node (node (lf 8043618171440365453450) (lf 7822284257551779889168) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 1004392885984198664) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564517) (lf 6936642381429482881036) (lf 7852564517) (lf 7852564517)) (node (lf 3162419) (lf 6936804531906789441586) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 927833889731887144) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430036103) (lf 1098983323445657636) (lf 14430036103) (lf 14430036103)) (node (lf 16443662547) (lf 9002749779680795328532) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 1335392) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 136353669906516) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 1098983324787834936) (lf 1728595) (lf 1728595)) (node (lf 16846250203) (lf 8707628904894762926116) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013707411) (lf 119859854442586) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1135023662652096564) (lf 135802102669479) (lf 135802102669479)) (node (lf 16846119123) (lf 9002749773083725561864) (lf 16846119123) (lf 16846119123)) (node (lf 3219847) (lf 7674755353052736733222) (lf 3219847) (lf 3219847))) (node (node (lf 12684861595) (lf 1116971880479064080) (lf 12684861595) (lf 12684861595)) (node (lf 35738222026781) (lf 1099000913752653832) (lf 35738222026781) (lf 35738222026781)) (node (lf 1958119) (lf 7748371178268217606156) (lf 1958119) (lf 1958119)) (node (lf 3350935) (lf 7748542335944778924082) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 89619861766160) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 116559910174766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 860285396771553322) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 112434676543674628493180980) (lf 1098959680723877908) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1171471) (lf 10939531316) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 819750793317351470) (lf 32439284441139) (lf 32439284441139)) (node (lf 5704933445) (lf 1062957277017636932) (lf 5704933445) (lf 5704933445)) (node (lf 16980599021) (lf 9002812838871671652388) (lf 16980599021) (lf 16980599021))) (node (node (lf 85771907383428) (lf 756683905725431824) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362543159) (lf 9150539929242110165056) (lf 4362543159) (lf 4362543159)) (node (lf 778331) (lf 6789203534629336137736) (lf 778331) (lf 778331)) (node (lf 3326229) (lf 891810587452260400) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 783712100559470620) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138551351550138) (lf 1004413776973873164) (lf 138551351550138) (lf 138551351550138)) (node (lf 136354878750888) (lf 1098955282677366796) (lf 136354878750888) (lf 136354878750888)) (node (lf 3293511) (lf 8707755016679445807160) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 963877533110681628) (lf 10134560903) (lf 10134560903)) (node (lf 11342766245) (lf 16643981364) (lf 11342766245) (lf 11342766245)) (node (lf 1495254455284219916) (lf 122608834625584) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 8121147447) (lf 9002839851673342902292) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 1135007172595253302) (lf 13892968591) (lf 13892968591)) (node (lf 31339638579237) (lf 9150512897748741242926) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443416773) (lf 1098993770618060882) (lf 16443416773) (lf 16443416773)) (node (lf 115457138689183988937637950) (lf 8707745998485074772004) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3825377289) (lf 783705503489703952) (lf 3825377289) (lf 3825377289)) (node (lf 105565532897448) (lf 981902372954128470) (lf 105565532897448) (lf 105565532897448)) (node (lf 1876131) (lf 7748479262460251439112) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 909834881834975280) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 927827291588378652) (lf 1318945) (lf 1318945)) (node (lf 96716463925156082222497824) (lf 860288693830090772) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13429788193594314408036) (lf 7453331359479384997900) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277145) (lf 7748542341442337062972) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 8707773038774536716358) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 819747494782468136) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 860288694903832612) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 9003074034455920082956) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 756683911430455428) (lf 1597492) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1053944578863022218) (lf 12885819456) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510223439) (lf 1099000916571226162) (lf 6510223439) (lf 6510223439)) (node (lf 16712114361) (lf 8707800032884510294036) (lf 16712114361) (lf 16712114361))) (node (node (lf 7674566190327676371080) (lf 116559172075604) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1499191) (lf 981890277923356724) (lf 1499191) (lf 1499191)) (node (lf 794711) (lf 7231790284410349322248) (lf 794711) (lf 794711)) (node (lf 8658034801) (lf 6936777503711955402790) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537050976269) (lf 9150449830861283524624) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393259) (lf 122604673695752) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876165) (lf 7674512144379207122956) (lf 1876165) (lf 1876165)) (node (lf 3359031) (lf 9002839868166017318962) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 9150539916047970631720) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712327) (lf 860288695038050342) (lf 1712327) (lf 1712327)) (node (lf 16846315731) (lf 7231871355800711905300) (lf 16846315731) (lf 16846315731))) (node (node (lf 7453250302387237781643) (lf 16644333688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622121) (lf 14362214486) (lf 35737416622121) (lf 35737416622121)) (node (lf 120410953392339) (lf 1004411581171810364) (lf 120410953392339) (lf 120410953392339)) (node (lf 2072701) (lf 882795691481890852) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 13087146080) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 7516979252) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 6936723444023752441864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 846770192460939306) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638221) (lf 95667980976156) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860061) (lf 1004392886252634124) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 6567788564747913576460) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 9003074055346641010738) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 927831143100301328) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 11677859886) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 1004411579963850794) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104664576213) (lf 7305712375291212873748) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301739535) (lf 864791194952532022) (lf 5301739535) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 95665028235310) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 1004417079401119814) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249050861) (lf 7674674287159932289060) (lf 17249050861) (lf 17249050861))) (node (node (lf 954848892909928580) (lf 95667175669776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543157) (lf 105560633245760) (lf 4362543157) (lf 4362543157)) (node (lf 1827031) (lf 9002812823478508863496) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 846777889042399280) (lf 3375389) (lf 3375389))) (node (node (lf 1564833) (lf 864776894657495068) (lf 1564833) (lf 1564833)) (node (lf 138551351550108) (lf 1062972117002059788) (lf 138551351550108) (lf 138551351550108)) (node (lf 16040960235) (lf 7748434228663000907788) (lf 16040960235) (lf 16040960235)) (node (lf 3359055) (lf 9002947957855609290808) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 1116982328255512604) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 117659958689846) (lf 101716168319113) (lf 101716168319113)) (node (lf 43435743043599) (lf 122609640030256) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130775) (lf 7674692292762348781588) (lf 16712130775) (lf 16712130775))) (node (node (lf 44531361898505) (lf 102265521045562) (lf 44531361898505) (lf 44531361898505)) (node (lf 33538661834773) (lf 9150548926545760272430) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098995421161226388) (lf 6051162634893771505672) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105567) (lf 9002902910864219226148) (lf 2105567) (lf 2105567))) (node (node (lf 466953) (lf 7895990169053459496976) (lf 466953) (lf 466953)) (node (lf 1116998273120780456) (lf 1117010363386036310) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892515) (lf 7674728314962298044424) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 1098986069003108400) (lf 3326245) (lf 3326245))) (node (node (lf 6509830173) (lf 85769423945756) (lf 6509830173) (lf 6509830173)) (node (lf 96718788228421268019740704) (lf 882810540257738772) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16913375466) (lf 7453367388276404027404) (lf 16913375466) (lf 16913375466)) (node (lf 3440987) (lf 9002956967253887303740) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 8707809069770579001418) (lf 1335429)) (node (lf 10773132748219717271556) (lf 92365419610152) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1026937276495052932) (lf 882810541331480612) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990771) (lf 6789140490831622602772) (lf 1990771) (lf 1990771))) (node (node (lf 2885804043) (lf 13087752250) (lf 2885804043) (lf 2885804043)) (node (lf 25841409253391) (lf 117661569302606) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412305) (lf 1004410481391730744) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389615675) (lf 747687701318516772) (lf 8389615675) (lf 8389615675))) (node (node (lf 936836693155217544) (lf 981902379597906006) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 65424633258023) (lf 1135012667535654964) (lf 65424633258023) (lf 65424633258023)) (node (lf 991317) (lf 6125057697579801018376) (lf 991317) (lf 991317)) (node (lf 8657969217) (lf 6936804525309719674918) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478020867438799962124) (lf 954842293356625936) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 138001260109979) (lf 1004403881100640264) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676901) (lf 738667307924226060) (lf 15906676901) (lf 15906676901)) (node (lf 3506487) (lf 7305793456577180106802) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 92366493712424) (lf 127005338443943) (lf 127005338443943)) (node (lf 1712265) (lf 1004410480183771174) (lf 1712265) (lf 1712265)) (node (lf 2007157) (lf 9002776801278559600660) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720907) (lf 963877534318641198) (lf 86321394720907) (lf 86321394720907)) (node (lf 62126769446959) (lf 14630649946) (lf 62126769446959) (lf 62126769446959)) (node (lf 133604958691475) (lf 1004411581708681284) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727329366077) (lf 1062939679261065252) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1220629) (lf 138551552344160) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 864793390553235514) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980287645) (lf 9002758780282980319240) (lf 16980287645) (lf 16980287645)) (node (lf 3244301) (lf 7674647268860702900266) (lf 3244301) (lf 3244301))) (node (node (lf 10537312397) (lf 105563585773596) (lf 10537312397) (lf 10537312397)) (node (lf 68723570810909) (lf 860285394758287372) (lf 68723570810909) (lf 68723570810909)) (node (lf 15503777959) (lf 765688905688498188) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 9002857885863061717048) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 89619862257680) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061861) (lf 12482723892) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315480645) (lf 105015708942384) (lf 7315480645) (lf 7315480645)) (node (lf 139104664461525) (lf 9002812830075578630164) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731956875) (lf 954870335600754742) (lf 9731956875) (lf 9731956875)) (node (lf 133602945163411) (lf 9150404811357684154414) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852433429) (lf 1004417079669555274) (lf 7852433429) (lf 7852433429)) (node (lf 139104664527037) (lf 7231970443788607258660) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 712727) (lf 113259361976336) (lf 712727) (lf 712727)) (node (lf 4362543145) (lf 963883576398102606) (lf 4362543145) (lf 4362543145)) (node (lf 942181) (lf 7674674271766769500168) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 936849882931986480) (lf 3490077) (lf 3490077))) (node (node (lf 1564827) (lf 7084387479601361141788) (lf 1564827) (lf 1564827)) (node (lf 516151) (lf 1004392886789505044) (lf 516151) (lf 516151)) (node (lf 16040943819) (lf 7305739392490930634764) (lf 16040943819) (lf 16040943819)) (node (lf 3490127) (lf 7305793462074738245692) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122313) (lf 11274838056) (lf 1122313) (lf 1122313)) (node (lf 828755251310133384) (lf 105565599039546) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912858300615) (lf 860288695843356722) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577781975) (lf 7305793440084505690132) (lf 16577781975) (lf 16577781975))) (node (node (lf 44533509398537) (lf 105564055797824) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412501) (lf 1116988373153480750) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839052823) (lf 6936606350433440595976) (lf 5839052823) (lf 5839052823)) (node (lf 2056415) (lf 8707800041680603316260) (lf 2056415) (lf 2056415))) (node (node (lf 6107144219) (lf 864770297587728400) (lf 6107144219) (lf 6107144219)) (node (lf 67624059232307) (lf 105014367084580) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990851) (lf 8707773004689676255240) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 1062960569982206000) (lf 3309863) (lf 3309863))) (node (node (lf 4362346513) (lf 102265856147496) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231151800) (lf 1004413777510744084) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584211023) (lf 9002893890470824935436) (lf 7584211023) (lf 7584211023)) (node (lf 3375457) (lf 8707755023276515573828) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 9003074072938827055186) (lf 1335431)) (node (lf 125355601207458) (lf 7896071247040891846696) (lf 125355601207458) (lf 125355601207458)) (node (lf 12027736546106338197510) (lf 1004417077119418404) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255332403) (lf 7453223277486374420500) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403029131) (lf 14228676692) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 117661971955796) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965201) (lf 1004417078461595704) (lf 7583965201) (lf 7583965201)) (node (lf 16980599003) (lf 7674593222366639472676) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570256915) (lf 117660831318102) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957927) (lf 113257214492724) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287405265141786) (lf 6936714436824497684488) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018049) (lf 9002857875967457067046) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914386186389) (lf 9298122862643030704144) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 1004411577682149384) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 7231862344203410636812) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 8707746006181656166450) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 100067235512366) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385788735498) (lf 1062972118746890278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727329169461) (lf 882786895388868628) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79174300680324) (lf 116559171977268) (lf 79174300680324) (lf 79174300680324)) (node (lf 62125695639569) (lf 16912449632) (lf 62125695639569) (lf 62125695639569)) (node (lf 8043744303020015894674) (lf 1004417079266902084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 14020102025499227553852) (lf 7231925407792333471780) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 46732801187861) (lf 1135043458626453624) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 927847083871420480) (lf 31339772813353) (lf 31339772813353)) (node (lf 16913219740) (lf 882780298319101960) (lf 16913219740) (lf 16913219740)) (node (lf 3522833) (lf 7674728333653995716650) (lf 3522833) (lf 3522833))) (node (node (lf 270363) (lf 10469769244) (lf 270363) (lf 270363)) (node (lf 139101174472891) (lf 1004406080392364044) (lf 139101174472891) (lf 139101174472891)) (node (lf 2040037) (lf 882782497342357516) (lf 2040037) (lf 2040037)) (node (lf 3342661) (lf 7748515317645549535288) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 13087506460) (lf 4764803079) (lf 4764803079)) (node (lf 10920724719606218145800) (lf 14362001460) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5436383245) (lf 103360468844592) (lf 5436383245) (lf 5436383245)) (node (lf 1117027414004498644) (lf 7453313349478921994260) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 11745222795) (lf 107214598307894) (lf 11745222795) (lf 11745222795)) (node (lf 1089971177395601554) (lf 864786792409727022) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14295916693) (lf 1004418179583852624) (lf 14295916693) (lf 14295916693)) (node (lf 1056891) (lf 9002857874867945439268) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 9664462864) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719529) (lf 1117005965339525198) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892581) (lf 7231970428395444469768) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 936852081955274800) (lf 3440927) (lf 3440927))) (node (node (lf 1826967) (lf 8043645193033766928412) (lf 1826967) (lf 1826967)) (node (lf 1564855) (lf 105013292957716) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 8707691942095406694412) (lf 15772246187) (lf 15772246187)) (node (lf 3277139) (lf 8707746011679214305340) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9740061023700435124228) (lf 837761900606865448) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994736874783047434250) (lf 12483166266) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532717255) (lf 882810542271004722) (lf 131405532717255) (lf 131405532717255)) (node (lf 2039929) (lf 8707745989688981749780) (lf 2039929) (lf 2039929))) (node (node (lf 82209907429036952849055752) (lf 963883583041880142) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31339638464533) (lf 100063074762804) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951430) (lf 8707493781512778776584) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023615) (lf 801731996492890150) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 7084369458605781860368) (lf 12550643867) (lf 12550643867)) (node (lf 67623924883483) (lf 1004379691844468744) (lf 67623924883483) (lf 67623924883483)) (node (lf 7852630117) (lf 6051198665889813790732) (lf 7852630117) (lf 7852630117)) (node (lf 3260715) (lf 1098992666072973360) (lf 3260715) (lf 3260715))) (node (node (lf 12953329821) (lf 117659019165736) (lf 12953329821) (lf 12953329821)) (node (lf 1597507) (lf 1098983322371915796) (lf 1597507) (lf 1597507)) (node (lf 16040943791) (lf 7674755338759085572108) (lf 16040943791) (lf 16040943791)) (node (lf 3490145) (lf 8707773037675025088580) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 8707809066472044118084) (lf 286725)) (node (lf 352291) (lf 138549740404776) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 105014366699556) (lf 1614019) (lf 1614019)) (node (lf 62129722499121) (lf 9002947933666353479692) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731907717) (lf 107213658783784) (lf 9731907717) (lf 9731907717)) (node (lf 837765199679471754) (lf 117660629778496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092566125265038) (lf 1004418177570586674) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130745) (lf 7748542319452104507412) (lf 16712130745) (lf 16712130745))) (node (node (lf 114908697043081) (lf 1117005970372755534) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325524299797) (lf 1135009369000722484) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510272597) (lf 6567707497755597504520) (lf 6510272597) (lf 6510272597)) (node (lf 8658067569) (lf 936839987327270950) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286173) (lf 7896071233846752313360) (lf 1286173) (lf 1286173)) (node (lf 103916399648923) (lf 860278797419986952) (lf 103916399648923) (lf 103916399648923)) (node (lf 6778560549) (lf 7231790286609372577804) (lf 6778560549) (lf 6778560549)) (node (lf 3195187) (lf 7231952437086679138354) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 30239724199943) (lf 7896161319033439420456) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466157489704943750) (lf 1099000915631702052) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662515) (lf 747678905225494548) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 1597536) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260750) (lf 138552693194836) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020456222141603906) (lf 1099000916973879352) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846250171) (lf 801730896981262372) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161191059) (lf 119857707090010) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 981902372551442484) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569883) (lf 747672308155727880) (lf 14698569883) (lf 14698569883)) (node (lf 3285391) (lf 8707800042780114944038) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 1134986279256981520) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311931) (lf 860268902083624972) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023655) (lf 8707601870102859120652) (lf 2023655) (lf 2023655)) (node (lf 3375425) (lf 9002920932959310135346) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 819744752043212816) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 117659421818926) (lf 1384489) (lf 1384489)) (node (lf 981897982089117834) (lf 860288695306485802) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 112434676557187076642734132) (lf 6789203541226405904404) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1140973579) (lf 13087014964) (lf 1140973579) (lf 1140973579)) (node (lf 32439284424723) (lf 837765192095268910) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852433491) (lf 1062972120760156228) (lf 7852433491) (lf 7852433491)) (node (lf 139105067180221) (lf 6936804524210208047140) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 954848892909928580) (lf 7895963147455695224848) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655849) (lf 963875879816708160) (lf 3825655849) (lf 3825655849)) (node (lf 778327) (lf 7231925392399170682888) (lf 778327) (lf 778327)) (node (lf 3408153) (lf 936846584397054000) (lf 3408153) (lf 3408153))) (node (node (lf 1319067) (lf 783712103512260636) (lf 1319067) (lf 1319067)) (node (lf 1135012671898730652) (lf 1004417075508805644) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925227) (lf 6789203536828359393292) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 7674755362948341383224) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 107212853477404) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335497) (lf 16912449588) (lf 101716168335497) (lf 101716168335497)) (node (lf 1695823) (lf 111063492804656) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 7231970434992514236436) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 963877535123947578) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 954858786031042606) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295802005) (lf 1099000918718709842) (lf 14295802005) (lf 14295802005)) (node (lf 2105595) (lf 9002893903664964468772) (lf 2105595) (lf 2105595))) (node (node (lf 172041) (lf 6715398548333900709904) (lf 172041) (lf 172041)) (node (lf 1116998273120780456) (lf 117655261151318) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1925351) (lf 8707709954294892953608) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 936856480001851440) (lf 3227941) (lf 3227941))) (node (node (lf 270365) (lf 927827292662120476) (lf 270365) (lf 270365)) (node (lf 96718788228421268288241712) (lf 1004403881905946644) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 138554371817700) (lf 7748479264659274694668) (lf 138554371817700) (lf 138554371817700)) (node (lf 3293529) (lf 8707773033276978577468) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 9002920943954426413126) (lf 1106053)) (node (lf 1400995) (lf 837761893560385576) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 1004403882979688484) (lf 1613893) (lf 1613893)) (node (lf 111225898279995991998988336) (lf 6125057704176870785044) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1138699) (lf 12215148598) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 136352327729216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965263) (lf 860290895269298232) (lf 7583965263) (lf 7583965263)) (node (lf 17249018041) (lf 9002947938064399990804) (lf 17249018041) (lf 17249018041))) (node (node (lf 936828446616682632) (lf 116561319559252) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772796967) (lf 105559559241780) (lf 31339772796967) (lf 31339772796967)) (node (lf 991319) (lf 7674512142180183867400) (lf 991319) (lf 991319)) (node (lf 8658034785) (lf 7231925408891845099558) (lf 8658034785) (lf 8658034785))) (node (node (lf 85835946946058649289785356) (lf 927820694518611984) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001394393243) (lf 860285394489851912) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876133) (lf 7748299120674179547148) (lf 1876133) (lf 1876133)) (node (lf 3408183) (lf 7231970451485188653106) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 963862685677174824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630345) (lf 1004403883113906214) (lf 1630345) (lf 1630345)) (node (lf 16846315699) (lf 9002758786880050085908) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 16644595832) (lf 1155085) (lf 1155085)) (node (lf 26941189333009) (lf 136353804124246) (lf 26941189333009) (lf 26941189333009)) (node (lf 133605092925651) (lf 1004417078730031164) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727732084797) (lf 891802890870849572) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14161240211) (lf 136350381572192) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 864791191529979958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980336853) (lf 7231871349203642138632) (lf 16980336853) (lf 16980336853)) (node (lf 3227913) (lf 936842186350526506) (lf 3227913) (lf 3227913))) (node (node (lf 10805813389) (lf 10469408796) (lf 10805813389) (lf 10805813389)) (node (lf 35738221977629) (lf 1004393985764278284) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911015) (lf 7231871351402665394188) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 7231970454783723536440) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 963877532305375248) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061863) (lf 136351119769646) (lf 31339370061863) (lf 31339370061863)) (node (lf 5436432453) (lf 1004418177033715754) (lf 5436432453) (lf 5436432453)) (node (lf 139104933028069) (lf 7674647256766074994708) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301723147) (lf 878307492667850806) (lf 5301723147) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 1135002771930906670) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158293) (lf 1004418178912763974) (lf 64327135158293) (lf 64327135158293)) (node (lf 141304224653501) (lf 7748461263454904713252) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 116558702747780) (lf 9664102416) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524816023605) (lf 1116998268757999680) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 6936804508817045258248) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 882806686598234160) (lf 3391773) (lf 3391773))) (node (node (lf 1826977) (lf 85768349843484) (lf 1826977) (lf 1826977)) (node (lf 1564735) (lf 1098983321835044876) (lf 1564735) (lf 1564735)) (node (lf 16846266603) (lf 8707664920497642422284) (lf 16846266603) (lf 16846266603)) (node (lf 3408207) (lf 8707809059874974351416) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208417415) (lf 1116999920441557020) (lf 11208417415) (lf 11208417415)) (node (lf 12416524453) (lf 12214599734) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465414) (lf 129755190755376) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712130743) (lf 7748479269057321205780) (lf 16712130743) (lf 16712130743))) (node (node (lf 26939175837705) (lf 1116994973108994106) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325524299827) (lf 95665028595758) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761367) (lf 630578717843881992) (lf 1761367) (lf 1761367)) (node (lf 2105535) (lf 7674755351953225105444) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450144256008) (lf 783705506442493968) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 136352328261800) (lf 136347495825504) (lf 136352328261800) (lf 136352328261800)) (node (lf 1990891) (lf 7748515291257270468616) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 936857579513495600) (lf 3162407) (lf 3162407))) (node (node (lf 270353) (lf 95668786282536) (lf 270353) (lf 270353)) (node (lf 106115557171361) (lf 1004410478975811604) (lf 106115557171361) (lf 106115557171361)) (node (lf 138554371817700) (lf 7674728317161321299980) (lf 138554371817700) (lf 138554371817700)) (node (lf 3490139) (lf 7453376426261984362564) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 9002956974950468698186) (lf 1597573)) (node (lf 10773348921001831055364) (lf 92366493351976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 1004410480049553444) (lf 1630279) (lf 1630279)) (node (lf 7852679251) (lf 6936714443421567451156) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885902347) (lf 12886237248) (lf 2885902347) (lf 2885902347)) (node (lf 61026049810471) (lf 13825212494) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434513) (lf 891817741928415288) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255135803) (lf 6789149506826970382372) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 117658683703382) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 954876376337989684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 991329) (lf 738665108900970504) (lf 991329) (lf 991329)) (node (lf 8657838145) (lf 7674674288259443916838) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478020865789331144716) (lf 963849491537641488) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7010609527555859234970) (lf 1004406080123928584) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547845) (lf 6567779557548658819084) (lf 16443547845) (lf 16443547845)) (node (lf 3522871) (lf 7453367409167124955186) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707719) (lf 1116985074618466344) (lf 100616656707719) (lf 100616656707719)) (node (lf 114362498449544) (lf 1004411579695415334) (lf 114362498449544) (lf 114362498449544)) (node (lf 68727597867093) (lf 801722100888240148) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321394720901) (lf 107214061436974) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695688721) (lf 136354072559706) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605361377491) (lf 909834889686761540) (lf 133605361377491) (lf 133605361377491)) (node (lf 14020102025499227619436) (lf 1098968476816900132) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3557007381) (lf 136350381572208) (lf 3557007381) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 9298023806540972556346) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16913219796) (lf 801715503818473480) (lf 16913219796) (lf 16913219796)) (node (lf 3375377) (lf 9002812842170206535722) (lf 3375377) (lf 3375377))) (node (node (lf 12684861589) (lf 113260167282716) (lf 12684861589) (lf 12684861589)) (node (lf 11658900736126696767540) (lf 1004400582834143244) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 2040039) (lf 801717702841729036) (lf 2040039) (lf 2040039)) (node (lf 3195205) (lf 7305793459875714990136) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7231862348606289805445) (lf 1116982327450206224) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 12885426228) (lf 26940786647049) (lf 26940786647049)) (node (lf 5033730061) (lf 101161445556272) (lf 5033730061) (lf 5033730061)) (node (lf 9298276040563618513108) (lf 6936804515414115024916) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9731956871) (lf 963870386754863158) (lf 9731956871) (lf 9731956871)) (node (lf 133603213598867) (lf 7600923345159537033262) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135043605) (lf 1004418179181199434) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549821) (lf 7453331372673524531236) (lf 16980549821) (lf 16980549821))) (node (node (lf 5838921751) (lf 116557896908816) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023593) (lf 963883577471844430) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 7748461248061741924360) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 1062950674377408560) (lf 3522845) (lf 3522845))) (node (node (lf 1826971) (lf 837755300114546716) (lf 1826971) (lf 1826971)) (node (lf 516143) (lf 860278798225293332) (lf 516143) (lf 516143)) (node (lf 16040943787) (lf 7453313345080875483148) (lf 16040943787) (lf 16040943787)) (node (lf 3539279) (lf 7453367414664683094076) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1140924421) (lf 13087604776) (lf 1140924421) (lf 1140924421)) (node (lf 1400875) (lf 113262180548666) (lf 1400875) (lf 1400875)) (node (lf 131405666967755) (lf 1004403883919212594) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577781943) (lf 7453367392674450538516) (lf 16577781943) (lf 16577781943))) (node (node (lf 82209907429028706310520840) (lf 105564055928896) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 33538930286629) (lf 837769590141796404) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116164807) (lf 7231754255613330292744) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056383) (lf 9002947946860493013028) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 954842291477315600) (lf 6107389979) (lf 6107389979)) (node (lf 32439015923739) (lf 122606687084582) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 8707800026287440527368) (lf 1990819) (lf 1990819)) (node (lf 3424553) (lf 1098989367538040880) (lf 3424553) (lf 3424553))) (node (node (lf 6509830161) (lf 105564391079976) (lf 6509830161) (lf 6509830161)) (node (lf 9445602264933595545760) (lf 1004417076045676564) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584210991) (lf 7453376395475658784780) (lf 7584210991) (lf 7584210991)) (node (lf 3408225) (lf 9002902928456405270596) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 1026913085091496068) (lf 864783493874843688) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12027736550504384708614) (lf 945860936114782244) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7718199347) (lf 7674584206371291693076) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 14362632278) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 119860995244116) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192721) (lf 945860937456959544) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980598971) (lf 8707610890496253411364) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570453523) (lf 1117010366271782998) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 963886874261880884) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696389844703002650) (lf 7231862342004387381256) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304157634752) (lf 7674728331454972461094) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 10537361557) (lf 79172354179088) (lf 10537361557) (lf 10537361557)) (node (lf 9224227823600260169882) (lf 1004418174752014344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449927751) (lf 7305649320498383061004) (lf 7449927751) (lf 7449927751)) (node (lf 3506491) (lf 9002893911361545863218) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 734172510832263184) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 102266258800686) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129207314800843) (lf 1098983323579875366) (lf 129207314800843) (lf 129207314800843)) (node (lf 112434676557187077582389332) (lf 909808493555744788) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85771571798154) (lf 116561319460916) (lf 85771571798154) (lf 85771571798154)) (node (lf 62126769446929) (lf 16643981424) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929206032956583854226) (lf 945863679390810175) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 14020088513050675347516) (lf 7305712384087305895972) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 83418980840616371454885892) (lf 85771570872336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825655861) (lf 7896161332227578953792) (lf 3825655861) (lf 3825655861)) (node (lf 16913170588) (lf 936823494652854280) (lf 16913170588) (lf 16913170588)) (node (lf 3178773) (lf 828760191729549360) (lf 3178773) (lf 3178773))) (node (node (lf 270351) (lf 10469900316) (lf 270351) (lf 270351)) (node (lf 139100906021021) (lf 882810539720867852) (lf 139100906021021) (lf 139100906021021)) (node (lf 16711983273) (lf 909804095509233676) (lf 16711983273) (lf 16711983273)) (node (lf 3162439) (lf 8707746009480191049784) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617368583) (lf 107212853116956) (lf 2617368583) (lf 2617368583)) (node (lf 10920724719606218129416) (lf 14630469684) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7315529741) (lf 122608163455024) (lf 7315529741) (lf 7315529741)) (node (lf 1135041812513980628) (lf 7674674278363839266836) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13892706443) (lf 100066497790006) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376418857106) (lf 9150449847353957941294) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470319301) (lf 1062972121565462608) (lf 134704470319301) (lf 134704470319301)) (node (lf 1056879) (lf 7453367401470543560740) (lf 1056879) (lf 1056879))) (node (node (lf 14429642887) (lf 9664593936) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184567) (lf 963886874932985940) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925349) (lf 7305757404690416893960) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 1062952873400696880) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 864776896805077020) (lf 1564815) (lf 1564815)) (node (lf 1564847) (lf 122605479002132) (lf 1564847) (lf 1564847)) (node (lf 9224444023324234301610) (lf 9002839847275296391180) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293523) (lf 9002893916859104002108) (lf 3293523) (lf 3293523)))) (node (node (node (lf 92918464454791) (lf 954855490918711336) (lf 92918464454791) (lf 92918464454791)) (node (lf 10994736881380117200906) (lf 136351925076026) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 1004410480989077554) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121131065) (lf 9002893894868871446548) (lf 8121131065) (lf 8121131065))) (node (node (lf 79724190736521) (lf 113260637192270) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864357) (lf 1116992771199516724) (lf 64325255864357) (lf 64325255864357)) (node (lf 999917328870719638) (lf 9002641686692668473352) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1958111) (lf 828753594659766310) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 819734304535265296) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550665770) (lf 860268901815189512) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315693637) (lf 666609713886167052) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 1062964968028782640) (lf 3309867) (lf 3309867))) (node (node (lf 12953329809) (lf 119858042454056) (lf 12953329809) (lf 12953329809)) (node (lf 565315) (lf 1099000914557960212) (lf 565315) (lf 565315)) (node (lf 16040911055) (lf 7748542315054057996300) (lf 16040911055) (lf 16040911055)) (node (lf 3514795) (lf 9002920942854914785348) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 9002956971651933814852) (lf 548869)) (node (lf 417827) (lf 6715398561528040243240) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 860285396368900132) (lf 1630403) (lf 1630403)) (node (lf 13577380161132323242064) (lf 8707809035685718540300) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11342520453) (lf 11678277678) (lf 11342520453) (lf 11342520453)) (node (lf 1053944579064422562) (lf 119859653066816) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8781650092016033906830) (lf 1098983324385181746) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17249018101) (lf 8707773011286746021908) (lf 17249018101) (lf 17249018101))) (node (node (lf 114909770817677) (lf 963886881576763476) (lf 114909770817677) (lf 114909770817677)) (node (lf 64324987297813) (lf 927847081589604404) (lf 64324987297813) (lf 64324987297813)) (node (lf 712789) (lf 6789068426640514777096) (lf 712789) (lf 712789)) (node (lf 8658067553) (lf 1062940778772693030) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537051025421) (lf 864770299735310352) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001394393267) (lf 1004393985495842824) (lf 138001394393267) (lf 138001394393267)) (node (lf 1941733) (lf 7305577262904345001996) (lf 1941733) (lf 1941733)) (node (lf 3277107) (lf 7674674294856513683506) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 954855486422417448) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027382981) (lf 105014500917286) (lf 14027382981) (lf 14027382981)) (node (lf 16577880275) (lf 6789149498030877360148) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 1335408) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664227982) (lf 119861129461846) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438002440724053245970) (lf 882810542942093372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846119099) (lf 828752495148138532) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013723795) (lf 1117012567442522202) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 117654187327540) (lf 100617327796375) (lf 100617327796375)) (node (lf 16846119115) (lf 6567788562548890320904) (lf 16846119115) (lf 16846119115)) (node (lf 3326211) (lf 9003074048749571244070) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638229) (lf 92369446043676) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064504349) (lf 1004384090159480844) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892551) (lf 9002749775282748817420) (lf 1892551) (lf 1892551)) (node (lf 3408193) (lf 9002947954557074407474) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 837759150552727568) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 119858445107246) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576127045770) (lf 1004403883382341674) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104933028083) (lf 6936777493816350752788) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973575) (lf 10939662388) (lf 1140973575) (lf 1140973575)) (node (lf 63225878470707) (lf 864786790262145070) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704933397) (lf 1098986074036666436) (lf 5704933397) (lf 5704933397)) (node (lf 16980598973) (lf 7231952429390097743908) (lf 16980598973) (lf 16980598973))) (node (node (lf 116558702747794) (lf 756683908678221840) (lf 116558702747794) (lf 116558702747794)) (node (lf 8120639543) (lf 963875880890449984) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 7674647250169005228040) (lf 778319) (lf 778319)) (node (lf 3424537) (lf 1062947375842476080) (lf 3424537) (lf 3424537))) (node (node (lf 1319063) (lf 9150368772665060474908) (lf 1319063) (lf 1319063)) (node (lf 1135012671898730652) (lf 945860934504169484) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315742763) (lf 7231925394598193938444) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 8707773031077955321912) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355786375) (lf 89620667564060) (lf 13355786375) (lf 13355786375)) (node (lf 12416524455) (lf 105565330604086) (lf 12416524455) (lf 12416524455)) (node (lf 44535523139655) (lf 114362027737136) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130803) (lf 7305757411287486660628) (lf 16712130803) (lf 16712130803))) (node (node (lf 26939175854093) (lf 102265520914490) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864371) (lf 963865984212058158) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443416725) (lf 1099008066416705644) (lf 16443416725) (lf 16443416725)) (node (lf 2105591) (lf 7453376408669798318116) (lf 2105591) (lf 2105591))) (node (node (lf 466965) (lf 7084333429808762830864) (lf 466965) (lf 466965)) (node (lf 136352328261814) (lf 1117010363385905238) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990887) (lf 9002857859474782650376) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 945863679390810160) (lf 3260709) (lf 3260709))) (node (node (lf 2214830097) (lf 954848889352650780) (lf 2214830097) (lf 2214830097)) (node (lf 96718788228421268288241696) (lf 860290892853379092) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 138554371817700) (lf 8707709956493916209164) (lf 138554371817700) (lf 138554371817700)) (node (lf 3359067) (lf 8707800054874742849596) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 9002956972751445442630) (lf 1138821)) (node (lf 1466531) (lf 864783491727261736) (lf 1466531) (lf 1466531)) (node (lf 11953940565910645915652) (lf 860290893927120932) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13577380161132323012656) (lf 738671705970737172) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 2885787659) (lf 13087719478) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 138551351017536) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 1004406083345154104) (lf 5436465169) (lf 5436465169)) (node (lf 1153058410315284664) (lf 9002956945263654748180) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 936836693155233932) (lf 1117009268907638868) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 65424767508531) (lf 105560632983604) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120967253) (lf 7748299118475156291592) (lf 8120967253) (lf 8120967253)) (node (lf 8658034753) (lf 7453286337776762372134) (lf 8658034753) (lf 8658034753))) (node (node (lf 10477894764999764770828) (lf 927820695592353808) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 102816351084699) (lf 1004400582565707784) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443613413) (lf 8707529812508821061644) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 7674692309255023198258) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 9150548923247225389096) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712325) (lf 1004406082137194534) (lf 1712325) (lf 1712325)) (node (lf 16309182643) (lf 6789167512429386874900) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946296333) (lf 16912769148) (lf 1946296333) (lf 1946296333)) (node (lf 62125695688745) (lf 138552827412566) (lf 62125695688745) (lf 62125695688745)) (node (lf 118211795902611) (lf 1004418178241675324) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727732019261) (lf 936838887815643172) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161436819) (lf 136352529055840) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 9150449851752004452406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698586269) (lf 7674593206973476683784) (lf 14698586269) (lf 14698586269)) (node (lf 3293449) (lf 6936777505910978658346) (lf 3293449) (lf 3293449))) (node (node (lf 12684894365) (lf 100066027552796) (lf 12684894365) (lf 12684894365)) (node (lf 68723839311925) (lf 860280996711710732) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781959) (lf 7674593209172499939340) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 7674692312553558081592) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 89619862126608) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 138550143057966) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315529803) (lf 105015306240048) (lf 7315529803) (lf 7315529803)) (node (lf 139104933028053) (lf 7748434233061047418900) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5301723143) (lf 927841589735833654) (lf 5301723143) (lf 5301723143)) (node (lf 102816619585683) (lf 7084369475098456277038) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852433477) (lf 1062972120894373958) (lf 7852433477) (lf 7852433477)) (node (lf 17249050813) (lf 8707691955289546227748) (lf 17249050813) (lf 17249050813))) (node (node (lf 1237015) (lf 102264245534736) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 1116998268758130752) (lf 3825639465) (lf 3825639465)) (node (lf 12987084341976450596896) (lf 7231952413996934955016) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3440925) (lf 891813885987192880) (lf 3440925) (lf 3440925))) (node (node (lf 1269911) (lf 85769423585308) (lf 1269911) (lf 1269911)) (node (lf 532543) (lf 1099000914021089292) (lf 532543) (lf 532543)) (node (lf 15906726091) (lf 9002812825677532119052) (lf 15906726091) (lf 15906726091)) (node (lf 3440975) (lf 9002956965054864048184) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13356032135) (lf 11274616867) (lf 13356032135) (lf 13356032135)) (node (lf 11342749833) (lf 12214730806) (lf 11342749833) (lf 11342749833)) (node (lf 100949364644900102929465358) (lf 134153237332016) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880279) (lf 8707709960891962720276) (lf 16577880279) (lf 16577880279))) (node (node (lf 44531361882121) (lf 954868685058244672) (lf 44531361882121) (lf 44531361882121)) (node (lf 29140480991253) (lf 1116988373153349678) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151175) (lf 6567671468958578475016) (lf 5839151175) (lf 5839151175)) (node (lf 2056439) (lf 7748542328248197529636) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 9150368766067990708240) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 138546787516512) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 8707745983091911983112) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 1062958370958917680) (lf 3211559) (lf 3211559))) (node (node (lf 532513) (lf 11274715176) (lf 532513) (lf 532513)) (node (lf 141300197728441) (lf 891817739512496148) (lf 141300197728441) (lf 141300197728441)) (node (lf 16913375460) (lf 7748515293456293724172) (lf 16913375460) (lf 16913375460)) (node (lf 3539291) (lf 7674737355146901635140) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 9003074068540780544074) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 819747498674798632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504854511682) (lf 1004411579561197604) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852679219) (lf 7231862348601457147924) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033517067) (lf 13087801408) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 13825343566) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7584096337) (lf 1004411580903374904) (lf 7584096337) (lf 7584096337)) (node (lf 16980599027) (lf 6936723459416915230756) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 117660831187030) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 963883575726948404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248956272724) (lf 6567779555349635563528) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 17249050873) (lf 8707691956389057855526) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478020867438799912972) (lf 963849492611383312) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 9224227824150620029098) (lf 882810539452432392) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547813) (lf 6789140486433576091660) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 7674728338052042227762) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 1134999473396383784) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 1004413778718703654) (lf 1663051) (lf 1663051)) (node (lf 68727597867061) (lf 828743699055116308) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 702640716170477700) (lf 1116999921649516590) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416572945) (lf 917600) (lf 35737416572945) (lf 35737416572945)) (node (lf 120410953375891) (lf 1004413780731969604) (lf 120410953375891) (lf 120410953375891)) (node (lf 114852675792889672658419772) (lf 6789203550022498926628) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5704491029) (lf 136352529055856) (lf 5704491029) (lf 5704491029)) (node (lf 1515577) (lf 7896134310629814681664) (lf 1515577) (lf 1515577)) (node (lf 14631469212) (lf 828737101985349640) (lf 14631469212) (lf 14631469212)) (node (lf 3457297) (lf 6936804527508742930474) (lf 3457297) (lf 3457297))) (node (node (lf 12684861581) (lf 116558702215196) (lf 12684861581) (lf 12684861581)) (node (lf 11658900734477227950108) (lf 860288693293219852) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16711999657) (lf 828739301008605196) (lf 16711999657) (lf 16711999657)) (node (lf 3260741) (lf 7453367412465659838520) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 878294296783290396) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 13825065012) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315480589) (lf 122607894986800) (lf 7315480589) (lf 7315480589)) (node (lf 1135043461982863588) (lf 7231952420594004721684) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745239183) (lf 963877534855512118) (lf 11745239183) (lf 11745239183)) (node (lf 837769598262853778) (lf 7822284274044454305838) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295916741) (lf 1062972121162809418) (lf 14295916741) (lf 14295916741)) (node (lf 16980484285) (lf 7674692301558441803812) (lf 16980484285) (lf 16980484285))) (node (node (lf 12282159251) (lf 117657408552976) (lf 12282159251) (lf 12282159251)) (node (lf 8120705081) (lf 113257214640206) (lf 8120705081) (lf 8120705081)) (node (lf 942187) (lf 8707691939896383438856) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 1098979471933243440) (lf 3359007) (lf 3359007))) (node (node (lf 1237135) (lf 9297996768450533867548) (lf 1237135) (lf 1237135)) (node (lf 1581247) (lf 1004393986301149204) (lf 1581247) (lf 1581247)) (node (lf 16846250187) (lf 7674674273965792755724) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 7674728343549600366652) (lf 3162451) (lf 3162451)))) (node (node (node (lf 22541129293829) (lf 92369915904040) (lf 22541129293829) (lf 22541129293829)) (node (lf 32438747488267) (lf 116560715481146) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912858300559) (lf 860290894866645042) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577650871) (lf 7674728321559367811092) (lf 16577650871) (lf 16577650871))) (node (node (lf 82209907429036952849072140) (lf 1116998271643877440) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 33538930286613) (lf 864791188308672564) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 7453115184498247565320) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023663) (lf 9002956954059747770404) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 79171280076816) (lf 10537361555) (lf 10537361555)) (node (lf 67623924949035) (lf 122607492390962) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 9002956938666584981512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457321) (lf 945870276460675120) (lf 3457321) (lf 3457321))) (node (node (lf 6510092321) (lf 113260972589096) (lf 6510092321) (lf 6510092321)) (node (lf 1153027620231151776) (lf 945860935041040404) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449731119) (lf 8707754992490189996044) (lf 7449731119) (lf 7449731119)) (node (lf 3440993) (lf 7674755369545411149892) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 864783494948585512) (lf 125355399856260) (lf 125355399856260)) (node (lf 14430101703) (lf 1004418176631062564) (lf 14430101703) (lf 14430101703)) (node (lf 16577896691) (lf 7748371182666264117268) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 14362894422) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 14227865684) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 1004418177973239864) (lf 14027448465) (lf 14027448465)) (node (lf 16846315739) (lf 6936741473815424745508) (lf 16846315739) (lf 16846315739))) (node (node (lf 10134659219) (lf 1117010368419266646) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 116554675683380) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696389844702937114) (lf 7674584199774221926408) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162371) (lf 8707745999584586399782) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186381) (lf 1116971880478933008) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 1062972116733624328) (lf 1548349) (lf 1548349)) (node (lf 7986798663) (lf 7453223273088327909388) (lf 7986798663) (lf 7986798663)) (node (lf 3522875) (lf 7453376416366379712562) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 10939924496) (lf 4630814725) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 105564793733166) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129206509461643) (lf 1099000915765919782) (lf 129206509461643) (lf 129206509461643)) (node (lf 112434676557187077582258228) (lf 936830091722620948) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 85771370446980) (lf 117660831105076) (lf 85771370446980) (lf 85771370446980)) (node (lf 11215908654132681310224) (lf 16912449648) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8929206034056095482002) (lf 945863686705791044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 14020102025498824900668) (lf 7674647265562168016932) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 117108525670547) (lf 7822122127965194256400) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136309) (lf 954868680561950784) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 1062924286098276360) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 846774590507466800) (lf 3277077) (lf 3277077))) (node (node (lf 221207) (lf 136349911810076) (lf 221207) (lf 221207)) (node (lf 139101174472861) (lf 1004410478438940684) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876137) (lf 936825693676109836) (lf 1876137) (lf 1876137)) (node (lf 3211591) (lf 9002893914660080746552) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4765048839) (lf 878301993364799516) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335525) (lf 786484) (lf 101716168335525) (lf 101716168335525)) (node (lf 7315431437) (lf 107764957872176) (lf 7315431437) (lf 7315431437)) (node (lf 1135043461982748884) (lf 7748461254658811691028) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 11745222791) (lf 1116992774085738550) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 927837187193028654) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 117112149942421) (lf 1099000918584492112) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007735) (lf 7674728330355460833316) (lf 1007735) (lf 1007735))) (node (node (lf 14429905047) (lf 136349106503696) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297257) (lf 963886876006727764) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990885) (lf 7453331357280361742344) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 1098981670956531760) (lf 3522847) (lf 3522847))) (node (node (lf 1826959) (lf 864776897878818844) (lf 1826959) (lf 1826959)) (node (lf 1581121) (lf 860285395295158292) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 7231970430594467725324) (lf 1941613) (lf 1941613)) (node (lf 3342675) (lf 7453376421863937851452) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9731907719) (lf 963862690173468712) (lf 9731907719) (lf 9731907719)) (node (lf 102816082649227) (lf 138550948364346) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125297862) (lf 1004411580500721714) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13872528070710259515448) (lf 7453376399873705295892) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 114908697059469) (lf 113262784675918) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864341) (lf 864793387331960884) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 6051198663690790535176) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1958079) (lf 846767993437683750) (lf 1958079) (lf 1958079))) (node (node (lf 12550627467) (lf 9150404794865009737744) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 1004384089891045384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 6567707499954620760076) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 1098993765584617520) (lf 3359023) (lf 3359023))) (node (node (lf 105563922071696) (lf 11275075624) (lf 105563922071696) (lf 105563922071696)) (node (lf 581699) (lf 860278799299035172) (lf 581699) (lf 581699)) (node (lf 16040911023) (lf 8707773006888699510796) (lf 16040911023) (lf 16040911023)) (node (lf 3539297) (lf 7748569367438147846212) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 9003074065242245660740) (lf 155655)) (node (lf 1351843) (lf 783718700582027304) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 1004400584444756004) (lf 1663171) (lf 1663171)) (node (lf 13577380161132323242032) (lf 9002956940865608237068) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 11342585993) (lf 1335348) (lf 11342585993) (lf 11342585993)) (node (lf 1053937981793255562) (lf 12885688384) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1712209) (lf 1098976173398679602) (lf 1712209) (lf 1712209)) (node (lf 141303956283577) (lf 9002920916466635718676) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 720655664502898824) (lf 981901280086278228) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93091568025198314593337364) (lf 954868679756480564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120967255) (lf 6936642379230459625480) (lf 8120967255) (lf 8120967255)) (node (lf 8658067521) (lf 1098969576328527910) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537319477269) (lf 864770300809052176) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399583387) (lf 105012487651336) (lf 103916399583387) (lf 103916399583387)) (node (lf 2007269) (lf 7453151215494289850380) (lf 2007269) (lf 2007269)) (node (lf 3424565) (lf 8707691962986127622194) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553314) (lf 954855487496159272) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630405) (lf 860285396503117862) (lf 1630405) (lf 1630405)) (node (lf 16577880243) (lf 6936723450620822208532) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 1597552) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 14362083414) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020455122562727954) (lf 1004410481660166204) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9298289549712696230074) (lf 846766893926055972) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161207443) (lf 10939662432) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 117655261069364) (lf 135801968418983) (lf 135801968418983)) (node (lf 14698504347) (lf 6789149491433807593480) (lf 14698504347) (lf 14698504347)) (node (lf 3178761) (lf 828755793683021866) (lf 3178761) (lf 3178761))) (node (node (lf 10805813397) (lf 756690502795198492) (lf 10805813397) (lf 10805813397)) (node (lf 68723570860085) (lf 860277698176778252) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892519) (lf 747674507178983436) (lf 1892519) (lf 1892519)) (node (lf 3440961) (lf 9002956961756329164850) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 864780748316999696) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 11677728814) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173196812426) (lf 882810541734133802) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905641320661) (lf 7231925398996240449556) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3154255887) (lf 138551552344116) (lf 3154255887) (lf 3154255887)) (node (lf 92484965266054652776169490) (lf 954858784151732270) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327135158341) (lf 1099000917779185732) (lf 64327135158341) (lf 64327135158341)) (node (lf 141304224719037) (lf 7305739405685070168100) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 116558232961156) (lf 756683909751963664) (lf 116558232961156) (lf 116558232961156)) (node (lf 35737953542185) (lf 9150548936441364922432) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827035) (lf 8707664918298619166728) (lf 1827035) (lf 1827035)) (node (lf 3490073) (lf 1098976173398310960) (lf 3490073) (lf 3490073))) (node (node (lf 1319055) (lf 837755296490618908) (lf 1319055) (lf 1319055)) (node (lf 138551150198940) (lf 1004418175020449804) (lf 138551150198940) (lf 138551150198940)) (node (lf 7181262891) (lf 7305712370893166362636) (lf 7181262891) (lf 7181262891)) (node (lf 3391821) (lf 8707800052675719594040) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 107212853608476) (lf 11208351879) (lf 11208351879)) (node (lf 11342766217) (lf 116560447045686) (lf 11342766217) (lf 11342766217)) (node (lf 61028197556295) (lf 115461539381296) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130791) (lf 7453331363877431509012) (lf 16712130791) (lf 16712130791))) (node (node (lf 26939175854089) (lf 107214866743354) (lf 26939175854089) (lf 26939175854089)) (node (lf 33538661834789) (lf 963865985285799982) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470204565) (lf 5460866824533992112136) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105583) (lf 7748524313849688014884) (lf 2105583) (lf 2105583))) (node (node (lf 270345) (lf 7822203192758487072784) (lf 270345) (lf 270345)) (node (lf 136351858475176) (lf 1135024762163822678) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892547) (lf 7453367386077380771848) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 1062957271447273520) (lf 3309861) (lf 3309861))) (node (node (lf 4362346525) (lf 954848890426392604) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268288176160) (lf 1004406080929234964) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906717924) (lf 7305793435686459179020) (lf 15906717924) (lf 15906717924)) (node (lf 3391835) (lf 9002947960054632546364) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 8707800062571324244042) (lf 1204357)) (node (lf 1351717) (lf 927833887449972776) (lf 1351717) (lf 1351717)) (node (lf 14295801989) (lf 1004406082002976804) (lf 14295801989) (lf 14295801989)) (node (lf 13577380161132188794928) (lf 6567779561946705330196) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 5033271307) (lf 12483584058) (lf 5033271307) (lf 5033271307)) (node (lf 26941189349415) (lf 116562057658446) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192783) (lf 882810542673657912) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389615707) (lf 9003074038853966594068) (lf 8389615707) (lf 8389615707))) (node (node (lf 936836693155233928) (lf 1135023667417153620) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 30239992635415) (lf 1116998268757737524) (lf 30239992635415) (lf 30239992635415)) (node (lf 794709) (lf 9002677715489687502856) (lf 794709) (lf 794709)) (node (lf 8657969249) (lf 9002812839971183280166) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478020867438799962132) (lf 7896161305839299887120) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 138001260109995) (lf 860288693024784392) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676933) (lf 9002677717688710758412) (lf 15906676933) (lf 15906676933)) (node (lf 3473719) (lf 9002857882564526833714) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 96218610196615) (lf 9298122875837170237480) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613961) (lf 882810541465698342) (lf 1613961) (lf 1613961)) (node (lf 9224480056519836713138) (lf 6936741465019331723284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887580933094851559428) (lf 16913031292) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416622097) (lf 14630518874) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605361361107) (lf 1099000917242314812) (lf 133605361361107) (lf 133605361361107)) (node (lf 70926889558077) (lf 945846087204601892) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 7748434236364146507923) (lf 138549404860512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1116992771199991862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980336797) (lf 8707610875103090622472) (lf 16980336797) (lf 16980336797)) (node (lf 3326217) (lf 7231925411090868355114) (lf 3326217) (lf 3326217))) (node (node (lf 103914386137229) (lf 102265050841116) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311901) (lf 105012756086796) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781927) (lf 8707610877302113878028) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 8707709980683172020280) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 107212048171024) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 12214255668) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436432397) (lf 122607492284464) (lf 5436432397) (lf 5436432397)) (node (lf 136905641205973) (lf 8707664924895688933396) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5301985295) (lf 954863187500105782) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 819750797209681966) (lf 133603213631667) (lf 133603213631667)) (node (lf 5704818709) (lf 1099000917913403462) (lf 5704818709) (lf 5704818709)) (node (lf 16980549869) (lf 9002839860469435924516) (lf 16980549869) (lf 16980549869))) (node (node (lf 450583) (lf 105562780467216) (lf 450583) (lf 450583)) (node (lf 8120639541) (lf 7896161339924160348238) (lf 8120639541) (lf 8120639541)) (node (lf 843877) (lf 7453313342881852227592) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 909828284765110320) (lf 3473693) (lf 3473693))) (node (node (lf 1269903) (lf 1134992876326256668) (lf 1269903) (lf 1269903)) (node (lf 516155) (lf 860277698713649172) (lf 516155) (lf 516155)) (node (lf 15906726059) (lf 7231952416195958210572) (lf 15906726059) (lf 15906726059)) (node (lf 3457359) (lf 9003074058645175894072) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 11275624488) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416524425) (lf 136351656640566) (lf 12416524425) (lf 12416524425)) (node (lf 100949364644900102929432590) (lf 134155384815664) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880247) (lf 9002857866071852417044) (lf 16577880247) (lf 16577880247))) (node (node (lf 44533509398541) (lf 963875884313002048) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987412517) (lf 1135002771931267118) (lf 64324987412517) (lf 64324987412517)) (node (lf 7986667591) (lf 6789032397843495747592) (lf 7986667591) (lf 7986667591)) (node (lf 2056431) (lf 8707773020082839044132) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 819734300642934800) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 122604673818632) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925283) (lf 9002893888271801679880) (lf 1925283) (lf 1925283)) (node (lf 3260711) (lf 936859778536783920) (lf 3260711) (lf 3260711))) (node (node (lf 794657) (lf 100066832859176) (lf 794657) (lf 794657)) (node (lf 869299194305118368) (lf 1004411578487455764) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1957999) (lf 8707745985290935238668) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 7748524331441874059332) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 9003074071839315427408) (lf 1204359)) (node (lf 10773348927598900822020) (lf 9150404808059149271080) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027664488512300269574) (lf 1004413778584485924) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986896947) (lf 7305649324896429572116) (lf 7986896947) (lf 7986896947))) (node (node (lf 9597722763) (lf 13826023502) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 136353267253326) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223377) (lf 1004413779926663224) (lf 6510223377) (lf 6510223377)) (node (lf 16980599019) (lf 7231871364596804927524) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 117658683834454) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 113256140750900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 6789140484234552836104) (lf 1794139) (lf 1794139)) (node (lf 17249050817) (lf 7231970444888118886438) (lf 17249050817) (lf 17249050817))) (node (node (lf 86322065875085) (lf 9150548910053085855760) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 1004410478170505224) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369543845) (lf 6936714439023520940044) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 7748515314347014651954) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 11677368366) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107553867) (lf 1004418176765280294) (lf 6107553867) (lf 6107553867)) (node (lf 66528305913909) (lf 846758097833033748) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 702640716170477700) (lf 105564055535668) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62126769446953) (lf 16643981408) (lf 62126769446953) (lf 62126769446953)) (node (lf 8929206034056162730178) (lf 936856487451033668) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 14020102025499227619388) (lf 6936777502612443775012) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5704687637) (lf 1135043456478969976) (lf 5704687637) (lf 5704687637)) (node (lf 35737953558581) (lf 927847082797678656) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553096568988) (lf 846751500763267080) (lf 138553096568988) (lf 138553096568988)) (node (lf 3490065) (lf 9002857878166480322602) (lf 3490065) (lf 3490065))) (node (node (lf 6936696433977169445004) (lf 117658213859356) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557187741) (lf 1004403881369075724) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892521) (lf 846753699786522636) (lf 1892521) (lf 1892521)) (node (lf 3293509) (lf 7674728341350577111096) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 10940022812) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061833) (lf 14227767348) (lf 31339370061833) (lf 31339370061833)) (node (lf 7315529797) (lf 105015977410608) (lf 7315529797) (lf 7315529797)) (node (lf 1135043461982863572) (lf 7305739396888977145876) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13892722831) (lf 100066497658934) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376620322978) (lf 7896071250339426730030) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16443416787) (lf 1099000918181838922) (lf 16443416787) (lf 16443416787)) (node (lf 9445872513900345131196) (lf 8707709969688055742500) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429642899) (lf 119856431841296) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 1117005965339394126) (lf 8120639529) (lf 8120639529)) (node (lf 106994141370981130044981282) (lf 9002839845076273135624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 882808885621522480) (lf 3408159) (lf 3408159))) (node (node (lf 1564823) (lf 7822284264148849655836) (lf 1564823) (lf 1564823)) (node (lf 1564859) (lf 860280997248581652) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 7748461250260765179916) (lf 16846250155) (lf 16846250155)) (node (lf 3195219) (lf 7748515319844572790844) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2751602697) (lf 819747502097350696) (lf 2751602697) (lf 2751602697)) (node (lf 10994736881380318601250) (lf 12483035194) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405666967695) (lf 1004406082942500914) (lf 131405666967695) (lf 131405666967695)) (node (lf 9150697582724241866934) (lf 7748515297854340235284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 82209907429036952849072136) (lf 1116999922857476160) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64325524332597) (lf 954863182198259764) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116164759) (lf 7674476113383164837896) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023647) (lf 9003074047650059616292) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 79172353818640) (lf 10537361547) (lf 10537361547)) (node (lf 67623924949019) (lf 107764958093380) (lf 67623924949019) (lf 67623924949019)) (node (lf 1876069) (lf 9003074032256896827400) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 1062963868517138480) (lf 3162411) (lf 3162411))) (node (node (lf 10805813393) (lf 116559507521576) (lf 10805813393) (lf 10805813393)) (node (lf 1153027620231119008) (lf 1004418175557320724) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943823) (lf 9002902897670079692812) (lf 16040943823) (lf 16040943823)) (node (lf 3473761) (lf 7748542345840383574084) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 7822347321140702724136) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 1062972118612672548) (lf 15503909063) (lf 15503909063)) (node (lf 16846332147) (lf 8707601874500905631764) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 14631329882) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 14227996756) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027440272) (lf 1062972119954849848) (lf 14027440272) (lf 14027440272)) (node (lf 16846315707) (lf 7674611236765148987428) (lf 16846315707) (lf 16846315707))) (node (node (lf 10403094675) (lf 1135024766928781398) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 116555749425204) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569931) (lf 8707601867903835865096) (lf 14698569931) (lf 14698569931)) (node (lf 3187075) (lf 9002893904764476096550) (lf 3187075) (lf 3187075))) (node (node (lf 10537361549) (lf 1134986279256850448) (lf 10537361549) (lf 10537361549)) (node (lf 35738222026805) (lf 1098983321566609416) (lf 35738222026805) (lf 35738222026805)) (node (lf 6912794663) (lf 7674584201973245181964) (lf 6912794663) (lf 6912794663)) (node (lf 3277117) (lf 9002902918560800620594) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9463472261) (lf 13087408144) (lf 9463472261) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 113261375242286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314768011) (lf 105014769352746) (lf 129207314768011) (lf 129207314768011)) (node (lf 112434528969722038816768052) (lf 1062930883168043028) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85771571798148) (lf 119859854393396) (lf 85771571798148) (lf 85771571798148)) (node (lf 1466419) (lf 138555109113976) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1004418178778546244) (lf 1744981) (lf 1744981)) (node (lf 139105067245757) (lf 8707664933691781955620) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 117108525670533) (lf 92368640737296) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558569) (lf 954868681635692608) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 1098953083654111240) (lf 794719) (lf 794719)) (node (lf 3293461) (lf 882803388063301680) (lf 3293461) (lf 3293461))) (node (node (lf 221199) (lf 138548935098396) (lf 221199) (lf 221199)) (node (lf 105565801365660) (lf 1004411577950584844) (lf 105565801365660) (lf 105565801365660)) (node (lf 2039977) (lf 1062926485121531916) (lf 2039977) (lf 2039977)) (node (lf 3260743) (lf 7674737348549831868472) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597689991) (lf 927848736091652124) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 917556) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495239061718728716) (lf 122608700391472) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 2023543) (lf 8707691946493453205524) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 1116999922186387510) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286643) (lf 927837188266770478) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470319253) (lf 1062972121699680338) (lf 134704470319253) (lf 134704470319253)) (node (lf 1007727) (lf 7748515306650433257508) (lf 1007727) (lf 1007727))) (node (node (lf 963870385950048390) (lf 138548129792016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184553) (lf 116555749523540) (lf 136902151184553) (lf 136902151184553)) (node (lf 1876163) (lf 7674692286165279014920) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 891820483057057840) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627507527822) (lf 9298023790048298139676) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 35738222010417) (lf 1004400583371014164) (lf 35738222010417) (lf 35738222010417)) (node (lf 8389533805) (lf 7305757406889440149516) (lf 8389533805) (lf 8389533805)) (node (lf 3211609) (lf 7674755365147364638780) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11342520455) (lf 963877533915988008) (lf 11342520455) (lf 11342520455)) (node (lf 129205167055019) (lf 113262583201856) (lf 129205167055019) (lf 129205167055019)) (node (lf 8191291231262545068174) (lf 1004413779524010034) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712130805) (lf 9002902902068126203924) (lf 16712130805) (lf 16712130805))) (node (node (lf 114908697059465) (lf 113260637323342) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538661720085) (lf 954865381221548084) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553853078) (lf 6124985639985762959368) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445859000902036996286) (lf 882796790993518630) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 7084387473004291375120) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 860277697908342792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 6789068428839538032652) (lf 7852564549) (lf 7852564549)) (node (lf 3211569) (lf 1099008059235991600) (lf 3211569) (lf 3211569))) (node (node (lf 303139) (lf 11275206696) (lf 303139) (lf 303139)) (node (lf 614467) (lf 1004393987374891044) (lf 614467) (lf 614467)) (node (lf 16040714415) (lf 9002920912068589207564) (lf 16040714415) (lf 16040714415)) (node (lf 3342691) (lf 8707800059272789360708) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p29697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfbe1ea83ee8a53151c2945113880a444a850c591214143ae20490eaa1c3082c87051378b2a086a861c1f92185411e2a49046a0e70834839504d87b241327afc2091ebd139e02784e6a26b161c32a51338156041a3a2c81f0e8944c62d3823ea25f048c0a4512d853e037406a80888eaf1d5c0e0512b80761032894c13b219e1032893c5870b82159432a4773903e1dca3c6c81f0f19449603b8d34a24718fc890c40d223f1edc40a511d83f20fd288dc73f1029446603391110479445e2c78410a22b1bfc14e81dea22701b42d88422a223037406c8026881b0fec206510f898613442668e76a21b081c2d390a7001608fa885c1e90ffa063c3a9c7af0ea5442634d8394903b207c40e51078b4e1702882c063008202226ffc45108ba37fa866c5972199440e3c087b0a20339ec2629004a1ff102420184e8a1f343e44de50fd9cde3fa42648fda9efb3da472084c91ef943ee20385d90ae943e654583a114f50e5e1eb8396a1ef014420850f5824612ea879c01300360222878d0e921d943be00b8088a1db018c11f50eb8a8e152425b50e98b5e16ac37f42c9840a0b22873c3df13122d3456dc2b315b5439634d8396a10b1c5c1f9472d8fde1cb23e2c2090b4e08ea3bec0c707a217cc387849b210a18343e2877c852b031c14a439987ae0e62871c3d70d360e62870c5d9014e0a2286fc7010c6a1ada152c3db054943761ea81f907dd087610385950439436e15090d98bfa17e42ba50d78406023413d50d582d2058c6bf40ef81de34d40768db481df03bc0788cee961f38d40b18d3495f72cb45878af506aa2bea587c341068a2c3a869c04d0281434610390d08f6f1fbc3db473f8fde1cfa868c0490439433e3dc87418f421d02866c0510fb11a9e2b185650d4d3fd62d88ff4a19716142d39094a1931fdc863c80b10121832862c0d50219430e1de90c18e2e0fd285fc70707c942f629f870f0936153285dc1fb07e942e675486031db942de84a87150dfd42d60b481631ca942ce341868b0dfd42c604a82788f0320843c050af8bbe2ae2088c1631b05042e08881c70215086e103804d043542b685685810afa401a856cee10af23b8a74bc253049a3a5a77fcea904923bfa855c5750c8a178a854c12d09790c561e883148f671ca43d950a78b161f6283dc3cd20f5429618c8ff4a147162c850c0490fb1427e04e8442a13b15242f6802702ea077a84dc8310ef9426670682491c45063629f854d031a425e3f9874b90521d2a84ac6970d2a15d2849c1fb210f035408750399d5a3c0c1248d3a817f174430040bb8176003405f423d841208f2807c09d08893fd610490389c033ddc2288f6e87ef0f5438c835b07ed37e66fc8fff210e3fd26fccdf908a611447004df9a01e11746fc50918baa1114220801f0d3a15d2847c3d507ed42362c386890b81422e0df80f480d310140fd810f00d2035c211508982e21472843c45508a237aa842c5f304420a52240c54b01c212026b9c09d088d33de6b48d7308ba33da841c585210317342f3507f8a7e07d483d854d20fb1eac3fcc7fb0ff141ee0fa83e8a0f3011c03a8026a0ef1a4c0b9837ca0eb151c1eb86a50dfd41ce316812d05b141c606a81fb020d41be17884d3022a04ea836c59f00ba106a835c24920d340c4833c0790ec21ca64118728a0cb07fc831c301042d41860238140a0bf048482ec047035e050282dc1b50179416638f87b0a0af1b542f4505583fe00d410b5053870e077a400c819100141460d481010169413e18086b10c81413633a815d065d084e01b82030b06084a825c4cb022e04ea824c581060a085a823c67502ba13f2822c13b0e7b1d94401873ca08719fc34286fea06f071c0e282a50dea0cc20a5c58b043105160a5800f02891f0620387c09ebf169c132831f00d608fa402c07502811f062ec80a7088903a6351839480eb047c08e81de8003039c06380e900ea032400044818bfe1202151c3db05451ef62a585ff090900063de8001005e410a3dec00120891dc61069036800b17b40ef40038a961202000d04700623d8c3de8f5f000a000c000859f045210643b887ef0f811f1641888048f7720843e2471f8e3e1eea3ecc2070435139e20184e68eef20843bb47238e461f62823c597005241023dec0310b16081c0148eff04c2086a3c2c7230f091c8639087bc8f07165c820476d8eda208c3c15045806200bc7544f5f88523d7a821c42d1d59139e2c984e708210a7e1ed829e8ed720843b55041840e087281fc0f9207b1fdc39ac80b0e6917b60ab815b004d17a62f6855b0bd140ee0ac8155004d0fd61ea83f4a07301b411f465d876e07e41fa43e7879a0f9a040c12105b101ee03d8081004d195e32e855d0cad2cb61a7834906762cb281bc1210c460b6281ad0351f8a11747da503588aa114c7dd4fd388ba3f4a819c31906c940c60ff8212a05b08242b282cf048140968149025205a3b641708f8ea05340a417b82df05e63b02813d02705ee0bcc759502f8dd61b8c0bc8396a05b0b9417d8eb6a0573a9c1778f3ca04b4094814d02905d60c0475a50299d9e0b9c7c450279d4a0c047aa50259d863e041778fb0a047019c03581dea0430ac415d896ca03f012c208501d808e0522673d01d19ce00ac0178d7899cf407467e803519cd40760168033007233a280dc1f507c9) (ReplayFast.packedGroup 6 0x1d2c40981950d7a29bc17e82f1062947864de86a90bbe02b48f080bb0bd247446df51e1a36a02ec2f491d31b7d46de8db818ea3bf0bbc69f51dd82aa0caa8edc7cf0fed47661609076a39f054c8e751d782420b528eac15d09fd474e1598a4aa3a30ae450051cf8a860f3c33182c1062a47363c9882ea2b71c148ad51cb854a08bc11a8366a393444415251c785823cf28e2c0e10549470e3318314a38312048709130a37f1fc42a651bd802e05028ddc7590fa546d61ac908f0dca1b9c8da51b9827206528dbc7510f35413e3fb86df209d43c603b90f0a36b08b415281d5066146ce2549046a363088419c8efaa263038489851af8096445a8d6c041235742c404451a9839e043a8a6c1f52299469e09081469c0338047b151a58086468e2c89040a3431d443d5519f819203d284dd09b081905de0e383f480f705d40bb807aa13b02cc84e519d82ea05dc013519b83f643028ccc1df064a0a9a3e5c7e70f95465e0bc90e2a32b098489b519388a63d9a8c8c66d0dfd463e21b918d8bea11b2313c6270dfd45d685e91750fed462e2e791898b0a179a8c3c04d2081461637382a4a3071a8c1cc51818e3a1d7c10b517f839e438a8bec7050a9945ee377839886ff05bc348837ea2f3173c142517790261e928bac8090c1144563879115217945ce14f82a50bf20a2284dc7690f711cce84d87328a3b1a4c21b851ca2e340ec198516f819e11ba8b6c6a50a5145ae043915ea2d314a4254853aa2cf126c15d914ca2cb011c05b5163901e182a3abc74b0ead20b63a9882ca2c3021c085515f81ae043a3a7c1910e9e03d28aec0630479456e88a854ca117422c0c851598b4e08f28a7c59104311b6e347851c8c1f07a48a746098c1e1b6c304515783d215321f3c71107cd455606a82a2a2a71c4c1f3515180861f628a7d0bd212e06428a6c71307ce41f683e854ca28b1c4c8a2514b813a02f28a4c4571b71451e0c890970a99203e3d6880ea28b0d4425251438be218328a0c54d0ff22032898c5ff05453df68878f7c8e7303dc39c860c8e9f1cd43a751238e461ed288cc4531db9445635c910190261fca878d03d01ed436e02690a6a1973d4c7a5845d1b6942fe0fc908ea163017c03081dea07f126c81f90bc8ebb07043ae50ab81ea182c39cc739101d424600a8088a11315fc891507f883a13fa837cea90afe3aca835c0d9053d414602190a6a09f20243055049825a18b416d503787b6445280dc58d21553bfe10491309d2f0f6c86d4839841243c20c6c1e9031920de017906a906b082488c4833a21e44023bec2b90ef920c674b8efe905316048274827879a41fa14ac3d30529208e10490ca90430f3485f481f8b8e42c240cc5412111202e0e490368ff700e482447ef807e41423f5c40721211ebe01d906e858f0814163421183fe08421f4c3cd07d109de101827684f7080c13d4279840609e221cc3ff0871153629f854c882b0ff420a441b87fa106a18bc3d1062d08ae100822a844f08041134229840208a2189c3d106250dee1e7837a842b07fc10a421783fe085a165c205059512961e6901a87cb0f341f243e3879a0f8a1f0c3cd07c1100620084a4882f0ff420b441987fa1062251c401094514662a085188a3b150428e446d8a8a11b23acc7af0eb11eb63d787ac8f3b1ebc3ce47938f5e1e4a39cc7af0e7107063fd81c08ea31fec3a847d18ff61f423d0c7fb0fd51cde3fd87368e8f1fec3a340098f4200223b4c7a10ed11cbe3d0872e8fc71fbc3f147db8fde1f6a404c80b10111f3e40587ce8eeb202c3ba4787903e1e1a409c829104d1f9e41487e68f8f20a43e3479790521e5a3adc8310eb51c9641887248fcb20c43f247c990621f223cac8310f291e2641887889007200c40947e190061f823cfc8030f3d1cc640c87308fbf208c3ef477f90461dfa38ec8210e391f5641087d48dc320d4370482f90721b823ffc8330dc11d7641b86e08eb720bc37045578ffe155a0e0c75b03811d663ae81c08eab1d640e047258eaa0702004c72500111c7638e8008a0c707fc2bc9062a27f013c271841086fb0f3c1be437f879e0dfa28dc5410a3511ae2a2846a88df151423744a78802129a88bc403222d44f6130910ca2130f5c884508587aa4212876c20921d9407e201901ea1ef100c87b50fb841643ea872c3d721c943d620490f4a14b16c485250bd83e642f283dc71320f543160fd90c4a13f101c84f50a98c5a42a26b9c4071ae544ee2be9054a0ef0f3c83b414b840e052a807c407201d41b61fe906c81d30f5c07442a187b60a82153c3db054d08661038218890b152c242428384160a0a143c20b050d0a161058284a273101c80f441188061042224c4070891110e20384428883101c2204081841a020223fc54b08fd11f62a5847c8907152c241432d87b20cb2198c3d906610cce1ec8332896f102425b439b87ae0e6a1cac3d707290e4e1eb8392847f082411f423b841208ea120c20904810a26105828885ab083416a42d9841a0b6225ec409097912e620484b88473082411c45018a92140227fc54909fd13f62a484fc86570f64195432f87b20cba32ec3d70cb90b7610682dc85af083416b42db841a0b6a145c20b0515108e2028422888b101c2224447880e111a25dc409097513e62a484f889f7152427d43f187aa0fc21f9c3d507e5)) (q (ReplayFast.packedGroup 6 0x311c5b8c28f18b925fe1eb83db0b9e49d24b2c2fb060a2f821b8c34114710c365c183d907b649943e2826104ce324c9309299250e0c3401e803116fd0c361ec83db0b4e090400b800b0f8a099c130926918421dc46029281181a0c341ec83db0b4e090400b800b036213940a1430d98060f7c5bf8b7107ae076c1e581c907b20f6c1ea8107252e2e9c4bc896512fe0c342df837108ba116487389870e1217cc909528183660502934c3d907b6169c120801700aa002c3e2824304ce160c94082f305c249f463a8b8b189a05040d7926917614a062c183d907b61f1412182150ece1edc1ec83db0b4e090400b800b2502051a943cc9307b20f6c3e28267250d4a6664983d907b61f141339298a4c3324c1ec83db0f8a099c930929982d205945bd526199260f641ed87c504ce4984943c169172949861ec83db0b4e090400b801500aa002c3e2824304ce0984930857f250e00c420687b30f72038c3b480b9252e0bec10a5297980603ac5d352878afe4a1c5bf5295807a426c81847b3806210343d98078a52715fc943c2fb24c700f493f5261897e051a649c3d907b6169c120801500aa002c3e2824304ca099c13092631812323c5c78583007a40c43b3872d00f2324c07180b707b20f6c3e2826504ce2e3c1308c09007a090c931858320621d9c3968c9303620f641ed87c504ca099c9304c93992631445da8059250d4a461ec83d515f5497e1eb83d907b60a1492f82828eab1e343aa528f93d60abc4f9528d8ac6178a945c1b302852b5615d82b315a94a262e6900ea50f03ac03c52858bc64a0e2b58654a50312fc206527fa136085293ec3d707b20f6c93dc2d705aa159493cc017048149de1eb83d9198a492c63c527581360a2a939c3d707b649c62ec80a7051549962c4926497db2fd42768beca4df003c208526d8e3a1d7c10a5265a4ca2e0a5b0c51316c149ae1eb83d92495267639187be9327142c2898992932f265c284899ca4d303ac83452678a8a033c0e0526587b20f6c1ea913f0f8a10bc13285bf15f64982931c3d907b616c40368240a4c32e3c0b18be0a4bf158c00a8240a4bb162489f525ba136085a92cc51f1ae5495e2c992568ca71884329525789c2407a92ac3d707b2494e096862d05b949462e685e2a49f162480f524d87ae0f6c917517987ae0f6c8bc4ac9961a0abc564524b8c460b5a924c59121a12c0e1d08b02a48f013410e524583620512921c01d028d30a61ec83d506c92e0e6148b8324830f6491fc3d5247716fc1b252378c4248c62c38658939f06c480e49c79392271c1d189cea45f026c141522d8c36046c2004c2998522e0c915c3d907aa489e2df8afa984f048c0a34c258dd61be43464b839706309c9138c249877085c617c63f17fb200c3b24b8397062ff41ec83d5245e30961ec923107aa2bd450483db18492f4e354818307852e0e91883d907b60f54916923d184e43346178b8324620f641ea8c3b21b62f4c91b84d324762bd430a82c90f02204431f8355245548f61eb83d905ae0b542ae800f0fb148ee91382f1184d2e0e5c18c3b0b0215fc91d4b83a47a2ff42c18b83185e139c5e9523da4620f641ed83d5245b48b457a8a09184b30945604b83a47a058c5c1523d8aee45445fe8583085e30ba91dcbfd219a30ba918c3d907aa0d8491852398c2a18fa91bc3d707b2044c08a82d5184d48d631090f4a46348c41ea8c2906860d04506523387b20f541b05231a44e309c9188bfd245a30ec17890db17a548c69138c2707b20f54917c2e1245548b69138c2707b20f5489b8bd305c648ae1b08c28984b0aa46124043808648a62ca87d8a44f0f5c1ec82d705aa475c2ae8623001e2f4c3ec8c3b060a2ff2331c3d907b6018c11c4337875a20820a9c3a302a6198c1608337062a20843c487a2a44b082c10482a08c4f18ac31352239cb63f241828ec8a44300e4108518d819e463290fc7150c9a1a3290ec0d101a6009a90dc16f0d220df28cfc1f30922467a18bc66302a60c5a90cc1fb241f0d7c9075217854a45cc373865ca42b0ea453c52138c0a202437052118b061032880d1010d79483e38c908ea0f3026c1059078a41b026c05e520ba15e2ad2904c345029e198418b52078a1614445ad4a6982ba14020a8c68f22b504ae0a7815114d1049e095812703bd48162ef8abea40712a427c52018016005405e51ff83da0eb4383834907c947f61eb817903bd45ae0bc839896b345ac5abcb5923fa122c5ab51fd892a2d665ac8b6aa3f717fc0708482a23f447c31d51c382a6470a8fcd1d720491e5e3cb87a4a3e3026c8fa516b890e47c40fb916aa3ef021c08751f58b9e0a1a8cbc3bb232d454e0fa915296b312245ac51f1a3e2267424a89a0a3e705e487251f1892e12645b551ef8c461962827c5df0e0607a424a917d209e456a845c1e50e6e1d44845503da07a03d28f0c03f0169039e25484fc81cb05bc1e781e501ce062c07280eb0eaa1d140b540e78e9a1d243a2872501ce05aa88ad1e1222a2aea8e2c5ff238947b614f81d5066544562ef870314c22adc85e91150fe61a3c40986bd0c722a842968ab2a3d7175c14451e1951647844ae51e9901218128f3c13303c6063a8f2c1e9092a45f28f0cabb23c229828f1c68f0d7147864de91e10bbe02b40f28703156e42f488a860f0fea1fcc36e81bd0f1a) (ReplayFast.packedGroup 6 0x2dc625f84c1158e2f1a592c50b16492b1e2a48547158d2bfe09090d295ef18848754acb836e14d2563c12309712b0e20490a894d316448a849c1860a08524cbc591230d264e2a3854b12ff173422048018d4a05fc1cc47db9af638ec2298e388c33186434882ca8f3f0c6481682d88ef3264c4cb476d8fb649a23b1c05d04511cfe2d383b48e7b1cf417782f119f91cf668183051a29185e2e786168e7704ec25387d50e75185e1c082888bc3173c2f345c385fe062482282168aaf173422243cb8bb2111a1e1c5c521ad0ed618c823e87671a6c36b436386320b62163c0a5014e0e6213dc67514d109d601e8216844f00d40178cf2844b00e41b7811504f61de43bb87850ebe0b2c2a882168447007405e4201848a40c2049c03d2421022e57a89650116024c1008223058e0b9c1768be48447160c01e84bf17ba300463a42018126022c57a8965040208941118274844b0894113427584ea160c01e90e7061909d62c1803d097e426a113cba302ca2ed2100caf50126160c01e808b097e25941b18bb11746045417682751796080439e822684eb18541768115061a4a6413a436395ea024c0458965044a088c163c4bf058b160c161c03d24b5088e1118bdd060a3212113c3d707b20f5410a8243078219341b14201897e0f5c1ec83d50276060c100409395ea25940498bba84030f0c3268364812731e41868be901260c2c6478be92466058c1378b9481270c3494b803905da045418682c3044d022e57a809301160802113c2c50ebe08542a8854f05921db411342c58ed61e044e042c3a49a2e0a100cbbb12ca31e45f482ed07b60804563924d188e2dc4186427580721604161821484032fa426882251989022e0498af512ca09d45d184cf12ca2ec41008bad022a0bb42c1803d07f60c341eb83d907b62bdc57f8ac7058a088410a875f0ed2022a100c11505da133c18683d707b20f6c57b8aff04022b1a13ac275099e08942668bf884eb493413a8bd7249a31041768a5685870f5c1ea87670eca1cfc401813b17a6190213ac275044a2f746428305189a0c341ed828f158d09d61128223058e0c341eb83db14ea2904161820184ea0802111c2ef05da2fe2100c583007a0fec1008221044649b2163c3d914cd08961eb83d5036a1b4c1e1409395ea25940498c75194a2f9401e858305da08943b387b7081a133c5f242778d9e163432d4225861a08541228c5681272bd44b281c903a2024c5d881b705ce09da045c30d04020f5c1ed82250446155c38e85c301160a2a13bc3d707aa061e5288a53074226aa049caf512ca2e9c5f4896518f20b9c18683d707b6024c623836f16e22b0a049c11500720b9c939897f215632cc66085c30ab615ac1ff857d042e1d7c3b48781030e1aa40494187861a08041ed865b198a1854358855705920894565409380720b9c5bb857d042e1d7c3b287630eee1e043cf88010126311c9398cb3089a32dc21881631729024e08a830d07960dbc2e2827704f60b2c1d983b5058e178414982910126185c30c8711030e0c3c3ae4ba787ae2e9c6028bdd05ce2bfc1b78bc4980b160c01e8c0185fe496a5d3cba7099e2f725d3cba7099e2f125e7c3a314a52f169268bd6974f0b9c1b783d707b22bcc18683db15860c2c1478c5107ae0f64579830d07b62b0c110923f14152bd64b28af5178a30246028ba7181a0bac61083d907aa1a241b24ba787ae2f146068965180a2e9c9268c0106de0c341ed921315852f165e78ba68123147c221405b8402024402d800895eb2e9c6028bcf181a0b7c186830b07b20f5457a83df180527061138553059125964b28bc5174e49541eb83d905aa475c16b801d0c4627045e7c3d707aa06d41df49c187ae15ac1ed828b1802308460d8c11179e13241868c0d06062704909c28f180527061eb83db07aa2b1c5618ac507460e84565853113812f161eb83d924d60b5c2ae8bc521a22f2a5e2c3d707b20b5416b855d0ad60f6c00e828b24c20c345e2921321a22eb45d7828f05fa0f641ed83d515820d045625213a1a22e8a5e2c3d707b20b5c2ae923d21a209ac5da4b9f861a0f6c1ea921292cb0afc4b285830b0249da4b2c96525222e7c932926112ca4a445d19255178a00f4943830d253309145d7529187ae0f6416a927f801e007405c5275802a02e2670c00f1943007405b4bf58a5214e25bdc40d224610024b2d265007a498492a830d16f60cd41238ce117ea49ac5fc8965098e184c10a876510063282670cb7b24ca133c186803d048e0be493f4ca18c7e19e49484c9b8daa17aa5bdd26524c249d45bd4b9fa4d62f2a5bdc03d16f6326c5cf84d3060a49fa5cfd26b01c649541868ce1173e132494c4c9b96f600f492a83d707b24a6c64d92872496328294dd25524d6075c37c826f09fa13a494d5287860a4a1c10a529b899e2fb6511850914492dee92a81d70df22fd45f0926b17f2131c94d8b7b04de13f42748a2308562fb294dd25517ea49ac5fc84c701c60c3494cc0570f6549d6186824504860f641ea836118a149969309255057e0c3465e8be9007249d49329287042a4a5e1228c5ca50f184c26581170ebe1d943ea88030802142c31f5275860a49da934c50b0801499615f9276a4c30f5c1ec91d6a4270a3c1ef8a3ca1cf0854122824718a142ae1eb83db24e9324e2ef90aa9707))) (q (q (ReplayFast.packedGroup 6 0xef41dc89bd01ca29ea88acabf222a2572992c49d021d2a8e52b8aa30c6a2a82650c1af19420502991d32305660ac44a75323947a0aec4a45321836a02ea98fc2bb12bd039609980e49b2f035c08342c79b2e0b1a98ec15d263708b41985319869e294a6cbc5871b2d26d609b89b4a62f11cc3e05315857224ea989c55b0ab21bf497b8107256603543005311937a4c3e28989b8a61b0ae4985c95925d314244aa4d978dde1b9c36b8d970b7a1b9c97486e70bbe4c226cbc58b1b2d4c265018ed7056e42ec5464d978b12365a97ac4911529365e2ad8d96a5cb4b944a782b7127d4bce2898958a5cb0ae415d89f2a5c72afc2898ab8a3d3177c5014ed794060ae44af46af9512177c54642c79dae161c163858b1d9a3bdc17b83df0dce0fc452942c78b7a0b1a224c0d5053d0b1e37786e70dae3b5c2c58ef725d23b5c16382b714060eb44f642c78b123b8476b86e70bde0b1c74d844907ea07ec35782b912b216e4750c51312b91abe50189fd127e1abc85e849b103f47a43fb444993e60ab41268a3d1a3e17fc53f84311de2123c54342c78dde1b9c9738ea1058e0fd40e1839925c64bd2163d2e71d42156c2bb86ef13e62a3415692e5147a00c42ff85b9151618cc20687b10eee207c77792f310020b1c22452f3a5c24bcc5384ed78b163b5a983d30706920d545305307969a0d3c5865305855e292253ed305075a0e7c53e530594e20e9c546530395160d245304de19bc211446ee530181aa07dc08752ffa5fe3b6c22a8d98a5ff11742288d9ca5fb115c22d8d989da73b7422e8d9e9b2f3b4422e845108ae365c76992ef1da937962298de4a5f7026c05c52f98c7218dc55f52f78386073c0835015a00e40542298e08a0d718048358444a5eb4b844f892f386de3afa978c1f7036d4bbe239900e903f0a3414c881f1d414ba690a92e915794b9e2ad855925cd4b962ad85590dce347c031915d076a0a649728ebf1d424854971836f056e29c2976c1f7020d4bae15a8a88a5d3297c1d683b1151219744dd5215957a29e490a83a3223a2a22973c299047a005414352e58dde0e541cb829901460a1a971c3f5223a485415c81fb127625341d4895ea42b26ec90a8abca5c315742ac8319076a005c16e422585d208928e5c0dd2395170e01a85c29073198c41c52d9a5b220f296fc4cd25a14afe2d092be96cb14445b25267806a40c28c7c3d324cd1476067918e82e705cc28e516783e6459a57bc4bf15ed089e01e8226a4370ea490d52dd83d245f240fc203103d1fee0ff87fa894b1c4c252523589be48d296dc1c3039e043296cc2ab10dd4b5e44982a910dd4b56106820b07820f240bc839a8b8b012c8a54469899611a213cc08d0b8a09e2969c4cf08194b462bf840ca59f147c22352cda2e60a0a8eac67523a94b2e2d085a30dfd4b263308314a58f162c13852c58136025c15151db8a9a476c23751018e1e177c88091e4a58700740078105035602da960c2f905fa348295fc5c90b0a15d295ed2bd05da0c147d252bd9d160bbc72552bba5760bbc1768e7ea57739241828f9ea57309b482852b7861a09241228b86a56b189c16d52b38a96035c0ef491b9236142449549c9939204d40998b069393272409b89d696cb143c2828b64860f0b0418352b18bb2029c2978446a55f17dc2ba48278e26209a956c0c9092617c423752ab81360a22954c9f700ee254a953c1f907e52bde26284d1099e331c57b8cbea54b05c40c852a383d2063a0c8c1e903214a8615d895888d300e41828468a53f1854164529d860a0bc4603529b807a2dea94cc4ed24594a5e08b811519054a4615c80f6a51b188c32a50cf87020a0a513c54b143f287c512848f144d04ee867813aa50f4a1c60382ff18ed4a1e17682e9181d32de8d78cb6a4ef0e04151478380a21e0a939c2ff185949be0d79164a4db132c31f5269836214d2932c26321d917ae2b5855d0bd5496e04d8286a03b06bc80e523fa47e0b841798c76a47f32341738c72964b144c592503f83e640fa91ec2432199484e26b8af6a41300740a0483780ae20da903c4e3180146ee4fe850913f143de09081408b2f165c87b51518daa14e288dc4650a3543ae02090ef028d14de0d9854709ca14da873c5cf05112b1e26c8ac69597188c27282768fd3151c27087e91595435e369865aa1a746ec23650c9809e445a863c6232157048416d50a986321dc213ac58304e9426e2a3854b213d41162a386cf0a7140b628992069597495c0e581d30a8e139c5654bcb8a1e2d3a3f4c6d30a651ebe37481cb0c330fd41b0451b80ba167c20c44698c262f2c825437f87ea0daa165c18308d1016e30a87410afe0fec17887af022a190431f81e302e2186416582c90a360ea40a787e90fda1e343ce87592412016c1bf4b618a92151c2858b609a2b156c1444cb78de21ba42a385330a6a06d436b4c8f8aba49ba610c5592519306e2c7913e9823151c2a580a70bb2112229bc6d30a6d303631182da980b1b4c29c44698d5214e2233c46908ce1d72600c5470a96110c220800d0ab610425f2d1770d692f5e2ca90d097a715242a38ac29797446c3204bc5a11e2cb25dad0c90a992e8e5d183e897631c3c24d8bada19242f25d3c71107c52e8e86387a8972b173c2f483b905112e0e0fa87130d1e0eb419b8b77a2ee1ada114c28f0451) (ReplayFast.packedGroup 6 0x19443258a9f0a1a2aea09cc9b103d215343f9874b03264a94542852b26ae04e454053098dde1b9c36b86510c962a04286932ea42b26ec24492dc900f0aa452485ff152a1c4c0fa8abd0abe201c4dd83af10570f943d587f909121532403c2a9149217fc54a80d50e2607d437d86e703ee02c4059823514da12242a687f50ffa1e343d68317094a2aa490a85ed23f91dfe96e87f710124e1a237d3430bfe29fc247870f01aa17bc37a81f7016202cc11a93510bbe1814403880d0f1a1fe43e883170a9a2a0c0dd85ed08dd06e685c82c70dce27fc0dc9331268617fc4fa89f30e2202ac4fe81f50efe20ac4d293090fe61ff43a587ad27120e740c984a505f24d5a9c4c9f30dde1b9c36b93570ca20eac4fb8139032520ae9a180d50abe156437e86fb03ee02c40598235105606741dd81df21bf28748b9482b8dde1b9c36b864b0f4b144c997477f93fa280c9a185ff13ea123c4f981f50e2217bc2ef82bd903e15320dcc2bd13f9064e0c981b903291b7631a87030e9a1d4440e882b21be1b7433e42bda17202ac3d282c713fe46e44d286e703f60fd41ce870f03d20af41dc89f10aef05bc0c8874b0fe612542a642bd815626944f686e703f60fd41ce83dd13fe038c2ae855b0aee15641e38a03057a180492d80d70efe280431a91008eff280c0f4870f13da1b9c1fa839d0dde0d6c9a7839b026605b40bd8193212e27ec3a886031056478a15ec1e9051a17fc15e89f50efe123c3b09097007240c28dcc6e703f606d41fa47a5866a27fc85c89f326861c442ff89f50f4a0e748dc89a503ce0f943d587f913fa4c26247854ca37303542af93908f4b4e244ff89f30e224d0c19a80ab21720b1c2af86ef0dce4e4c4d281e707560f943d587a50ea2204c9ca93090dae19448dc89f6a72b177c35e830503294e4e06a939183ee02c4059823506c14e269ab89fea70f177c30242358dfa1bec81d91fd03be45cc0ba8235004d42e69c490b888df4e1c237538f89ae411a9c6c42923a94e269c482b912b216e428991d0a717144c5004dcb85de372a9c4c5b9264f4c9c5005387882613fa9b7c6ef0df61b9c37a9371206d425e96e909703294cd649f849313e94c5698a89a4a5d74dbc4ff895b05562922972d2e513fe4bac4ad4b6996d62cbe2848b6896332c644bb8491165125f60da83c892df25f41a2834f12dd25f64be833b14c12be65978a61068a2be2597c34f06762cba510ca21091228c250ec06b047d285650e83411429344612b824b1a213ba62ad8559218a4cd40864ebb9dd2385c1788ebaa6f302649bc5385813a02e2777d04906653b867708da308a63bba9c1d2fd1dc211646d14b399692122459c406d80da08f29b8c06b26e14e0602580bca68b1bbc37d86e70dea3d7c81b4d2181b24d124cdc73d1a4126364c6848913354df65a4850916894d560e79355053d05ee0bf817b078d4dde2898aeaa6db144c53053698a262aea8e7d1cf15514d868ea8366858f0b1c85cc5b926653a7e2878a9e95572a7c2878ab4858f162c3738aab058e3a7c99885bd0b0e10c42dc91d121724da43018ec89d3f16f42c386e70dea1a349b042c7858e162c555936d0b7a1b9c84781c5266216242c386f50b72474485c8ecd1d3e10a427f937ca6db16f42dc9360a6af27b415b8a52a2070d244f950b9a3a20d5c76bc34f13d92aae2c582c726da161c2c485bd0b723b5c218842b26ee020c03e8367061247549ab860323762aac156934907d6156c2bb855901aa431499f8e1b270242e401d8ef31d7a0bc4881535786ce0c248dd82ad15564d241f5855b0aee156406a90c5267e4d5c9c0c3b508920e0495553579c3e3bdc75f82f126ad4dfe4ac82b913f94dde8e883670a26142c8ea8aa69daf0fac76b9337085216e42de836726834754973caab0a26142c5534ed7a6ee16e42de91d10b12161c1b3937f1d3f180c2bb8d1d21723bcc0189341055a0ae4126894b1d3218dc31a92e7081a3b5c74f87b1077a1ddc05d82791b3d4d064f6893f0c6a03ac9a08ed6a6ef347c2dc85bd23a20d9c9bf8ef101e24e0449f85ff26ed4dfe214937ea70303c4245895095572adc2848aaaa5e70acc979537fa3aa4df62858955057227e29bdc9f70572254a3bdc72d0ef54de60ce80b4a6df4dbc9bbc2ad05722522650c04719414dd64f682ad146d4dce1608a76a66f156c2ac9336a6834d046cf5371863e08fa9b7c93f056627aa9b6c5bd0b720daa236c45508d94dae04c819d01794da6766867b1ded4d9e02c87b2a6cb2a2c9b1c2b114954d869978513150e0adc4fe535f8f624d7638f841aa6b703c43d95359805a346a881d0b91de6440c75e53579dc23bdc70f8ebf0076440e2698615022a0b24881840ca6ab0e1c0519172a6a70e1c1445333a6662aea9a8ca65056e27ba9a7c6fd0df60b6416b8383024a077a9a6c5df14c54d2e0d98144a693144c52353478a262a1a9a2c09b053d47468e8895ca6874d0c15882b713d54d0e4f982ad147941ae23987c120d54d061de80baa67f1bf437d81af1009039688a8a610bfe039299ec94b0576294a99dc53101754c4e989933983aa041a99bd093021e4cd606b8600a667144c55a533183f6423a997ca8b056e2802996c5ff093d4cae545932985762572993c51313f944568e9895c81cb0f741ce895d14de2a5c88a814f0a8a)) (q (ReplayFast.packedGroup 6 0x191c9cd812b274a02ac0dc874514ba26e40f1813302d61d0c3a581928e8b07bc2848a590e8a33fc4db47458bfe2a44247870f0e8938662048405114613e4284889c9c17082c104844883231b9c0fd83f50272086406a93310bfa01c4126825320e206e48dc8191001608fc0b18e0a94cf1b9c0fd83f5266204e406a836725ce1bf437d815d23aa411c0ef840509564d5410490d88feb08d43738951266204e44fe93952716191c1ad939b237508d64a8937f15561b9c0fd83f50272086406a93310bfa4e8c1ad87f514ce29742828137154e423411a86e703f60fd406a807104a6424c838842d237238542668e2094cf143c3fa423594ce431411a810e94cf03540fd86f5086210a483884f9237241cc4cd47f58dce4cc49d1835b066a04e410c85fd153a299c0f7814f1c321fd40b589b503724e96838843121891fd62ff8a8f091e1c3c0f787458e8a1fd42a64e198dce07ec1fa80d50bf204e4038825302c6424c838842d25de46e42f38e151c32114470f53a3a73e4e86288850f156d4e7e86f8a9ca72f188432c537f93fa4dee28789f6a5d31b4c32b4951a72e1b9c37a937f26f64e4c323868d06b625449cd92e9273b142455452e985724ba29cdc6ef0dce1bd4255939109fa18bc7fa81c503aa055c14f83f527330e0416a4951a6fe07bc2ff8951272e27fc4fa893f0e1e03248dd85ef0dea4e4420991daa7274e4c9bf53978bf217f409c9395272e0ae445288a721b14e5e41f883d0ae94e56437887321b14e4e28991d0a72312ac27c537ba6fe143c9bd53378aea4cd6255904692a34cdc99a82b912a14dfe9bf8ab4a3a3474455d537ba6f62a7a252c1f5075612929c4c52d13f54c2627f930909f11f2e04f82868a3b05cc3e5851ca70f1a3c0b886b7105b20b40c746398c72298298cc35526314dbe1cb8a76a0fb1c4c0f6907d23fd4d5e2878a80a69f04cc9a743138f121e54189828f06f54a3e9479357129e0aa44a45357927e4a3e94782b5055628f29a8c15d06654d3e1d89096a68734848b949b5a68626d44d55343826604d452b533f956e0d1453551cda39a4b22885d10b0a994cde97a895a92a3123c4a852bda57a3bcc70d82f11d7928b62848a2c93371cf44cd532f94ba18d455c532b92b20acc5235323886e3962989c1f725654c260ab84baa60b144c99552f3829e4b2295dc713094b41f42524ebba5763aea970d32312b64c1454445778aee4d0c54482a9149104e62c28138a42b4d540ef51e58a122d728e7cd21242e02f28dcc047267d451637e86fb0dea0ccc88ac38d03bd04e62b08138a1bf143c2898aa0a1732a1c81ac51315153ba609481de9a630d241a08a4e94f340d46ec8dcf08a2374a415c5df15591e96543877f8562291a3b1c15d06611d3688a8651a5e64d2209cc5bd02710b1e2cf8762827342e409c82c703f61dfc77442c7827242e41638a8913fe0aa452485ff01aa2a543a68ab5090e19444dd81f70eff10c498946518e2607d4328474d821a07840fb89bb156a1c4c24486518a9a1ff43d69145073a0ebc3288abc858f0b1c15b8a870b721e92163d0b9027227f49a180d5058e4c4c218810c858f27cc0fa93430bfe27d4245871103ee15343fe87ad134a27cc0fa870f0e9a0b1c1f2474d93e60d249ab4577a68627fa237c48f13f90b1e1d59356846b1dfc0dcc6e703f60fd4058819d0469064605e936b01364dbc22441398dce04e485c81fb07ea0e7416381b904a60944055855b0ab21bf437d846f156a297c2bb83bd077226ec53c81e902de06443a687451056180406b849d266e00fc9b581df029a33fe099816a90571b9c0fd83f5077a26ec1ce80ab077229e40b781910e961fcc0f4855b25564cc42ac85ff08922a549b7936b0912002c2a6823f0e160d6c55d457788de0b1c0dc81390dce42e49988ab514be07ec1fa839d04a202ac2ae855b0ab21bf437786fb157a1c142bb89bb19fe180492d80d7078e20ac2439337007e4dac1cd81df06364d3a415c1e9105533fe2378ab521720b1c0dc825102722af43828577137607a437381fb07ea0e7405585ff152a297c244882b8266425a2bbc6e703f60fd42af855b0ab21bf42f7865d016202cc0ce8a7914be08d43488601256640ec2f691cf14d911be3738139217207ec1fa839d058e06e412980ab055a11bc1de83b9105626a45238a3b0e1e07a42bb482b8ab61b9c0fd83f507724aac1de93310ab21dfc224936f25c202649b5800f008e060441585870e7b083c39e8d0f05da3522415c52b100d207e28989bc900f29742878a5688df06e41568139058e094c12290b90bde46e423789a9149a291c38185df23ca125440f446f8dce07ec1fa93310ab211bc3bfc6e703f60fd4998803f017a4dac04d936f225911be2ad85ff201e1564377853b0a7205ec294936f09b2135c6978cff1a620c149a6423583f61b9c99880d526de485a09cc2c70372094485c813915122ad415481f50e2629242ff8a9510562a241548a490bfe2a541228251157a201c1ce84a50f561fe40da92148273091412880ab056e4d0c54385ff0e1e29fc247877f073a11bc09c80d50abe156437e86fb03ee02c4059819d0776077c11a90de88df157c546846f07911dfe15b93430bfe29fc247870f048a09442af85ef26122a34237877f136120ae328839d1055194637786e70dae) (ReplayFast.packedGroup 6 0x1bec41c87cb20a53866094838305a9365e2e982869a5b048c80e4c878582470a602c0a303bd2fd60cb80bc95a7070c8d44ac186ee13a2555c1cf07351b760e286dc949305341994a3f81ae021c99248cb868a2b0241cc5d3050917ee2478ad2832701840af416b868a232a09cc20b041208348f640e5a62a26ea067c221062d02fe368865a800b064c2df8a3f1556064c0b588a7114a039409c86e70aee07ec1fa80050bf617dc06b849d0aea04340878647237210ac217847f24b213a2002c0e502d6064c2bb86e7147e2aac998835b14da053c55a81ef152a1424554800509121bbc0c980e50aee1b9c555933106b61bec41c816b149227fc5368221086216842178601017e3c6c2e48f2108a23c8a002c16b156a1224072816b1492033c4ff81930aee1b9c555933106b629b41108139043207ec1fa83d30f8a0014558cd2d04a63a62002cab50a7e229c45285ef0dea10a427f84f903aa12a40028ab1137610dc0b890d29557064c07285bf25d528fe0b58aaa83cf079c1d583e493f308241038270935f200429a46938aca15ac30041738a8a05cc34991b6903b295421b8a5a8f4b071427e47518812101413d889c8e9b1d344d583a114a11d361d5839f135d1d2632a902482b30cbc196815904791d1e0ea810e8dbb07540864605891229520c9c16b1576144c0b58ab4831f12ac27e418b83860fd20b5c0e5031615dc2df816a831703940b586e70e9a48640fd83f5073a437c0f7818b21861974950850f103a12542ef815122b64e2434882ad1475001637e86fb020e02cc0ce80b10009062e072816b0e9a486486f818f02721bd4956850f0316142470c881d0bf617dc4fc880b0ae9063e44282ad10dd062e072816b0e9a486438786e726ea04cc0f781fb07ea0e742f7818b091e15343f887f30fee1f243a5880903264a8c30281bf08d9062e4fa82ad147d05ae0c580e502d615942b586010dea2adc287818f15410c4e20e84f8831703940b585650ad6180437a818b031f202c973418b8a264c720b5c0e50f4a1b9c3a681fb07ea0e749988335180a039409c93a302d6430c32e865505ae062c5258ab714de2afc53d8a610e1e07bc0a7869105820c4c3f888250a5a2acc8f1860322f9062e373874d0cba430c998833501ca17bc3848513190d05ae9d186e70e9a07ec1fa839d180a039437a816b156e26f45fa8a6f14c204cc0c583b914f605bc29592a315661d243ca91d8831726f45308133156e07bc1ce8abf25ce021c29c849501ce425c0ea913282d71b9c3a681fb07ea0e749988335180a03942898a47137229ac52e81e3029e04cc0c783b914ee05bc16092c90f221d443a3918f031605ac54980ab00e2365a0c7cc0527461b9c3a6933106ce144c4dc8a5d0266078c0fd83f5073a0cd437a8ab90a162a9c04386dd031e064c0b880ab155e041c0ea80e6990f291c53b8a6b14ba2ae499783d305821a440a78661190e4732602c0e5180a1e969b285130f494abe104820d0659290e2e9925a93f3290c15689f8a55b269415689a8a543280c1568a4ca36f1f9c3ff4c058e9a04e43738c050b4217028dad21b075205bc8db50df93fa0ab45234fe3856226a27ecca4105622a026f2ca53056228da67fc5c90bcd30161ac933097eb292c1568a00903b290415689f68e9b039497585bf0e99202e20e93908e9b03943a647cf8bf64aba095c6371cc10396072812b0f9b2ad42df93688dc33f8c6f28fd888d7004c01080bc879b0ec44d840e5825616fc973881d0bfe2a4c245881d156e1bd409c85fd0bf204ac3a180e5150e4a844058a6b0cc2053c1aa81ed010e035438883cd0bfe2a4c2a286ef0bde144454e93910956104c27e81cd038a041c08792ef0a522abc21b846b0f9a1f4c3e7878d0f5a1b8418a83e50d260afc1ce936e901708b4405481d903a16fc0954a678812101427c481da5ce03942fc85fd02721bd498280d51c16437c70c81b90ae9202e0ae8333208e0dde10684090c5a15d2072c12b0b7e0394973423586b246d4116880a81cb04ac2df83770dea04ac11a86e70bf204e43778a67156e437c9c884ab09fa07340e281d5211e0fd419a80e5010e424c838842525de46e429484e9036a30121bbc679027204ac53386f5046a1b9c2fc85ff0dde33fc2898a9314d64cfc1bb895903f6035404383f5212641c497791b90a222a749c884ab084a13f427481cd036a1b4c5fa43778cc2053c1e885450e121bbc2f780c903d64ab43e687d30f9e1e3440e87590dc24b240b68377057e29dc1cb83b9265e19f267fc13914ce1bd42098cff27224c762888a9c99ff104c09c8a670dea4e4486f4a678bf217f44a8c7431147144c3fac8a9115615d23a1c8a1114615d211ac359263904ae09592e51c16035409c86f5046a1d0c4538ab521b206e49ce4743846a04ac9728e0b01aa04e437a87430fea0adc44a8a8721b214240dc8a828feb1b9c37a89fd272a4e2c32383610d1906e69c884ab085210ac0dc84fc8e8704ac11a92e51c1604e43a182b7112a2a1c86c93350e8b14245414743846a04e49ca9335237508d6555937f02560adc9ab8a8683730714087419196ca4e7a095c23512a2382c09c86e7266204ac4538ab521b24da41ad864727364e72095c23512a21fd470586e703f60fd41ce9331066a17f409c86f514ce0d6c0c88e1921b2)))) (q (q (q (ReplayFast.packedGroup 6 0x128a04bc097013a000a9dfc5890821452e09180268c37011c0d8914a8593186c16453bd8e2e0fc2100c58304014eee0158078a7731c3c2a653b78936124c58b52bb83ea4aea9dac1fb147d4ece322864b0f9d4ec61ec866b0dfd0f2e05383caa75f004400f80b8a047408c12053a7a74e0c141778e46a75b252c05689aaa75710242569110a7530e248f553a79c2a0bc475c53a58c4e0b5a61dc581187518e631c890f127218dc46346398c66243431a88ba8c6718cc31c539b8f824e5422246298c52189437f539581b20a8a9c8c26b02954e2e30f861d0dfd4e2634492e8a6ff1a6c1cd5375827a04fc88846678cce19942ba536f8cd2107483f81d509054d5e15d8b44a6ab1c64998533f8b6616e484a533d883a47ea978c6d525e12b2600f8446932319a427f49679322259a4b0cac912c14ce691280272222018c152533584120a9a997d33d14bd4c764a98a8105762a7a98aca8114ae0e7c53a4bcf94a22f3c5315305875a1c1c5bb91fea5e7175422051638b961792777c15d23aa411c0368eee87c71c448b183e2a5df16142b185cb2166170296fc25323e5479638781e91769478e14c91e48bf70ab42fd4ad995b2478a969c4d3058900b601692d288d316042344b4983622d22810c5dd2041063e336818e8e1b1c2438652a1868a4bca8b7c66d272117d62fa916ea4cf00c496f51f38afa499a65bd257196d1d8e33a876280db16c40365199877647ca869c54521a51db608b876c9bf30f6c8cc4def9bf237bc22b845b089a37a26eccdd92542115c22d8dcea543375422e8fb69bb33f1c7dd84591bb1246e2268fb49227246c289850b12252a6654e8509153147b68f684cd099e3902887c5750e86142444d4ff98ee61e9a6fec5d1088137be6f7844f08b23fe26f7cdef089637f2746ca330a1628aa5afcead058a3d8a419c833221e133c2608e8c95d72bac5af4bfd97fa190a8f2c063254144866cf844b1b3928862bf803b09a64484321446f88de288256fc2a915bd450606a81068b5716ac11d46078c0e2d12575c50f23c92b6656c82a9056e2baa59fcb3f1695182e38791410c15478e8f18a1a945b144c5164b2b96562d1278ac50514550af638782bc9a5f27cc1aa8a00905f34bc766882f1a3d34be78a882f048e34ba78acd5504923c52417c255049e3a6a237c46f13e9203e4178a868c0f203c3034b01960233fa595c80f16554b262c78cfe9deb20cc88784c11de91dee3bd807896a714245a94917922e1424493487d90fa142444052ad9caa39842638e5c9a47095469152a38b023dfa950c5ab0479485677884511dd541be01890889aeb41bc2c085831ed135ae6b584d309923f326b5cfbd09963ee2686cd6b1a1234342638d0e9ad735ac26984c91ae935ae6b784cb1ad52ba62958ae8a3db3da42688e389693011c26c912e8447003c11146418c26190256ccb49055a2b628f1ca310562281a8edc70f1769473614c8d96a0cf00bc8338214a033406480384c32005406626084cd203146e601d84d321113c0602c80571e0125ee316897aa28f00e468450218af642b25aac44d08ae3d824edc1ed03de276a47bc011003e02f20b5c16b11ed05ce46c88fd11ce24843308172968b1c441f44b3f8a162d0a0b5c35502d52cae388860a905f20bc4dc46078e22181a573c1631ca520be1d08a76905b07140ea81088f3b04b427446b9905a1ae23c9c0e70a7112be257853a8f0f114c7e143078f0e0c1a239cd5701d6376a1e7c5d108e611021bec3cf0cc20cf4160882f0f261e740ded2c9037a0df2571c1f3015a451a4bccdd501d63542115c05d0455140620e850092c725e44b149df874a0e9c4ef41958266065256ac48d16a9268617f8e8a93232b5459f82af15c5259e4c089910562259a359c8130d6525e64bc82bb1341129638984a495b733848304ad7883a47524b4c50b12d12b362ef8fce92f704b425d4979959a2caa4b1c97912c625ea566c2b315992b3e38291da908f2144158884693430abc56749638562258a4b0c9a112c12b2656482bb05662b124d0c977056225c24b4cad7134225a256bcad705660abc5a24ad795ae0aec57349a193060ac44ca4989931226845a682af15e126868108ada931326244d04ae9897a13a24c4d0211311202e37a880b0f9d2b965728aed0a122ba2572c5130a162b928dbd08f038a0cc247bc8f70682237a8d4c58d0bc5468637e86fb024a3ba284bc5690ade1802788cfa505ce3bca5b4ced51f1a0bbc7f34b2f96d2144c2858b6283cf079c7888b2f212d3c4678881e78a26142c0f34f11a12e142478845a98b52108a73cc4531cf13afe2ef81509c3f387c1788ebe9663188c16c49dd81ae11fa4e6c9cd161a2cc41d289dc8e1b1c2c3868b489c9f0bbc72749e1891627828c7c583106d44ce02c9069805e41a2829c1c526712c062ac8b0080df006400a800b046640ec0374f8185d23e2279acfb11ca60bc47c049d5873e0eac1d689d48e8f07143a349db83c6276a560c62315813c4657482b1168d079e8298ae4832b0eac0f391a103292ce659c849509162cda580c55b0c01274e788828f1e6912c637786f50ae218bc2588026939b274c4e683a11601274e1d5839f13a5437e2e88444a12f2dac5a582b115d9414e5b182b11685407604c809703bd3c8637e86fb05320a6c90a48398dfa) (ReplayFast.packedGroup 6 0x4f46322864b0ae92ca6594849712ed25a64b48988a7832624288896695a30cec56842b5856a284a994ca8b26522aea9a8d3511cc613347375351899e13447ed5337a38a1f02599c3b116654b7e3739154a55b12b42744e8d945a3a32931c06501110ece38b83b2a46b3ee42618fbca1cf0a1c14185d7072d09a62d686690845010e13480429b57116c6d54f938cd60cca797c53b0a7232f628f84e8977713949a549438b9e250a5d8c405083e4cda51dc1c70549274606b80d10889266696280bc8edb13143b6499586de28ea4a1d0e7050a027c152477ba58a4ce23bbc2510e63160c931472b9ef213347b1452781aa0a9227ec66909f90ff615c8bb0878719d49a8436d9e8e0bb47204279997a3b8a11ec51f12f502be20e849d279d0236956845d047a3ae479f808d0afa4ab422e80af1a8603ac41b81691e1609947c1423d811a4ab422e823d04d63e0a11ec45d255a02bc0b48d42815f117422d92ad08623e52048cbbb2225023622e845b255a3e5422a8f93086210a46a18f9100b202342ec80a70f820f2c96784630a2e3e5c27684170f7e1c8c04892ad08ba116c7ca84311a8610a47c884551f2602342ec80a7259e3e5c0b18e470f82118c02c84ed082e1f0c3b48525262e3e6c91a91371e164f4475c408da55a1174797808d1e7d024630993c0811b4ab422e845b1f2a10a47c884311a86016401580eb011a01e412981631d72436c723408da55a117422d8f950862350c2148f9100b21dec78585a701d6023410183fd0056024451c8c7b08aa3e4c393872b0eee1c7439893d904f20f0c08980af051a0db40c1823d00d6019c0ef852703011dee075802b0ef5024622e845b255a3e5422a8f931e7e10c42148d431f2200ac07580590122250c79789951e161dee126877b13a1265622e92ad08aa3e4c22d8f951e7e10c46a180eb0122250c0e385a7132a005411e80050545265622e92ad08aa3e4c22d8f951e7e10c46a180eb0122250c2148f9100b200ac51c8c7b132a26647c1825700f21ca43b092df21b63ae24ccc525085207149ed8443088a147c27d8998a7b7127489892ea9333174485992e6932b4ab422e845b1f2a10c46a181631c8d250e2148f910862350c0e285dd0bb2029c3e08525259e12747cb84fb09da26544a185df056e093412b899913063c2c7c1871707d6169c84686d681234ab422e845b1f2a10a47c884311a86016479f80eb005611547c9824300f21c9c39487770e3e1d8496f8eb904c23c2c4e88091014e3cba91aca3918f63e6c91a9043220d0246836851b09da118c0488f96a7b3115422e92ad1f260054053823d1e5e0a3413c45258baa149422353d7879644c422153d5802a110a9e9c0a108ea110a9e8c24923e54bce29292f2a77308fc3e2806705454ab6956845b085a4974725533588c6145c22052ad82c6116c217842d1a89494e28f84baa46b161c2c48f9aa40b0bbc18083051c8946468c882ed05fe3e3a8c8ce6f05ce39428bcc22d05491d560a78755254145d627092e893a30a3c13c49c7938e27544ef89d0a297147c91a51198a92464216ec62705b9324e3818c92a0ff16342f3433787ba298457d8336a0cb4b3c2744f2782ba19d48268333045a0daa39dc58120c9170e7938f3b06de3d220ddc1170b860bfc2a8873a81f301048a540f381e606ec07c501787a2053c3ac4ebf892a3afa800c30d16fe09346014ae3892e2b8a7dac2f11d653bc61dc83f48bfb035422482a303be17f450e4eeb893645d2602c3a703791cce38c907e852b0a0c04f8c0481ef0ae411080c70be60a5439980f69c07091c1248d349a47348c77d4d6b9ad64ab26e9cdd31c1237c422b8e029dd33da46e084591ef10b2608d82c89bab375488c8eea9bab113c22c8eda9ba7374c22c845d202d374e803845b200133162e68446998316d42dd85748f0f1e1c6e78dd50896374a3c3c7871f6e113c7da478788b21e1a65ec20f274e3e6c1768e7a9967116422e8ef0994b13042668e0698f3481455d4c5d8ac6156c2e045698ad215842e04c478ada157c2f14be984164cd25ddd0471fe929b68ea806d0ec505561ec81551dd219ac1974a3d868229b251cd179198228e49268bbb07ae438422a8cb2947345e462e83d707b20f6c62393b9147628e451e8a3723ae0b0463c4a3d947a32941ec83db14720f5c51d8be9197a31e41608a36997b0f5c1ec83db07aa494c9358cbd198a0f041df84cb0a62290251ec3db07ae28ec1ea8a3d0de61bac1ce83a306de293463c926b0dad45e662e83d707b60f549e89179277228f451d839f146d4f4665283d707aa1b541e053b9861a0a3c623481b80ea1e6602081468f13162c8c3467d892a2a4a330c49527710cf630984a6837b0cf416086610d221c0431a81bd103619f20dec7890f2a06f2183c3070f314f0e33484f88c9f193c323857499f733b467d82ef19d147de0fd91f6a54f00fc9e14143809e050a904c1fb07dd45b60998b1ca0ff0d6c9534b7782fe1a941cb43e596ee0f920cac349032928c6334907e928b251424c8a308ce30034904443f895245bc90184fb0dda19c40e685ed0aea10fc2944ac9959215d2350c17f22d91a7634e86a10ae94f3e06b8482a79b00440118142a797012c04e80b6a793158c2f353c78362459287ac4d921e94f16891840ca787027401353c18986)) (q (ReplayFast.packedGroup 6 0x1e2c18a87910ff224b43d0c50f03de4fbc2988939091245f23c5c40508124fcc13d88df0a2623620b5c33502d5098e3fc87a104c51c062b8855f0ada159c28987428c734fcc288850f125905462018405080e10241ce89d502a209ec53384fb27e61bb40e688bf0a5218e436984e91b8d18e62b8855f0806102432a84e911a22434483890f0c724a8434787010d6e204c3c5415193aa05446e3d3ef12153496335868c992709241228d3282a30094009928102a12c0e12982451a4905460a885710abe43fc36988c78d121952446c911123e1a3c98241518ae2157c2b68567117e43fc31886d30caa0544284874287cb10142048e4d09da39220a8c3e5073a15c401284070812054416c82db27ce1a8448f89110d1e4c1444a83b710c204cc0f193870e0a24520a8c3e50806054475c8f831f360be44468e4682a30f941ce88c710c206cc2968915122207bc298891f02a2370c6be82f91b25054622c845d02a1231e0128013030604cc0a08e43069a16fc43f43e587ca22fe0d988969177095439843e587ca275445d43e593aa0e742b880250abe101c20486310da6223432a88c716060b6416d86a1117e1a3c649833506b6225438381ed07c9324e9f988bd080a324c2768dc7058a3b1c0b28e169b8f100c2028fb302ca39c2649c4090806324c7dc81651ced324e2038409058a36842298eec960715c42af8403080e102432a93f3117a2c0c2768f971b92114c7d04b03880610142038f9d1f22114c6e349d5897e0094201801308122754945883293ab12fc2b8855f21ad24060e986fe917743fc45d488d89ca2232457c66b065922ae0bc8392914f0bcc13a41ff83fe00d4047918082d70fcc0b5489f8e3242ea44ccb0313a9225e0128013028122460a084e8911b0094009928a91131c641f8487384c208fa433c2ef211121562c190308ea315fc3d9446ba0b210321fec6ed0dc61a32115c59f04550ed637686d684c7206436c915682930ed41fe8149112a102420382630d4214e2131c1fb004215b41e3828925be0fd20a4c3b507fa0094010856d0806004c204889523360ee4144915504c614ac3698149000a3df444c4263a3360ee4010856d0512455437d80d522e61c5c99881fb07b600942b3818103be4dc4131846b20e10ed61fe88950ea208d40fb80d5003600842b68567242e21548aa8289076e217c1da83ee90ab07dc37a86e70df61bbc998911d063e068481b475181aa15c401280210ada159c16c921710be0a248aa86e72662447493281b520e10ff644a889f0ea2215444483fd03f215c4184802505b221cc861920f115e22ac602889110bf0edc817483f8bbe40621fec83f27ea0ff242dd20523210ff62b8855f0ada159c44b88a70e8617c41fe4855907e219c9fa885f0926216c2b88309004a0b6400d855f0ace004c44687d9047e215415c833912023bec7a88ea50862380a480c8550abe004c3ec885b004a159c879814100ee42344cd488d90c6144c2df886a90bb07ac03b92908e731c2439c4751913e1d4444a47398192124c2f882b90e71182e2f8860a90b307cc305475190b22234285875090b3216411a885d11be228e0fc920e90b3222441f90f310b201dc439485990e60d342af8013208215c40128859111a22ac1ad87331a2e06cc1db8d0505b60bb46a0489f912a228c44f4757829e0f443ab91e6913f20fc0f293f50ae2157c2b68567112e22bc2a280c9120208d4446874309224b743fe9017080e10240b8816f113e1a844484901907e02b443989010572229a480d3f5112e032445781e5114e124c2f88c929147225441f90f127ea15c42af856d0ace1d0c480835f114524062b3856d0abe15c43a188a703ca21cc15c8900a1e320fc9fa93fc9203240444b88a710e6032487890bca7fb1c5c2b8855f0ada159c2038409211e0fc40e1839d0d8a14a444b88a7113e1d0c44484930e1e05c40998eda8e171c2c496870f12691c2e384870b12514fee0fc83bd21092406248849b12014fe637183f4a7ef157c2b685e6a1cb0b043aa418b8e2e0ee40c590e4a07f02b481f53f58bfe101420380e109094fce3348a66a7e30ac48a653ef8a2614249f7890d0cd224129f7c50914ce24123dec0e10f7940be817911c8f2f1e5c83b53ed86b60fc29d3c35b0cd60cbc0e283f6a5ff12542ef860aa5fb3fd48e24ee1a5fe3b82581c3af138d27564e389d516053b4e97e8ed2a52b3f2477982f31fcd45a67718fbd05f239ea885d10b06024642885d10b1c420bac707510b85d20c0c76047938d921b0437f46a78f2614ea1c5c629097505ee0bd838b0d4d3bc653b8c0514d53b6e0f4910a9bd327446f74d9da2d214e2586cb0d1b3a00dc76d4b0d806a00f46f44a3b8bae0e241454279a74e09e22e5c5c90b961bfa506c2a50542071c778894292ef28ec1fa49718b064a524a0c0050a4d0ad64a08b0d056a25da4a0c94112e20ae45064941856e0aec4a053eba1b215d42e782a2a22b0c9488a53e38a1a4f8a9f4d19d03ee077c08680b120754f9e335921ea7cb17242e79154944b28cc2888a24a7c7144c514498b892a1264245898aa5eb256c97a8ab4a7b7471486f93daa507156c94153e1a7520fb437f4281850217e48aa53df87864f7609690469f8711447e153db8f820a825b1c50f16c54f6617c84cf0e6113f6256815709f9) (ReplayFast.packedGroup 6 0x1bbc06081cf038e04e41cd88d711ca0f4435088f107ea483c1ce892b118207ac384837d05823cc41bc87548d430f44106820904160aec38881f11e863cac7818373061f0dd418783110eb918e61cf88868ae3197c19942b9910a038470586390572124c428849111fd0ae61068885244a1bbc1058209053e073c1cd86f50272382c1218207002244b481c857105722114421884105822c0c75e4571841a214447488db0ae2231231cc8851c16090c103820904160044493884d0572124c89690388bc723c428488ee8ae30b0403b8d448927221407084930ae22132249c88501c2126c24988fa8ae3123c42443a38746223a2b6c8570742223a2b3c20d04160e4c1ca81cf0dde2fa22afc48b09322122070c0e10bfe2fa22aac4952299150e1c981c327f20e521f2c20d040e464476c417f82fe0f92153c5f9054d14a629484c1098a3952294ce5d099e3ee2278c6bd0db21aea277c5a704ce43b2233c009267d10e61cb83930813175c92d41f583ea123c2f88314880f06c404e9164880b2c7424d8972880740ac7ae43f987522c421f2c20d04161a941cd43398a521a6429d41bb831206ea19bcdbb1ec211747b843158e222e8a13dc5850bc5098e7018d22840b19ac19840b7a1ba482405b4185a02a37fc7fd84551be105ce0f6935682d7122428e41518e2e4cc20a4c3b71155046e1a6835714c1033e06a9178819b1acc3f940218672033a009c2b7104d002600980090a1215c42af856d0ace1d0a009d3f30ae2157c2b6856712a100260048021002602f400481ab036206d40a48895122a033487f811b0e321a241f94149801205240d8815108ce14b487f88bd0c6222320a8c1850293245443081ed001202ac38981951179046e2b8855f036214c421c40f7a46a13342608fcc819b098c28789048197035c24240098012157c0099040804b13347b2400980124fdc012408f83d2006a012c403080a10240478025019611540668dec811f1014204808f062a114c70284ed1be903362768de68197100c202840708120f92012c45d08a20092047c403080a102480184ed1fe100962028407081237cc2768dfa8037123c2f882bc8013101444e8a670dea101c20484fb03aa12140e686ed0a521e2c1e8814d27e609ec00d83f908061c2c31c802503c6023c4968925120624d424a9157086e1fc458687e50011023e0f18407081214a415f83f90806144c49088fd125205c421b848b0be22c3400481730fda0e5c3a9839d23ce230a004c171040a206428c86df023648b486987dd019603340044025880a102427d81cd14ce1bb43c593f3057e15c42af8403004a144c431890b0a62195446184e9058206cc1cb88e6804b101453386f5080e102427d81d5090a0734376852927e609ec486892d10d6249448181ef0a621e84244843712721fc43fe87c90f5a463445a83370291006e0a8816b011e03dc43089150036144c48e401b88ce24540c2891f0806102445e84ef09d2069c00d83ad0f2241f424488f8803715c4012801b0806159c2038149112a22c4399871907e6235416c824106be21fc1108f0b1e1a114c6d444ef917a14b4318888d112a1c6488e4467830a15c42af89050cb6247c20184091232311c41f42c39fd213047ed41858a62061207bc4ef02a2023c16184670a161424496893111860eb40a4889511661ccc44f81f9241e23644278883125207ac24c807701ed13be04784670a62098a233c50910c50c562028407081240442769008811f023c28583148873195487f4315811e05ac289891485871c044258314811f05ac047818504c714146e34185920a143c48a408f82d6101c2048263011e245448881e90d4214ac471891f0d22486c38283a9236a1e54098882521fe18c435b408f84c612fc0a88405081222440478315030a0b0c2768d9b06020bfc6fb84e51b090b0e6d0830105fe381c2728d8a830b100c204818509da36841628dec830b100c2028de7058a366a047c4bf080610142038409117e0624047818505860b141f2cff709da3faa161c405080e102477284ed1dd906162038409030a13b47768e83060213948094185880a101c7728e7d06021394805408f831212fc2b88025080610142038409011e13b40c284e507ca385c738858305860eac17982d905b622544688e56830b100c20484e90306225a047c4bf0806101420488df09ca023c8068ee71fde0c04162408f830a07a42a184ef09e2241c38283b108a6023c20184091dbe32ec80280350d561cec61d875f0aaa1eec2338438920f100c20484531dbe401418080350b022ff439d48df831215c40128403080e10241f28e771c3a0b141d582f305b20b6c44a8e5d11a31a841ad8924917f1c04425c45308061014204884a9123100c202840708122484350852b11ce24c41d48701062a114c425cfd709da3f423c8d3f51162101420387911096277448c848727e11e468b38918862b10142048ddf09da378a131c517030605ac01284030026102429c831504c624b2380c405080e10247ee84ed1fc10c560c180250806004c2048509123a098e326889082d705442028407081209ec53384fb27e6197c37286ed0dea05340e681c503aa14a4242816b0f160c543c88701124a240c45f886b125a10dc2448262917f4fcc202840909f607542038a670dea1214481865f029a))) (q (q (ReplayFast.packedGroup 6 0x4804083421b84d6086a26fc58709be188434486588fff137c91b47e789f2475433682d88db71a3c20d84170b3611943ff87e70db520e6807855b2272427c29685c4906b163c840482581322fd2411c5a70412161c34290432716175c2ba4819868e1292004c00927d5203600493e8901700249e847fd8012472207cc00901f11fb60048cc08c9f002432747cf80124a9a3e4c00915911a76004869c887f002421f47bb80124ce23d6c00926e91e86004909c8f2300248ce46678012199a3c5c00922e11dee00493b28ebb0024887407b801201ea3abc009101501be004806e8eab00243e7475380124afa3a4c00924391d0e00490788e77002486c4733801220d2392c0091d2d1c2e00488228e03002485b46d98012406a35ec00921291aee004903a8bdb00242f640278012009a2bac0090ae91ade3e093d71bfa4e52359cb2514c102a696d80a88d5b0024041877b02191aae7da8ea28d43133c162465f867e234c28488d683a307444804639841a08247c943118aba0c42306c3dd113115c61ce910a8acf09147014201807a0802187cf21061d150696a80b48a7f00f442a44b18e324fb2249d2b720010e8e01a873a873f4b5c070437d81364ea21bac009051a0384888405b8a82016a0dcc66d03710dce2b984b086231594560419583da0652187c5d310710abe0f1934e85270e7c4ef414d84c63a44752824f1a2505262b98561118d02d6452837d052602d44498555114102d618880b50292430c0a6429181c20a4415782b311e50a4642380e0829b0a4c2b3829101c20f4c1068209041620f44528893018e17cc15981f10e220f9c7948efd18b21e8c1b983750e4a0c3c3ad814d0ae2222a1bec0b50292038415890c311250de67cc808d1b890cb606b8002852702d40a490c3041a082c0a49109111e18e44494291829208341059109111d0706335836a816b02d4106820b0292442407082090746223c42b88a102de07a41bc85671dfa0dd4149829106fa222c0e0889323360cb4249886e86fb0b044434379841a082c0a4910906f9070629f80e107a60834104871322a61eac3d181c106f21d6a1d1c0e102920e8c41e919b0adb224c15888a4874703841c9c2b3114902d6106820b0292442407083d3003e00441c9871723360fd41f8883d016a078444788571142031c0b7853f07464b64196835f1116221c87288a88747215c10580ad1b610e4e106820b0292442410388930ada3cb474e80230022221c17681410d410c468cd814982920834105865f115a0c441d183af072605e442b43118cbe22b418886ad0ae6158444386550d561832356c887075a1aac344860c8623197c456870701c20f4c106820903da1adc457888b114a0d042f982b1168a1acc3038efb18a63cec3d186ad06221d6a35bc8870ae6083410385610e911ace07082090416274c7a4460d81c20824105860c8d57159c070820d040e0824105902b05de3a741478e948d430384104820b1c6e38bc1478e268cbf0524449460d9eba3c641478f368acf0384106820904163cb479e828f1e110f960f681ef11e10e8e1d1889286f3197c524416da07a15320a4c0e1041a008c104820b002205b41f2886f115a08841bc814910ae221c1d881330282389a1bcc0e107ca05b44378221041a08244478379110e0b0478443e59116083410483c311360e5428588a8872b083410486a082db05b40fd820d04160cb490c83f50dc60e540bfc88b02fe22b20dec513124d05fe44388a9180a223a0b6c16d0d560cb4445416d82da05fc0b68573041a081c2b09025111219520bfc8c107e21c649b6416d910e1aac1af85610ae619541068023040e082c008816d221618340a0416d8d561acc1af85610ae619540b680e102fe0acc106820b037a05241f286351eb90f9610691c711d506f61068023040e00440a083e50c6a481443481331c2505fe1068023041600442b38853037a18d442283e5029205020b6c8c510a20384063820d041624cc0f58c0511d205fc0a48393124621940b6854107621d5a359c6b30d550cb6106820906b20cb419586e5038a0fca359c6b3126e144c49746b386be2222355c8a101c24b6443788ad107a229438280c70be6126c09c46a186b622ba306c14906f1159e106820b10820e9c1d88845029220ea249c019040e08240088ea71dfa0224248c2491a6d0386442820904161124070437d910e223c1d2885686f3221c45683a7111d05de37381768573083410483c3115e244a09cc60d101a1cdc42e40e182722214070849e827322141bc81391c16124c355849110a104e644281391c1620f209cc2b9110a0834104820b244a0a7c37a86ef039e04e41cd837d10f221dc2b3887486fb22141bc837d244a1bd409c820b04120a7c0e386a11192483c28988dc8d4322141bc837d0d42144c2df88f48d43083491286ef0416082414f81cf0736071c907936d041a144c4758567858200147a1437d86f214fc44280e10412082c389837d114a0aec35991530ace489414f86f50bde030409c86a111991ace1be88a5057608341058f4306de3caa1bec88506f20df410682090416489414f86ef155623a2355c0e111fd0df615d837d2299159e3d488090576450a1bec39d0ace223a1bcc88501c223ec15c8881124e17c42a2820d0412082c7059225053e213424986f50dce) (ReplayFast.packedGroup 6 0x2f5c5db8427192210a422c8c989127224c43448ad826e259a449d39105da04c415f8861271213846098893175222b421888d788b23062456c1631701224e3698547036a14e2434c2bf108a224c4348be3272221845e8921327122fdc25f84e117d6236c01e8583057e10ac46b88ac91b72df45ed88d584a625c2434c84510d223543c48c0a91ab211429b886910f206cc563821b183a130c46a8ba92696138c609857f006e236421188d71829236600591bc91ab086c0d988bf183e151c2a5934b09c6304c228909f182d21e6651821b184521a60d98537158e0afc1778869269612fc2718cc70b0600f446a887920c2005c2118ccf11af4f1494c48d58a6e138c66381b30a8e14e436a845d19c922fe2a39150912721146468be7117e224c10d8c0e917f2f9c4228c8d1107152427286890321211642292b9110605a45c44883908a4ae446a88bf1106211495c82e302c22e3245fc8450b1622fc1308218917f22fc31181cb108a076419a86e9211e162c37b8331165a0b6400785bf0fb1235637481cb066a423c45f8845257207742a4804d09ca469c46a82df07be2e3446b8107176603ac4c089850a06260a46bc4e50a8e49a246ac04d232a13948d381dd0df60a9419a86f703b20cc429b92b90a8e30b463b830b24d21ba40e58335211e07740838962917f072c0ec83350dee22fc10f83310dd2423c3468b2c917f21142c5814b230e098461e82fd17a921161a6884511aa235c61182f7181e06cc45f88d302d22e0246bc84511aa22fc17d82f3195e06cc0b48ba111a7010487b48c38a92064245fc8bf11863222422c1650a9221145e888cd89ca213a422c5490a960cd437b81d9119a0cc4889832f0c460bcc469884510a612fc27284e112e22faa422d2130a921b4c6548cad09da2112469c3350dee0764466832f0b0e234c36988c909ca16fc8f748d38b0e16fc94648cd91a6233446b84ef1106234c46688d709de0cd444048d797aa0be45ff48d3866a076437b821f0662234c46488d524261b4c46b82f905c22fdc5ef85870c46196c16c84bf09c2005c5f584230b0600f45f7846b1131235e469816517a1235646a8c2305fa2f4246ac2f905f62fea469c3350dee076410f8331119a1ba434683350dee076410f8331066a1ba40e58bc491a312fc2718971198d233619a87710a6e48fc60382df181d232646488cd17c60bcc5f348cd85f20bfc64648c998162f4417a8c0e918f0c2c17082c8884715242a5842290e7169c43948c385f6301a45fc2e505c2308a45ec24d26b5108e2d28422916b13b444c899d245922ce63d82ed17d522c602081409127224c65782e7191122be9628026915b2fbc1768c7c9157227c17f88a9985a09245c9489f97aa09245be489d970a2e6c44cc4ed20d9225e61b8b9b04920b1a44ac54925cd224e177830118ed22462a3854910c22b0c4328bf6911f0914630488b8c2618544458c1c911b15242a38c7f1586334a445cbd3180d21de43b8c4e910f304464b48858a920644344888117c6220e0b48b7c9103058c0b28b9090ff320c2768c7c90f32f341778bb290ef2b0c634486999c60bbc641486599c60c1460e486190c22fec5e882ef17bd218694e8c8905da308a428c56b0aba179a426c4311971210e3098615197e2f4c63d483d9c3e0c1472747e78a12123c5e54703801a42422b9c03f2355158651293e30a1e28a210dc58b0435157e13590cc891b045c2648400872b137486443938fce055c27d42918b0e1a2494640238046221a103cd951bb60bbc6e141bd860a390a09cc6690d19008e41e8209041a008c103813911ba0f0c4894139837a008c09c820d04120a441c9839507860d921cac02312250e4e1a785608523081c0de813900320044445834f0ac20d6404483950abd06f601180e1056606f4499420781c20e4c1488309004604e49d78207015a215c0bfc0b5077a0edc0bf42ab9e863de41778eac85230c24011813905222cb41b28560840f083410380739b2236cc1778dc080470aac1488139091a006400880230b7e0222011c55f00ee02d41068023040e082400880731d663a8c17892811c1901ce231807325020db2039c07305de0c142c08ef91c6605040a381af097e36cc0768f43206225c43af8f3f0e3e146c2128f408abf08341038864855704e405a820d0046006410380110b7e022415583bd0282266c1cac07710dd0aae1ca813901c2083410382090ae60aac2af88508ae716fc4374561841a081c0a4cf551d4a0bbc79d413981c204e41c9883c8273218443b884d01c215cc1068561041219544378149115e21a446d884311c217cc0638703027121de2b0857310c216fc32a48618da602d2428c0e111b6210c46b886111c121364268851092e249a426c499092a2132434c0e1041246c2432cd1323be34ca2afc2211df23a441778f06891b21a42af848d10c921d60998d7a90d71a24918448d891a23fa434c8510abf157c432c83d114a228407082b30e1e17cc5d64863856621862f981f325fd21767208e3305de383242ac2fb14c102fe2c680be90a7161c32d484f9532143c2828aa6909716e42d9857490931c3c8ab46b5815a422a1a5c7030c6a0d2c35a9177174d211e05385d9050d21165158a2d0c9a143c5114307860e4762420ced905e23ada06fc0df004d20fe24a84a49077)) (q (ReplayFast.packedGroup 6 0x1f8440188990b06050c1bf81670db61cfc5ba853d0b3719e444a453d883616742cd853d0c751b6e20d859d0b3614f45b98bab0de218ee28a863b0d1e1c143ad86db237d1bc608485490c6a144c5b386d508ba30e230cc04302860dfc644873f1879077626281d302121c7c3d881dd2696186425f809283bb13140e9804310c207745fd8163174107763df872309da04240a186fb03ba0c142c0861309862df420081130de22f5418c826505aa49dc3e246f1805e1f0c3b485368c331f0c3b480430212050c1bf81b3269623642718cc7172e31ec2c0802f0e7e30c429bc249206113162ca80430212308c4458c1d09da130c2628c130a6e1efc3918401022e2f442ccc4e3269514de0e98b8100b2165460e84ed06fe301c08481430df6077444c841b17fe166418c82650e7e08ec00b9399054513160e98b810b2a3074276837f180e010c611888b0212050c93387b10e3e1f5444c848d17fe2f4439f81b311b111ae1298c5e83cf108c5cc41d383ce074c021814308d621844488bfb17a2130c21587af17de2f5402e859f085e2fac01e935f242111ae2ca804302120dfc0d980412696050487b84bf09c6044c6448c07190631ec30985812535079e2ca810906fe079c0d9804121ee10ac43f41e783a6010c44884ed08562fba0e9c595008604c4432842b085e13a40e984ed199e0c1460a41d38086165443284c50a92152c5a78b5b0862072c2478b5c8397010c66e83051831010e08481430da60a441bf81e70396050c603804303a5079e0e5803902121b4c29b814324260dfc344858727120a448ba8655097e320c45992970c22160c0f3842b10fe2dea0f3c10902861b4c148837f0396074e0b18b8c83970424369853702860dfc1488bde82131bc4084814303a6186494382910d9e079c27084bf039610ac2ca884500720bfc6568ca9194e22642c1846a908b307460a8c1f182622642bd803b08d51bc60a181cb03a6186494387af24e62ffa30cc10903ce138427284bf039610ac0a181d30b2a0dfc5e88bef17ee2f7c5f5803d0b0610343d8871f11321ebc5ea41e78212050c34488c2839704240e9814306fe072c5c98b81171a0bfc3118b7d09ca21aa0e5c10903a6050c1bf85470a961a242c381cb180e0a448f786cf09c2307c609845108ba305c84f8ba8839704242c381430d12072c121825303ce139488388aa83cf161c0a1868906fe47bc62741cb8212161c0a1868903a616541bf8619039613948f788691905072e0a181090d121bec0ee86e90a92072c746826507ea0a940f38c5b05fe2f6a30cc14302121a242a486190322138465382ff17d518660848883028504260e9837f0de204246118c89195e0bfc5fd8121108a1e645d0861910d249746634869898225c2422c10903a6308c65782ff17f60dfc64486f1028612fc2718cc7007a234430c8ba10856333c90887b10e3e22643d78c3c8c3304240e98c2304a631ba084c61906fe31dc0e98c0f060a2f9c09086f10286130c0848041085643dc65481470362138c5dc8ca7006a48443d8871f113230b43d7c0630e7d042637884c30c32074c607830517ce07742a481cb17261ebc65384e3084e32dc2168ca9177232ac08484ed01da263a3d7c61917261bc426181d3181e16040a192670f621c7c3d78265185a316c44c8057117a32a42148caa8f5f18640e98c0f0de2130c1bf8c7702861ebc18c88a912e11ebe3d781428c331bc40e98301108a304c263830317a20dfc603814310f21ec438f886917fe09942d383190e7e43b4005861890f315fc1bf8c0724ce2e0402090f703622ea401b840c90d3074c18086f110f21864215886890f3002c21188699132305239fc2650e7d186618081d317021bc44228c1306062f441bf8c0702861ba40e592670f621c7c87b81b110d22ffc13283190c3121a65d48899182a10a446b484586020c0c92e8bd08de3074c2ca8c1d19c60c0465645958942484c56388908aa71a241b541d3a722050e42281d31946050c64683010606302c3c48be2828721140e98ca306fe31cc2a98c0b060a2f8c09081b30b2a324427181428b2b21142ca8c9f0de211745db46f1908a154c605837f18e6074c651830520be2f8a2cac84503a6328c2a98c0b060a2f8c0d988be8aa721141bf8c730df607742c585530702052c8208261001a0a941414553908a162c8688c45108a2edc95c8b910df607740e5814b04c230ac1528c55020e0a3c20ac0eb1291076600e828883a721141bf8c730de215240e985870b2a105494681910d9e1b4c2708c9f119232440ec8451110e0e6220ac8450a8e15241bf8c73158632742ca8be3098a045c33c886909c2324401d87d9181622042158c9509da48443d887b50e3e1f543f084010a2a154c20a8431091232623ecc5bf029507662c3862303b21bdc60682d7001e0cc413087d890d321141bf8c730b2a2f8c2c386230cb61b4c46492b9110116562a488cc86ff21142a4859505d60ba4173886906fe2f8c60584e5226e16fc0c8486990f22fea1bfc689073a1ba40e5886904d60dfa434c6890a922f4427281908b2b0afc422886905e216546469287195e1a2413586e903960dfa2cac86905da0bc415f884503b21bdc449832f1946302c9098595193a131446d8c2b04c221cc00587d891b721149098c9d11b622d464a48db908a) (q (ReplayFast.packedGroup 6 0x1c9654423800e189a1e8c00723f90dfe0038742824f001c09342cb800e46b2164c0071bf1077e00390b083bb001c87441d3800e42ca0b3c0070e0104ee00390428233001c4024075800e01d2084c0070dfd019600381de80b72fb42878f148087199c346400780ca042422c805b00ca001c0218b711749010e02d810900ca426c0b38547097e49a2003c119008610ac84d813b03a62b1c032803d007e001c37d873124221ec43c081dd19960dfc619820900c613bc0e5830905920b2c63e437f808610ac44741dd8276019401e92110f621e0438f909b03a62b1c0ee8cd306fe226461a437f958e426c6698043007e001c37d820900c613bc0e58309059231fc165c121115d0776084844b00c9074e032805b02ce042209dc1dd0595046608480650a8e152c08c8bc912fe112c5e0411980ca115c084405b8846019402d81090232112c66b411983a6045c03284c900760424021800708ae11642258cd51782046482282cb030604ec90841d380b6042403284570896108c1bf921319a5016e084806503a6112c211888d00ca15fc01d84d3081a1ed440187b10f021ee40038615022a4a7c8dc83d100b5074e032857f0076134c20687b10faa001c30981d30919108e032810908b2115c4c9909b17910dfe2a3854b19ca25fc66b42cb8212019422584570a8e152c60f897f182d077695c8042823309b48504109808610c408c810909da33640848065000e484c5638bd319ba32045f9861503a7142c8dc4119808610ac664843100850426021843100ca04640848cd11326426c66d845d1785072e031826722b1046600385490a962c52084c0070a92151c21b8b2280cb0194217804280cb0424003854b162e010c4268043023232c403284228233119465a89932136330c22d8bbc8213010c2188cb90912001c2a4854b0a122c52021c1090086072c5cb40438212010c19a86e90a921bdc20581d317421a3433d819102322b1c25041d38212010c9098b9b098205945be84e50a79072e3f4810900860cd437485490dee2e8434682cb032104660848ba11736074c3098118821305a4021c1dd021213142ca81cb170215241bf8b7d09a200e4816859b0c2a184c021459b83962e040038c3a86ff072c5c085810c6216540038ac71736184c261837f0c7e205c3b4811903962e040038cb718362de489d8b9c8233072c5c08b97007a04621bfcac71736130c1bf459583962e0425f84c50c620b2c5cb803d09422b1c5cd86130b360462250c1cb170212fc31882cb172e00f490887b510061ec43c087b916de2df427484a10086185408c805b80b62d82165c1cb1702160425f84e309aa2df45cd80390c26045c165840109da109c5cc42cb897e001c2a387dd0faa1d04408904b05961902262cba10d122252235c1711db504260ee810911290dfe0038549163a141c58d4213886616942e041e78aba1702084c679000e1a242dc8213005e0dfc26281090b02079c421863f102e1da4235821483cf19e4344802f03cd042601780070212331a262caf7098a331c5fd84c1158e338a262caf7099a130c5f58ac7197d0dfe109842d084e0dfc89f816317f50dfe262837f0c2644fc29e84d502c62fda29ec0070a922c742848b1a898b12fc26184d1180213145638c1b19b2337c2268cd2898b15242a58bef17e62fc4232850f0a0a2d421bfc581000e15242a5863f1022205438f87e3227e0dfc0b18bf317ee135458e87e7163d0dfe0b180070a922fbc5f9805909da105c28a848f164d084e0e580071846222c0b18bd1158e3074261906f24ba304a0f3c00702131cc412985490a8e31bc08486150c2621da0eec88117c62b1c64e81cb1816077464884c1000e0b120eed207183610b464b8c9f089a32620e5c59b0dee4e4437481cb0d1a001c53041d397422e6c2638b968397072c2a48191110a16fc89b41cba72213940e58b9102ca2df20e5c4e5272205a44408be282cf112c5f84143a20e0cca08cc007172e42245d04109800e317c8448c6e800f050c9c88006808715242a38b8d15862e6a003c1d30212001c5c0816317a1001e084800703a6165402185490a96167408c91130852109c0b3883309d206442df8a2702c6227a08cc04317de0c146674109800e04240d988d90232108c60a411983a6001c08481b311b2079c00381092696138c0d988d90086050c1bf842318fa333c658905f21ee1cfc9338bbf001a30cc3dc82490ed211741098ccd0c2e3122003c1d30b2a010c084814306fe13140038c8311222e6c0d9934b11b2138c82f90f7005e12fc65f8bc7001a48443d887b90e7e1dac3b48c37112e09241468213219e312a003c1d3098a07742ca800709da010c0848899023206cc43081cb0a7a167402c841708ca10b40b3459d80862e841828b7c8233077444c859503a61314003810902860dfc08c934b11b2138c63d873f186104660ee88990b2a074c262800709da010c0a18861039610b40b3853d08ca105c02a8059023114f60a185470a9614f41828bd517e24f5439f453d8086151c2a5861927aa335a0e5c043198e0c145f5416783962fca003c0430a92102c00384e9109d001e260803d24221ec43ea889909da04240a1837f0366236430c86130802044c8308007171a046639f889c800f13b4260803d24221ec43ea86130802001c08c84a30f6a) (ReplayFast.packedGroup 6 0xd441ab8b4a9467286c1aa8a32958b3b244b88fb68f174abc3c5416b958a2bf45848b0b02d62c125a0c34f16812d567a984571e95202e443880b18492d4609480648fd31fa42ed4b4f861a091c1258c02967b31ac58dc45d175d28d658d830c867f28d412889d285530aa419f4b339a9a11746aa48219ea23d2c22c8db48e0f1c1c5f2882087f30fe457e429385262cca59dc5a302112b465688d9c965b2cb467a845119f12cb622e84531ae12c9e051828a8717049c1c540cd8e0a03342a64b0da6324c0a1d7ca63075e294a53eca7d179d0db6098836c879b2c341e68a8c964b468416a4b2384c63a9468b824d1d25124675384911df9159e310812e84c7098c2b3825304a2349a58dcc51048a302254cc38505ad1fa605284428fcf1fa43f38a98962f0f1c58ac0b10166009a302c60514b91d061e4874107812c461108a4e94970d8490f4353a692292a1a3c34706a629821d7c3af13552c361d683ab137d132e26984cb1fad18ee1ec863a849f0c34586824f048e2dfa586c30d171e09246044b0393e60d044f74af7843e08ec0eec30d03b92b9e1678360958f0f6435d802700ca04a419948dd91ba019251acdd5158e366249cc939143528be517850914692b4627481a10a4614e2447c1df111d2b2601d8d78895b055c2564ac79baa4482560cead1ec638f47a893d915333ab478182471ea1299e7548f6905de3cfa524d0671d5128b61eb8064945720c469c4a299ea23d3c2258f4a944f01d409384e8944b13349494a23888a37ba50cc5d70211277e6f084551fa513de27b84e88b47168c33b49d59c6e0c147ae49d38f0211642258dba938300ec706499d8afa4a8a4cdcdb3011a3d12420c16502d23402412c82510820bec7454921807e4244490499383aa3d7c152498f81464d4a4c1c42b23aa13ba4c0c015242e23624bac43f0a7124863f7892092e70e0416b856b2555258e13f83810cde0cca4a8c271258e4342426c84d069e2b42495c92b04e112b625684fa9273142450c44af895e14e2351c6a30d3e212a2fec3d5013617f249bc5850bc917f652185fc926b10dc846493389b213ea498c1af120924be83882670a4d23ce2bf858320423bda1cdc39b0d3e23ca496c5870a7a195213ccebb04f24d9c4cd492b8b4e1312494c53d0a8e13a2493c6f50dce1a32492d3dd20990e1e34f839a852b0e1c14a4923a4de022a2f2c5cb0bc91e8605887a0850b175c14248e78352239a490c03f26f215ca2c6c58d2509247e2a480bc91bb005446e428587120a120e4c1c903b6041a48ec62d0471060648a85490301246693c82d891df1b144774915820a03f403249138cde0422488c6ed070a0cba487c56321d924367678eb505e2384210cc3b9214e08640068d14863f0fac18f490b81661c4a471cecd11c6397a483c7150919241611190609207077411f4321864204221c9d073072524062b5828891ff23ec47ecb3b0a122cf247dc50f0a0a2d0a47cc2fd14c112ae31781270956057a47ad1550dce4cc2479c6a30ae923c602492fa91df1b3408448eb9cf23a12474cd831b1a11446c3467382be0c3a337c6730cde15d2473d27f0172057c2a448e58baa0422471c2ed1f0d238653085131639237e032911902bd1a1e34086870211237600e815e91b712544ba4387870e0192361c6c30d96042245ec1691179235e0e481db021d23461f783f1038e4612466c58b21a1232e67f82a4919315ac16c48c38f8237ba21cc09b08720a0a45fc8870bc922f60b28d0691672b9c6a548af843e0c3421183270b9615d2455c355167122a6130814a913f087c18680650d76131244ec7150dad22062c888808f2349240854713847e1e4435d8064832b1c4c0ca48978356067c03248958cea172a449c7b700590dfe082837e912309948834405880a2c7a412c8411c350dfe023837f104a18b2447c15f00c922367d883051ca5222e09087008fc71f8c7f348878cce059a442c7150d19220e242849e91034f942f3487f809602e2086c1fb021921e617e8ed890ef108c2ba486b8a9202e2355c121004d0db61b686aa90cb379452f486185f20bf4759485b85f23ab2426c8cb14c121160e481db0219210e092815e90830be417e8ef286db0c141b648238b0200e44e0481b89c6135472e480d8afa160474748058c02108a021c64f00851fa67648f51048a3c4a3f3c24b04a23a623f1c3051cd11c0621182d8867f0cfc11087008d331a640c047e185fe0c0472047dd8fba0be41708e4a8fbb396c1768f848f27161492847819b723d8c2278f608eb738043a1cb551ee2112c7b3474183ee0f42385c85b1082384a380c2591ff241ea13ec27d02fa45ec151462d80d6019c0324363825a18b41b146ff871a019233ec48b0cf91bee2bf912a8def13944e746f18082046218fc3d506420c7c2fe86e98146019236dc30525a50dfe082837e8c83161438591628c7719d40ae8eef27be009c3a4817d00c918a6314816902c63842314cd1702ca33f2003c007235515ce00385728c4f001c4114619800e4e922e5c0070b950e2e003838a8c2f001c3c945fd800e4f822d2c00722291676003880c852b001c14a42dd800e0b722cdc0070bf91656003881a82ab001c0aa454b800e4ad22a4c0072039151e00386288a7b001c9c544c5800e408a250c00725dd123600393b0886f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1142ee85cd08562dbc33c899107ca16cc42586110496193c02d424b9ec63de439582fb211106ee0418f5118ca0b4205fc045017e0cd45b78b550b9a16e4333827a817f2e1438180831ec636f40228f5106d62d546628a690b9a145c75692cf1eea21dc2608799012638f43d8811703761f542538f59067a184405f8ee8810710bc041842b10ea2d541258a15100b4d5462e8b92849721d45aa804501064ae4402842b108a2e5c125825123f63b4c0e58e9a90eb420c02246678e2a008c333884b0c8a1a32402d0831bb1196e8fd92ea8bf7188c32d40a980c60014054459d9e96133c71a45639d4a38d41768f3a880b155c0224083885e158c04183d5008a101496d86dd03f6043495980d113a2437c2ea81d2880b158c041835b0e320f54022870320a22e5c02f86890d062394832890f23da269c20290c3104a24f422c8874810710bc022859d0106029c898857706c20f64168cb9116a9020e47f859d01ae0d842b186dd0c72020c03e866b008a009c21591fb0906072c2e882d1109516761b0856311fe1b7431c808300fa0f6402287c113aa0074068859d1162201456c85fa900b1f0436e86390cd62d5453485cd12fe279c34586890b66212c40291ed06320db41b949e78b9a251c65e49d58f82437c2ab91550bf62d524d3c27b16a923fe1b08563008a2e5c4d390eb13aa10bc47f49d5885647ec94748ff95ae19ac1ec833516aa17742e688ff03da1a242dc85b304f647b44ea8aeb0bde181a4d3c42f10ef011443b92e516a921de5c287030b9a33144a3887716f5251e32691a88ac701141b58367128e01f404190c503f604344e8856322ba0ad615a92e6928f0d9c5cd842b23a9017e020926300bd2516349853c91cb1744472493d93ce24f424d89e4922f0c1420242cb81ae043202fcb8507aa0104458808903f2017c16584830dce4472168c2d1066520161ec8449100a0cca43bc7990a5a22c23f5d0df0fd5218600291550aed216e28f8f7c908b251424b8495128d1cfe4308e0d05f6390232fc3031d6518ee58c93b711b5141617583011d79123e42d8e3c873f0dcc1a68a1e86e72c4c58e848f163d0d067b18ead1ef238f41828a20867f3d8c7568f790db638f2022c42f0089081648383608153123448140459bde011431d88450b0a2a64054408f934e283c509808f142102a62c28cff0c7616cc02287810dba10ac4c880a9073e4ae4422852706e6081419f8787068224e21b9c68310ee0d82054c0450b0a169c0418b990f020e7c2ba80630dba18ec21589910a0a193c32f91e3124e02a439f83728cbf16142d38b99073e211445f45e38a122cd21f2c0e107ca197c2f189170be6181a43bc585040a0ccc34584a110ed2a669aa84a10bcd27560b386c30169262e5648a2893072754753479d9732462231dc42f17450f0e090879c856b18ec10683c2808b0ad45d08045170a1c0c3dd42b5856a37ba3d7c7190cd62a6236cc4af09d10ad615a8ba1174616e497588510bc21c9215acdef20a22e842778983174616cc0118ba5056a1ebc342885d0db11ebe0e58481220a262c3d7878715921f9a4c5c98b25792e96335871906b64e9c42e868d0c46212a5d1cad51bdd2e862178780973b06941e84b539c7a0c147bc46878bae174c3434ad598ba46224c6c6cf0b1921761ec866b0b950db61b6885c9317262c4c68b5315a92e6e3bc8499165d2e662b193e522b92d4e2448b52972f262c97a4035807a00d2489c3d912252856002857722aa47ec4614341868228525c9cde9021921f69ed887c96ef4c240c8490f800a1c0c9758adf27b6243c9cd4b039606464c6df4b6393a204323f5c7eb02112c0e2288b0295bf4bf48fd4ad9800a45522fdcad908de2ce42fd848915bd2c0e22a8db891fb44c487087bc91f723ec58147bb800a1eec97545058a0a23f2564cb3906a211ba02dc8ff06a2016a47dc35106862992282c4bf11f6016c15b850516c528ee0848527147523f657588fd056e016a502c037159100d601a80391b0521f61e58b7724e112b697384ad2745079e2b281e686830ac41a08a048cbf178c31c865f10f922d67818f6b1e8622d47ba4b91894246225c6c75509052e2639d82a483ff15649e44115822a07fa5c2c00f21dd2e067b48f7308a637024e9ca5d0a122962165c9d303320b2a5a7cf4f1b6a114c7a54a9986b646da1d4c9ab14c60ea452840a981a202a2004cb7f00111ff691287fc862315ac188472596fe1c9251acb4f146918ae3158a9884fb036413e4b7f9c16008a5bec51f09aa156c223801d0aba12ea1ffc08500fe021c011802683bb087c0ee41ff87fe07fa5bdc5cd20c9166e1ed859a8bf70adc2fd45c98e12450a2d2c3d90b4906ee01c81ba894317242504b799c6a3d2c75286db1ea92dd6240806c93a722c408f82ca8f03274c3c08f6f08a636f21bbd04d046e0dda5b9c2ff060239825b8c03f24ea0222491c03f01120054055892312412dbe08d8d2e96cf13fc9734b61a5ce45bc9d14b5d96ba115c7e14b5d9f8a112c7e34afd9e0a3db444c8f7a904b3da475483051c711f9e41292228acf188c2b3433f8f0e0cfc3f34a1b95fa2c2c1a68a1a95fb0d241a88a1094672bf45194b5b8e3a1ec42064b5596aa36fc8a48dbc96ab2d547b1845d1eed2d5622d84591ecd2c265aa8f50960b35441298ec895fb) (ReplayFast.packedGroup 6 0x1424554806114d905662d98383124e0ae40a5824f0b7219ac0b382c90c0214240ac42c98296093c9728373164610ec7528f5507920f0409e813f03320bbc0d287331e76169416485ae82b3052c1c18b230296093c2dc85b30cd6249c0b383830b3615dc0ac459b849e16e42d9866b124e059c06a859b1056018606a892707fa16e40ae904d23aa411c8d987411762412413f80610731166e7668fcf06020bbc7d7859b1f0d18061c18a87056e1804352d12512b1180615c814b049e16e42d9866b124e059c3008663a41620ba300ca87157247fc3d488090f4e1dcc15b83830296087c12c81630c0205660ac915906e60c9403387408c032ae454383ad0706035490586091f5e397c24383c90e8206bc41645af8c5a45622cdc3250e8115ce2ab8b228ae316e415c876314da4134492904706ee30342fc86a30275155e7fa8a1d13211466342867f02ce14f4429411ba08e3fd427c84fb0b5e2872054c11b015112f61728ea2880b0e0c38c848d080a12be1a6833b13dd111e06a87ca880b27b41a1c343149d0f464468ec2873f0bec753438b824a0b6a1c1c557069a440a1b9d0271e910d0624c88da856b1d5423e42a9968a0fa43868b6a854f3e341768e6885030c044d041f98fc63b520dcc27f15560a9a0d4cdc505de37c20d0d00705de3e620c9ce091b96368a0aac5850b6622fa086cd81089e399a080c31b0706019204cc09906020b9c7cd40999dc60bac75c4083899a130c7eb407d8ae21c2a031d3830219018620e87e9176101160b88518803f06b40d08064803310142744007808a10ac217803f00e2428c15a801900c2001c104801f016a21d43f7807d01061a14344867f211e1e2c03188fb0b39020e10691ed06da22e203ec0b5035e4f32031c0e111da21ec48482a9119d01860eb8991109d001e0228101056a01148518431085610bc2b980070d0a1a24847880500fa06a4030815509de1bc4560868900c6420c47d8b0880c711fc4c54061856a1a14344908f0862018400286ad0aed01862158045086201f43e7847f056a1a14344908f214610bc0c98045086201f43e7842f0f3a1d6a003c045000e01f40d4857308620ad400c85b30b72428c215842f007e0184111891f0f9e073423f806301061bc400287190f5e4d5444781d327861a741c540838cf247b429d86a90e2a119c1a0839f06e628a41b68b910636166c36b406383963d7c49386ac80c31e844274007808a15cc21882b50032428c217803f0e062e1404491e103f21eec491800700c20f448f693151eb23d7475389171c6d00660228101056a16cc2dc8045214610c4215842f0156018c34286890c8e19348478083013208242b78019016a008c43a854103520f0437786a515824f3c3e4898a810712fc1ed83d703ae28e457a8a350aee0f044c887310106315a04cc045086210bc15a80630cfe193434285b90bca16cc32788e516e201f40d4842b0c8e15cc5c68689211e428c01f8099017a0a040e585770327262c560409981621c4c378875a80c70ad4022803f0132018c00f905b016902661ea83d906c23092031c045100a03ec03e82b500c610c42d985b9214610ac217803f144e009c3e78b150a92348404c86f1000a1ebc9aa81930d06059c4ba409988fe289c2d985b920c213a404c81b90ad612f429585e90eb506e62ba8601110e12ba04cc5b90cf206e4334897510961aa438a83410b961d0a031c42f008a10c401f82090cc6018c0e585730112289c01386ad01324d1449342b5808a0ad4080c10116e10ad622382b5274515ce0e780fb0ae515a68ea8190888f0f541ed83d90aee111a15ac045100a03ec45884310ad2079c62e842b085e0ad42c385c117122e34807865511d2466c38b86bf086d0ad60228431100a03ec03e88b10ad210bc01f8a27004e1f3c58a8d21035223a415a908f241205443718ad125cd0ad615a836691d315dc1b58b6f1451111e1b48446916310ac9a084ee8de325042bb41a981f60404378419d8352067403241f98e0601148f083d50e3207e449083f4868b29841ab8a61068a282243bce371eba0bc479e465f8cbe383243ac0e110de0ab445246f180ea1bc40d780b51629068e01d9128832f122454a4125824a2d42003c03f032e068c003480596e2011621880448fbb01d40a347998a1e2972343c6870c9d1cfe9b68a5c8dbb23a4475845508ba39ca333d1bb261a196e9ce8ab48b370b6416a87011c321a4c1c0859a8bab4b3c2b592528aaf294c1a889ec8a474d840c8451b9662188c253c129024a28b416b444796de314221dc73f1d4a38d41828f54880b148c25e43e591ca111a19ec11b0676285a19bce351eaa0bc479d42d185fe0bb479e42cba0ca13a42b5843b0979092e5818336810728bc1d6893880bf3a9c4b88f5680b71b3c2f44045885e011402d83d50106017c5c981bb100902a676b8a0080bf017c215805b07aa011438192eb23f611149ed852518ba1c6405441bb8ba217540e98c5c821b3b746598d9e8107016c02285cd16c61c0c022805f0856196c2ab405f96aa017c02d810d01a20b2c202405f96aa020c5348ead008a17343818f6300b61114231805f1c7a133c04987b10e3e10ac7b591fb0a36072c781405b90ea016c2158a1525ca016a05fc7e70c461f7202dd05116aa020c75681bb017e1b746de8f63006e)) (q (ReplayFast.packedGroup 6 0x350a3aec54f26ba1c9a3a8ceb31e0e092469f406f80de2b1a0bbc29f02ee0a823a1cd1301da36423a0c24d048a347239cc6a3072d1cce0018b968e274cdc93842a7854e0bfc1738e4a853b49ec30c829d16490b0e1ba829e8107020c161470da2620f2c3de470b806200ec67e4707863249ea381c2e905a23a8a37fcf571c6e3d74269805e8dd3418435ecadb023a047c48a41899c4606246d3460d80ee281a2d5c04d234d0fe63ed830317010e4600481cf038e06da0e8c31b063a0e440e8806485270ba470d406d87f2271c306829280cf01b411c85ab00ce12121fcc60d07f2271a06fc99f09322db206dc0db01bd129e0fc90ab094d1ab67d184531b991a9e968857f223d129e2538b688d4b0bfc1808e7a8d330034921467f9da23e2c1778fda872301941c8838a8cdf0b5430c82d7024a11dc34941438cde050a335d0470321199e4bd88012091199605680f28cc736042298e6689430b5c349861884f7128413d450589d241cc03e44a78a0a3c42140c4a705b107e614081f886830d04594465b80fa41cc419428185023bcc1818e1a867708ec0ee869b043e0c3411d8239123a077400a80170d310b7619d834f14dd07662eb838f03b20b72327c959015a26e2321c64305fa0b9472246439cde0b8c7c7463d9ab203ac6ee4607807600c468346018d7a1b5a2f2c09f0dd1176e090854a817302ec05c801511cd16be7ea8fdf08a23f922d2c0a710f915ce9268a19255515c65998cee89eb13d41a78349169515464d880ad129d150642186fe89fb0bac1818e4289eb29841aa8b0a862f13a427a8316895f355c1828d0488df3ae41728ee2868b3e0c76282ef1f79018603083448883094412b8d1c880b144453043fd96ba3eec48d8fb6878347a44ff439f9aa2058c72d43779dc2061433d885486e72104587434d824a0b621a1c4291105098e8138373073e3d720a6c14d1646098c68840ef81de25e47a8433d9d42256218bc4e909e61a9a183c7311a250ae62d393b884b300c401d8d04849f13342678e608277174c2eb813a837301dc0f5873882b3190c2a8863c82ab2dd488940cd80b21d42054c3011f5900860a580212666008439f802127464b9c054932703ce31740aa851302b2033424a8b23220e046c2c384a921ea2acc3f38531093a26f454b844102664c8a066cad50a2607bc0f38abf0372046c2548ab30d1e43d431484951d7e177c18080cc8373177c4174159804202a44ae91d12249055601093a325ce02a499381e702aa056459191070236161c2c484a921ea18a429889b9026634141298b7882b32adc8938ab90c6a42bc7e7415580422b520a9c49d267901861a7833c804300844f68061070612bc1ea87190cd61a342b891ba80c300844fe81ef13fe27b40a591bb0a1e19a44fb921f09fa280c03089ef02a627cc1ea87190d1a18c45988155027617bc00292fe82ab21bc2d985b90d461a744f889fb074e0b0418381631a81054e334921f140627f40f789ff059247fa030cad723aa11bc2138429158900860108061095e0d0a030c02102a6052c1278571069a274a010c1530042052c2d9815500c215cc33f87190296093c2dc884f0c9a1794284865b155a4d544aa80770bbe3552030c15502a600842d9814b00c2155c0ac864d27f626d40a286291c4a092468241598b6613ac33f87190296093c2dc85e502b101860a5806082ab054c010814b049e15c40aa850926aa199c892895482ab4d5433386a482a7008438c814b049e0ff4493868d080a123433489d302a60184284807726aa2552030c0611645054e68b8d5705de0c146a0888b1a0901865538a6b043e0c5c9aa878f0cce25643ba807704b100860a585b3070601840aa8153037200840aa80610706052c2d985b90572093c32385730a1218c432d8aad1506226c15b8b8303ea2a942d28a90804305540308383029616cc01081538c9a0ae2010c38300c205540a585b305722ae4127867f0b721a142f28a8703da29ac55a88a10b66193c0ac84eb02a600843518a7682ab01841c185b3029605540dcc57313a505561fe8061070616cc2dc81550e2a1a3433286690eba213c32d80210a12125454188190a6226da010ca8714d62a9c0f682b7168a1e9c3c68c8700420c5c8e18a77148e087c15f81b882ab01841c185b30296055415cc573109d05561fe8541124e16cc0a583c10b5e196c0aa850906ed05562d7865b0b660ff42a083c1124e052c12785b9150e0ae40f682b70bba05542f585cd0c0e166c2f88a928b5f16cc0a5857285730ae455a43c182964b941b98b2308760f241e087c5143a1eb45ce437795060adc0fa8a9101ae12742418ff516450ae62d9814b150e29ac0f682b7168a1e9c3c68159062e087c5914159954e155c33140618706052c12785b30b7219ac15c815900c218c43428571109e191c326804311ca0dda2d2c69d0eaa04ea1bbc2b906ee4b9469a807726150dde32d859b06ee14245418a91056e07d22cdc755093a0cb21bbcab9150e07b415b83ad06ee1b7c905860686ef482c383415993a6297452f8a5315ae0adc0fa8a5480c3056403042c98f561fe433041598572052c12785b90b6619ac49381670bd101862dc892707fa01844278a6d0ec641348238377209209fc11e85da80c30ae40a5824f0b7216cc335892702ce0e0c1648159156a) (ReplayFast.packedGroup 6 0x2cea21cc7e3050205e434f843907311eb63d68ed092474dac05e809b26fd24662ac855d12312486142830f0211239626a8410908729744138a5281470c6c0518064907b144c90544f38726210a18bc31709e613a21bec6ef06fa45523a6ca4d151a0ac455e44f389e623ba1d2c83d1361061e3a683a5030d19de22a81630db91896676808d1a8d16b647289d089e713cc2d686250ced246e33a8190922f21940cb81f8922b2194487c1972579242e58f85df1641079e0f3923092131b9c37786d692030e043f147418e822ac247fcee104a611522d1d2151db9115659684548a8f1b3447785470b4523ce024891e907b3f8c4dd46338c664be453146939fb22a7a21cd25b087215ac1404445907a3ea477b82ed1d1d0e8647990ac871b1a4c16c40a5814a11121c5ca7f13660e8453940a381460e34480838a869b04941a648ed93c227a21e6c57b26cd0ebe1e683ae869b0d34349c6930e010dde1bb8a78874b29c41d289b091d7119c44e48e98dc206141808ee08dc3277c37048e78b0241a233ecd471a3e0bbc6bb42a786321f120cbc67d032e2ad2149c2a71d7a0a4c76a41eb83da07ac4c248e188524d0228ec6050a39237622b8cf8906328ac4188d1b048a34aa22acd6d1ace11546794393a3aa0e4a44dc6cf1135236e2df88b9931a22e2469c2e71c65233e002917925c122be11691c48cff22bc4ae4099813219fa45fc5e90d9e22fa465c00525c20f6c08448bf915a16fc45cc89b0bd122c678087b2915f474c55d479d9de22ada168ce3705a23a9a380c79d0e01147652a8a3714b614745284307860e34e23d2c7a507e922b69198b90914306640a0489f8c261a9a44dc6d5003122567b184cf1c79223e3958b5e911b3ef41778f828883110458248878d12449a43cc1dd048121367568f5905fe38f2417c43104e11b6636c853a85170a2c593809f11b9206681286b2883f107c34e46638cc6398a3edc2e11f551f2e8fc83d08e9f2dfc5c443b387720eca355c20d0d5512ae0ea84aa8e6707dc4854181820a0602392c0dd13010dfe92f837e83cb07943a746678416258a31bc209113d17ae10688ae86970eb41a545e78b6e15d2253c3d1080911ee546931f157910861e890f720490ace526895f05662af21fccc210bd600221a1c3b1140504f609f813d004d0ce64268af9056625ba166c0ad12a507660ec810883fb001415092e08317256455a82bb150d05f64ac82bb156904a60b281691a15006656a873f003221e44cb88510bd204a438b817d01020fd40c581c710a2008c3a9908306861ccc253417d932e0d6411a9085204a070c85590f721c600348fa412ba08e4b9a094c879003204a41b2814510a24b9c82391b321e904a64cb88510bd24094855808111a616142f082cd21c61b940e6931b25c2098a00ccad500321cfa037c2d905ae04a487140198bd20064037826b277901be00c88510bd201f41e8835905b20b5c094918b21c500660378783003205f400c806f0b22179c820800f0bc221e442881fd04d61644820800f0bc221442f4833902560fe4465917f05b507f657d836505b23cd407490f9262a1d3431b8818803301bc2c885e70b9a1e0c43c80bb03fa4cbc00c8afb06ca2d3a00cc06f03fa0064135882e87f308b419581d5119500661ec806f0b2217a4820800f0bc2179c3c1885105b6006487141fd80de16442f39041001e178443c885103fa2bec1b282d91e6a03a487c8513101d07f643c806f0b2217a42f385cd0bc21e0c05d885103fa097439292e107fe0fe443b43ff8d921f6a0fec06f0b2217a4820800f0bc21e0c42881fd21c60b6c8268ae8867308b497087e883fb0f6403785910bd2179c820800f0f06214400cc6c9112a0062037c1fd00dd0b3667f85e703fe008c45787db04e107f639f858f0bd233fc03e83d106ca0c741ec861682fb4cbc8f68a5680df1cfc43c807d07a240cc1b2806f07a201f442885e903fa0c7418d83d90a6a1b2430b87db02fa199c40082db07160074094833908f61112037c3d100fa0c7418d83d910a217a40fe806f0b9e05f430b429ba66e211a0bec3d902fa45141c5417d85361f2a037c07d017621442f4806f07860b6a037c3d100fa0c7401190e3059a073c0be83ff00a6009c03784210031220e03e873e90fb21f424a849712b521f64ac8499156921ee1758ea2880b101447048798bd221be29893a2905b1cec151412b82561fa21e8c3d1105a21bc43c8e1290df0bdc17a8e2087a30f4442acb731d9e0c0c708412b8fde04aa054c0a9252a0bdc17d8ed4890b10a42424841a20e0532054d29501523b22417d04d0d65201624f8b970fcd1fa640287e8905b0be417982fb1cdd190e3218f3490573d247aa82eb1e7520664e48e60900b201472082f51eb9201617b82fd1c6d1fbe1a78988825726244b388ad02551fa67a48f55060638d23f1c12505a90f8e36f83e28fb70f6418e85ca8f7b45ac4d7446988d23dd2033cff50f7a019a3e7c0db0eaa000a3e4ce3d0f77058c69d4425884a220a0efc26f000d06960d2819903bd1ebe18e83850211037e06f8495092e268a241c0db09051eb673183051fb51e761eb82d48f1f2b943bcc77905662cba012c4c3004906de2ca81b688ff036c3e7847e8f1b021c003478b87da1c6a2a1c54307321a7c16c465389ae194a3bacd6f05de))) (q (q (ReplayFast.packedGroup 6 0x1d9c07887b71f4a10b47cd89710e0a12fc9a58e50835f01641ef8ec104a600bc0d78f9b085a3e94078906900f2153c2be87271f521c7c41a841908ca3e8a0d7c3df1d82094c2c1853f20d21d9c07187b701761c140d78e508d43034421484271f4a3e6c22b90571f5103461ef80d100fa394435081631a911c161ef8ec10b0600b2350c3df1d8210bc3508f9a81a3034437fcd49072b099c00340d181a23ea47a383951f360f7c7608f4704a625c4374c4bf24890e561ef8ec104a600bc21683951f4a109c7d380f11f3e1b7e276805920d21d7403c40d181a249747cd43df87be23346e643df81561e0c7cd83df08ba1ab47d485910b9a326a1efd3911f123e3c1ef83ef11120fc486e93bd0386071437286e3072e0cbc16e83a887bf3d1c7c793911f120f7c52982f50f123942352c5a51f451a7e9dd80591f3d0346642808d08ae37340688fa48cbf09ac853460b885e3e6a300c6f1251d17d64c187e10cbd178e3168efe89fb13f47c08e6086ab0d541a48b4086ab29841aa8b068b5302d438a85b50b761802242c4ff0321000e2428002876b1b941da4569816a23aa2b0c6a50f5913c62f885f315c10b2641385e30c164df2043c087030107460e8828084d33a8c6498ef884432e5c0b7c7412071039698885bf137626e40b789bf0e0a07bc4d280e513620b242b040e5937626e40b789bf01ca4c3c4de816f137e09a44dc416f89e226944dc816f10ae144c28489bd136e1c542338669091a04244d683db061a08844d444f19372144c2784561856e0d441f445458b7e04e2278c5bf137911b659587ab0e6e1f4423680f482df26e40b781ef13761c3c00285ef17690f4e2df80208273001c01040e58e0a05bc49d81f30a9a1fcc40985df01ca0e7409c84f107a626f2072c93b0e0a05bc0f9854d0fee20242ef80e50c110f4e31a89aa81cb03941e98719103d0f4e1f8835f262104e62ef870502de09a449d81f30a9a1fcc409839d22b613c436f863110b203941af813884d31c640b781fb1376177c0f783f5073a456c36f82bc82df12544dd41398e3204e428489b6829f4584003810a81cf001c08740d183621ba2032c041008e013402781fb07aa041c06885610e32019434185ad0d3d01962b48561028a07ec38c835b00ca011c020810701820f5497b90532566042c243907100161bfc209826913d627d44d289ef07a615142fa81e3029e1f4c3ac817102de27ec4f8907501ce16a237fc04100ca011c2b09053132246ea2b0c06501a2010402381fb20a6041c085804d009e317421489d108aa092c7708253237624cc2b040658ad20f54020921900ca199e272814481a303442f445698082430c09f856907aa486432b80648ad3011c09f80410216199c1b384290ad11a7e22a824b04a63b82333c1fb0e3206cc1fa459b89b2309a2a3ca37162227b2290cf1b1b563c721b8c03514090ac651e82b106e112862c085831f7910f605a839d01c222dc46088c50562155221cc2dd0e7d0ffe3c6915e871b042418e861881a7034c41d4321a38a17fc190433f80962662167ce8d15ca0ab459741818b7e01920bfc1af0dd1034682b919a80cb0604167905325ee0cfc0fd835900ca0344069838d02fe04f49d1438d859e414c0c0810b028a10a449992e6867f0d9416788e102150cce2eb82868647370418bc45d1ed10b3e0c082cb836224120c0c5bf0596042c0c082cf0216414c0fd83f50dca10a45b34307894a40d2165c18104ca09ac2de82cb060e17a48cd8317016a420c428859b06650c1e0c082cb04d617a48cd918908520d948ea86b307fe01f2165c18104ca09ac165919b12120d94167831706460cfc1838196859f23841b242cb8302099413582cb059e0d6418b8323067e090c0cb8a3f03ee0ebc37f4323884e4d0218bc0050a4e245c183c0af25cd0b3e165818104d60d949da819703f21cfa165c18104ca09ac21680fd020a10a49a0836507ea1b9c29382cb0872220a165c53b0a0a1cfa0ceca870efe2ad20c0c26b0486060408585bf0852127421682cb059e0d641f690710772128436a83a1033a1cfa167d34106c90b2e1358181021610b421485bf048617a41d0873f033a0e4c973419d81c60b3a0c0c26504d6090c2df819d03f60d649da82cb21860ee411182d503021d1c48f804b121e181421987c9080a001418b418188521b54216822305aa038c1d08181059f4e8413c4181885a0e841118405085a038c25f8181000a0c1a165c19d276a0fb41ac85bf04d60b2c84982cf09420edc111838c859f243c39f42cb84ca06741ac83ed276a07ec07e82cb12e611241a642cb885a09940ce835907da16fc13582430a4210b41b6869e833b16dc2de85bf04ca09ac121897d036a06743a38ad306ca23dc1df8323063a0b3c2ba8667077e0b3c47b82230a8e2b5c2cd843d05960642333c8f70446012c2e287cf0a8f23bc0028333832e1f22191c3bf11ee248c1cd83330096178433386f5108e0cb448a875a833b0d9421680fd020a10a424e91d5116202cc05883bb033a4d0c35d831b0646425c361854691630d948ea83bf02021b542a3c0e307421acc5b2827889ef4af439f431789d20c5c2a3418189d214ac477854709ee060234fc5e90742038c214878b0a4247b4183c3071e0222c45244521800a4e8c0da84a989d224a429c85210952) (ReplayFast.packedGroup 6 0x12ae0eb84aa8da30824399454187ae1502154d07b055114662c385188d73090c42046ad8ba241aa23fc03f08fd1a7e0fb87a086ff03f41bf468f816a1ce214ed27d0539179e1ce8702817f083c05f45cb8e1e05c4347846b0c061ae22c7c0e5015a24fa244c8ed092a12244f1455f8b7a179a249c8510926065a2a7c18106c113c645681388927163c41a875506591066121814a80bb106473d84931d1e017422e8d8e80bb0174687854f1c42157c13584f08abf0174687854f214638822a7ce4109263a3c20c8e7b17f2115c1298e8b08ba25c46c78451097e20cc743851fa4b2147c2b593d309764b0c09344938a9e017424980208a9f153c5fc8b908a9f2fe404388be88cb466c43044198da2172c356805d1a1e109c73f8059085a3a2c72080f10abe3884017869f00f2153c393871f083211948418e868da3172c35684271cfe10b4745805d1a1e3904368855f1c411b4602c880d0d3d172e02e85ca8d5b0174687923d1c42094c720464780b209222f5c1d300410806121800680bb017495c8e2080bb001c2178e7b08623a2c12182671c8238ac100875f0e3e1dac2f5842b1cfe01742cf911b04523a1c3e08e308bd710bc73d8e4104ce38ac100875f0ed6090c8e285eb1d1e191c6c791f11c620a3c163842b1cfd191e2178e7b0862116474545eb885e39ec21884571d15128617080d089272fe42498e8b08621282249c4931c56099c13285cb9a1e13c60b48e608927090c2788427092610bc73f87c31a1e05a402e872f1cc209ac7208e2101e200bc03c44f19cf613c473f805d0b961c9c3af85eb1a1e09b472082011c4117ae121803100f203c472045cb8b3e0174121871f0ed6446c1638e87051a211c71882291c8113c65fc842b0943343c0b48e61030222fa249c835084e3a1c88d8e7e879b0f348d740ed81da41a2211cf3d1eba0b947a4441b90560b7c17b80d0880f090c003849287171bf437386f5126d039e06a80e68593012c9c242bd9b2a33bc1298db4819b10b4214878d01c6033415e8f4a819b0b2425f84290f1a038c1c580cc879b032c2f440cd92e2345c76380cd1d9d0b263c680fd0852038c16484bf08521e340718407079a3d4c7528d351e9a15f49b343cd81c61e34214842d057a12fc20389711a2e3b1c1e68ecc880f1e341c5c24300410b262c382c904862104203814d0c8e251c342885d00121f12164c4bf12e2345c763803100b21ecc03c854f0e4e1c7c20d84ed09ae3b2a15ecec51a9a3ecc129802f00b241a403c854f09421c9c38f841b09da135c7dc411f823e22820eec18106d505ae38b83f281d3355c1778d4081971e34360852b0a621b5436480cb03ba161412283f3057a276c243849d10a24624010826127ca33fc2f085dd059203a4812838b14ba05ac432914c859317ac0374245843e0c3412242bd8d821b2406581dd0daa14c43c68021043e0c348c485cb0b0a33fc3c682610b7e042c9f29201048219d42f5881881971b4436a85310bba1e348cd89db0592108c2df92c704e2178467f90831102032c15e84f107161ab47a4438b8716203a356d19b16190e2e4e6801b071513c61eb90e30386073447992f6857b276c0ce81972666144c27882bc88471e342118180859314c436a919b13b6214436880b50bba1e3437886ad066a2b5484187531722032c1eb81d711ae315c4c884870592203a368c6a50da21e3413884290f211b4635286ad8f1a00821f9c1fb07e51a963c686a1915a182e920818088470f6491d41d1884607422c6c71906b6349229fc61324d9137600287fc880f169c0a643df89a61bea124c25320d109161328b90842b160401782fb04aa08520d7c6d10b1903460d780e301a23e6c26e84271f3d06be26e84071f3d03461ef8ec101a23c3c0d78fa50a7e352422c8dcd0b06015c12482450dd21eca26ec0d11e1e14fc6a4805707be3b04124802f048a06bc7d286a11f36162430580790e4e1ca438f8761223622647d18fa709ba432489c8fa923e63732305c53f1a9206bc3058fa48d4314fc6a481af1f4a0344787805707be3b0412485830d3e3d1a203c245084e101c7cd460b81e23d1a29fc60b048a1e34203c1af1f4a112c22c8fa3080e3732122ce51048a14fc6a4842f099e3e6a29fc1631ca109167a380d11e1e0f7c76082450a7e25c47cd453f884e0f7c7608e51007206bc7d280d11e1e3e7c2cf805d1e8e09144b88f9b0d4215f47d4842f1a9203c403c87270e3e1dac88d82291f4614fc79946a187be3b040d78fa51f3e3d1c0688f0f048a25c47cd805d0d3e10bc6a4469f81e241a20d7cf4701a23c3c1ef8ec10d3e1d7c0d7469f8d3e0f7c76080d10d423c3a0d7c201035d1a7e34f84311a911a7e0688f0f085a3e6c1478f330d3e3ea402b84510e0a1a9234fc0d11e1e1a7c356828d051e47c479946ad81a23c3c1ef8ec1085a3e6c100875f0d431dac12282c70d411a7e0d790830d5914fe3e080a7238a47d20d7c42d1f3503467a383df1d8203446e683951a92094c0d78f9b0a7e1d9c8f98fa9085a3e9422790831f4514fe7a380d11b9a0e546a480eb07be3b04129872d0d3e06bc2138f9a835f3d1c0688dcd072a352407583df1d82094c29f87670e5a11647d281af0d4310a47cf41af80b24eea068c6ff01a23d1c35081af1f3d1c161ef8ec104a600bc2be903120d2)) (q (ReplayFast.packedGroup 6 0x365422d8ecc830309247e080590302239c7e584db1f9d09262be824900b23efc22d8dd085af10b421482b7a19629e415b8dcf1b2a25c443484cd099e375c6ed914b1afd0ade59982d701d60adc2c1845d22663f0216bcec508ba3b3215bcfbb1f6615f432341f585aa323c16b41e582e207920dbd16d13c9054e1be81b7148227dc15b835102a62a7454f81f5151d054e0a9884e856f2a7c15b89f6836f2a7428985bf154101ee0fb807b020606da1beca4115024e7c37c81fb01aa486400381070e320fd41be83f707ea473c9b5853d8a7a152a37cc1fb01aa486400381070e320fd4851837d07ee4d5437e800b0a96149c14f9343000a462c4b983b90dfe0f541b686f88dff340471f909907811bf63688041008e041a37cc90b0def058c69e46f392261c020dec90d037a0174375c2ed01a106f617781bc8dbf17949d446bd8d7a116422e8f228d7b36bc22b8dac8117022c35e451f8116147a2a7c08b0a9d1b4604587dc83bb022c0ee41a5811606922f2c08b0bc9178e04585e28953022c254417f811605fa361c08b12410e36045838c8147022c05141d181160742080c08b02010c860458320869b022c1a6469f81162402346c08b12551a1e04586868cdf022c3f1466381161eba05cc08b0171076604581d88517022c14541b7811606da316c08b0cdd09ee045827a8bb7022c2ed46278116225a28cc08b0a3104ee045813a87cb022c1f241258116049200fc08b003d1866045869e8377022c0dd461781161faa300c08b128917ae0458a3a8b77022c36145af8116237a2d1c08b11dd1656045892c8ae7022c368454b8116240a2a4c08b123914f6045862c89a3022c30c44c78116185a262c08b0b29124e045854a88db022c2a44465811614f221bc08b0989108e04592b2824f022c09341d38116074a0b3c08b02cd0466045811880eb022c03a41098116042220dc78d22090c3e18780208533022c14c8626880f0bec02e417383e20aec2f880c908da05ca1edcf5b07b336dc22e8f5685d30ba4175805c87af022c2f543d5811624d435f888686df022c3c6854e808716ec021430f8b7e195a043c7150c9a022c33480870d190c360458436852b022c18782a505290c2e045886a85bf1334267805c859b0b9c82a42838b5e168c6f782ff0506043473a4283821a3a042288e88821b048437b40b7816e398c2168e69021a39b4141844d1ccd0a0e05b8e63050636040868e6d059a116c73442cd816e10b4731428385060b2205bc0b71a0e0434736843108ae39a205bce37059a384c141810d1cda114422e8e671b020274024865f1ca602dc04e90a304c24f6c4b085bf0fdd0b3671b825301160434736886912e2117422884571cd612fc6c08e670a3e39a2158c261220d0a0e71b878d1a0e0a0c709939102d2394a141c10d1cda15f407180710506191c2148e648507022c0868e6d1cd2042c3a38ad3089a115c7338e630b8a4c4c41c4181805e1b7a086c10d056210b40c08e531cc638dc02d935105050ac60868e37000a02d473482b11cce112c731849310fe025c0cb42b1821a38dc2e688351cc60604729925920fe39ac02e84c705070a0c3bb92491c250a0e92483d0821b36041418e69021a116441a8e628507420c21686628303022c45f878d0bd21b3c0c084651c6d075e16680e48393106c21140ed850615cc14c92cc8117022c21681c90116109c07681d70df20f6c1ea842f0b7e235c27f8968839303b4186821f07b60f5430040ed8392314438280ed0cf20ac2076c0ed17b2300c0e48c5105be31b49358c4d05da1a2453042df980603b45ec83050b02072462883d907aa134420388230eca14fc4018c6724aa313491c81630cf22e1c137836881db300c20381c918a20b2c5d7808b061a0ac43448c6d0b0210bc2168b8718ca015c07642b1839230a462841c987b20f5491588fa81171c0c0e48c570de6315c05582cb12ca022c63a87050562322a0e4c30d043e0f5c37e830b12860dbc4b287270dd60b7c37f81c88e4f2ebc165808b0e522f621b7ca390156114c0e486eb2106318a185c3d707b60c2c05582cb245e259404582df861a0f5c1ec870506de30fc16f8c4c86df1c141b78c410562310a1b7c30d07ae0f6c5cf828f132a31c2185ca3907b60f543998b3c85bf0dbc628830b05be2bca381c7270e060f6c1ea872d011602ac399c1c925c11cb639386f30e0a1c9c38180ab12ca4ae43968be105622f72396c72d02c20ac45c5472d82c62e3a158c3d507b60c341ec830b05622992393c70317b21c9c04587298e0a4ae46288161170d1c9e51c80ab0e4e2cf2382c26b24651c0e1658703175e1c1463587279472114c63186d50f251c1651c870305962c6a381c2cb0de70724375c6f30dd61be41ea88ca83931e340e446ff8596022a26dc4db272d167e914800f18190936024920c845301642cf824d0451132e26590fc8df7058c69b40898f1a0222086c10d1cd111968c584650bd117060ff85c08deb29e422a81610db9175606585e889ab188c86b441196fa1354208800d001e175210bc769042d1af60d886bd0ded1ba62be853f0ff516b6298852f12f514fe3b288030ece0c14309876d0a7d159627181448ab3498444540cb8d9e032a0edc1db0b590dc6205837083d707bc0f5423f88161d6a11cc23f0aca08242ac882d0471) (q (ReplayFast.packedGroup 6 0x16e4003800510ea0f5c0b386a3036a0f1a168d2f30d5a074a15cc023057e0d6c12180070e3200141eb92eb13261a8c1688eff057200548f542d192ee0a841f586de806f00dc018803d19d108862168220857f106412180070e324cc45cb849f08810a0e30a82f1237108ce11981a3095d08ce68b92c119f9086611982830486001c38c9331211e0fc40e3800525d62e5c2f482a304321102141c71904664cc424f4233848622b2112c75726dd087695c80208407462c8aa41ff84a20be491041f98c1609c20fac14503ee1bf20e0c24b0d5a2d520d6c1090d3a0f920d3c02f228d068e17c8406833f011c119815d209a11b4355419b8c96191439d890682fb10a4256417382661222091c5bf246103fe00f80ba80df0d74138401fa186007c03780070aa6008207dcb3f0a12144c5a340db8d8e1afc084406f803e036c32690c32172007c06d864d2666430c58680fb00de03fc4ac8123172e05cc54941238e7e4b9c8618b0d083a2b5c1c9836514d646649b98f3a81ff007c06d864d21862c3407d851316b2209a07dc01f01b6193403790c3265203ec289817c81f7430c00f80db0c9a01bc9a3932881b716fc9d14095812a27047544095807a00e471c408185a2179c4698e0c80f738e471d84511c7d007e07d806f21864b8400f85310102295a00fc07b036614c400f82630b560722040c08114ba140c52c4081812a01ec00f806f2186036c040904d14ba252c52984971a62209a040d0470101036e04a807b0a6203ec2b586950cda18bc06d91970d320a1a06dd04723ad025603d819b034e14c429780fb003e0254037802321ea048c2d684b90aba466482691870d1a147402080db098901ee298852f01f6007c04a806f21861aa40c192e101fe1b5436086c910a21fa41a08a5700f616b425b84bb209a003c00e801724fe445c8d18cc510f220bc3c0407b9efa1e0c216807a81ff070407d80ff00de430c97081b5012a16fc00f843b0a62165c86191ed06aa432a07fc06f012a007c07d853121864b843f485a9080903ee07f819f090203ec298852f003e01bc8618b970346165c0d68def03fe21444cb8591072106b6024927f249223c41ba89090545068e054932f103a3dba0cfc52f256244c435b40ff8a6214bc03780ff0e2a127c386841d032103fe037809501f603fc2df801881ff01bc04a80fb00461b5c34a86970abd03ee00f809521860eec0d986cd035a03ec07f882f0b7e08b457d829d02c306f439f40ff8a62165c07d86d5036a007c04a806f2186127c89888af0b7e4ac457d8a7881f71b540da83bb0a6214bc8e086b701f6165c6f740fb80de06cc1ce801f2186201499780fa803f01bc86180ff033e068c1dd801f03ea470436686c5172e05849978005071a4af20fac01f012a01bc24f8265238905860d1839d033e03fc03790c31d5a2d4c07dc94b01f6294a00fc06f21864b840cf816101fe007c43e8ead16a61cfa00fc1a302c2430c1b2806f25c2067c07f81c106da0c7418d85a3003e11dc24f41c182c214c420241a38a62067c0b080ff21860d94202807d0b5a19aa0cfc26b012905862df809481ff03fc04a886f036616a2081c2a1238a127c46140ff80de22fa04ac4f1012a06cc09c90c30ad20daa058c36d063210ea04ac06f016203fc04a814b06d9025604a83bb2092040c25f8f7d03ea411c4274103a1860584861806f012a0e741dd82bf0a5e067c07f81f103461e8c3ca85310205068e1a483e0833f253c4ac894d12ae1e5c8a941618a622a02081c3bb14ea0e7415f90770a5e2a6a07fc095073a430c529806f129603ee52e8497229902c686192e4812b430c058914f00de14c49728094816314c42b493a2812b17d4403407b9d5a38f42348f7880df025403d80fd016202cc0da85310c4e02d42f681912186025403d8103036a06c429880b3016a02c407e86270bda1aec0fb819f00de03ec34483d281f7153c1da8885032101be05a80fd0206462c36086cf24921ef40ff885100de153c03e875322aa18dc3468865029a23ec2e18a0a80f701ec216809480f7025486180fb0a5e14c40d9807b25da4f4c06a80d701fe092c097c6930a1e067207fd18b10a21b2436086cf132e2c043de90ab02121474812860b03820dba03dc0fb036602d42988095000e03fc03d40e18ada038207dc095218614bc298878d25da4bdc06a93d325e2092c4328693026e1b7204ac14f012a14c492740958df20ffc0588283012a111c7b740958df21c0c05986ff0e92073c0fc9197050603ec0d181b11e56080c69d8f6301aa07542e38095025e04b47a1816117ae3ab20b0ce3d044a06d47ac412f9c7a00c41fd81131eea04bc264821d1d5a024c0b087b11ea21c7438380571e05068e7b181130306068c0d88e3c83473de42bf8d3b09a605840d18f51060a182c8518eac888f14bc22142838e060354861819d0a62143c34941f98e06035405986f907fe1bfc3a490c32316111c91787c10ab646641dd8121208214c480f875b10ca0a0c0fc470383ee1e3408746ff836a02d21ffc1f707fd1be60fb83ff032d1af605680e48aeb161c23285748a6f00bc29b45218d9217a226dc6bd0a410f569a68a5e8493221c36383d483030b5c07781811ea634d475290cb0afa109c83480591e9906066ec8427049206041becd551aa2116c67742499d92) (ReplayFast.packedGroup 6 0x28c6bf809b1caa029472c84271cae10bc68280590b1244e425f804b090e495c40d805d09da184c20b87bf0e464a6425184011c86145c089820d1ae61744241409d814635fc04d8e55014a39642138e57085e341402c8589227212fc04e804b2512403c2218e5f0ade145c21f92570a5a206c02e93cb09da184c2bc84a309121f5c3ea87210fbe204420b80ab09162cba055c67926aa145431f81951671029604d8e55014635fc2268e5f24ae0f3407f85e88147026c72a80a3106a116c72f40a3889e396204dc09b08ae397a04dc4591afe4924708840b089639642e6905724b241fc6b583d10589025671a8015234a3844121842f1caa01d64b8805b049d01b62bd840d00ab015425f806d1caa117422884571afe396472d851f0a5101b602e8593203e35fc22d806680ab18c402a84c31cba104472c844d00cf10b472d4055897e39546b5845d08a2115c6bf8e590a3e396a029c14500b9005600a805502ce1c6443a800513fa46ec287866913ee04242dc8053083e480a029c01500aa059c03389f113da014c43a91bb13fa001438c86690212119c50183a703de3afc4fd4067802a01540b389fd002a01540b389ed0e321974072813303c6014c43a8005237619a4084907508ce27ec50183430b9501569c980070042001c00a81fb000a01548cd806722aa0354073852720e20d9c8e590a30136028c24382cb015608dc2b980e500da2974893807c80db144c53082af157d0156002801500aa019e9938053055a0d4a02ac52722aa035418f836680a727fc55a801502ce4da200ad2e5000e2184070800500a60f5c2eb80150d464aaa00ad2e5000e00840298683000a0f5c378857710c20a5c070814f25da10b402a80670d464b94378857710c20a5c00392ed002a01b487086e080cf4b944308015000e00141eb86830de215dc14b92ed029e10b402a85a7211a052c34d90e111d223fc4f64055800a0e242d183c480a74b9400380210de2169c84681dc802b462c43040118486001c02a814b002200540b7805301ae065a029c055002a090c003814b10fa05ba00ac243057e22b400a801100a603f4990405380aa0afc0b3842d002216cc125847505a1004602a8243000e005415f814b02ce1a243a8868307d61c6433c80670022029441884cd00a6025414f8243000e16840a58751106213341f5842900ea18b41a68393077212742f480b9038101d612180070ea209a430a828301b6344c706906f023201d482e8073003e11741c58eb081b7185401e8866812b1bbc38c867904160a5434f85d30852212c30880db06da025484440db8da20464255916f0cba1c9414540538486005415f868300a616ec13d4053802a01541528243000e0f5c14282bf07d61c640e8814b02ce1a2405280670cf2014c01186a308ce0f1c0c481b306d9014e121800702961d4441884cd020e05fc04a8052814b10b403340118052003c006800b00ce01541218007002a0afc0a586890d060fac0b387190cf2004408380b300ca10b48f688ad00a60a542f5931701da17f49d4815f07720a34568815280a7090c003842d1aea20c43a88449093a10341a687b506da200c91c81591e8a1aa41ea401180ce005402a82bf117e16cc21685b90022003434181670e32014c650824b038206b2029c243000e052c216932100a5019e02a8015057e090c0a583eb0486001c0b7810f10f9015606d80150486001c0b38719221a0afc1f581e102f6019c0cc86ef0bf2152c29e8605014a002c02a936b023e41c49968ead1e8638f47b78dbd0d1209144ce81148333090c38c8015057e0fac0bd85e30332074a033c17b1fea019c47e417b82f6007c19d4199839e073437786df0545036e12180070042090c886801502ce1c641f580db076e078411081cf03b20662110c243002a0fac2f141e18c56386429e40db802a0fac121910d02ce1c6414e80db03331a241b640db848600541f5871902ce036c0cc85e281b70a748868209078e0cec06d836d11b23bfa06dc68101b61914325873a83b32364338854b275208e200ac01511121c6488e824302ce1a240a588ad048607642d38eff0aae23642fa89d283b3090c00384910ea207642b483a883b317d48eb80248313252c5278a5d146e1df452f4025860221ea00ac71907ea070c05a80150d460e6200ac243000e059c444814b03b212443448719223a00541eb8977047610240c440158486059c00a80071112052c0ec84910d121c6488e85d3004a365c52181898ce217d4072854703110096444871907ea070c37783970486052c003816703b2124434481fb016a471413e88ad044241cc12180070ea219e441880251096184416980270052422435383010d623ac200ac1d91112052c344871907ea07ec0f0911d002a23642fa823b0bde365c8e2863b14be476c52e423b800e1c641eb89770665076644486830e320fd40e18eff002a005c2a191cd03b21a3a033c0670772095c898817b847615240bd8af684af17644c783890a79086612982571c21059e15c821902ce090c15f835b15be4baa15fc24302710ae612180070042001421485b30b72059c10c80230486074c34e870d25d508660b38243000e035c0fd932482cf0afc34182b903f6106410c8243000e1c640b381070216076c21688fe82cf090c15f82b90e3207ec1fa85b30d06))))) (q (q (q (ReplayFast.packedGroup 6 0x156c94190410c1606f200ec10f000a0054067852701e21e34838915501aa47dc1bf826508720072087c0f1002a001406783650f1a043c0859301000a0054067852701e21c6c57d823122aa080c5bf8999067e011c1fe85d90a7615d4254410f800a005406780f115f64554101849d0f82043c082842d14f1043e0029155002a033c29380f10f1a2bec11780d516fe4504165810f003b012c00a8243000a039419f824d026a0072087c61925cd04360fd86190a82217a078c5bf002903b6132801481cf18cc55140bf802a02460488e3d017e10bc3dd40bf812222547b180e701da3d4424780bf01e23ab2076c0e70122225471e80ed16bd03c6100873081cf4ae469d816927223d4205fcd3b0122058c71e4091817e34ec048821b02d23d4205fd2b9012303c47ba8091098249747b1409181e23dd475680911ea2039c05f8f790c26160433d81130c7e34ec40a842f0f6e024c7b140bf9d5a02447a880e701e23dd40868f4324ba3d8c05f8f6b117610ac69d410d89ce2b2c0868b5481cf0bec17082f31ef23d0c7ac858709ca1352048d25d022a077c078843301ce099404890a509ca0aaa073cf631d5a024c3dc87690b06043c69d409184ca046c04890a502aa11e407382aa822b03c47568115048609943988f63009e138c21391a71169045608a8f59036615945af41159d5a04547bc858101e23dd430981df1a76046431f88291eee161433c85c082333ab42c0802f042e205a08ac4e50d12079a089c58105f619ec6178214821f14dc78140f181e2043c08988bf1ef23ab47a882fb1836223a089c78d1692042a087c0f109b249747568f63007a1cac7bb8f7901261ee43b4906326963d62078c10f09ce03c47b1410f8c42136413b40f1a29608fa076cead02622d4c7568131109a0bb47a186d305210386094839e8197094412a8d36817f4a648918092817b1e3436a816b00ea0f4c2c28cff0196131c48d8afa80eb01d405e80cb274502f644d8075812a1b24360830d0b0a1b5405a86cf0b7e249c40585cd002a01d45144079828a26d4586804a80330bdc17a805c802f02e45cb40098012005c77f824310e613bc00c801c8073058c0254019801e4efc2708018803b012c314816312e2353200cc0171dfe16fc00c92e7255a4e8a00cc0171dfe16fc277842d0032042c03c4019802e3bfc43984ef084e090c21685a7048216f42df804b001e006400e81bd0c52058c01c82111aae239405f401d872647ec025801d26021acc0b987e6803b003c67081ab06150026004801d001e02f40d58ce0817b0064185401d802e3bfc2de801d097e005c77f824309de21cc00780bd0302058409691171ad502f600b85bf1dfd007625f804b003200742b381751369007600b84bf02463bfa004c0170b4e090400e800f0032035407080090c4e02f2004c5870b4e005c12080d51dfe090c277887300324bdc085856700120b5a070c0170b4e090427780ed01c207dc11140ed802e13bc2d3824101aa12fc02592ed1369038606a8127210e10b46b540bf8b0214fc6a9401981c216fc07082671ebe044c0ea81c50032043c083806b819a4e8a00cc0e104ce3d7c0358019085a03b4025401981c2099c1218f5f022601ac00c81c501e2046405f9057022904660789321017d045612185bd0301044e130821c81e33a942ce87311e9503b643e81631aa102fe1f7932e80d73d7c035841b004101e6077833c80d70b2c2df85bd04ce09841218f5f03aa071408380790301006603581c503aa02fc09283251ebe038413081cd04ce1a3428d82d920e6090c279842701ee16fc2148747003210ec11983110fce03c44a94019824a0b642ae851b0032417434f82a3000a208200cc0190596060205fc0ed01c2099c05f82611ebe161c12185bf131a0602074c0e908e603ac6e182ef1b2903a60748d1681db03841308f5f029200140de811d204a071413380bf048607342d385bd0b7e060432080ed086e0ca42dd85e881db01ac0ea81c5039a08b400483f90d9616ba05fc0e104c23d7c05f81bd023a03b205fc0e104c23d7c0ea81c5039a169c05f800f003a04740ab86370ac60014151829925cd02fe07085bf04ce09840358f5f038a0b2c0258563022608b40af8119022a423c1f793330dca1c5c0d7913511c6135c3018067017e3b2208cc30f003e26d208acf5f01c209842b18005009616fc08a801f0266039208ac71b0b29044e0e681c50b4e10dc0ae80e10b7e4b9a076c1bd20ba4092073c5a7041214640f340e1800e3d7c01040d7807a1c2a01dc03b00724d6205cc835259211f2055c109070a124a052c2ff06020172051c20506d5026e17d84a0812b026c3c6805b0d42026c04a85d5028a026c04a905700b61e341e985d50b0a129c290905707e6462c29a880110a20ac48d190d1001e414c16d832b15f626d4025409b917222fc21883d2812b007c2f4407991b6008203ac42f004101b697d81fc80cf10a427c40559b1239d422e8e888097012c0338e548097012c72f80551afe114c8418e5880ab012c72f80551c2202546828e350432012c03a8e5e80ab012c9248e5e8097026c12c8d050096396c22e8d7f00aa38d446a8e1100da1ec43dc876b0e5e10a472b80592146090c13080791c4a038c11488f11c5902761c782888137012c2188e5a80cf019c025c09d08c6) (ReplayFast.packedGroup 6 0x139432a861d0ca609ac9738b610e7e0c4c21481970525032634481e70d1214c4893403b80763852053c1330095028602d80a71a2e03541218d55014210b46a68b3308a233bc6a7861b00c9029e02d8d551a6a03043018d51085a2ccc5eb8cee814335446aa837d08ae495c6a6408583e605b203fc6630ab101e61af812480db061c34d83ae80a7039c029403f810a00fc003826f00f206d486e403f872a02143c6803f086201fc0368090810b001c2df878d117210c403f8007012209bc133878d085e37bc04293db1bb21e3c3b18338810b37bc3c680a1014e0a7c015407f88621e342178b97085647ec0e581df00fe032406784db010a211412392b900c502163c68431172e10ac067807f004610bc04285bf16aa12b40028482819f008c079918880ff10c43c68b970856008c003807f019d03260648dd881e7156c2b585cd0569011e0238a2281b300cc8d34017884e10b405e8016811302f445f4041808202240d288d8818b22f445940bd817a0314344898c818b1a9405ec0bd0bd1030e67988dd19ed02be99985bf000e16fc55a80af01860082057c5bf13fe2a241a880ae81870d7c1ad801113fd03063e68014815f4e749998e9f015e229441384870b7208940cb40af94be143c54f9333000a00540608087015e2af40cb907c81830f7497080d9257604641d6801f157901160de80fb05f603fa00cc0190c8500060008045140627b44fe89ff01ca00541d8904e808b27f4295937a800303944fe81e913f605c429c8001127e27fc24a86610fe61d2c02289ed23ce0e748cd4045802a27cc1c18826800314d407180e513fa163c05d80010e1e27fa000c9fd092e038c4fd817103d221b44388015031a15343fb873501ea03cc8cf80c1018a031c061800113ea27ac2ff8091008a045c77589fe822f10d42ee813100e2109433b404583d215343f987c70fe21f940b8818d097e011422f8461022e15ec5ad412d98ba050a095c1b115b504a60088360824f2e5c0158090824b02cc0154123803e195a08fc3031c650476174887682372e5c0484027804e08bc3fe411987560392012c0252055011e2e780468033006427e411580322152089c6d3251900f601e81a6821f162c158410d87ba0aa2081c09b111902ae3808327015503fe17282fd1c1d03ee02e80d105c606f201ac207013600d46d240f18d7a2572077c17115c503a65738386819f49fc23f40b9972e109c05c406580ca25c203cc78d01750196267804a809b052404d84bd1d65011e2ec8dee806b0b946c94033802a16fc01980352652144c0c54035802a00d409f80e500660104023810b00d6121c43285bf033a2c34183403780f24b8201ac033006a01ac0974035802a033c019c005006a00dc0328033009a43740a2404d800a00d401b804d0e2e06cc29d806589b204aa026c005006a00dc00a8041009a00cc138822d211e4cc40e28065021219d43c740658dda24442ed832e806f1c6425893a7091a0e142ed4035802a16fc01a87170bd2011c020804d0066002c00a82710b4e0904035801504861cfc19e82dd05ae03ba01ac00b0082013400a803304e2169c120806b000a011c006908f07e242fc0e382a3006a0f1c1c0873f067a165416e80e8806b00545ca824307721cfc14482dd0ab60602019c0b3002a0d7c032802b8cfe19449994029806a00ac01493bf006a00ac2718032805700dc1138d1b0056366201ac5bf000d00ce1b88033085e339a019c0351b3200cc70a40d5802a34d2064c0750bd1014e4da8052803b2aec9948a8b003a4d8a04ec01d033901e6035887d00d64cbc0c580f101aa03ec035809d265207ac0c58a8900f211ec287931d0a122a0c33480c924063afc54240c98826107406440d581f601ac04e9329265e07ac0c5839d01aa2a2403c847b075e29f4287827d263a1d1400a800501fe26445188413019329fc06485f1159d03fe1ae8b7f03aa056c2f682a5054604f4207823104ba1a1c28240d580d64cbc1d680d481f701ac4a7932f031603c603c907d08f50276035809d01ab01e423d409d8cf21aa438d806b013a035206cc487267a2e5a04ec06b002a00141b288cf045a3c9c33a80d9054204242eb809c81ab19e40c580fb0a0e255415d8aa8816701ac00a85bf01660354289932881ab00542df8079016601ac13291c5172e4e8c00282a10b6e16f44c9835925c6144c5308a6f03de09cc973818f0fea09fc53d8691074e0b041bd879b0ff245f2059c06b00f200542df826527460014150899316fe2ae452e818b156e0d643ce827f0a16157c0c78aa680f301ac00a80790166033e98e818b0b7e143499440b381da01e419a806b117e03fc035818b238a2e5c9978005054a075400f8b7f0206109c20780b3275613ea059c0e5094a1d1203cc01504ca1c5c00a8359000a01e405983b309a20d7c00f806b054247148709391172e02ec0678565085a13da067c49f1bdd02ce38b800501da283203cc005002a1c5c369826512ed01ae00a80050a4e09940028015019e149c078878d003a054457d801f0406090c89e85bd03024b149c080f1000a0054067801d02a22bec293913d04061e3412185bd030201ac00f915507fa0f2c2958078803b005408781fb01e20014293822f22aa03540678b7f23ee1e34838837f258a00740598b15021a1cfc092828905ba)) (q (ReplayFast.packedGroup 6 0x2f421680b5011e0334069801f013a14d442d807a81a7023c05a8a9c811f02d400e808700ce006c03080bd085a1e3404780d3019a13a42958a5d01ea153c0ee8715272203f412583db06da0f3c33183be81fb01843c6801d0a9e019c07e810506da17d4080904881eb019c3c68372819b021c05a808f01a6019c05e842d120a0f6c047890500ce006c03080bd085a0efc34d90cb011e01844ed801d010e019c00d878d090e182c05185ef062a02ba00ec08700ce121c00e88270036033400f864d028a021c04e80d30da602da00ec087003a006c00f808700ce121c07a8119229903d6030801b019a021c03380bd085a1e3400f843d066a19340a28715090e45341ce818700da1ef4698848d03364c5c52186f4819b02bc058808700ce033407a8ba70f52202424e8067090e2a4c2e48ab681eb0334043801b003e034e08c8a5c819b02c405ac08700ce121c41340b1810e019c00d8061003e13d4983855502321cfa04ec0b5036d021e0308087150d023e00f801a810f018404785131516006c03085090a1e2a0c5408669010e292a047c0610a124e34541406780c2039c060806b033a006c00f83a500ce142454180150a26143c54580870d25019e1a4883e803b0d2452e401b80c202f400e801b01ce0f547a98061011d006e030848700ce03d404e80c103de177c83e849d003629fa033c06100ce023e586801d0f1a0f4a033c01d017a3d4c0578061090e045c905401d893a007419a80610f1a121c9c880030d06046c34585b30b72153c00a884300ce06ec0ed8617201e0b4497686710161019e03080bd085a092c4be82cb0be9007619a8061090e02bc07f801d10864b8c0338ab7104e2a2a033d34706960eb41f1401d80c20074289809c80c307ec03083f7002201849aa8003017a486403390a301a605fc07e81fb07ee06d404783b3002a19bc1b689ec811f018490c89ff085a4d5400180bd00ce428c1d080d302fe03f4214849d0d0607ec1fb878d01c61b64140853b0a7212fc9018279145e177c047406780ce018490c801480cf01849aa81fb0f1a041c38c868303b602f4216824a80c307ec3c6806718ba10a40309053020e41c44e8812706ce4cc437284ff0199049e0fd878d00c2019c8388c5d020e274421491d5019b02f421682cf049501860338429024e4d04851836700c20332093c0670852079c09380fd214607d40c891d507260d9c0228404824f019c214878d20a6148c99886e50909019e3c680670237000c305406788524cc4372806709f24b9a033c06726621b94214811b24064b9a08dd3310dca054490481fb017a10b43c68539076e06d48249053020e0cbc9e9843914f1019e08d815126621b940c88067096614ca08dc78d13f2157c99886e70dca054490484290b6e06445bb806723aa13fc25a905302b6254412088f5125e09fc58b41178bbe209c54640ff907a31e207cc6fb016d03762cc8046813f4974023407995a6421c3464047808e024400a82671ad209940b48fb6808f024400a800501fe042408b91c505420a940e381d501ba027c03c808904de35a402393c702c639d203cc28d0212008c76e8f1b048602447db827108563fb4163876f0ed61e143af81ff1cea00cc03c80f91f2a231c7fe41178122005407f81090b7e00aa084c78d03f2000c13840ff84da162c08480ff0bc23ffa084cd690b163c6c04880051e720a8414790d1012237ac0a7841481ff09842ee88cd053637ba07dc35f25c503d6035874c81e71ae40c04095866e0bf41728e3280eb01d404a878680eb01d43c940e780d6219203cc1210d561794161400f80f20052006c0d30b16043c9c89041230e0fc41f788d1001a003c37286e30386071419880e721ce232414340e787320b5400c873e81a72224069858d06be1c6488e8129000103560d8906081a7000c44440cf82264ef494640c991562d5a021c5b50d0a000c105813b008502d609a813713950206248805e8007039c2c386891122033c06a871701a6192406480b52336430424f81c3038a071c3aa800301e6438c040826b0b3e04b41b3408181920354067868901ce466c86081c508524b9c04084df09f503ce87d85a50e260e3c1864081a5ce0e4c39f81250101039e01f80cf01a6035406486890b0e03cc8cd90c101ce070c10990e304d60d6492584e50e7e21f414940f38b0e1a24448803f019e034c06a8649019202248cd90c1038e1d3c07382130b6e43ec015875a81cf138406940d581a61384344913501aa10a45b040d581920a443448587112203542d2928301121d6c6f780b324b503560678689019244d430e86210b0e224401f80d302ee4b9c8b7818f062610a43a3812681a71a2432b86890b0e1964067871701921a24310861d0f4a0642067c689019e034c335836481a71a242c39397019f033c34492e6819f1a249c7836481931b4c34485870caa188430e80c906264b9a064c5870d12195430f80c907920fb430e8109000a033c24f811a819f032434485870f1a092413280cf0852127436986550cae0f243c5846522de18041f5835920e2112406982230ce5033e12485b70f1a1a242c380c915a6042c3a388f70da6044c32a83c7079218741cd83eb07da424c36140c98d12032413285b7003e195c27080cf036a1e2c2ca8089000a0702067c5870d12032400f928d0cae) (ReplayFast.packedGroup 6 0x2545619073072610749c680ac812b02541b64093803e037c031811b016a04640628101076613648248092820302d4031811b076a037c00f80c52182071407180910046140497340c582020cd44ed80c5021a1eac3fc80e5015e038c42480c8820337046db830305d60c046bd8db315fe364205ac0df003e4ef408080b504c62bfc0e441018fd202d605a8513021503d69c888cd01a200c42ee90cb05fa38e4073c45d1af50256018939101290346031802c806300c47b480e70bea10ec044802d08ba0342073c14b257200c4135826112a22e042c58323210200b2018c7830bea10ec0448031085a024422d80d181623702056c1970121024e43b811d023e0342045c20f004a100c02cc2e701a100b6016803f1a7900b6016925d006338fc01f86f6805b3d9c0568eb10b06016471f802d0f721da47588583006240c436d82551efe000c7a9405980b23dfc049861b01161d6a049c0591efe3d9c0568eb10b0636fc12580f501261ee43b48bbb1eb60b3429b88a71e8a3c148548f5280b33d9c0568eb124ce13343d887b90e3e1f543b482151ea60b2c6df8b5504960e8c7ad81b301ce3dec30984291eda2bf402c84ed04ca105c25181bb2669039e26c80e6815b1e2405640f5899a13047bf914b1ef502b60b18e3e80eb3ac475386b11d65012603a804924ba435203ac0751bb210a405682bd056d02b603880ac817b00fc00b40ad8862005a050c305009501262178017802e3544024842d1a99005e0248d4d002e3554243844d06fa04046a740498092018c6aa40498142012430d84511a9d028620580ac8093102c056840b0142012422880bd1a9d02860258d171a9a028436d8d56815b17742b84067a1b6019c41884cd0ea10106056804115c503a60b8860e81bf037c031856881bf000c2a240d78c1a01e203fc07f0bb5028600180a08187018c1bb4085871e03a2031c0f50b7e13c2020c1bf010900f60198dd91776374c0d98def0ce24d2c87b8141097e00f402082430b7e4a4c031825f27b6477406f403d9bb205a4061845919ed00ee06b803d007501ae3cf87068037006c035412580360cf208dc01b2675003e00d800e8233006c092403780364aa2013c01b006d007600e8026822f006c995410b8036062a084c01b0cfd00ae00d802a81e3006c0784107803611ea082c01b2781040600d82c881fb006c9d640f9803607f207ac01b117103a600e86f281cf006c0eb40e3803621f206fc01b0671034e00d82b2819b006c06f40cb80360d02064c01b0c9d031600d8550817b006c9c240bb80364b8205cc01d0fd902d600d93288163006c99040a7803602ea051c01b1295027600d8958812f006c4a740878036257203dc01b129101e600d896a80db006c4c34053803625b2017c01b1309008e00d849e803b008c00dc01b03ee00ba00dc0530f1a046c029807906d601b400d878d0e8e014c03c83610c72005400e890500f6021c1d780f8810f014c044801b010e028c19680970a49021e3bd890880db006c3c6874700a601e41b0863915a600741df83c90d361c54051807b064217dc52180e9109500be017878d003601b203dc197005d014e00d878d003a021c03d805313ba1714219408780a610742a292e680a701ec00e82230a8a01e4830805280f707dc09c802f147e065a03cc02f0f1a006c0fd806d8e8e2b4c211819680d719fc31a82b280a30144035807880a301ec028842d1ab201b468c801b0006359436d812b016d01e6028842d1ab201b468c8d4b01964f6403c80b71aca21a43ff8d6080f701442168d5900da3464678807b1a96032c22e80791ac6016c6b2407b99e201442168d59011211746b1406b8b7e01aa03cca251ab101b63c487d9029609ac6a580b700da359433d88f880db052c3ec80510852356c02d8d63016e34dc1308d290486006c2168d590c0e133c2bd840d0f621c7c3b5807a80d7005469b405180d634643c4805100da02246a580b71aca0bf40358d191a6e02f4006932e80db016c028c0511ab2358c22b8d5e80a301ac68c80510cbe0312035c06b1ab2357c03684571ac501b60358d591abe112c8418d5c80d7357c03c806b1ac6053c036406b9abe01ac03ccd5f002e358c6af844d1aba49742089257016e35843748d6480d7116c67840699f9e0bbc7c34053805e014c24480a70c09014e064802f803600bc3c6811b017d00be05a8243005e05a4029402f80361e3408588cd00363b24017857d0b023f1c02d8fc8805f1e3400d8d511d9200bc05a824301c602747899069206201643b38fbf0f6e16c4035810b03f601a403c819f01c101ae05a80af0036024403585bf084e4d940438046813b02d410f810880a71e3400d80bf0236014c00d85bd227e0382029c01b00a61e3405a809d03f6042c08d88cd00f1027605a80530f1a006c04e92271aa1027605a878d0235014e00d804701621e3405a810b013a046c2df8d1d1aa225c458684bf02a24ba40da8052816b006c05f40b18f1a006c6af8091002a02c41ac92088163006c04e8d1d002a039c08d82f31aa1027600d858b21a2053a047c2df12e1021e288809280f741b416384eb0ef101b624380b880cf000c89b814c80c3132c05b401d8f1a042c00dc07b003a021c033801b00c202f4243801f016201b48a685bf143501b61ce806d113901ee00e80670036))) (q (q (ReplayFast.packedGroup 6 0xb400c83d88087083c01f8003097e004c03f85f500de010a005c4bf00260d8c18c891900ca018409091a7001601aa032d1ef01be17ea021c359020900f612180130046022400d820f007a048400182650086017e4b88089041e000c1d0803f00a2017c78b883701aa18f2021c0d5003100f612180130046006c001897100a5008e00d820f0026019400980230036083c121801f21ba00f405d82630c4644d48638853017205e402191828047006c10780130046019600a809304c5008e009801b041e008c444806500aa098c019842080cb161c06740238036090c00980230cce00f60208065010d008e107801b002602ec131401b803606cc00d803d0ee2008a01ec01b036600f400d80030047008c009403d8272006c0d9801b00e2004c1ac803d079101c62df801b0026018c82f90f7006600b486582fb0b7a044c191401b8036000c0384093807e083c000814d011f161c2a29106810f00fc043407180e2006e058801a810f42d400b81651a11021601f809280370214043808f048600540098089005a006c0734087810a004c10780890742021c412809701da025204bc83701d6044204acf1f060a38a2043c03f1a120c146b74085810a018c01f820f011e021c11982530875024e1298251002d02160428012810f00fc13a82c50ece021c25f87b704aa024c11e8d6a81271b741ef8184810f12fc22a823d1a19021610781a3014245a203dc3050dd501e6533845d00e501c636986230a8a44d2029c20f0ac1010617980708003018c00a8041003e0002018c353006216fc4f54031848601ec03c8aed048601e40298af100ee005481f80311389014e03c8053048601ea03cc0790486144c06b40798cf2090c03c8ae515ae0d5c1b380bc80f34ddc289807903722b7203fc65b002501ee03d89eb002300441ad813880f702bc00a8063005a177c03d802f002a27ac1a88aef019a209a03dc015005e01ec0f8849900fe037c1ce83e70f561fe433080df073a007c00a807b0d6a270a03fc07b0932007c01789eb002a0d1c03f8827138501fe017807b03e21c4400a89eb068e0fa43d587370932209c06b866480db038c216806d0b7e02fa036c06d085a0464048406d81c610bc21680e1085a102c04f403982d200e2012c025219501061e0802c805f0054017806300fd00be04b802f003e2a1c00a806d015e01044ec852b0a1e275a020c49b0e1e037c1ce804080db00bc06f801f073a2a1c05780e50e1e03ba017c9f300da2a2c0428513005e06e459b4085951627cc81a802f146601dc28580bd16862b5c1b4406d969a01b44f9835700ee0dac05e407f8d5e00b203ac345020611ba034c09b00d101c617c80b6808b011400940619dea0294030405587a2004e39f801307aa0152009c01301ca297405180af217a1fcc3a5879914ae14ac06f8a5b073a03f495240558b7e297405180af217a1fdc40480cb002a1822009c01314a6297405180af217a1fdc40480cb030601c402a83d50c1101c60098a53002a228c39f40138e7e16fc52e80af01960f741c1801313d9015606f83bd01c9013e0238163002d011e03880bc807b007c0018029028900c6031802d003e31e2015c5df00590096068803f24ba10b4048845b004a33ac0b18d7a804b1e0c0589257085a024492e85f50195006e18280308033006400d85f5004700340a2401b801e108401981148033007c00d8023002a001400c90dd2052045405d8a7d024200cc00ec27d0039006600d80230032005200dc01f0036034c08380b321b9006e01685f5001a0094759801b0115009618080251b22469c027845d1d51008e2fa802d00ea1ac4045800d003704846e0802d028e013c18b400d8052018c006800f004600b400d80fe8047038c031800f005a482c19a88270d5d006e1ad835f00220f0200cc0270166228c015400d8036038c0068783085a02a2006c54501c6006c006902501524b9c011841d0725003601e801b005200143c488a9001a162c00c84e901f21c6c05d83c3209209fc042403d8036098c3c487e88037006c01e854509c6006c01e89310052018c0168c79008e19ec191404780c6432a01ec43b0f0603d200dc0e3007a006c3c1842d0fcd006e058803d002a00a42df8047002a0e741e480e5003608d416e80548037030408b801b2202034a02ac0631e5e29e2023c0c10052018c29680471bb229e401184710e1a006c56680d2808f005421c8b0d046a0d3c084403d81c6005403189310b3216fc023803d01b9011e01181b3006601fc0a0402981260154014800f0a8a138c00f80330282003c03180a7008e05f401e407fa5ce10742564047803e038c02380230066050400780a70f12030c23884ac8053015400f80a7012614ac35484bf010e1c5426c84e30a8a1e2433c8063005a2d54191824b079e00a403f809514ce036c4cd40959d523acc44f8eae810f007c02a8093073a14ac09880e5015e02540788087156603a455b409581ca02bc07187090122008c214870d012a032404e8aaf148e031c0f24095815e11ac8f285f31489015604a878301ea02543c18063003e029c00780e30156374c02a82fd1bb102ae04a8023002a16fc08791c5005502560498095002a0014071800f008a1f9c216882f07861b340554095812a038c0484095885a0254274400f801e009a04ac52b09b2) (ReplayFast.packedGroup 5 0x2c0758473248e0122005cf55248e006a002c0050296001400a80130706006c001801900da00b4057802f03da2d143d38773000200cc266800d006d0016002802700c616f42df8b0d0012011c3c482cb01e50016121802500da4e44001826504de00b400c8d75002e007402b84cd24ce1ecc3d880210ed60b2c00280910b7e0d9418484290456002a012c0630b7a16fc586801b21a20092010c02102c60072002c0050e8500c611a80308067001412d402d800a3aa2011c0051d9900860028e0c803b0014689401b800a3a9200cc0051d65005e0028e90801700147554009809e012a002c06300120004009800b0012001401f820f010a0534047804c801700240008013002e001401f820f04a6002c00182cb0cfa33ec036845d0ee9005e002820f002e00b4009800b00060b2c039806d08ba299a00bc0090001002e0018005007e083c1b682530e7900261218005041e004c004806d0016409402d8019002e25c425f80a70a8a048a00bc01705ce1f6a00bc0051f160bcc7c1400b8016090c009800900da005c02d89310033001401f801905c218940b480198b0e00fc107854501e5002e00480130072002a00bc013000a083c04d804500ea25c403184bf01ee34b400b40098026090c002820f003201b4001808b0012026403e803312e2166c041401981620224036820f00060e840098243000a00fc11390310ece1edc00c82650036064c33e80eb003a499c8c78f24803b00140d0401b802601b40018005007e083c00d877508ba33ea00dc24300260224036801b0006006401981b3003a11744b884bf225e329200ec20f0742001400e837901d6116c177864701ba10a47f9401d800a06a200dc0b100260224002820f000601ec222805d05de02346be4019800a083c03c802c802f0014107803500d2117403a400b8016001401f801705f2340a005c2e105da012a004c00506020162002c06d000a000c00280890026006c10780090016006400a82cb00c1006601f820f014a17d4129805080170004004c0050112004c005801b041e090c132800902420b2c00c801d20e6020c021803309b9007600d820f000a0224009824304ca0024165801902420d749d0805e8013083c1d08013007e00ec05280532062014405b88930ecd001601f8021041e006c009800b007e09c411680050ee22cc40208008800b015413187cb024200cc002801c8017006c01f820f0046004c01e801500ca002c00185f500ce0002032c03d002a004c011801b00060a9c021c03f041e010c1808f690ea225c2021c03f041e020201ec0130046022400d820f007a12fc00580030086048406c89cf00c3)) (q (ReplayFast.packedGroup 2 0x4e8c55f80290da64ef2005c00d0012004c55c8ab7003e0d3c9d180e5005204cc0018631009602f4165800b248e03ac024400d800a0d7c2a24009815e018c004800f00550026002801300c616fc006803105ba005c3c482dd0011005e05785df0045003605785bf10c6004c55b8635069e011c05e80090596) (q (ReplayFast.packedGroup 1 0xc0038001001201dc00a9391003900260018138800b001400880008007001400680090026002c07d93a3000600a2005c0050016003400480130a26) (ReplayFast.packedGroup 0 0x2049400680048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29697 : (runProg 6 (evenMask 217) (s29697,get4 s29697 0) p29697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h12 h22 h38 h44 h76 h86 h88 h90 h100 h102 h108 h110 h112 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,Z7753,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5206 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6174,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2855 u120 120),Z7020,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z179,(R Z4238 u112 112),Z179,Z179⟩,⟨Z1065,(R (R Z5366 u22 22) u86 86),Z1065,Z1065⟩,⟨Z2027,Z6424,Z2027,Z2027⟩,⟨Z3101,Z7145,Z3101,Z3101⟩⟩,⟨⟨Z390,(R Z4640 u120 120),Z390,Z390⟩,⟨Z1306,(R (R Z5529 u90 90) u120 120),Z1306,Z1306⟩,⟨Z2241,(R Z6734 u88 88),Z2241,Z2241⟩,⟨(R u63 Z3265 63),(R Z7311 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z669,Z4852,Z669,Z669⟩,⟨Z1478,Z5964,Z1478,Z1478⟩,⟨(R u49 Z2550 49),Z6890,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3553,Z7567,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R Z5289 u120 120),Z922,Z922⟩,⟨(R u100 Z1800 100),Z6230,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2946 113),Z7052,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4298 u22 22) u86 86) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),(R (R Z5401 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2083,Z6490,Z2083,Z2083⟩,⟨(R u127 Z3164 127),Z7200,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4696 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R Z5571 u90 90),Z1376,Z1376⟩,⟨(R u110 Z2327 110),Z6763,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3320,Z7370,Z3320,Z3320⟩⟩,⟨⟨(R u110 Z707 110),(R Z4901 u120 120),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1503,Z6028,Z1503,Z1503⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6911,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3613,Z7606,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3994 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R (R Z5320 u22 22) u86 86),Z969,Z969⟩,⟨(R Z1918 u102 102),Z6298,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2990,(R Z7094 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z300,(R (R Z4406 u90 90) u112 112),Z300,Z300⟩,⟨Z1236,(R Z5418 u90 90),Z1236,Z1236⟩,⟨(R u44 Z2138 44),Z6562,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u110 Z3211 110),Z7226,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4770 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u12 Z1400 12),Z5736,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6806,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3420,(R Z7492 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),(R Z5088 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6072,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z6958 u88 88),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,⟨Z3649,Z7658,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4168,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1000 116),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z6368 u88 88),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u63 Z3025 63),Z7117,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4466,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1290,Z5486,Z1290,Z1290⟩,⟨(R u110 Z2179 110),Z6670,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u63 Z3247 63),Z7255,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4799 u90 90),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5853 u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2529 113),Z6833,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,(R Z7523 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z758,(R Z5168 u112 112),Z758,Z758⟩,⟨Z1627,Z6122,Z1627,Z1627⟩,⟨(R Z2775 u22 22),Z6984,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3729,Z7706,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,Z7774,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5222 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6186,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2882 u52 52),Z7036,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R Z188 u76 76),(R (R (R Z4260 u22 22) u86 86) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1074 u86 86),(R (R (R Z5370 u22 22) u86 86) u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z2032 38),Z6448,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u116 Z3112 116),Z7156,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z401,(R Z4658 u112 112),Z401,Z401⟩,⟨Z1341,(R Z5537 u90 90),Z1341,Z1341⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6738,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u63 Z3269 63),Z7321,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z688,Z4857,Z688,Z688⟩,⟨Z1482,(R Z5976 u88 88),Z1482,Z1482⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6894,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3572,Z7577,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z940,Z5296,Z940,Z940⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6246,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u113 Z2955 113),Z7058,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z244,(R (R Z4306 u22 22) u86 86),Z244,Z244⟩,⟨Z1187,(R (R (R Z5405 u22 22) u86 86) u120 120),Z1187,Z1187⟩,⟨Z2110,Z6500,Z2110,Z2110⟩,⟨Z3177,(R Z7205 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4712 u112 112) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,(R (R (R Z5581 u90 90) u112 112) u120 120),Z1387,Z1387⟩,⟨Z2347,Z6768,Z2347,Z2347⟩,⟨Z3352,(R Z7400 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z711,(R (R Z5073 u22 22) u86 86),Z711,Z711⟩,⟨Z1510,Z6036,Z1510,Z1510⟩,⟨(R u113 Z2632 113),Z6919,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,Z7632,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4018,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,(R (R (R Z5324 u22 22) u86 86) u120 120),Z973,Z973⟩,⟨Z1923,Z6316,Z1923,Z1923⟩,⟨Z2997,Z7098,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z309 15),Z4426,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1259,(R (R Z5428 u90 90) u120 120),Z1259,Z1259⟩,⟨Z2145,Z6576,Z2145,Z2145⟩,⟨(R u110 Z3217 110),Z7231,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4784 u22 22) u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u12 Z1406 12),(R (R Z5747 u112 112) u120 120),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6817,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3451,(R Z7501 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z745 79),(R Z5104 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6096,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2727 113),Z6965,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3680,Z7672,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4182,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1010,(R (R Z5346 u22 22) u86 86),Z1010,Z1010⟩,⟨Z1990,(R Z6380 u88 88),Z1990,Z1990⟩,⟨(R u127 Z3050 127),Z7121,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z360,(R Z4502 u120 120),Z360,Z360⟩,⟨Z1294,Z5497,Z1294,Z1294⟩,⟨(R Z2186 u108 108),Z6714,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3251 127),Z7264,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4807,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R Z1445 u76 76),(R Z5860 u120 120),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2533 113),Z6841,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,(R Z7530 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5187 u112 112) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1631,Z6130,Z1631,Z1631⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6993,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,⟨Z3737,Z7722,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,Z7806,(R u65 Z22 65)⟩,⟨(R Z885 u22 22),(R (R Z5231 u90 90) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1763 u102 102),Z6194,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2912,Z7041,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4268 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1141,(R (R Z5391 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2039,Z6456,Z2039,Z2039⟩,⟨(R u63 Z3128 63),(R Z7174 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4676,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1356,(R Z5541 u90 90),Z1356,Z1356⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6748,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u63 Z3273 63),Z7332,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4886 u120 120),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1492,Z5984,Z1492,Z1492⟩,⟨(R u113 Z2574 113),(R Z6903 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3578,Z7588,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z950,(R (R Z5307 u112 112) u120 120),Z950,Z950⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6256,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2965,Z7081,Z2965,Z2965⟩⟩,⟨⟨Z275,Z4348,Z275,Z275⟩,⟨Z1191,(R (R (R Z5409 u22 22) u86 86) u120 120),Z1191,Z1191⟩,⟨Z2119,Z6536,Z2119,Z2119⟩,⟨Z3195,(R Z7213 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z459,(R Z4720 u112 112),Z459,Z459⟩,⟨Z1392,(R Z5660 u120 120),Z1392,Z1392⟩,⟨(R u110 Z2393 110),Z6778,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨Z3375,Z7416,Z3375,Z3375⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z5077 u22 22) u86 86),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1519,Z6050,Z1519,Z1519⟩,⟨(R u113 Z2636 113),(R Z6932 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,Z7642,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4038 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z981,(R (R (R Z5328 u22 22) u86 86) u90 90),Z981,Z981⟩,⟨(R u38 Z1930 38),(R Z6354 u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3008,Z7106,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z328 79),Z4444,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1277,Z5441,Z1277,Z1277⟩,⟨(R u44 Z2152 44),Z6604,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3221,Z7238,Z3221,Z3221⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4791 u22 22) u86 86),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u12 Z1411 12),(R Z5824 u112 112),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u49 Z2511 49),Z6822,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3456,(R Z7505 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z749 79),Z5127,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6104,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2738 113),Z6973,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3686,Z7688,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4191 u22 22) u86 86),Z141,Z141⟩,⟨(R Z1017 u88 88),(R (R Z5352 u22 22) u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2004,Z6402,Z2004,Z2004⟩,⟨(R u127 Z3061 127),Z7128,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z372,(R Z4538 u112 112),Z372,Z372⟩,⟨Z1298,(R Z5506 u120 120),Z1298,Z1298⟩,⟨(R u44 Z2198 44),Z6720,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3255 127),Z7276,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4815 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1454,Z5887,Z1454,Z1454⟩,⟨(R u113 Z2537 113),Z6861,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,(R Z7544 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5196 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1654 u88 88),Z6140,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 Z2814 63),Z7000,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3758,Z7739,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,Z7842,(R u65 Z26 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z5262,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R Z1788 u36 36),Z6208,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2930 49),Z7045,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4288 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1168,(R (R Z5397 u22 22) u86 86),Z1168,Z1168⟩,⟨(R u38 Z2046 38),Z6468,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3153 127),Z7181,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4684 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1369,(R (R Z5563 u90 90) u120 120),Z1369,Z1369⟩,⟨(R Z2317 u46 46),Z6753,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3297 127),Z7352,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z703,Z4893,Z703,Z703⟩,⟨Z1497,Z5996,Z1497,Z1497⟩,⟨Z2594,Z6907,Z2594,Z2594⟩,⟨Z3593,Z7595,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z964,(R (R Z5314 u22 22) u86 86),Z964,Z964⟩,⟨Z1897,Z6288,Z1897,Z1897⟩,⟨Z2984,(R Z7085 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4394 u90 90),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1201,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1201,Z1201⟩,⟨Z2131,Z6544,Z2131,Z2131⟩,⟨(R Z3201 u46 46),Z7217,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z478,Z4732,Z478,Z478⟩,⟨Z1396,(R Z5729 u120 120),Z1396,Z1396⟩,⟨(R (R u110 (R Z2398 u102 102) 110) u112 112),(R Z6796 u88 88),(R (R u110 (R Z2398 u102 102) 110) u112 112),(R (R u110 (R Z2398 u102 102) 110) u112 112)⟩,⟨Z3399,Z7446,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1530,Z6060,Z1530,Z1530⟩,⟨(R u116 (R u100 Z2687 100) 116),(R Z6949 u88 88),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3641,Z7646,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4128 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z995 u52 52),(R (R (R Z5334 u22 22) u86 86) u90 90),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u38 Z1937 38),(R Z6359 u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z3015 u90 90),Z7110,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4456 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),(R Z5460 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u110 Z2169 110),Z6632,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u63 Z3232 63),Z7247,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4795 u22 22) u86 86) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1425,(R Z5835 u120 120),Z1425,Z1425⟩,⟨(R u113 Z2525 113),Z6829,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3463,(R Z7515 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z753 79),Z5143,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6114 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),Z6980,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3703,Z7695,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4206,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1046 u22 22),(R (R (R Z5360 u22 22) u86 86) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2015,Z6410,Z2015,Z2015⟩,⟨Z3071,Z7135,Z3071,Z3071⟩⟩,⟨⟨Z379,Z4628,Z379,Z379⟩,⟨Z1302,(R (R Z5518 u90 90) u120 120),Z1302,Z1302⟩,⟨(R Z2236 u108 108),Z6729,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3259 127),(R Z7307 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4827,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1467,Z5956,Z1467,Z1467⟩,⟨(R u49 Z2546 49),Z6884,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3522,(R Z7551 u88 88),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5202 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1659,Z6166,Z1659,Z1659⟩,⟨(R u127 Z2847 127),Z7009,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3762,Z7746,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,Z7757,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5207 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6178 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2875,Z7021,Z2875,Z2875⟩⟩,⟨⟨(R u100 Z180 100),(R Z4240 u112 112),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1070 u86 86),(R (R Z5367 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2028,Z6428,Z2028,Z2028⟩,⟨(R u116 Z3106 116),Z7146,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z392,Z4644,Z392,Z392⟩,⟨Z1307,(R Z5531 u90 90),Z1307,Z1307⟩,⟨(R u44 Z2243 44),Z6735,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3266 63),(R Z7313 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z671,Z4853,Z671,Z671⟩,⟨Z1479,Z5966,Z1479,Z1479⟩,⟨(R u49 Z2551 49),Z6891,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3555,Z7568,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,Z5292,Z934,Z934⟩,⟨Z1817,Z6232,Z1817,Z1817⟩,⟨(R u113 Z2947 113),(R Z7054 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4300 u22 22) u86 86) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R (R Z5402 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2104,Z6492,Z2104,Z2104⟩,⟨(R u127 Z3165 127),(R Z7202 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4698 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1377,(R Z5572 u90 90),Z1377,Z1377⟩,⟨(R u110 Z2328 110),(R Z6765 u88 88),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3324,Z7381,Z3324,Z3324⟩⟩,⟨⟨Z708,(R Z4902 u120 120),Z708,Z708⟩,⟨Z1504,Z6030,Z1504,Z1504⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6915,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3614,Z7611,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3998,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z970,(R (R Z5321 u22 22) u86 86),Z970,Z970⟩,⟨(R Z1919 u102 102),Z6302,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2991,Z7095,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4408 u90 90) u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1247,(R Z5419 u90 90),Z1247,Z1247⟩,⟨(R u44 Z2139 44),Z6564,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3212,Z7227,Z3212,Z3212⟩⟩,⟨⟨(R Z507 u76 76),Z4778,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1402 12),(R Z5739 u112 112),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6808,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3433,(R Z7494 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z742 79),(R Z5098 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1549 u90 90),Z6076,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2700,Z6959,Z2700,Z2700⟩,⟨Z3651,Z7660,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4176 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,(R (R (R Z5339 u22 22) u86 86) u90 90),Z1004,Z1004⟩,⟨Z1977,(R Z6370 u88 88),Z1977,Z1977⟩,⟨(R u63 Z3037 63),Z7118,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,Z4492,Z353,Z353⟩,⟨Z1291,(R Z5491 u120 120),Z1291,Z1291⟩,⟨(R u110 Z2180 110),Z6672,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u127 Z3248 127),Z7256,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4800,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R Z1442 u90 90),(R (R Z5857 u112 112) u120 120),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2530 113),Z6837,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,(R Z7524 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z5169 u120 120),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1628,Z6124,Z1628,Z1628⟩,⟨(R (R Z2800 u102 102) u120 120),Z6986,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3730,Z7710,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,Z7775,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5223 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1712,Z6188,Z1712,Z1712⟩,⟨Z2883,Z7037,Z2883,Z2883⟩⟩,⟨⟨Z194,(R (R Z4262 u22 22) u86 86),Z194,Z194⟩,⟨Z1075,(R (R Z5371 u22 22) u86 86),Z1075,Z1075⟩,⟨(R u38 Z2033 38),Z6450,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u116 Z3115 116),Z7157,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4660 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1343,(R (R Z5538 u90 90) u112 112),Z1343,Z1343⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6741,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u63 Z3270 63),Z7322,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z692,(R Z4879 u112 112),Z692,Z692⟩,⟨Z1483,Z5978,Z1483,Z1483⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6895,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3574,Z7578,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R Z5299 u112 112),Z941,Z941⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6248,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u113 Z2956 113),Z7067,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,(R (R Z4308 u22 22) u86 86),Z247,Z247⟩,⟨Z1188,(R (R Z5406 u22 22) u86 86),Z1188,Z1188⟩,⟨Z2112,Z6508,Z2112,Z2112⟩,⟨Z3184,(R Z7206 u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z450 65),(R Z4714 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,(R Z5605 u120 120),Z1388,Z1388⟩,⟨(R u110 Z2380 110),Z6769,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3353,(R Z7404 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u110 Z712 110),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1512,Z6040,Z1512,Z1512⟩,⟨(R u113 Z2633 113),Z6922,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,Z7633,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4028,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z975,(R (R Z5325 u22 22) u86 86),Z975,Z975⟩,⟨(R u38 Z1925 38),Z6328,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3002,Z7100,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z315 15),Z4428,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1260,(R Z5430 u90 90),Z1260,Z1260⟩,⟨Z2146,Z6580,Z2146,Z2146⟩,⟨Z3218,Z7232,Z3218,Z3218⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4785 u22 22) u86 86) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1407,(R Z5748 u112 112),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6818,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,(R Z7502 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5111 u90 90) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1553,Z6098,Z1553,Z1553⟩,⟨(R u113 Z2731 113),Z6969,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3682,Z7676,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4184,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u116 Z1011 116),(R (R (R Z5348 u22 22) u86 86) u112 112),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1998,(R Z6394 u88 88),Z1998,Z1998⟩,⟨(R u127 Z3051 127),Z7122,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z365,Z4506,Z365,Z365⟩,⟨Z1295,(R (R Z5503 u112 112) u120 120),Z1295,Z1295⟩,⟨Z2189,(R Z6717 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3252 127),Z7265,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u12 Z586 12),(R Z4809 u112 112),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5869 u112 112) u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2534 113),Z6842,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,(R Z7532 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5193 u22 22) u86 86),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1644,Z6132,Z1644,Z1644⟩,⟨(R (R Z2804 u86 86) u102 102),Z6994,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3739,Z7733,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,Z7807,(R u65 Z23 65)⟩,⟨(R Z887 u22 22),(R (R Z5232 u90 90) u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1765,Z6196,Z1765,Z1765⟩,⟨(R u49 Z2920 49),Z7042,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4270 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1142,(R (R (R Z5393 u22 22) u86 86) u112 112),Z1142,Z1142⟩,⟨Z2040,Z6458,Z2040,Z2040⟩,⟨(R u63 Z3140 63),Z7176,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,(R Z4678 u112 112),Z406,Z406⟩,⟨Z1362,(R Z5559 u90 90),Z1362,Z1362⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6750 u88 88),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u63 Z3274 63),Z7336,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z696 u46 46),(R Z4890 u112 112),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1494,Z5988,Z1494,Z1494⟩,⟨(R u113 Z2575 113),Z6904,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3579,Z7589,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z951,(R Z5308 u112 112),Z951,Z951⟩,⟨(R (R u100 Z1866 100) u108 108),Z6260,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2977,(R Z7082 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z284,(R Z4356 u112 112),Z284,Z284⟩,⟨Z1192,(R (R Z5410 u22 22) u86 86),Z1192,Z1192⟩,⟨Z2121,Z6538,Z2121,Z2121⟩,⟨(R Z3198 u46 46),(R Z7214 u88 88),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4722 u120 120),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1393,Z5662,Z1393,Z1393⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),(R Z6793 u88 88),(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,⟨Z3392,Z7422,Z3392,Z3392⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z5080 u22 22) u86 86),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1522 u22 22),Z6052,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z6946 u88 88),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3633,Z7643,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z87,Z4042,Z87,Z87⟩,⟨Z982,(R (R (R Z5329 u22 22) u86 86) u90 90),Z982,Z982⟩,⟨(R u38 Z1931 38),(R Z6355 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3012,Z7107,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z331 79),Z4446,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1280,Z5456,Z1280,Z1280⟩,⟨Z2156,Z6608,Z2156,Z2156⟩,⟨(R u110 Z3222 110),Z7240,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4792 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1412,(R Z5825 u120 120),Z1412,Z1412⟩,⟨(R u49 Z2515 49),Z6823,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,(R Z7510 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z750 79),(R Z5135 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6106,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2739 113),Z6974,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3688,Z7689,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4192 u22 22) u86 86),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1023,(R (R Z5355 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2006,Z6404,Z2006,Z2006⟩,⟨(R u127 Z3062 127),Z7129,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z376,(R Z4542 u120 120),Z376,Z376⟩,⟨Z1299,(R Z5509 u90 90),Z1299,Z1299⟩,⟨Z2229,Z6721,Z2229,Z2229⟩,⟨(R u127 Z3256 127),Z7277,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4819 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1464,Z5890,Z1464,Z1464⟩,⟨(R u113 Z2538 113),Z6867,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3510,(R Z7545 u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5197 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1655,Z6144,Z1655,Z1655⟩,⟨(R u63 Z2815 63),Z7001,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3759,Z7740,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z914 u90 90),(R Z5264 u112 112),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1789 u36 36),Z6210,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2932 49),Z7046,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4290 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1171,(R (R Z5398 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2050,Z6470,Z2050,Z2050⟩,⟨(R u127 Z3154 127),Z7186,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4686,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,(R Z5566 u90 90),Z1370,Z1370⟩,⟨(R Z2318 u46 46),Z6754,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7355,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z4898 u112 112) u120 120),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1499,Z6008,Z1499,Z1499⟩,⟨(R u49 Z2606 49),Z6908,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3595,Z7596,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3978,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z965,(R (R Z5315 u22 22) u86 86),Z965,Z965⟩,⟨Z1911,Z6290,Z1911,Z1911⟩,⟨Z2986,(R Z7087 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4396 u90 90),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1202,(R (R (R Z5415 u22 22) u86 86) u120 120),Z1202,Z1202⟩,⟨Z2134,Z6545,Z2134,Z2134⟩,⟨(R Z3202 u46 46),Z7218,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z484,(R (R Z4752 u22 22) u86 86),Z484,Z484⟩,⟨(R u12 Z1397 12),Z5732,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R u110 (R Z2400 u102 102) 110) u112 112),(R Z6799 u88 88),(R (R u110 (R Z2400 u102 102) 110) u112 112),(R (R u110 (R Z2400 u102 102) 110) u112 112)⟩,⟨Z3412,(R Z7489 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1536,Z6062,Z1536,Z1536⟩,⟨(R u116 Z2688 116),(R Z6951 u88 88),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3642,Z7650,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4136 u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z996 u52 52),(R (R (R Z5335 u22 22) u86 86) u90 90),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u38 Z1940 38),(R Z6360 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z3016 u90 90),Z7111,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4458 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),Z5462,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2170,Z6648,Z2170,Z2170⟩,⟨(R u63 Z3234 63),Z7249,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4796 u22 22) u86 86) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1427,(R Z5839 u112 112),Z1427,Z1427⟩,⟨(R u113 Z2526 113),Z6830,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R Z7520 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),(R Z5144 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6116 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2750,Z6981,Z2750,Z2750⟩,⟨Z3704,Z7696,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z173,Z4226,Z173,Z173⟩,⟨(R Z1048 u22 22),(R (R Z5361 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2019,Z6412,Z2019,Z2019⟩,⟨(R u44 Z3087 44),Z7136,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z380,(R Z4634 u112 112),Z380,Z380⟩,⟨Z1303,(R Z5519 u90 90),Z1303,Z1303⟩,⟨(R Z2237 u108 108),Z6730,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3260 127),(R Z7308 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4835 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1469,Z5958,Z1469,Z1469⟩,⟨(R u49 Z2547 49),(R Z6887 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3524,(R Z7555 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5203 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6168,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2849 127),Z7010,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3763,Z7747,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,Z7758,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5209,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6182,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2880 u52 52),Z7025,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4254 u22 22) u86 86),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1071 u86 86),(R (R Z5368 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2029,Z6446,Z2029,Z2029⟩,⟨(R u116 Z3108 116),Z7150,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z394,Z4652,Z394,Z394⟩,⟨Z1308,(R Z5534 u90 90),Z1308,Z1308⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6736,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u63 Z3267 63),(R Z7318 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z679,(R Z4855 u112 112),Z679,Z679⟩,⟨Z1480,Z5968,Z1480,Z1480⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6892,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3559,Z7571,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R Z5294 u112 112),Z935,Z935⟩,⟨(R u100 Z1845 100),(R Z6238 u88 88),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2952 113),Z7056,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4302 u22 22) u86 86) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),(R (R Z5403 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2107,Z6494,Z2107,Z2107⟩,⟨(R u127 Z3166 127),(R Z7203 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4704,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R (R Z5573 u90 90) u112 112),Z1381,Z1381⟩,⟨(R u110 Z2329 110),Z6766,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3327,Z7397,Z3327,Z3327⟩⟩,⟨⟨Z709,(R (R Z5057 u22 22) u86 86),Z709,Z709⟩,⟨Z1506,Z6032,Z1506,Z1506⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6916,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3615,Z7617,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,(R (R Z5322 u22 22) u86 86),Z971,Z971⟩,⟨(R Z1920 u102 102),Z6304,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2992,Z7096,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4410 u90 90) u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1248,(R Z5420 u90 90),Z1248,Z1248⟩,⟨(R u44 Z2140 44),Z6566,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u110 Z3213 110),Z7228,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4780 u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u12 Z1404 12),(R Z5740 u120 120),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6811,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3434,(R Z7499 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z743 79),Z5100,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1550 u86 86),Z6078,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2707 49),Z6961,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,Z7665,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4178 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 Z1005 116),(R (R Z5341 u22 22) u86 86),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1978,(R Z6374 u88 88),Z1978,Z1978⟩,⟨(R u127 Z3045 127),Z7119,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z356,(R Z4498 u112 112),Z356,Z356⟩,⟨Z1292,(R Z5495 u112 112),Z1292,Z1292⟩,⟨(R u110 Z2181 110),Z6712,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u127 Z3249 127),Z7257,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4802,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5858 u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2531 113),Z6838,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3493,(R Z7525 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z760 15),(R Z5174 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1629,Z6126,Z1629,Z1629⟩,⟨(R (R Z2801 u86 86) u120 120),Z6990,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3733,Z7716,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,Z7786,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5224 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1736 u36 36),Z6190,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2884 u52 52),(R Z7039 u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4264 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R (R Z5372 u22 22) u86 86),Z1129,Z1129⟩,⟨(R u38 Z2034 38),Z6452,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z3120 u108 108),Z7162,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z403 u88 88),Z4668,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1345,(R (R Z5539 u90 90) u120 120),Z1345,Z1345⟩,⟨(R u44 Z2254 44),Z6742,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3271 63),Z7324,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4880 u120 120),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1490,Z5980,Z1490,Z1490⟩,⟨(R u113 Z2572 113),Z6899,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3575,Z7581,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z948,Z5301,Z948,Z948⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6252,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u113 Z2958 113),Z7070,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4310 u22 22) u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1189,(R (R Z5407 u22 22) u86 86),Z1189,Z1189⟩,⟨Z2113,Z6512,Z2113,Z2113⟩,⟨Z3186,(R Z7208 u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z452 65),(R Z4716 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,Z5606,Z1389,Z1389⟩,⟨(R u110 Z2381 110),Z6772,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3357,Z7412,Z3357,Z3357⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z5075 u22 22) u86 86),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1513,Z6042,Z1513,Z1513⟩,⟨(R u113 Z2634 113),Z6925,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,Z7636,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4034 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z976,(R (R Z5326 u22 22) u86 86),Z976,Z976⟩,⟨(R u38 Z1927 38),(R Z6350 u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z3003,Z7101,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z318 15),Z4438,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1273,Z5432,Z1273,Z1273⟩,⟨(R u44 Z2150 44),Z6596,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u110 Z3219 110),Z7236,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨Z512,(R (R Z4787 u22 22) u86 86),Z512,Z512⟩,⟨(R u12 Z1408 12),(R Z5750 u120 120),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R Z2478 u46 46),Z6819,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3454,(R Z7503 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5112 u90 90) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6100,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2732 113),Z6970,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3683,Z7677,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4189 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1012 116),(R (R (R Z5349 u22 22) u86 86) u120 120),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2001,(R Z6398 u88 88),Z2001,Z2001⟩,⟨(R u127 Z3056 127),Z7126,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z366,Z4526,Z366,Z366⟩,⟨Z1296,(R Z5504 u112 112),Z1296,Z1296⟩,⟨(R u44 Z2191 44),Z6718,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3253 127),Z7266,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,Z4811,Z618,Z618⟩,⟨Z1447,(R (R Z5870 u112 112) u120 120),Z1447,Z1447⟩,⟨(R u113 Z2535 113),Z6846,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3500,(R Z7537 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R (R Z5194 u22 22) u86 86) u90 90),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1645,Z6134,Z1645,Z1645⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6995,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,⟨Z3741,Z7734,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,Z7817,(R u65 Z24 65)⟩,⟨Z888,(R Z5244 u120 120),Z888,Z888⟩,⟨(R Z1786 u36 36),Z6200,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2921 49),Z7043,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4272 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1154,(R (R (R Z5394 u22 22) u86 86) u120 120),Z1154,Z1154⟩,⟨(R u38 Z2044 38),Z6460,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3151 127),Z7177,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4680 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,(R Z5560 u90 90),Z1364,Z1364⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6751,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3291 127),Z7341,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4891 u120 120),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1495,Z5990,Z1495,Z1495⟩,⟨(R u113 Z2576 113),Z6905,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3589,Z7590,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,(R Z5309 u112 112),Z960,Z960⟩,⟨Z1871,Z6264,Z1871,Z1871⟩,⟨Z2978,(R Z7083 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z294 u86 86),Z4364,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1199,(R (R (R (R Z5412 u22 22) u86 86) u112 112) u120 120),Z1199,Z1199⟩,⟨Z2122,Z6540,Z2122,Z2122⟩,⟨Z3199,Z7215,Z3199,Z3199⟩⟩,⟨⟨(R u12 Z472 12),(R Z4724 u120 120),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1394,Z5726,Z1394,Z1394⟩,⟨(R (R u110 (R Z2396 u102 102) 110) u112 112),(R Z6794 u88 88),(R (R u110 (R Z2396 u102 102) 110) u112 112),(R (R u110 (R Z2396 u102 102) 110) u112 112)⟩,⟨Z3395,Z7423,Z3395,Z3395⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z5081 u22 22) u86 86),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1525 u22 22),Z6054,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u116 Z2682 116),(R Z6947 u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3637,Z7644,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z4124,Z88,Z88⟩,⟨Z984,(R (R (R Z5332 u22 22) u86 86) u90 90),Z984,Z984⟩,⟨(R u38 Z1934 38),(R Z6356 u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z3013 u90 90),Z7108,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4448,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1282 u90 90),Z5457,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u110 Z2167 110),Z6624,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u110 Z3223 110),Z7241,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4793 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u12 Z1413 12),(R (R Z5832 u112 112) u120 120),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u49 Z2518 49),Z6827,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3460,(R Z7511 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z751 79),Z5137,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6108,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2743 113),Z6975,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3697,Z7690,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z153,(R Z4198 u90 90),Z153,Z153⟩,⟨Z1037,(R (R Z5356 u22 22) u86 86),Z1037,Z1037⟩,⟨Z2007,Z6406,Z2007,Z2007⟩,⟨(R u127 Z3063 127),Z7130,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z377,Z4546,Z377,Z377⟩,⟨Z1300,(R Z5510 u90 90),Z1300,Z1300⟩,⟨Z2230,Z6723,Z2230,Z2230⟩,⟨(R u127 Z3257 127),Z7282,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4822 u90 90) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1465,Z5902,Z1465,Z1465⟩,⟨(R u113 Z2540 113),Z6873,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3512,(R Z7546 u88 88),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5200 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1656 u88 88),Z6146,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2826 63),Z7007,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3760,Z7741,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5265 u120 120),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u100 Z1796 100),Z6212,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2940 113),Z7047,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4292 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1174,(R (R (R Z5399 u22 22) u86 86) u112 112),Z1174,Z1174⟩,⟨(R u100 Z2063 100),Z6472,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3162 127),Z7191,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4688,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R (R Z5568 u90 90) u112 112),Z1371,Z1371⟩,⟨(R Z2319 u46 46),Z6757,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3317,Z7360,Z3317,Z3317⟩⟩,⟨⟨Z705,(R Z4899 u112 112),Z705,Z705⟩,⟨Z1500,Z6024,Z1500,Z1500⟩,⟨(R u49 Z2608 49),Z6909,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3596,Z7597,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3986 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z966,(R (R Z5316 u22 22) u86 86),Z966,Z966⟩,⟨Z1913,Z6292,Z1913,Z1913⟩,⟨Z2988,(R Z7088 u88 88),Z2988,Z2988⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4400 u90 90),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1203 u22 22),(R (R (R Z5416 u22 22) u86 86) u120 120),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2135,Z6546,Z2135,Z2135⟩,⟨(R Z3203 u46 46),Z7220,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z492,Z4761,Z492,Z492⟩,⟨Z1398,(R Z5734 u112 112),Z1398,Z1398⟩,⟨Z2401,(R Z6804 u88 88),Z2401,Z2401⟩,⟨Z3417,(R Z7490 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5086 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1542,Z6064,Z1542,Z1542⟩,⟨(R u116 (R u100 Z2689 100) 116),(R Z6952 u88 88),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3644,Z7651,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z998,(R (R (R (R Z5336 u22 22) u86 86) u90 90) u112 112),Z998,Z998⟩,⟨(R u38 Z1943 38),(R Z6362 u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z3017 u90 90),Z7112,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),Z4462,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1287,(R Z5484 u112 112),Z1287,Z1287⟩,⟨Z2171,Z6652,Z2171,Z2171⟩,⟨(R u63 Z3237 63),Z7250,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4797 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1429,(R Z5840 u120 120),Z1429,Z1429⟩,⟨(R u113 Z2527 113),Z6831,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,(R Z7521 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z755 79),(R Z5145 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1606,Z6118,Z1606,Z1606⟩,⟨Z2753,Z6982,Z2753,Z2753⟩,⟨Z3706,Z7697,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4230,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1063,(R (R Z5362 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2024,Z6416,Z2024,Z2024⟩,⟨(R Z3093 u52 52),Z7137,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z383,(R Z4636 u112 112),Z383,Z383⟩,⟨Z1304,(R Z5521 u90 90),Z1304,Z1304⟩,⟨(R Z2238 u108 108),Z6731,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3261 127),(R Z7309 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4836,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1470,Z5960,Z1470,Z1470⟩,⟨(R u49 Z2548 49),Z6888,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3536,(R Z7556 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z5204 u22 22) u86 86) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6170,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2850 127),Z7014,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3764,Z7748,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,Z7768,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5218 u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6184,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2881 u52 52),Z7026,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z4258 u22 22) u86 86) u90 90),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1072 u86 86),(R (R (R Z5369 u22 22) u86 86) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2030,Z6447,Z2030,Z2030⟩,⟨Z3110,Z7151,Z3110,Z3110⟩⟩,⟨⟨(R Z400 u88 88),Z4656,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1311,(R Z5535 u90 90),Z1311,Z1311⟩,⟨(R u44 Z2248 44),Z6737,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3268 63),(R Z7319 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z683,(R Z4856 u120 120),Z683,Z683⟩,⟨Z1481,(R Z5974 u88 88),Z1481,Z1481⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6893,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3566,Z7576,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z939,(R Z5295 u120 120),Z939,Z939⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6242,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u113 Z2953 113),Z7057,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4304 u22 22) u86 86) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,(R (R (R Z5404 u22 22) u86 86) u112 112),Z1181,Z1181⟩,⟨Z2108,Z6496,Z2108,Z2108⟩,⟨Z3175,(R Z7204 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4710 u112 112) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R (R Z5574 u90 90) u120 120),Z1382,Z1382⟩,⟨(R u110 Z2330 110),Z6767,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3351,(R Z7399 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u110 Z710 110),(R Z5059 u90 90),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1507,Z6034,Z1507,Z1507⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6918 u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3616,Z7622,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4006,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z972,(R (R (R Z5323 u22 22) u86 86) u112 112),Z972,Z972⟩,⟨(R Z1922 u102 102),Z6310,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2994,Z7097,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z308 15),(R Z4420 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1256,(R Z5424 u90 90),Z1256,Z1256⟩,⟨Z2144,Z6568,Z2144,Z2144⟩,⟨Z3216,Z7229,Z3216,Z3216⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4781 u120 120),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1405,Z5741,Z1405,Z1405⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6816,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3437,(R Z7500 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z744 79),(R Z5103 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6080,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2719 49),Z6962,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3672,Z7671,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4180 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1006 116),(R (R Z5345 u22 22) u86 86),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1989,(R Z6378 u88 88),Z1989,Z1989⟩,⟨(R u127 Z3049 127),Z7120,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z359,(R Z4500 u112 112),Z359,Z359⟩,⟨Z1293,(R Z5496 u120 120),Z1293,Z1293⟩,⟨Z2182,Z6713,Z2182,Z2182⟩,⟨(R u127 Z3250 127),Z7259,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4806,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5859 u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2532 113),Z6840,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,(R Z7529 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z761 15),(R Z5175 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1630,Z6128,Z1630,Z1630⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6992,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,⟨Z3735,Z7717,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,Z7801,(R u65 Z21 65)⟩,⟨Z864,(R Z5227 u90 90),Z864,Z864⟩,⟨(R u100 Z1753 100),Z6192,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2885 u52 52),Z7040,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4266 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1130,(R (R Z5390 u22 22) u86 86),Z1130,Z1130⟩,⟨Z2038,Z6454,Z2038,Z2038⟩,⟨(R u63 Z3127 63),Z7172,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4672,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1355,(R Z5540 u90 90),Z1355,Z1355⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6747,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u63 Z3272 63),Z7331,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z694 u46 46),Z4883,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1491,Z5982,Z1491,Z1491⟩,⟨(R u113 Z2573 113),Z6900,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3577,Z7587,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z949,Z5302,Z949,Z949⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6254,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2961,Z7071,Z2961,Z2961⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4312 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1190,(R (R (R Z5408 u22 22) u86 86) u112 112),Z1190,Z1190⟩,⟨Z2115,Z6532,Z2115,Z2115⟩,⟨Z3190,(R Z7209 u88 88),Z3190,Z3190⟩⟩,⟨⟨Z455,(R Z4718 u112 112),Z455,Z455⟩,⟨Z1390,(R Z5650 u120 120),Z1390,Z1390⟩,⟨(R u110 Z2384 110),Z6777,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3359,Z7413,Z3359,Z3359⟩⟩,⟨⟨Z714,(R (R Z5076 u22 22) u86 86),Z714,Z714⟩,⟨Z1516,(R Z6046 u88 88),Z1516,Z1516⟩,⟨(R u113 Z2635 113),Z6930,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,Z7641,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4036 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z978,(R (R (R Z5327 u22 22) u86 86) u90 90),Z978,Z978⟩,⟨(R u38 Z1928 38),(R Z6352 u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z3005,Z7105,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z320 15),Z4442,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,(R Z5440 u120 120),Z1274,Z1274⟩,⟨(R u44 Z2151 44),Z6600,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u110 Z3220 110),Z7237,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4788 u22 22) u86 86),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1410 12),Z5817,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u49 Z2509 49),Z6821,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3455,(R Z7504 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z748 79),(R Z5114 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6102,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2733 113),Z6972,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3684,Z7687,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4190 u22 22) u86 86),Z139,Z139⟩,⟨(R u116 Z1016 116),(R (R Z5350 u22 22) u86 86),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2002,(R Z6400 u88 88),Z2002,Z2002⟩,⟨(R u127 Z3057 127),Z7127,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z369,Z4530,Z369,Z369⟩,⟨Z1297,(R Z5505 u112 112),Z1297,Z1297⟩,⟨(R u44 Z2197 44),Z6719,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3254 127),Z7270,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4813 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1452,Z5874,Z1452,Z1452⟩,⟨(R u113 Z2536 113),Z6847,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3503,(R Z7539 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5195 u22 22) u86 86),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z1653 u88 88),Z6136,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2806,Z6999,Z2806,Z2806⟩,⟨Z3756,Z7735,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,Z7832,(R u65 Z25 65)⟩,⟨(R Z889 u22 22),Z5245,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1787 u36 36),Z6204,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2927 49),Z7044,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4284 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,(R (R Z5395 u22 22) u86 86),Z1167,Z1167⟩,⟨(R u38 Z2045 38),Z6464,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3152 127),Z7178,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4682 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,(R (R Z5562 u90 90) u112 112),Z1366,Z1366⟩,⟨Z2295,Z6752,Z2295,Z2295⟩,⟨(R u127 Z3294 127),Z7343,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z702,Z4892,Z702,Z702⟩,⟨Z1496,Z5992,Z1496,Z1496⟩,⟨(R u113 Z2577 113),Z6906,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3591,Z7591,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,(R (R (R Z5313 u22 22) u86 86) u90 90),Z961,Z961⟩,⟨(R u38 Z1873 38),Z6272,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2981,(R Z7084 u88 88),Z2981,Z2981⟩⟩,⟨⟨(R Z295 u102 102),(R Z4378 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1200,(R (R (R Z5413 u22 22) u86 86) u112 112),Z1200,Z1200⟩,⟨Z2130,Z6542,Z2130,Z2130⟩,⟨(R Z3200 u46 46),Z7216,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u12 Z475 12),Z4730,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1395,(R Z5728 u112 112),Z1395,Z1395⟩,⟨(R (R u110 Z2397 110) u112 112),(R Z6795 u88 88),(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,⟨Z3397,Z7443,Z3397,Z3397⟩⟩,⟨⟨Z718,(R (R Z5082 u22 22) u86 86),Z718,Z718⟩,⟨Z1529,Z6056,Z1529,Z1529⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z6948 u88 88),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3639,Z7645,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4126 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z987,(R (R (R Z5333 u22 22) u86 86) u90 90),Z987,Z987⟩,⟨(R u38 Z1936 38),(R Z6358 u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z3014 u90 90),Z7109,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4454 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1283 u90 90),Z5458,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u110 Z2168 110),Z6628,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3225,Z7246,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4794 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u12 Z1414 12),(R Z5833 u112 112),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u49 Z2524 49),Z6828,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,(R Z7512 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z752 79),Z5141,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6110,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),Z6976,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3699,Z7691,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4202,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1045 u22 22),(R (R (R Z5359 u22 22) u86 86) u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2013,Z6408,Z2013,Z2013⟩,⟨Z3068,Z7131,Z3068,Z3068⟩⟩,⟨⟨Z378,Z4548,Z378,Z378⟩,⟨Z1301,(R Z5514 u90 90),Z1301,Z1301⟩,⟨Z2231,Z6724,Z2231,Z2231⟩,⟨(R u127 Z3258 127),Z7292,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4823 u90 90) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1466,Z5915,Z1466,Z1466⟩,⟨Z2541,Z6883,Z2541,Z2541⟩,⟨Z3517,(R Z7550 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5201 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1657 u88 88),Z6148,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2846 127),Z7008,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3761,Z7742,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z5285,Z917,Z917⟩,⟨(R u100 Z1799 100),Z6228,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2943 113),Z7051,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4296 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z5400 u22 22) u86 86) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z6488,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u127 Z3163 127),Z7195,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4692,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,(R (R Z5569 u90 90) u120 120),Z1375,Z1375⟩,⟨(R u110 Z2326 110),Z6762,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3318,Z7361,Z3318,Z3318⟩⟩,⟨⟨(R u110 Z706 110),(R Z4900 u112 112),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1501,Z6026,Z1501,Z1501⟩,⟨(R u49 Z2610 49),Z6910,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3602,Z7604,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3988 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z967,(R (R Z5319 u22 22) u86 86),Z967,Z967⟩,⟨Z1917,(R Z6294 u88 88),Z1917,Z1917⟩,⟨Z2989,(R Z7093 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4404 u90 90),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1235,(R (R Z5417 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2136,Z6548,Z2136,Z2136⟩,⟨Z3210,Z7225,Z3210,Z3210⟩⟩,⟨⟨Z503,(R (R Z4768 u22 22) u86 86),Z503,Z503⟩,⟨Z1399,(R Z5735 u120 120),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6805 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3418,(R Z7491 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5087 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6068,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u116 (R u100 Z2693 100) 116),(R Z6957 u88 88),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3647,Z7653,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4160,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z999,(R (R (R (R Z5337 u22 22) u86 86) u90 90) u120 120),Z999,Z999⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z6364 u88 88),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z3018,Z7116,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),Z4464,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1289,(R Z5485 u120 120),Z1289,Z1289⟩,⟨Z2172,Z6668,Z2172,Z2172⟩,⟨(R u63 Z3238 63),Z7251,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4798 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1438,(R (R Z5847 u112 112) u120 120),Z1438,Z1438⟩,⟨(R u113 Z2528 113),Z6832,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R Z7522 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z757 79),Z5147,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1617,Z6120,Z1617,Z1617⟩,⟨(R u38 Z2767 38),Z6983,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3726,Z7705,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4232,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1064,(R (R Z5365 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2025,Z6420,Z2025,Z2025⟩,⟨(R u116 Z3099 116),Z7144,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z386,(R Z4638 u120 120),Z386,Z386⟩,⟨Z1305,(R Z5525 u90 90),Z1305,Z1305⟩,⟨(R Z2240 u108 108),Z6732,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3263 127),(R Z7310 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4838,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1471,Z5962,Z1471,Z1471⟩,⟨(R u49 Z2549 49),Z6889,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3546,(R Z7566 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5205 u22 22) u86 86) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6172,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2852 127),Z7015,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3774,Z7752,Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29697 ok29697)
