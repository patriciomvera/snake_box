import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s28179 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008900885470511148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 8855274919476792344620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1089990970954113218) (lf 9002902895471056437256) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2056379) (lf 8707755016679445807160) (lf 2056379) (lf 2056379))) (node (node (lf 13624270987) (lf 963877535526600768) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 7896134310629814681664) (lf 1433647) (lf 1433647)) (node (lf 1810589) (lf 9002758786880050085908) (lf 1810589) (lf 1810589)) (lf 3408145)) (node (node (lf 7748434236364146507923) (lf 7084333429808762830864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 107758515421220) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040911047) (lf 118759604289572) (lf 16040911047) (lf 16040911047)) (lf 3408215)) (node (node (lf 10478164980977407000588) (lf 7895981175048344272936) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 963883583311200390) (lf 630578717038575624) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911055) (lf 108863999754296) (lf 16040911055) (lf 16040911055)) (lf 927848735286345744))) (node (node (node (lf 1089541) (lf 1008901980485435427) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 819750793317351470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12618104422856248672278) (lf 9395535884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1941725) (lf 8560199085085080240196) (lf 1941725) (lf 1941725))) (node (node (lf 9731940485) (lf 1008919577168183374) (lf 9731940485) (lf 9731940485)) (node (lf 92487031301390908245950482) (lf 8265123247394833252438) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 17248821465) (lf 8560090972305744085012) (lf 17248821465) (lf 17248821465)) (lf 3260709)) (node (node (lf 1761431) (lf 8265006115321614434320) (lf 1761431) (lf 1761431)) (node (lf 12550824091) (lf 13154115652) (lf 12550824091) (lf 12550824091)) (node (lf 131957033582820) (lf 120960775323684) (lf 131957033582820) (lf 131957033582820)) (lf 3162467)) (node (node (lf 8117288054694580748428) (lf 1008898681950601256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893197963) (lf 9002677715489687502856) (lf 13893197963) (lf 13893197963)) (node (lf 1153054011731837160) (lf 111063962566726) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 783715955829489692))) (node (node (node (lf 882786900221427845) (lf 117660831105076) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 128104447402121) (lf 1008901982096457774) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794139) (lf 7231952416195958210572) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 8117513257211776352326) (lf 2105535) (lf 2105535))) (node (node (lf 11745222795) (lf 1080987066810892384) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 891787499385962504) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990891) (lf 8560235087493820203028) (lf 1990891) (lf 1990891)) (lf 3424567)) (node (node (lf 14563844233) (lf 8043537106642709839900) (lf 14563844233) (lf 14563844233)) (node (lf 1417373) (lf 882803389875388466) (lf 1417373) (lf 1417373)) (node (lf 16040943819) (lf 9002812839971183280166) (lf 16040943819) (lf 16040943819)) (lf 3473785)) (node (node (lf 1826971) (lf 8043645199630836695080) (lf 1826971) (lf 1826971)) (node (lf 1941645) (lf 7305676339897124077576) (lf 1941645) (lf 1941645)) (node (lf 8121131109) (lf 14765719644) (lf 8121131109) (lf 8121131109)) (lf 1008895937198424092))) (node (node (node (lf 9740061023700435124228) (lf 1080971125167358006) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102815948431499) (lf 1080981565829988404) (lf 102815948431499) (lf 102815948431499)) (node (lf 9224371956933029609626) (lf 9003056020057410568204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105585) (lf 9003002015344788996178) (lf 2105585) (lf 2105585))) (node (node (lf 10805715085) (lf 6862945479326081286160) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669479) (lf 990868890211549196) (lf 135802102669479) (lf 135802102669479)) (node (lf 6778560549) (lf 12348489764) (lf 6778560549) (lf 6778560549)) (lf 3227975)) (node (node (lf 6107389979) (lf 783712105122873372) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231119008) (lf 990900776048754758) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175177901) (lf 129753781469226) (lf 16175177901) (lf 16175177901)) (lf 734172510832263184)) (node (node (lf 1581217) (lf 8264925065921484406828) (lf 1581217) (lf 1581217)) (node (lf 8781650092016033906830) (lf 8560090965708674318344) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440295481) (lf 9002902918560800620594) (lf 66528440295481) (lf 66528440295481)) (lf 783720904101576748)))) (node (node (node (node (lf 1335429) (lf 95668450787374) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 8855301941074556616748) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206034056095482002) (lf 1044953869933412360) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250171) (lf 9002956965054864048184) (lf 16846250171) (lf 16846250171))) (node (node (lf 7453250302387237781643) (lf 1008911880586788928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 963875881427320896) (lf 131403384971431) (lf 131403384971431)) (node (lf 778319) (lf 107762072190996) (lf 778319) (lf 778319)) (lf 3293461)) (node (node (lf 3557007381) (lf 783705508053106704) (lf 3557007381) (lf 3557007381)) (node (lf 66524816023593) (lf 120952655151140) (lf 66524816023593) (lf 66524816023593)) (node (lf 15503777959) (lf 945863679390810148) (lf 15503777959) (lf 15503777959)) (lf 3359067)) (node (node (lf 121506572230805) (lf 783718697629237288) (lf 121506572230805) (lf 121506572230805)) (node (lf 7047012421) (lf 7305541231908302716936) (lf 7047012421) (lf 7047012421)) (node (lf 1974385) (lf 120958627840056) (lf 1974385) (lf 1974385)) (lf 981891930814890000))) (node (node (node (lf 1409392645) (lf 1080959579020197934) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 7084369475098456277038) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311441748119) (lf 97865930522636) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056879) (lf 9002956971651933814852) (lf 1056879) (lf 1056879))) (node (node (lf 11610988677) (lf 113262784872526) (lf 11610988677) (lf 11610988677)) (node (lf 133603213598867) (lf 1080983765390327898) (lf 133603213598867) (lf 133603213598867)) (node (lf 876645) (lf 9002839851673342902292) (lf 876645) (lf 876645)) (lf 3211559)) (node (node (lf 14429642887) (lf 8855364976076177129488) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 13556768842) (lf 102816351084699) (lf 102816351084699)) (node (lf 131957033582760) (lf 1098999263142838308) (lf 131957033582760) (lf 131957033582760)) (lf 3285391)) (node (node (lf 778273) (lf 7896026211044618059816) (lf 778273) (lf 778273)) (node (lf 1663173) (lf 828737101985251336) (lf 1663173) (lf 1663173)) (node (lf 16577896691) (lf 129755660517446) (lf 16577896691) (lf 16577896691)) (lf 819744752848519196))) (node (node (node (lf 4765048839) (lf 123158389325876) (lf 4765048839) (lf 4765048839)) (node (lf 127554691580040) (lf 1080963973643681844) (lf 127554691580040) (lf 127554691580040)) (node (lf 104576584825608357357961242) (lf 7748515293456293724172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023663) (lf 1098997069622706246) (lf 2023663) (lf 2023663))) (node (node (lf 13892968591) (lf 131952335061104) (lf 13892968591) (lf 13892968591)) (node (lf 11363446580124630417428) (lf 990866691188293640) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1990819) (lf 8560280123490093989908) (lf 1990819) (lf 1990819)) (lf 3391803)) (node (node (lf 14564139169) (lf 6420241642551826022428) (lf 14564139169) (lf 14564139169)) (node (lf 516151) (lf 1044936275599810616) (lf 516151) (lf 516151)) (node (lf 15772246187) (lf 9002893904764476096550) (lf 15772246187) (lf 15772246187)) (lf 3219847)) (node (node (lf 1826959) (lf 927833890268758056) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 107761266884616) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 127558113624156) (lf 2023543) (lf 2023543)) (lf 107212853674012))) (node (node (node (lf 11342520453) (lf 927843788759089210) (lf 11342520453) (lf 11342520453)) (node (lf 8633913991695816810658) (lf 123153356161076) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53332555816989) (lf 882786895388770324) (lf 53332555816989) (lf 53332555816989)) (node (lf 17248821441) (lf 1098999269853921372) (lf 17248821441) (lf 17248821441))) (node (node (lf 3422724115) (lf 8855193839290336739344) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 747678908379611156) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443613413) (lf 14093533220) (lf 16443613413) (lf 16443613413)) (lf 3244363)) (node (node (lf 14698127515) (lf 85769960456220) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 990902975072010314) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 8560181056392919564330) (lf 1957999) (lf 1957999)) (lf 878296495001272336)) (node (node (lf 15101075617) (lf 927836086473228332) (lf 15101075617) (lf 15101075617)) (node (lf 16175079631) (lf 972878683709046792) (lf 16175079631) (lf 16175079631)) (node (lf 113643749955258445950943288) (lf 8560280139982768406578) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 107213926858796)))) (node (node (node (node (lf 1335431) (lf 837765199141748782) (lf 1335431) (lf 1335431)) (node (lf 96218610196615) (lf 8265069181109560524844) (lf 96218610196615) (lf 96218610196615)) (node (lf 7852417093) (lf 9003001974662858768392) (lf 7852417093) (lf 7852417093)) (node (lf 2056429) (lf 8707854095871248138296) (lf 2056429) (lf 2056429))) (node (node (lf 24740957921293) (lf 1080971125838446656) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 1008911877701107776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827023) (lf 14496727060) (lf 1827023) (lf 1827023)) (lf 3522845)) (node (node (lf 85771907383428) (lf 963849490866274320) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416639145) (lf 945847187588923430) (lf 12416639145) (lf 12416639145)) (node (lf 66528037642341) (lf 1062957271447273508) (lf 66528037642341) (lf 66528037642341)) (lf 3318163)) (node (node (lf 10805813397) (lf 8264925063722461151272) (lf 10805813397) (lf 10805813397)) (node (lf 180326886850628) (lf 81372987424776) (lf 180326886850628) (lf 180326886850628)) (node (lf 1657395039200723048) (lf 108864805060676) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 1080971122617221136))) (node (node (node (lf 4630683653) (lf 107214597963828) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 8855274920576303972398) (lf 31338833158153) (lf 31338833158153)) (node (lf 135804116164759) (lf 111060070252556) (lf 135804116164759) (lf 135804116164759)) (node (lf 974959) (lf 1098997069488488516) (lf 974959) (lf 974959))) (node (node (lf 1140973575) (lf 1008923977362178134) (lf 1140973575) (lf 1140973575)) (node (lf 1089973376418857106) (lf 666607518017028104) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1925349) (lf 8117450179329202356244) (lf 1925349) (lf 1925349)) (lf 3359023)) (node (node (lf 14563860629) (lf 1080943083460100112) (lf 14563860629) (lf 14563860629)) (node (lf 9224227823600260169882) (lf 1827032) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8255283307) (lf 93469628776486) (lf 8255283307) (lf 8255283307)) (lf 3482023)) (node (node (lf 86441664369572614215221262) (lf 7084387486198430908456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14832722117) (lf 990866690986508296) (lf 14832722117) (lf 14832722117)) (node (lf 16577880275) (lf 120959835799626) (lf 16577880275) (lf 16577880275)) (lf 864780749122306076))) (node (node (node (lf 13355786375) (lf 878307492667850806) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 963875879145439284) (lf 1400875) (lf 1400875)) (node (lf 121510733439131) (lf 8560199054298754662412) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445859000902036996286) (lf 9003056051943247773766) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1224988445433233416) (lf 6420169578360718196752) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 76972189581324) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852597349) (lf 11140382756) (lf 7852597349) (lf 7852597349)) (lf 3375425)) (node (node (lf 972878685320429716) (lf 7600833263271384809500) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1564855) (lf 945863680263340100) (lf 1564855) (lf 1564855)) (node (lf 1639371844329750572) (lf 9003074048749571244070) (lf 1639371844329750572) (lf 1639371844329750572)) (lf 3408255)) (node (node (lf 6509830173) (lf 8855446054063609479208) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339913230) (lf 14496628744) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986667575) (lf 134155988795496) (lf 7986667575) (lf 7986667575)) (lf 92369915904040))) (node (node (node (lf 2885787659) (lf 1008913531397734458) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 8855301946572114755638) (lf 1417261) (lf 1417261)) (node (lf 15101305051) (lf 990873288056274964) (lf 15101305051) (lf 15101305051)) (node (lf 3227907) (lf 8707908158857985982556) (lf 3227907) (lf 3227907))) (node (node (lf 10403094675) (lf 6715389541134645952528) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 891794096455729172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892455) (lf 15838576676) (lf 1892455) (lf 1892455)) (lf 3408207)) (node (node (lf 14698111115) (lf 864776898415689756) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 1062964968028889170) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 107764085456946) (lf 7584210991) (lf 7584210991)) (lf 107212047810576)) (node (node (lf 352291) (lf 1080958476085526572) (lf 352291) (lf 352291)) (node (lf 131956429406352) (lf 972885280778911752) (lf 131956429406352) (lf 131956429406352)) (node (lf 13872528070710125199416) (lf 972885284000137272) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 864785697394393132)))) (node (node (node (node (lf 1597579) (lf 927837191689322542) (lf 1597579) (lf 1597579)) (node (lf 6715398561535624495238) (lf 8855419034664868462636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241689621) (lf 81373255860236) (lf 6241689621) (lf 6241689621)) (node (lf 2105581) (lf 8560181070686570725444) (lf 2105581) (lf 2105581))) (node (node (lf 9731940491) (lf 107215269593152) (lf 9731940491) (lf 9731940491)) (node (lf 1466419) (lf 8855401038958056620110) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450695200) (lf 134150351650836) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3522847)) (node (node (lf 5838921751) (lf 7084369458605781860368) (lf 5838921751) (lf 5838921751)) (node (lf 11584834533905444192282) (lf 12819251250) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7584161833) (lf 1098987168514752548) (lf 7584161833) (lf 7584161833)) (lf 3473761)) (node (node (lf 10537312397) (lf 864783491727261736) (lf 10537312397) (lf 10537312397)) (node (lf 12175328513094792527882) (lf 7748299118475156291592) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194345) (lf 120959433146436) (lf 16175194345) (lf 16175194345)) (lf 774704900767768604))) (node (node (node (lf 13221568645) (lf 105564055535668) (lf 13221568645) (lf 13221568645)) (node (lf 10920940896786378440712) (lf 8855301942174068244526) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 9076798002144061472918) (lf 127552744914956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105595) (lf 9003056050843736145988) (lf 2105595) (lf 2105595))) (node (node (lf 9731956875) (lf 1008926174237950042) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864371) (lf 801715506838388744) (lf 64325255864371) (lf 64325255864371)) (node (lf 1925351) (lf 8560181044298291658772) (lf 1925351) (lf 1925351)) (lf 3195187)) (node (node (lf 10805747849) (lf 6862945485923151052828) (lf 10805747849) (lf 10805747849)) (node (lf 1532077) (lf 15839256684) (lf 1532077) (lf 1532077)) (node (lf 7181262891) (lf 111061815083046) (lf 7181262891) (lf 7181262891)) (lf 3252619)) (node (node (lf 1564833) (lf 8855274917277769089064) (lf 1564833) (lf 1564833)) (node (lf 1941701) (lf 6789149491433807593480) (lf 1941701) (lf 1941701)) (node (lf 16309182643) (lf 120960372670546) (lf 16309182643) (lf 16309182643)) (lf 963859940924637212))) (node (node (node (lf 13355901063) (lf 981891933365026870) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 105561169854516) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 138003407790235) (lf 1098997065730392076) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034753) (lf 1044953874899468370) (lf 8658034753) (lf 8658034753))) (node (node (lf 9731956877) (lf 6346436645261274316816) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957927) (lf 801717705861644300) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315693637) (lf 1044926379994693668) (lf 7315693637) (lf 7315693637)) (lf 3506497)) (node (node (lf 1269787) (lf 774704905868115996) (lf 1269787) (lf 1269787)) (node (lf 1441222253865320504) (lf 1044942872669577284) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1941739) (lf 111062083518506) (lf 1941739) (lf 1941739)) (lf 107213926793251)) (node (node (lf 1319069) (lf 6715398563727063498796) (lf 1319069) (lf 1319069)) (node (lf 16040714439) (lf 134149546344456) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 9002893911361545863218) (lf 16577781943) (lf 16577781943)) (lf 1080956280485314600))) (node (node (node (lf 10403029131) (lf 107214866939962) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 1080963974181027894) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832853149) (lf 7231871355800711905300) (lf 14832853149) (lf 14832853149)) (lf 3244301)) (node (node (lf 14161207443) (lf 8264916043329066860560) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 990873288258060308) (lf 31339772813353) (lf 31339772813353)) (node (lf 16040927463) (lf 118759201587236) (lf 16040927463) (lf 16040927463)) (lf 3539279)) (node (node (lf 51129237020685) (lf 6715389554328785485864) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 1044956066809110620) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 127555295051826) (lf 16175194319) (lf 16175194319)) (lf 878304191582781456)) (node (node (lf 1466531) (lf 8264961094718503436332) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222074355730) (lf 9002893888271801679880) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255135803) (lf 9002893914660080746552) (lf 8255135803) (lf 8255135803)) (lf 963864889196724268))))) (node (node (node (node (node (lf 1106053) (lf 1008913530458210348) (lf 1106053) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 7600923344060025405484) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 981902380672499858) (lf 8117477194329896861704) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315739) (lf 8707773031077955321912) (lf 16846315739) (lf 16846315739))) (node (node (lf 11476885643) (lf 981890282822516800) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 8855365002464456196160) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 794719) (lf 93468420816916) (lf 794719) (lf 794719)) (lf 3457297)) (node (node (lf 1220629) (lf 7895990169053459496976) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 108858027065380) (lf 35737953542185) (lf 35737953542185)) (node (lf 16040911015) (lf 1044936275599491108) (lf 16040911015) (lf 16040911015)) (lf 3424599)) (node (node (lf 10478164982626875768844) (lf 8264916056523206393896) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1035941177349128326) (lf 76974940848136) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911023) (lf 111063023042616) (lf 16040911023) (lf 16040911023)) (lf 963859940119330832))) (node (node (node (lf 872488965) (lf 1008901984982138926) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 864786790262145070) (lf 1384489) (lf 1384489)) (node (lf 12618104422856248573974) (lf 1044912086343516172) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153058959936815324) (lf 972892981386952772) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10537279629) (lf 1008919579315667022) (lf 10537279629) (lf 10537279629)) (node (lf 102816619585683) (lf 1080981566367072342) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101272225) (lf 7231952420594004721684) (lf 15101272225) (lf 15101272225)) (lf 3309861)) (node (node (lf 12282159251) (lf 8855301925681393827856) (lf 12282159251) (lf 12282159251)) (node (lf 16845856947) (lf 13289119814) (lf 16845856947) (lf 16845856947)) (node (lf 1080992019110461608) (lf 127557845188644) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3178861)) (node (node (lf 270363) (lf 1080956277062271016) (lf 270363) (lf 270363)) (node (lf 15772377291) (lf 747672307484622856) (lf 15772377291) (lf 15772377291)) (node (lf 7852679219) (lf 14497136710) (lf 7852679219) (lf 7852679219)) (lf 878297595318222876))) (node (node (node (lf 2617319431) (lf 119857706909748) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 1080959576134516782) (lf 128105521160329) (lf 128105521160329)) (node (lf 51133398278219) (lf 7305739392490930634764) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 8560235114981610897478) (lf 2056439) (lf 2056439))) (node (node (lf 13892706443) (lf 1080987068958376032) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864357) (lf 909801897895477256) (lf 64325255864357) (lf 64325255864357)) (node (lf 1925315) (lf 9002956945263654748180) (lf 1925315) (lf 1925315)) (lf 3506487)) (node (node (lf 14564139157) (lf 8264898035527627112476) (lf 14564139157) (lf 14564139157)) (node (lf 105565599924380) (lf 882806688410271800) (lf 105565599924380) (lf 105565599924380)) (node (lf 16040943787) (lf 972878685722312742) (lf 16040943787) (lf 16040943787)) (lf 3506553)) (node (node (lf 1237135) (lf 8265006128515753967656) (lf 1237135) (lf 1237135)) (node (lf 15906414733) (lf 8560054936911655288840) (lf 15906414733) (lf 15906414733)) (node (lf 8121131061) (lf 15571026024) (lf 8121131061) (lf 8121131061)) (lf 1008913529384468508))) (node (node (node (lf 9731907719) (lf 100066497855542) (lf 9731907719) (lf 9731907719)) (node (lf 129205167038635) (lf 117655797940276) (lf 129205167038635) (lf 129205167038635)) (node (lf 9224371956382669815962) (lf 747678904554389524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105569) (lf 9003056058540317540434) (lf 2105569) (lf 2105569))) (node (node (lf 10805715081) (lf 7084306408210998558736) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 1044912086343999500) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906709733) (lf 13153894436) (lf 15906709733) (lf 15906709733)) (lf 3424585)) (node (node (lf 10537361555) (lf 864776894657495068) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 1044943972181205062) (lf 1597507) (lf 1597507)) (node (lf 1941733) (lf 134151828045866) (lf 1941733) (lf 1941733)) (lf 878287698908119056)) (node (node (lf 1843361) (lf 783720901215895596) (lf 1843361) (lf 1843361)) (node (lf 1843407) (lf 9002812823478508863496) (lf 1843407) (lf 1843407)) (node (lf 70926621122617) (lf 8117477217419641045042) (lf 70926621122617) (lf 70926621122617)) (lf 94561490010147)))) (node (node (node (node (lf 1597573) (lf 107214061076526) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 864785694508711980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241804357) (lf 1062968268442927112) (lf 6241804357) (lf 6241804357)) (node (lf 16846119099) (lf 1044953873154637880) (lf 16846119099) (lf 16846119099))) (node (node (lf 1155085) (lf 1008911876090257472) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 8855419045659984740416) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843423) (lf 108861583835156) (lf 1843423) (lf 1843423)) (lf 3391773)) (node (node (lf 10182836931262867980292) (lf 819734300642934800) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11511308769138242404392) (lf 127550328922148) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9076870068535266164902) (lf 118760409694244) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391835)) (node (node (lf 10537361549) (lf 7084333443002902364200) (lf 10537361549) (lf 10537361549)) (node (lf 4765294601) (lf 8117197971152999383048) (lf 4765294601) (lf 4765294601)) (node (lf 13577380161132323242088) (lf 127555697705016) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 1008895936393117712))) (node (node (node (lf 2483134469) (lf 1080971124630487086) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 819750797746552878) (lf 31338833174537) (lf 31338833174537)) (node (lf 135804250415303) (lf 101164465455116) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056863) (lf 990910678431400004) (lf 1056863) (lf 1056863))) (node (node (lf 11611119757) (lf 981902377450422358) (lf 11611119757) (lf 11611119757)) (node (lf 837769598262853778) (lf 1080987063925211232) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 942187) (lf 7305793440084505690132) (lf 942187) (lf 942187)) (lf 3424553)) (node (node (lf 14429905047) (lf 927820696129224720) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 14094426194) (lf 138001260109995) (lf 138001260109995)) (node (lf 131957033566376) (lf 1062977062656868388) (lf 131957033566376) (lf 131957033566376)) (lf 3375473)) (node (node (lf 221199) (lf 8264961092519480180776) (lf 221199) (lf 221199)) (node (lf 1810635) (lf 882780298319003656) (lf 1810635) (lf 1810635)) (node (lf 16846332147) (lf 134153707094086) (lf 16846332147) (lf 16846332147)) (lf 878301993364799516))) (node (node (node (lf 9597689991) (lf 131952334995508) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468488) (lf 100063611633716) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 104576584825608357357895706) (lf 972885281047347212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023615) (lf 8560280150977884684358) (lf 2023615) (lf 2023615))) (node (node (lf 7600842263877932630150) (lf 131954482544752) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716797751741530132) (lf 1044909887320743944) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8929278100447367282850) (lf 9003001981259928535060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440955)) (node (node (lf 14564139145) (lf 774704901304713244) (lf 14564139145) (lf 14564139145)) (node (lf 516143) (lf 891820491177246788) (lf 516143) (lf 516143)) (node (lf 9224444023324234301610) (lf 8707809049979369701414) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3416479)) (node (node (lf 8191210140627507527822) (lf 8855401018067335692328) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 61028197556295) (lf 108860778528776) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147495) (lf 129757136912476) (lf 8121147495) (lf 8121147495)) (lf 774711505823563816))) (node (node (node (lf 11342585993) (lf 927848738104918074) (lf 11342585993) (lf 11342585993)) (node (lf 8633859947400709554314) (lf 131949449314356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6241869853) (lf 891794094777729044) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 1062977069904658536) (lf 3162371) (lf 3162371))) (node (node (lf 5570207763) (lf 756683910288834576) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 12819005460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15906676933) (lf 1769508) (lf 15906676933) (lf 15906676933)) (lf 3260747)) (node (node (lf 12550627475) (lf 7084369465202851627036) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 1044946171204460618) (lf 1614019) (lf 1614019)) (node (lf 7584211051) (lf 8560199070791429079082) (lf 7584211051) (lf 7584211051)) (lf 783715955024183312)) (node (node (lf 1335331) (lf 963864884029063212) (lf 1335331) (lf 1335331)) (node (lf 1974497) (lf 8560117987306438590472) (lf 1974497) (lf 1974497)) (node (lf 13872528070710259515448) (lf 9003056040948131495986) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 819749701120606252)))) (node (node (node (node (lf 1597575) (lf 878304193596047406) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 927836089292013612) (lf 127005338443943) (lf 127005338443943)) (node (lf 5570600981) (lf 8707908112678497615880) (lf 5570600981) (lf 5570600981)) (node (lf 2056413) (lf 9003002001051137835064) (lf 2056413) (lf 2056413))) (node (node (lf 9887652990688889487364) (lf 105561169854499) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664260750) (lf 1080969471739166784) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843297) (lf 120956211920916) (lf 1843297) (lf 1843297)) (lf 3359007)) (node (node (lf 1237015) (lf 1008885487811067920) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 118758396649510) (lf 12953526441) (lf 12953526441)) (node (lf 62129454227497) (lf 1098986069003108388) (lf 62129454227497) (lf 62129454227497)) (lf 3375457)) (node (node (lf 121506840682645) (lf 8855220874082240544808) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663051) (lf 6567707497755597504520) (lf 1663051) (lf 1663051)) (node (lf 1657395039200706664) (lf 111063828348996) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 89619862323216))) (node (node (node (lf 4630814725) (lf 102265520603188) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999397) (lf 837765196256067630) (lf 57728185999397) (lf 57728185999397)) (node (lf 9076798002144061571270) (lf 115458116829196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974943) (lf 8560280149878373056580) (lf 974943) (lf 974943))) (node (node (lf 3154255887) (lf 1080981569252753494) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 74773166325768) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990885) (lf 8560172037099036901396) (lf 1990885) (lf 1990885)) (lf 3408175)) (node (node (lf 12416376969) (lf 6346436651858344083484) (lf 12416376969) (lf 12416376969)) (node (lf 12953542829) (lf 14765514844) (lf 12953542829) (lf 12953542829)) (node (lf 7315742795) (lf 97867675353126) (lf 7315742795) (lf 7315742795)) (lf 3506545)) (node (node (lf 1319067) (lf 7600896320263237877800) (lf 1319067) (lf 1319067)) (node (lf 13624713357) (lf 1044909887320260616) (lf 13624713357) (lf 13624713357)) (node (lf 16577880243) (lf 127556905664586) (lf 16577880243) (lf 16577880243)) (lf 878307490923020316))) (node (node (node (lf 11208351879) (lf 927841589735833654) (lf 11208351879) (lf 11208351879)) (node (lf 32438747504683) (lf 981890277923356724) (lf 32438747504683) (lf 32438747504683)) (node (lf 138003407855819) (lf 972892977628856332) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 1044953874362597450) (lf 2105473) (lf 2105473))) (node (node (lf 1224996691971784716) (lf 702640710196887568) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93696104730989123407855654) (lf 860280996711710732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7047258181) (lf 801731996492808228) (lf 7047258181) (lf 7047258181)) (lf 3408193)) (node (node (lf 972878684649324680) (lf 7895981168451274506268) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564847) (lf 118760409915460) (lf 1564847) (lf 1564847)) (node (lf 1639370194860933164) (lf 101166478721066) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3441023)) (node (node (lf 4362346513) (lf 1008898683561574440) (lf 4362346513) (lf 4362346513)) (node (lf 13893198023) (lf 120955406614536) (lf 13893198023) (lf 13893198023)) (node (lf 16577880279) (lf 134156257230956) (lf 16577880279) (lf 16577880279)) (lf 819747502097350696))) (node (node (node (lf 5033271307) (lf 1080966176089964602) (lf 5033271307) (lf 5033271307)) (node (lf 24741897609229) (lf 864791192066850870) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101305051) (lf 1044916484390027284) (lf 15101305051) (lf 15101305051)) (node (lf 3293443) (lf 9003056064037875679324) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 6862963493724590800912) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 909808494965243924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274567) (lf 16375513124) (lf 7047274567) (lf 7047274567)) (lf 3440975)) (node (node (lf 14698373275) (lf 1080949680529866780) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 120960775348316) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 111062620389426) (lf 7449731119) (lf 7449731119)) (lf 819744752043212816)) (node (node (lf 417827) (lf 94566053478444) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 8117450172732132589576) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 8117450199120411656248) (lf 2056315) (lf 2056315)) (lf 878307491996762156)))) (node (node (node (node (lf 1335443) (lf 927848737299611694) (lf 1335443) (lf 1335443)) (node (lf 8486322024707362447522) (lf 8855446056262632734764) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7852498965) (lf 7748299120674179547148) (lf 7852498965) (lf 7852498965)) (node (lf 2105565) (lf 8707755023276515573828) (lf 2105565) (lf 2105565))) (node (node (lf 10537246859) (lf 963883583041880142) (lf 10537246859) (lf 10537246859)) (node (lf 32439284441139) (lf 963883578008715342) (lf 32439284441139) (lf 32439284441139)) (node (lf 12987084341976450695200) (lf 7231925398996240449556) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178789)) (node (node (lf 1237139) (lf 819734305072136208) (lf 1237139) (lf 1237139)) (node (lf 11585104751532957909018) (lf 12819300408) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8121032745) (lf 118761349333028) (lf 8121032745) (lf 8121032745)) (lf 3490145)) (node (node (lf 121506572181645) (lf 927833887449972776) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328519691862294538) (lf 972858892499451912) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 141303419347177) (lf 127556503011396) (lf 141303419347177) (lf 141303419347177)) (lf 774708756574732316))) (node (node (node (lf 10000375941) (lf 105557613084724) (lf 10000375941) (lf 10000375941)) (node (lf 10920940896786378424328) (lf 864786794020339758) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 9076798001593970114710) (lf 129751768203276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105591) (lf 9003074065242245660740) (lf 2105591) (lf 2105591))) (node (node (lf 9731956871) (lf 1008926176385433690) (lf 9731956871) (lf 9731956871)) (node (lf 29140480991253) (lf 828737104602660872) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990887) (lf 9002902902068126203924) (lf 1990887) (lf 1990887)) (lf 3391797)) (node (node (lf 12416458901) (lf 7084306414808068325404) (lf 12416458901) (lf 12416458901)) (node (lf 1532061) (lf 15838576735) (lf 1532061) (lf 1532061)) (node (lf 16040960235) (lf 14496874534) (lf 16040960235) (lf 16040960235)) (lf 3375481)) (node (node (lf 1269911) (lf 837761897721184296) (lf 1269911) (lf 1269911)) (node (lf 1613965) (lf 8560036922513145774088) (lf 1613965) (lf 1613965)) (node (lf 2007157) (lf 127557442535506) (lf 2007157) (lf 2007157)) (lf 963877533110681628))) (node (node (node (lf 13356032135) (lf 1008906383028650038) (lf 13356032135) (lf 13356032135)) (node (lf 102816082665643) (lf 963883575726948404) (lf 102816082665643) (lf 102816082665643)) (node (lf 9224371956933029675210) (lf 8560280119092047478796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969249) (lf 1062968273408983122) (lf 8657969249) (lf 8657969249))) (node (node (lf 9731956873) (lf 6420223621556246741008) (lf 9731956873) (lf 9731956873)) (node (lf 101717107957911) (lf 882782499154460684) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315693605) (lf 1098969576328445988) (lf 7315693605) (lf 7315693605)) (lf 3522881)) (node (node (lf 1946378259) (lf 7084333436405832597532) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705568800) (lf 1062957271447494724) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175177957) (lf 14496907306) (lf 16175177957) (lf 16175177957)) (lf 107215269134371)) (node (node (lf 10805813393) (lf 6862972516317008347180) (lf 10805813393) (lf 10805813393)) (node (lf 13893165199) (lf 7231925392399170682888) (lf 13893165199) (lf 13893165199)) (node (lf 16577650871) (lf 972886383109128242) (lf 16577650871) (lf 16577650871)) (lf 1080971124227833896))) (node (node (node (lf 11476770955) (lf 927847087293972544) (lf 11476770955) (lf 11476770955)) (node (lf 11611234445) (lf 8855301948771138011194) (lf 11611234445) (lf 11611234445)) (node (lf 1843421) (lf 7748380189865518874644) (lf 1843421) (lf 1843421)) (lf 3293453)) (node (node (lf 12013756563) (lf 8855211853688846254096) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 1044916484390510612) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577798375) (lf 1044932977064558628) (lf 16577798375) (lf 16577798375)) (lf 3195219)) (node (node (lf 10477894764999764770828) (lf 6862963506918730334248) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5839118407) (lf 1062970465587028060) (lf 5839118407) (lf 5839118407)) (node (lf 16175194287) (lf 129754318340146) (lf 16175194287) (lf 16175194287)) (lf 864780748316999696)) (node (node (lf 29140078370853) (lf 819749698234925100) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410953375891) (lf 972886380290555912) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056435) (lf 972886383511781432) (lf 2056435) (lf 2056435)) (lf 963877534184423468))))) (node (node (node (node (node (lf 1138821) (lf 1080958479508570156) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 7896071249239915102252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1089988771729391762) (lf 8117513223126915891208) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315707) (lf 972892980581646392) (lf 16846315707) (lf 16846315707))) (node (node (lf 13624369291) (lf 981891934036115520) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 927847084408291392) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778331) (lf 97866467393556) (lf 778331) (lf 778331)) (lf 3490065)) (node (node (lf 29139004465171) (lf 8264925050528321617936) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524816023605) (lf 115455096930340) (lf 66524816023605) (lf 66524816023605)) (node (lf 16577781959) (lf 1062950674377408548) (lf 16577781959) (lf 16577781959)) (lf 3473751)) (node (node (lf 86322065875085) (lf 8855211866882985787432) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575395639430) (lf 6789032397843495747592) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040714415) (lf 115461069619256) (lf 16040714415) (lf 16040714415)) (lf 963877532305375248))) (node (node (node (lf 1409359877) (lf 1008901980485607470) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 1008901980485484590) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311441748167) (lf 1062926485121433612) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056891) (lf 8117513256112264724548) (lf 1056891) (lf 1056891))) (node (node (lf 11611021453) (lf 1080977171206242382) (lf 11611021453) (lf 11611021453)) (node (lf 133603213631667) (lf 8855446081551400173658) (lf 133603213631667) (lf 133603213631667)) (node (lf 9445746397716005191840) (lf 7748461254658811691028) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326245)) (node (node (lf 14429642899) (lf 864770301345923088) (lf 14429642899) (lf 14429642899)) (node (lf 12550758555) (lf 13288333382) (lf 12550758555) (lf 12550758555)) (node (lf 1080992019110461608) (lf 134154915053604) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3244397)) (node (node (lf 270359) (lf 92367030222888) (lf 270359) (lf 270359)) (node (lf 14698504331) (lf 9127100424) (lf 14698504331) (lf 14698504331)) (node (lf 7986896979) (lf 120959567364166) (lf 7986896979) (lf 7986896979)) (lf 89620667072540))) (node (node (node (lf 4764803079) (lf 119859854393396) (lf 4764803079) (lf 4764803079)) (node (lf 101166412513416) (lf 864791188308672564) (lf 101166412513416) (lf 101166412513416)) (node (lf 67626072694859) (lf 8707691942095406694412) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056431) (lf 1044953874094161990) (lf 2056431) (lf 2056431))) (node (node (lf 11745222791) (lf 123156242038880) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 945830694914506760) (lf 64325255864341) (lf 64325255864341)) (node (lf 1925283) (lf 1044953870738718740) (lf 1925283) (lf 1925283)) (lf 3309881)) (node (node (lf 12416458889) (lf 8855193845887406506012) (lf 12416458889) (lf 12416458889)) (node (lf 532543) (lf 118759604609080) (lf 532543) (lf 532543)) (node (lf 16846250187) (lf 8560118003799113007142) (lf 16846250187) (lf 16846250187)) (lf 3539321)) (node (node (lf 1564823) (lf 8855301938875533361192) (lf 1564823) (lf 1564823)) (node (lf 15906611341) (lf 97865662087176) (lf 15906611341) (lf 15906611341)) (node (lf 13724918087124272316468) (lf 15839461484) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 1080953531236483100))) (node (node (node (lf 11342520455) (lf 864793393975787578) (lf 11342520455) (lf 11342520455)) (node (lf 129204361715851) (lf 1008926169741606964) (lf 129204361715851) (lf 129204361715851)) (node (lf 1810525) (lf 9932406804) (lf 1810525) (lf 1810525)) (node (lf 2105537) (lf 1044956074325377116) (lf 2105537) (lf 2105537))) (node (node (lf 720655664502898824) (lf 8043537100045640073232) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 1062926485121916940) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443580645) (lf 13288128548) (lf 16443580645) (lf 16443580645)) (lf 3162443)) (node (node (lf 10537361547) (lf 1008892084880834588) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 945866978798223434) (lf 581699) (lf 581699)) (node (lf 15906676909) (lf 7305793452179133595690) (lf 15906676909) (lf 15906676909)) (lf 756694357259911184)) (node (node (lf 12953329809) (lf 819749693805723692) (lf 12953329809) (lf 12953329809)) (node (lf 1974479) (lf 7231952413996934955016) (lf 1974479) (lf 1974479)) (node (lf 66528306077753) (lf 1044953872751984690) (lf 66528306077753) (lf 66528306077753)) (lf 94568939159596)))) (node (node (node (node (lf 1138823) (lf 819750800632234030) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 7896134299634698403884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7852499027) (lf 1098997065461956616) (lf 7852499027) (lf 7852499027)) (node (lf 16846332141) (lf 1098997068683182136) (lf 16846332141) (lf 16846332141))) (node (node (lf 15944059559947) (lf 1008913531800387648) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384938639) (lf 981890279936835648) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827035) (lf 111060607123476) (lf 1827035) (lf 1827035)) (lf 3473693)) (node (node (lf 10537312403) (lf 864770297587728400) (lf 10537312403) (lf 10537312403)) (node (lf 106115288719529) (lf 12819152934) (lf 106115288719529) (lf 106115288719529)) (node (lf 1908841) (lf 990899676335603748) (lf 1908841) (lf 1908841)) (lf 3490139)) (node (node (lf 14832345243) (lf 7600842277067709333544) (lf 14832345243) (lf 14832345243)) (node (lf 7047012361) (lf 8559919828922833928200) (lf 7047012361) (lf 7047012361)) (node (lf 1657386792662171752) (lf 129754720993336) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 1008913528579162128))) (node (node (node (lf 4630618117) (lf 95668451344430) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 7084387489496965791790) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311441649815) (lf 107761535320076) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007735) (lf 1044953873959944260) (lf 1007735) (lf 1007735))) (node (node (lf 6346382602072256233604) (lf 981902379597906006) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1089973376620322978) (lf 860264503768612872) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 106994141370981130044981282) (lf 7748515297854340235284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457321)) (node (node (lf 10134659209) (lf 8855401004873196158992) (lf 10134659209) (lf 10134659209)) (node (lf 138001260109979) (lf 1769663) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925227) (lf 1099005860212703268) (lf 1925227) (lf 1925227)) (lf 3441009)) (node (node (lf 188431) (lf 8855256902879259574312) (lf 188431) (lf 188431)) (node (lf 1941707) (lf 891787497707962376) (lf 1941707) (lf 1941707)) (node (lf 16443662547) (lf 115462277578826) (lf 16443662547) (lf 16443662547)) (lf 837759151358033948))) (node (node (node (lf 10134560903) (lf 131954482479156) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468488) (lf 102262634922036) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510733439179) (lf 8560172032700990390284) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 9003002008747719229510) (lf 1958111) (lf 1958111))) (node (node (lf 1187857) (lf 6198808649475800924176) (lf 1187857) (lf 1187857)) (node (lf 11363716797751741415444) (lf 1062924286098661384) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1876069) (lf 8707908119275567382548) (lf 1876069) (lf 1876069)) (lf 3506491)) (node (node (lf 828750302433935496) (lf 6715389547731715719196) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1581247) (lf 891820484734795844) (lf 1581247) (lf 1581247)) (node (lf 1941613) (lf 9002956955159259398182) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 2214830097) (lf 8855419032465845207080) (lf 2214830097) (lf 2214830097)) (node (lf 43435743043599) (lf 111059801817096) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147479) (lf 134155183489116) (lf 8121147479) (lf 8121147479)) (lf 878296496611885096))) (node (node (node (lf 756683911430455428) (lf 963877535123947578) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913990596238000266) (lf 8043645207327418089526) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510321693) (lf 945837291111481364) (lf 6510321693) (lf 6510321693)) (node (lf 3195139) (lf 1099005866923688040) (lf 3195139) (lf 3195139))) (node (node (lf 5570453523) (lf 6420241635954756255760) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 828743701672427540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443547845) (lf 14764703780) (lf 16443547845) (lf 16443547845)) (lf 3342667)) (node (node (lf 14698111123) (lf 819740902141902876) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 990907373118521426) (lf 1630403) (lf 1630403)) (node (lf 7584211047) (lf 990910676686569514) (lf 7584211047) (lf 7584211047)) (lf 878297594512916496)) (node (node (lf 303139) (lf 981879282806980652) (lf 303139) (lf 303139)) (node (lf 1843345) (lf 8707691939896383438856) (lf 1843345) (lf 1843345)) (node (lf 13872496543863466164280) (lf 7305793459875714990136) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 837764099630121004)))) (node (node (node (node (lf 1204363) (lf 864786796906020910) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 8855401020266358947884) (lf 100616656707719) (lf 100616656707719)) (node (lf 7852417045) (lf 9003056017858387312648) (lf 7852417045) (lf 7852417045)) (node (lf 17248985325) (lf 972886384317087812) (lf 17248985325) (lf 17248985325))) (node (node (lf 9887652997285959254020) (lf 105564055994432) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 8043744299713359953998) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1585337444088922204) (lf 127553281785876) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3473695)) (node (node (lf 5838659603) (lf 1080943082922737680) (lf 5838659603) (lf 5838659603)) (node (lf 105565532897448) (lf 1044926379995160614) (lf 105565532897448) (lf 105565532897448)) (node (lf 8121098345) (lf 118760543928356) (lf 8121098345) (lf 8121098345)) (lf 3408225)) (node (node (lf 10805813389) (lf 819747494782468136) (lf 10805813389) (lf 10805813389)) (node (lf 12175328519692063694914) (lf 7231790284410349322248) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132507192107241) (lf 115461874925636) (lf 132507192107241) (lf 132507192107241)) (lf 107212048367632))) (node (node (node (lf 9463472261) (lf 107214866432052) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 7600923345159537033262) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191327264458147414166) (lf 14496661516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 909407) (lf 9003002007648207601732) (lf 909407) (lf 909407))) (node (node (lf 5301739535) (lf 1080981571400237142) (lf 5301739535) (lf 5301739535)) (node (lf 31339638579237) (lf 747672311309844488) (lf 31339638579237) (lf 31339638579237)) (node (lf 1876163) (lf 9002893894868871446548) (lf 1876163) (lf 1876163)) (lf 3506479)) (node (node (lf 14563860617) (lf 756690502795198492) (lf 14563860617) (lf 14563860617)) (node (lf 1581243) (lf 14764728412) (lf 1581243) (lf 1581243)) (node (lf 7315742763) (lf 101166210285606) (lf 7315742763) (lf 7315742763)) (lf 3539313)) (node (node (lf 1319063) (lf 7896044225443127574568) (lf 1319063) (lf 1319063)) (node (lf 14832722061) (lf 1098953083654012936) (lf 14832722061) (lf 14832722061)) (node (lf 16846315731) (lf 134153975529546) (lf 16846315731) (lf 16846315731)) (lf 927831143905607708))) (node (node (node (lf 13355835527) (lf 927848737836482614) (lf 13355835527) (lf 13355835527)) (node (lf 32438747488267) (lf 1008911876090232884) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410684874907) (lf 8117513225325939146764) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034801) (lf 8560280153176907939914) (lf 8658034801) (lf 8658034801))) (node (node (lf 1224996691971784712) (lf 7084252365015470014480) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730989123407855638) (lf 12818939916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258149) (lf 828753594659684388) (lf 7047258149) (lf 7047258149)) (lf 3440961)) (node (node (lf 972878685320429704) (lf 8264916049926136627228) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1581121) (lf 990899676335603775) (lf 1581121) (lf 1581121)) (node (lf 1639371844329701420) (lf 107763548586026) (lf 1639371844329701420) (lf 1639371844329701420)) (lf 3506559)) (node (node (lf 6509830161) (lf 1080956277599633448) (lf 6509830161) (lf 6509830161)) (node (lf 16040714443) (lf 127552476479496) (lf 16040714443) (lf 16040714443)) (node (lf 16577880247) (lf 7305793456577180106802) (lf 16577880247) (lf 16577880247)) (lf 864783498371137576))) (node (node (node (lf 5033517067) (lf 1080971125435793466) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964965) (lf 8855401025763917086774) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709890977949) (lf 1098959680723779604) (lf 123709890977949) (lf 123709890977949)) (node (lf 3211529) (lf 9003074085033454960744) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 7084324422609508073488) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 945837291984273428) (lf 1515577) (lf 1515577)) (node (lf 7047274535) (lf 882803388063301668) (lf 7047274535) (lf 7047274535)) (lf 3457359)) (node (node (lf 8043618171440365453450) (lf 6420241649148895789096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369543813) (lf 127557845188703) (lf 15369543813) (lf 15369543813)) (node (lf 16175194347) (lf 14496972850) (lf 16175194347) (lf 16175194347)) (lf 878301992559493136)) (node (node (lf 1368227) (lf 7084369473998944649260) (lf 1368227) (lf 1368227)) (node (lf 6107619411) (lf 8560172030501967134728) (lf 6107619411) (lf 6107619411)) (node (lf 8255332443) (lf 8560172056890246201400) (lf 8255332443) (lf 8255332443)) (lf 927836092177694764)))) (node (node (node (node (lf 1597587) (lf 963877534318641198) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1008900882584829996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7852302357) (lf 8117234002149041668108) (lf 7852302357) (lf 7852302357)) (node (lf 2007277) (lf 9002902928456405270596) (lf 2007277) (lf 2007277))) (node (node (lf 11610988683) (lf 981897979403911246) (lf 11610988683) (lf 11610988683)) (node (lf 63225878454323) (lf 8265123242996786741326) (lf 63225878454323) (lf 63225878454323)) (node (lf 1585337444088922144) (lf 7305712375291212873748) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3195173)) (node (node (lf 1237127) (lf 7600923328666862616592) (lf 1237127) (lf 1237127)) (node (lf 11585104751532957843482) (lf 13153894463) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 132506789404841) (lf 990907372917112868) (lf 132506789404841) (lf 132506789404841)) (lf 3514795)) (node (node (lf 14832345237) (lf 963862685005807656) (lf 14832345237) (lf 14832345237)) (node (lf 14698537163) (lf 8117233999950018412552) (lf 14698537163) (lf 14698537163)) (node (lf 16175177961) (lf 129755526299716) (lf 16175177961) (lf 16175177961)) (lf 774704902311346204))) (node (node (node (lf 13221601413) (lf 107215269134388) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 8265069182209072152622) (lf 101716168335497) (lf 101716168335497)) (node (lf 15101272279) (lf 134149814779916) (lf 15101272279) (lf 15101272279)) (node (lf 2105583) (lf 8117477228414757322822) (lf 2105583) (lf 2105583))) (node (node (lf 11745239183) (lf 1080983770423492698) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412517) (lf 882810539452432392) (lf 64324987412517) (lf 64324987412517)) (node (lf 1892547) (lf 972892978165727252) (lf 1892547) (lf 1892547)) (lf 3424565)) (node (node (lf 14563942549) (lf 7600815248872875294748) (lf 14563942549) (lf 14563942549)) (node (lf 1581229) (lf 16376127604) (lf 1581229) (lf 1581229)) (node (lf 16846266603) (lf 127554489745446) (lf 16846266603) (lf 16846266603)) (lf 3424633)) (node (node (lf 1269903) (lf 7600923341861002149928) (lf 1269903) (lf 1269903)) (node (lf 1941725) (lf 93467615510536) (lf 1941725) (lf 1941725)) (node (lf 8121131123) (lf 129756465823826) (lf 8121131123) (lf 8121131123)) (lf 981874339434151964))) (node (node (node (lf 1122313) (lf 1008913531129298998) (lf 1122313) (lf 1122313)) (node (lf 96218878664843) (lf 1080977167783411764) (lf 96218878664843) (lf 96218878664843)) (node (lf 8191345281055680184474) (lf 9003001976861882023948) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969217) (lf 1098997070428012626) (lf 8657969217) (lf 8657969217))) (node (node (lf 88520417976457) (lf 756683905725431824) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802102669491) (lf 909804096918732812) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852564549) (lf 11408850980) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 3959660571) (lf 8264925057125391384604) (lf 3959660571) (lf 3959660571)) (node (lf 1441222253865320480) (lf 909835982755938374) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1974509) (lf 120957688315946) (lf 1974509) (lf 1974509)) (lf 105564055560256)) (node (node (lf 15100813469) (lf 7084333445201925619756) (lf 15100813469) (lf 15100813469)) (node (lf 16040714383) (lf 7305712368694143107080) (lf 16040714383) (lf 16040714383)) (node (lf 1112522164304265398) (lf 8117459203021131530290) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 92369916461096))) (node (node (node (lf 13624254603) (lf 927848738507571264) (lf 13624254603) (lf 13624254603)) (node (lf 15906218155) (lf 864793391090106426) (lf 15906218155) (lf 15906218155)) (node (lf 15101304989) (lf 8560036929110215540756) (lf 15101304989) (lf 15101304989)) (lf 3326221)) (node (node (lf 14161240211) (lf 774698308798349328) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558569) (lf 1564708) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638257863) (lf 882806686598234148) (lf 15638257863) (lf 15638257863)) (lf 3293523)) (node (node (lf 10478164982626875818004) (lf 7084324435803647606824) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821735768159698950) (lf 1062977062656868447) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943823) (lf 134152364916786) (lf 16040943823) (lf 16040943823)) (lf 878307490117713936)) (node (node (lf 88253503491431971867082756) (lf 7084387488397454164012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 133605092909203) (lf 8117459179931387346952) (lf 133605092909203) (lf 133605092909203)) (node (lf 2056427) (lf 8117459206319666413624) (lf 2056427) (lf 2056427)) (lf 981879287706239020))))) (node (node (node (node (node (lf 1204357) (lf 1080971124496269356) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 8265006130714777223212) (lf 1368103) (lf 1368103)) (node (lf 1089990970752647314) (lf 9002956938666584981512) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250203) (lf 8117513249515194957880) (lf 16846250203) (lf 16846250203))) (node (node (lf 13624500363) (lf 1008911876090232867) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 8855401031261475225664) (lf 96218744414351) (lf 96218744414351)) (node (lf 778327) (lf 101165002326036) (lf 778327) (lf 778327)) (lf 3522833)) (node (node (lf 29139004465157) (lf 8855220860888101011472) (lf 29139004465157) (lf 29139004465157)) (node (lf 66524279119913) (lf 14496292900) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577781927) (lf 891820483057057828) (lf 16577781927) (lf 16577781927)) (lf 3490135)) (node (node (lf 10537361557) (lf 774711502937882664) (lf 10537361557) (lf 10537361557)) (node (lf 8486466157489704943750) (lf 7231754255613330292744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 14497022008) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 981874338628845584))) (node (node (node (lf 2483101701) (lf 1008913530592428078) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 95665565106222) (lf 22542605918217) (lf 22542605918217)) (node (lf 135804250415315) (lf 93467883945996) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056887) (lf 8560235113882099269700) (lf 1056887) (lf 1056887))) (node (node (lf 10537246853) (lf 1080977173353726030) (lf 10537246853) (lf 10537246853)) (node (lf 133602945163411) (lf 1008926171352268890) (lf 133602945163411) (lf 133602945163411)) (node (lf 843877) (lf 8117396136133673811988) (lf 843877) (lf 843877)) (lf 3162407)) (node (node (lf 12282159239) (lf 7896134284241535614992) (lf 12282159239) (lf 12282159239)) (node (lf 16845856939) (lf 13557555274) (lf 16845856939) (lf 16845856939)) (node (lf 128108541542568) (lf 1044956066809085988) (lf 128108541542568) (lf 128108541542568)) (lf 3342701)) (node (node (lf 270351) (lf 7084369471799921393704) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 801715503818375176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 127556637229126) (lf 7718199347) (lf 7718199347)) (lf 107212853116956))) (node (node (node (lf 2617434119) (lf 123156241842228) (lf 2617434119) (lf 2617434119)) (node (lf 127555698237606) (lf 1008906378532012084) (lf 127555698237606) (lf 127555698237606)) (node (lf 104575551798932480008470554) (lf 7305793435686459179020) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056383) (lf 1062968272603676742) (lf 2056383) (lf 2056383))) (node (node (lf 13892706439) (lf 123158389522528) (lf 13892706439) (lf 13892706439)) (node (lf 64324987297813) (lf 118756383383560) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990851) (lf 1098997066267262996) (lf 1990851) (lf 1990851)) (lf 3359035)) (node (node (lf 14563942537) (lf 756690507358601244) (lf 14563942537) (lf 14563942537)) (node (lf 516155) (lf 990893079467360312) (lf 516155) (lf 516155)) (node (lf 16846250155) (lf 7748515307749944885286) (lf 16846250155) (lf 16846250155)) (lf 3187075)) (node (node (lf 1564815) (lf 864783495485456424) (lf 1564815) (lf 1564815)) (node (lf 1062970471896088716) (lf 101164197019656) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16443654372) (lf 16376332404) (lf 16443654372) (lf 16443654372)) (lf 1080971123422527516))) (node (node (node (lf 9731907717) (lf 878307492936286266) (lf 9731907717) (lf 9731907717)) (node (lf 6862972516324592599178) (lf 1080987063388209204) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510321755) (lf 801722100888141844) (lf 6510321755) (lf 6510321755)) (node (lf 17248952513) (lf 1062970472834891868) (lf 17248952513) (lf 17248952513))) (node (node (lf 1204243) (lf 8264898028930557345808) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 81370236092436) (lf 135801968418967) (lf 135801968418967)) (node (lf 15638241477) (lf 13556596772) (lf 15638241477) (lf 15638241477)) (lf 3195211)) (node (node (lf 12550643867) (lf 1080949679992504348) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 118760812568650) (lf 614467) (lf 614467)) (node (lf 1941677) (lf 8560172049193664806954) (lf 1941677) (lf 1941677)) (lf 774708755769425936)) (node (node (lf 15100813457) (lf 864785690750517292) (lf 15100813457) (lf 15100813457)) (node (lf 1695889) (lf 7305739390291907379208) (lf 1695889) (lf 1695889)) (node (lf 13872528070710259515496) (lf 1098997068280528946) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 94562496708652)))) (node (node (node (node (lf 1204359) (lf 878301994572759086) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 8043708252224643252268) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241804309) (lf 8560280116893024223240) (lf 6241804309) (lf 6241804309)) (node (lf 2056437) (lf 8560280143281303289912) (lf 2056437) (lf 2056437))) (node (node (lf 15944059559941) (lf 1080969474624847936) (lf 15944059559941) (lf 15944059559941)) (node (lf 855780147877691534) (lf 8855446067257749012544) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1827031) (lf 115458653700116) (lf 1827031) (lf 1827031)) (lf 3490077)) (node (node (lf 10537312389) (lf 927820693310439440) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 882796792805621798) (lf 12953526455) (lf 12953526455)) (node (lf 62129454243881) (lf 1044942872669356068) (lf 62129454243881) (lf 62129454243881)) (lf 3277149)) (node (node (lf 88521223348365) (lf 8043564134837543878696) (lf 88521223348365) (lf 88521223348365)) (node (lf 7046995977) (lf 666607514057605128) (lf 7046995977) (lf 7046995977)) (node (lf 1657395039200723052) (lf 134152767569976) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 1080953530431176720))) (node (node (node (lf 2483200005) (lf 107214061633582) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 8264979110216524578862) (lf 57727112241161) (lf 57727112241161)) (node (lf 135804116164807) (lf 108861046964236) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007727) (lf 1062968272469459012) (lf 1007727) (lf 1007727))) (node (node (lf 1171471) (lf 1008923975214694486) (lf 1171471) (lf 1171471)) (node (lf 1089971177395601554) (lf 630578720997998600) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1892581) (lf 972885281584218132) (lf 1892581) (lf 1892581)) (lf 3162411)) (node (node (lf 12416376981) (lf 963849493148254224) (lf 12416376981) (lf 12416376981)) (node (lf 138001260044443) (lf 1769567) (lf 138001260044443) (lf 138001260044443)) (node (lf 7449976939) (lf 1099008059235991588) (lf 7449976939) (lf 7449976939)) (lf 3457393)) (node (node (lf 778255) (lf 819747499211669544) (lf 778255) (lf 778255)) (node (lf 1663117) (lf 118756382900232) (lf 1663117) (lf 1663117)) (node (lf 16443662515) (lf 14497169482) (lf 16443662515) (lf 16443662515)) (lf 878304192388087836))) (node (node (node (lf 11208302727) (lf 864791194952532022) (lf 11208302727) (lf 11208302727)) (node (lf 127555698237576) (lf 927847081589604404) (lf 127555698237576) (lf 127555698237576)) (node (lf 138003542139091) (lf 8560181039900245147660) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958079) (lf 8707908146763358076998) (lf 1958079) (lf 1958079))) (node (node (lf 10035172900632860393480) (lf 6346382602065745772560) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1499191) (lf 666609717040283660) (lf 1499191) (lf 1499191)) (node (lf 7315726437) (lf 9003056024455457079316) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 972865490509791368) (lf 7084324429206577840156) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1564859) (lf 909834883244310596) (lf 1564859) (lf 1564859)) (node (lf 13429734148749317144620) (lf 1044953871946678310) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3383707)) (node (node (lf 4362346525) (lf 981877085797302312) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339945998) (lf 115457848393736) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147447) (lf 129757942218856) (lf 8121147447) (lf 8121147447)) (lf 783718705078321192))) (node (node (node (lf 1138699) (lf 1008908582051905594) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 8265006136212335362102) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1567305453124927516) (lf 118757188206612) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3219847) (lf 1099008065946943596) (lf 3219847) (lf 3219847))) (node (node (lf 10134659219) (lf 774698304234946576) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 882786897200971796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1099008067021611204) (lf 15570108452) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3359055)) (node (node (lf 12550627467) (lf 8265006121918684200988) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 1044950569250971730) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 101167015591986) (lf 7584211023) (lf 7584211023)) (lf 89619861766160)) (node (node (lf 319523) (lf 1008900880973856812) (lf 319523) (lf 319523)) (node (lf 1974417) (lf 7748515291257270468616) (lf 1974417) (lf 1974417)) (node (lf 13872528070710259417144) (lf 7748515317645549535288) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 878304193461829676)))) (node (node (node (node (lf 1335435) (lf 878307492130979886) (lf 1335435) (lf 1335435)) (node (lf 127005875314855) (lf 963864886311043116) (lf 127005875314855) (lf 127005875314855)) (node (lf 7852499013) (lf 666609713080860684) (lf 7852499013) (lf 7852499013)) (node (lf 2105589) (lf 8117459212916736180292) (lf 2105589) (lf 2105589))) (node (node (lf 95117487743115) (lf 105561169879104) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 8265105228598277226574) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1585320401457348640) (lf 129752305074196) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3490079)) (node (node (lf 5838659591) (lf 79172890689552) (lf 5838659591) (lf 5838659591)) (node (lf 1531963) (lf 12819185706) (lf 1531963) (lf 1531963)) (node (lf 66528037642281) (lf 1044943972181000228) (lf 66528037642281) (lf 66528037642281)) (lf 3440993)) (node (node (lf 14832378013) (lf 837761893560385576) (lf 14832378013) (lf 14832378013)) (node (lf 12175256455500754599946) (lf 7305577260705321746440) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194349) (lf 14497120324) (lf 16175194349) (lf 16175194349)) (lf 878294296783290396))) (node (node (node (lf 10000343173) (lf 105557411659811) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 8265006131814288850990) (lf 57728185999369) (lf 57728185999369)) (node (lf 9076798002144061571222) (lf 120955675049996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138689183988937637950) (lf 8707908145663846449220) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5301985295) (lf 117660831383638) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579221) (lf 12818907144) (lf 31339638579221) (lf 31339638579221)) (node (lf 1876131) (lf 8117459186528457113620) (lf 1876131) (lf 1876131)) (lf 3162419)) (node (node (lf 14564139159) (lf 6715371533333206204444) (lf 14564139159) (lf 14564139159)) (node (lf 12550774941) (lf 15570821224) (lf 12550774941) (lf 12550774941)) (node (lf 8255266859) (lf 107763280150566) (lf 8255266859) (lf 8255266859)) (lf 3277173)) (node (node (lf 1319055) (lf 8043618178033072422952) (lf 1319055) (lf 1319055)) (node (lf 1810629) (lf 91268592222216) (lf 1810629) (lf 1810629)) (node (lf 16846315699) (lf 14497235026) (lf 16846315699) (lf 16846315699)) (lf 927848736091652124))) (node (node (node (lf 11208417415) (lf 981884785264377910) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 1080969471201902644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 138003407855771) (lf 9002956940865608237068) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034785) (lf 990910679370924114) (lf 8658034785) (lf 8658034785))) (node (node (lf 1224996691971768328) (lf 8264843985735028801552) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93696104730989123407757334) (lf 9396019212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852630117) (lf 118758396182564) (lf 7852630117) (lf 7852630117)) (lf 3473729)) (node (node (lf 972878685320413320) (lf 8855211860285916020764) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1441187619047669792) (lf 990899676537126980) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16175177963) (lf 108863060230186) (lf 16175177963) (lf 16175177963)) (lf 89619861889040)) (node (node (lf 6510092321) (lf 783720896652492844) (lf 6510092321) (lf 6510092321)) (node (lf 13893197967) (lf 129751499767816) (lf 13893197967) (lf 13893197967)) (node (lf 16577781975) (lf 8560172053591711318066) (lf 16577781975) (lf 16577781975)) (lf 878307491728326696))) (node (node (node (lf 9597722763) (lf 102265521111098) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 1008906380142968886) (lf 59926403964941) (lf 59926403964941)) (node (lf 1810651) (lf 91269397528596) (lf 1810651) (lf 1810651)) (lf 3178765)) (node (node (lf 12013723795) (lf 7895981161854204739600) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 118757188689940) (lf 35737953558581) (lf 35737953558581)) (node (lf 6912794663) (lf 891810587452260388) (lf 6912794663) (lf 6912794663)) (lf 3490127)) (node (node (lf 1286173) (lf 774711498374479912) (lf 1286173) (lf 1286173)) (node (lf 125357547602052) (lf 129756868477023) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175194343) (lf 120958225186866) (lf 16175194343) (lf 16175194343)) (lf 837759150552727568)) (node (node (lf 1400995) (lf 7600878308063751618604) (lf 1400995) (lf 1400995)) (node (lf 7718264915) (lf 8707745983091911983112) (lf 7718264915) (lf 7718264915)) (node (lf 8255266875) (lf 8707746009480191049784) (lf 8255266875) (lf 8255266875)) (lf 927848737165393964)))) (node (node (node (node (lf 7158066364012550996100) (lf 981891932828155950) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 1080958476622889004) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1761367) (lf 8559955859918876213260) (lf 1761367) (lf 1761367)) (node (lf 2007261) (lf 8117477227315245695044) (lf 2007261) (lf 2007261))) (node (node (lf 95117487743109) (lf 981897981551394894) (lf 95117487743109) (lf 95117487743109)) (node (lf 92484965266054652776169490) (lf 1080977168320561230) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15101305049) (lf 972875385979420692) (lf 15101305049) (lf 15101305049)) (lf 3227941)) (node (node (lf 1499287) (lf 7896071233846752313360) (lf 1499287) (lf 1499287)) (node (lf 12550824107) (lf 13154902084) (lf 12550824107) (lf 12550824107)) (node (lf 132506789388457) (lf 1098993765584617508) (lf 132506789388457) (lf 132506789388457)) (lf 3539297)) (node (node (lf 14832345229) (lf 981877083783725096) (lf 14832345229) (lf 14832345229)) (node (lf 15772278987) (lf 8559955857719852957704) (lf 15772278987) (lf 15772278987)) (node (lf 17248952553) (lf 134153572876356) (lf 17248952553) (lf 17248952553)) (lf 878296495806578716))) (node (node (node (lf 13221666949) (lf 113262784528436) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160359) (lf 8855446057362144362542) (lf 128105521160359) (lf 128105521160359)) (node (lf 15034163414) (lf 8560090967907697573900) (lf 15034163414) (lf 15034163414)) (node (lf 2105567) (lf 972892981521170502) (lf 2105567) (lf 2105567))) (node (node (lf 13892722831) (lf 119859854639194) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412501) (lf 882780300131205128) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892515) (lf 8117513229723985657876) (lf 1892515) (lf 1892515)) (lf 3359031)) (node (node (lf 12416360585) (lf 7895963154052764991516) (lf 12416360585) (lf 12416360585)) (node (lf 1581213) (lf 16375513183) (lf 1581213) (lf 1581213)) (node (lf 15906726059) (lf 134151559610406) (lf 15906726059) (lf 15906726059)) (lf 3449251)) (node (node (lf 1564827) (lf 7896071247040891846696) (lf 1564827) (lf 1564827)) (node (lf 1810573) (lf 7231889363602151653384) (lf 1810573) (lf 1810573)) (node (lf 66528306159669) (lf 134154512400466) (lf 66528306159669) (lf 66528306159669)) (lf 981891931620196380))) (node (node (node (lf 2751602697) (lf 1080963977066709046) (lf 2751602697) (lf 2751602697)) (node (lf 129204361732267) (lf 113257751363636) (lf 129204361732267) (lf 129204361732267)) (node (lf 9224371956933029675162) (lf 8707908114877520871436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657838145) (lf 8560280157574954451026) (lf 8657838145) (lf 8657838145))) (node (node (lf 9731940489) (lf 6715371526736136437776) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 118756651819020) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852564517) (lf 11945787428) (lf 7852564517) (lf 7852564517)) (lf 3211591)) (node (node (lf 6107144219) (lf 8855220867485170778140) (lf 6107144219) (lf 6107144219)) (node (lf 17248559289) (lf 118760544133190) (lf 17248559289) (lf 17248559289)) (node (lf 16175177901) (lf 127554758180906) (lf 16175177901) (lf 16175177901)) (lf 117660831105059)) (node (node (lf 1319057) (lf 7600842279266732589100) (lf 1319057) (lf 1319057)) (node (lf 131405532717255) (lf 972875385174114312) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528440393785) (lf 8560181060790966075442) (lf 66528440393785) (lf 66528440393785)) (lf 107213658980392))) (node (node (node (lf 11476787339) (lf 963875884313002048) (lf 11476787339) (lf 11476787339)) (node (lf 129753983303820) (lf 1080966173204283450) (lf 129753983303820) (lf 129753983303820)) (node (lf 15101304989) (lf 8707610881700160389140) (lf 15101304989) (lf 15101304989)) (lf 3375377)) (node (node (lf 14161436819) (lf 6862972500923845558288) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023607) (lf 778276) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638257831) (lf 891813885987192868) (lf 15638257831) (lf 15638257831)) (lf 3342675)) (node (node (lf 10478164982626875817996) (lf 7600833269868454576168) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1035945575865442498) (lf 5460866824533992112136) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943791) (lf 107764488110136) (lf 16040943791) (lf 16040943791)) (lf 927831143100301328)) (node (node (lf 88255274414894044227608610) (lf 7600896322462261133356) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 133605361344659) (lf 8707754990291166740488) (lf 133605361344659) (lf 133605361344659)) (node (lf 2056411) (lf 8560181064089500958776) (lf 2056411) (lf 2056411)) (lf 981891932693938220))))))
set_option maxRecDepth 524288 in
private def p28179 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d3431b44ad8e4212b20d8c69703611a5634a81b08d271a640d846738d2606c2000c673000119c633880008cdb19b4000466b8cd600027b0c3d3074d0c661a3831886370d1c18d431d868e0c72224c4850891108624384208847121c21143d189120f421cbc367072d0e6e1b3839a872b0d9c1ca4f5f8906126224ac4830929125e2418496995f075c657437786d60dda756c48d1d590d860f483609e3b07d478e4f03891e3c0a790c3711e413d760ea849a9cef197c73b4ebf89b63afa76ac3471da93abe1a98eae9eb7139c74a4e8788f23a1a148c35305210a5e1a9829687c312441f0426783ee099a135c1f704d509a60fb826888b7123422d43a786de0e9a4d7c1f9135d0bb61a882ec85e30d4417842f386a20bca200c37108010cc61a78330843f07d410f421b83ea086a110c1f5044109b60fb826c855707e415542af83f20aba204c3710811100e1b88402843307d410c438586da0e1221dc48f087510e62478438886f123c21b42eb86a20baa177c35105dd0ace0fc82b2855b07e415642b183f20ac2137c1f704dd0e1e1b6838687070db41c1437f86da0dfa1c0c36d0701101e1b884068867123c2194435891e10d2252c48b0949118e246846288bf123422f445d891a1172230c48d08c1351e1b68d469e370dc478d4f0783ee3c1a372c48f0dc93b460fc8ed09d6b0d4475a455183ea1542149c219043e140c1494f59830e072a355c73f0d551b0e36187078e3a1c1a360c73f0d813d5e02981ca990315ec2d04c7998f232027aac053197a08727a9c651051a072a6a3c05b0a120e1a65ec0c50182007a657c4830cbe126263dcc7b082a10446574c7b997a1074711440586e2101263ccc7918f610746a34c79882a104463c4f5188da3cfa7a7c1cf02ba05f27a6c4151c493d2e20e84151c4d3d260b880b903953d1e32b84871e7a0fd4384870b0e9e1d2c3898701093206942104f4589c6149a7a1c6571e8311b4794869183a21c7c0be86dd0d213cfe0eb8f249e7b05842fc83f508913cee0ef814c893b120c24e437780720dda79cc4ff0a4d3cde7168cc50832399279ac5770aea132a799c351023e0baa798c163003d3cbe241865709323cb62f38f2b8e2e1cf639f873c9e53120c0e8846d0931398627f85229a9b332c71a84131cc1352631d86430c4510162dc8404990332046a684131a913c9e6cf8c99082636fa202c0ff08093c96241865f09323b6c7404f23836606ec0a64f2181ea101a78fcf191e3b013c10f4f1b891a123c2004f198a0e140c32842a183e60a8278bc1d902993c561b880f508093c4e20c84131a393b4e3308ed29e230dc42024f0f83be0552786c11f05e13c2e1b684fd07053a760fa84ff04351ac674e86b09e1302cc1424f078a92021c136429586a60a52782c2911c8b160c2bf84ca84b307c403882589c2b3914716838d1c2939161c7838b1c890d86334836087ab0f541d34f03824210da780c1b30376053a77fc1b303760552344c7110d1130166028c1108222fca77ecefd0836103c6034efd980a10546084e838a123a0a77dc10902f91c1624386ef0dea1d3c398867f0e0a034c0d284229df315c41a580b305050d761a281d706b9126e241865b093538ee26d853503e201c475f82570d5e1a6a35bc7470d6d055e0ab84df09b638ea0abcd1109ae344a0a9c153036a055a16ac34905a939de1a28e769def007c74582a705dd3bd62478e8d003e058c0e54ef38da23bc63a786b09ddf31941138c769ddb1c54345c74b0d153bae0f08ee982420552773c5911d3a1bba772c5fd0bf6132a10ec1f504393a0e0fa8e829dc70d341b04ee189ca148a76fc15f08953b762b885909db71b6438dc71d0e353b6601d80ef003d3b5e08f81e1061e055276ac5f902c20c6a769c5750ca13b462dc80ff055d3b3e05e81e501c93b362d485c69d8312b476085528e931354101469d810612fc25e84b904de05ac00f46758d3a1d2433a4ecb81be01b2764c6010ca13b1e33086229d8b12a4761c7250d3d3b0639187470e413afe0f6802b04f2081275ec5330a9d3aee0ec81509d7302b40c2818f03953ade19281ca8e4b1ce439240dd832a03740564eb58bb604ac1774139827204b40e54eb389be0b1c10246e58bb604ac21b46778dca1d1c33b4eb1836e06d414a864905e13abe2bd82949d5b17fc22f455580f602b22a8c4ff047e0b7c02b821e8953155425485509d5704ec754c12f03953a9e29985529d4b132c2c385ab0ca103be07880ef03953a8e1a982929d4312442c283e09cf707e473d4e9f8c6e16443a68e9d8e9e1caa74dc7470dc91abe3a386ae8dbf04840e5466f8cde1b7a74cc5531d2f1b943a387228d531d24354428f86a60a3a353c7470d4d3a561b583769d2703d40884e9181ae3a3e38c86838e621a0a746c1250252007a745c1270246007a744c11d0236007a743c5ff02d2117a742c0b301a93a0e02d821e9d030d141ae49af81e60aba4d3c9a7060a0bdc18189ae934f269c53982f9138d269e17d8307134d358661382791ac139fe6108cf104ee337273ec279187939ee07985af055d39e60ec811f02a9305e20b840b1c112fee1c4838f17f508060f682008c7f190431f8b8180a6015c0e54b7f80760442011cb8116fe008c0138c1696ff2e045c7802b16fd2e060128029005e2e0273bc1d706b5) (q (ReplayFast.packedGroup 6 0x8ec06986830dae1a345268a589fa325a47d489f308da3dfa7e7ca4d04753f36747849c9f9702cc12980d31df23f26778867e9f7b070c0a64fa99f523ef47e3c3eb14d13f160f184a49f533ea47de8fc387da29a27e0c2f502993ef619e896908da3ef27dfc0b707a13ef652c81cf1e493ea6535833d14b2245c7d48fb192d23e5c36b872f0db21bdc342865d039e3dce7d88f729f5325a419e8a59039e3ea27ddc66714993ee63058462949b0784526415b82b605f27bfc1d101223d747bf871903561a0c0694fb780d63ed60ef80e49f67047c1774f878ade3e1a7d8c3e314be15bc7d7c0b507a20e342c84fad8cd207a45264fab816618167408f8901a50aa6302816b05520cc27d1c5711ef5096e12d8ea29ef73e5c7aacd310b1d29361898ee2934b05842fc831c8ca73d4c069423b8476194c53489a5149a25a419f8a5903ae1a341f786d9122e1a147bd4a4d8ca629a4236865314d2074411d89a51e4a296419e833513e629340ae83ef122e02447aa8f7a9f2b06dc0e1814e9f23013c10e4f8589fe08727b8cf891d01194e1f5823b934a29ac11d86531ee229a47d18f8514b2075c740833b06821b6436886d7149a27cc34286c70e5e3e447ca89169f233e147b88f9114d13e9e0b484609f473dc4534896903a23e147c7cfa714b13e362b783ce9f0b199411d4f718476194c4d2866914b20fb41f1891714be074c02f8f8c847708ec4d28a6b1f0a0cfc1a08a5913e63e3c32e8a6903ae3a0436c86d70d0a1cbc7b889170a32017c2c6827901ad3dc652c8a6b0cba3dc44d24f8592d23e1452c81cf1f463ea65348fa788da3c927d2c39d08c13e8e53589a512d23e1452c8f970dae1cbc36c86850cba073c11d83ed122e146402f85910b1a035c2978f9f89b609e475f8f9d9d86154a7c2c969134a29ac11d833d066a27cc526815d1f3a29a47c28917012211b47bfc1d11efd3e1653589a504760cf44f98335149a3e7453481d11f093e760ae83ed122e14647cf805f0cfe1a147ce86c70e66189418e82750b193e861d080889f3f0fb448b81cd00be3dca7cec1cd07c63dcc52f86850ade1ccc2c84f9b82963b8a7ccc39d0b2705cc30584608b1b164c314858c9f2f073c7c9c65d1d0108ee4d2823b067e29647c78a690cbe075c74086d90d0a3e4c48b8f971ef7017c06a80b51ef53e5e7c9891704760cfc52c89a5068227cc7c78a6903ae197c74086d70e5e1b4436386d90d0a0cec5268a6b1f2b017c28c80d701aa16442c98277035618bc18e4f9384760cfc52c89a51f1e29a41f78f9194b2075c4d2865f1d021b5c3978a6b1ee30f9c7b84f8f87da0fac1f1891714d6297c02f81d30cba3e3605a8e811f1703547c4c6850db1298e05e8ea28d1b197c740423b847625a4531846d14d108ee4b48a6314d208ec34689169eff3d74513ceed02fd1a360e88f2514b20cf419a89f3149a02440ae817f0d1a1a2c341871501a63d7405a8f7e847725a453181df14d207447928a59067a0cd477182f5061e08ec1f78a6a847729340ae81d11e4a29644d285190cb63d7c38b87150d561a2c11d817f00ba022c5134f87816a0f3a7c2c3ef07ce29ac52f85190cb615bc52585909f0713942934f818e5e16427bfca6b1ef70f9452f4a6392d2078c4d283ed122e073423d84a5087a017c5318f730cfe1bbc7bd4f7d8bfe11827bdc3e307d6297c53580b51ef315bc7bbc37b07a134c636d873494973db424e4a27949629344f989a51d9e039451380bb0172094c104821904ce34c27bac04d00d93dce06a80b507c6297a7b8ca5f0a3215bc2c84f6f9ebe3db638d87329ed71bbc33f4f698af63a8a7b3c5851d453d962b982849ec7139c27e852698f731ec7934f559ea605fa782c0d51e0a16427a9c6830d193d260e181549e8f3d7474780d49e7b08bc6774361869a0d8278fc6970e250136025804d03953c3627185229e1307847714e919d223d720d8c1b10e413c1634387349def02d406a4edf99c613746794ed388223222765c57b05213ae607f85b905613ace001800f02213ac61a98f529c7700ec75c43d586de0f523aac3511ded0a4e0fa82928ea717347a3475186a23c323a7c3531e091d360fa8f1e8e9707d47aa44998cae12623a4c4d70aa51d1e2468f488e7f121479e47398bfa3b4a39bc34b1e111cc613c8e3a8e3b121476f471183723ac2386c02f1d651b760f6874881bb00d406e429f806a3b2a0f9c1f3053d07f60f681fc85070d2c141425783e2095a16bc34905ad08360f7820c841707bc105428586960a121ccc36707310b4e1a482d2840707b410141ff83da07fa102c1ed04090d6e1a2835a86b30d141ac4357868a0d5a1bec36506f90fe61b483f8888f1214223444b890a112a1e7c489079d1a4e36e86928db71b7436d46878dba1a1a0d8c71d03611a3e38e868e8def1c7437b46cf8e3a1c32342c71d0d091a9636786a48cfb1b3c33e40018e22000233dc7110cf51bf638886fc8e5f1cc439746f58e621bd2356c7310d591af639f86bc8e071cfc38146e38e7e1b8a385c74b0e151b263a586c88d771d2c35d46978e9e1a5a339c74f0ce51c263a787088ddf1d3c37746c78e9e1b1a35fc74f0d7d1ca639487368e1f1ca438746e98e721ba233cc7390cf112b63a384ac8cd71d1c33546378ea218da390c7550c6d1a663a986368d2f) (ReplayFast.packedGroup 6 0x438e0398092a1c3052409b81caa1bf05a423150dd863e0ac21ccc0730731436e24f843e873314cc1cc42598a6a09dc12c50d985b2087a86bc4f5204919b6354866ca1ab0b6415750438bb6410a74cc0730a663a641cc50d38056009c5c350cda19a2c7a868c4df0b46080c15086b70d35433e2d685c6a19b2bac20c841d21993fbe0e78feea19b2cf430f8b32a19703a408550c98a6a154a863c6590bd60d6c862c6db0e89430e32c835aa18303d45bf50bf8a6a153a85bc4e3216d42e61a78351211942a600a82aaa1470d3c1a8901896970ecc1038244961b09e41004abd83fe2ab6761854e87670ecc5a58afd161a088c11a90a887672d2c1d98aad15fa1354100869f0e4a2af41d990a315fa2d2c26a83a91d4e2c9a55ecb390772428a1d9d0a306e62bf458690b907662af285ccb0d04e2427c57e8273162d42a68388ab6a1472c7c5a58b0d21462b4e1c48b22957b2c34138909f15fa2b4c13a90be87670f0c1d990a9217d2ab65868afd006600841a88353155a013c11084af1d2a2c7a556cafd004e00ac0198b4b157a2ab25a5d0b9166d2af658690a307762af41c68b4aa17f2c34138909f163e2ce458b83c304e62b5285ec5ad1e2142e61a88b0d06a63a741208ab7217a2c3485190b9163d42f6586835106a613fc11080031eb542ee0e281b902a942e61c58b22a16f1674290509f869e0d441a98269213e099a159c0f3056542d62f2823aa16716b478a50b186a20d3418a50af869e0d441a990ad855a0aac25d800f044142ae0388092a153191c1a7864f06a20d4c13890a90972152c110800d04cd42a61a7835304e209d41348b16a14f1524043826ea14b009c15e86dc8ceb19d410046fd8dfa1a8a851c35106a64286284805b0441427e25c909d801a088284dc4db040a3b0c75346a180e61a8284cc4250e5301441c2407580ea14e41cd409580e60252350c6a30cf602522e2c6a10e52171284bc34f06a203fc2dc82b2a12b00fc7ad5093869e0d4c8415091869e0d4c52c4fc1838a06e47e0508f838a06e40a6508d8b5e0ab2845cfdb0129422603880948cf319e434f5087807e25a2842c5ad1fed420e03d8266a103145411d507f884a3c5283ec42520f713f41c25079807e3a5283bc4ed06ed41d62738376a0e716b4790507186a20d4c837c04f043141b632e860583a618121fec4bb07060ff2835c1f703ea0a421fec3fd08753f562db8fd485a7173c14d82fb05a5400e00f8cbd200541a60f18121094a18ec21c50678b9a179a7ebc0b71fad4196090814ea0c718ec32485a0a0c305cc305845ea0bf02e405d801ea0bb05940b18fe580ce3f927c4cf8906b5416e2ec82f2a0b30774252463f8c7a18fc14a505783aa3faa82ac1d5093918de3648636a0a7369c1c58d9aa0a308c4677504f978e362c11a8ce09db301ec0fb8ed8a09b07440af8469144f289c7af504b987209e46775049985609e467050478a2a2742822cceb1b8a09e461a5043825610ea73eccf31cfa374a820c5cd0bd503e607e80f9039540fe1a78167039540f61398afc9f4305940618fa085ab046416a503b84a6269281cc521049540d618e90351d011a3612985f902c21a3481bc31d206b1b2436950338a7e09aa818cef3050540be0eb868c9f1f11dc7c7491b85ee246a816c5af0b8d40ae0e98ef90cba3bc4368835aa013057c2358efa8a5717e480445298a5212bc2955029874e0f1a747ce8f01a51a5634a80d2a04f00d4056501fa03e05b4155502580860832808c5852021408e14781c305e5407e768901f0559408615e8bd8a03f16dc22f412382460baa37ac6f50e31407617585d50561406e14d8ed4a03303cc1555017825610e280ac1210871404e65e829488bb0dc41b7845ca023032414a500984a63be4804831c85ab174416a4ee9874a05c423046f39dd21bca807c6930df140360b681caa0170c3477190018c7618f480050098d921aca803c03b0aa9401601d80aca00709747514fff841e0a4414786491ffd400610782951fff070c1784ffd8a12016c1c24f6781923d9a0adc10502b53fee2728e949ff300dc026801e9fef13942e34fa58bfe3e927fac4b10982171a7f9c5fd04d93fc638587149fdf3a040bf8fed8d1e1b627f5c0b501a53fa6358858e9fcf058c0b2801e9fcb018c00f46958d061a527f1c70b0de13f8628c805f1e093f7e27685c69f9f15c405987130e323bc4341872f1df23f3c0694fdd8aa63f6e33e87269fb3174c3284fd78ae60f3a7eac5b30ca13f4e74a83c69fa315cc1414fcf84ee163a256c69b0b4612b27e3c66b0d3608127e1c15d02fd29a605980d294b314fc134496989da3a5211dc96907de08ea36fc48f0dbd08ee11d83eb12d1245e087810d003d08ee48b8a690476296432f81d51f633ea43464f7384a60c7211dc9691f7608ea774c703084529ae21e8ee892d33ec45358969067e0fb452c89170cba074c7c986d70e5e1b6437b86851ee53ec65358a690cb625a419f8a5903ae3e4c7d4c6d90e3612727c7c5ff02d23e92525ca4b0b1d27ce0488fca92d327cc4b48fc29ef719747bd4a5f851e0a542bf826c92d325a40e88f8f1f9e25a40e886651f1d27ce52f8a6b13e63f1a52fc91713e629a452f8fb114b1297e4f98a690cc63f3a4f9c9171fa229ac1f28a5f016a3f44535866112d23ea44f98091039a))) (q (q (ReplayFast.packedGroup 6 0xbbc1768127043947f6089843aa3f7048421f51f982ba3bea8fbc1f503f20bb2795cf2b0bd9160627c85208afb16042be51f58a2a47b22e0c5c11d8104a621b843302520e0a8f9c37106da10ca805c30d2016083c38851f1834e0f42401c8011006132a8f7c6f71ef147b617f918e99f30afc67c4d179a2e0e2c68751eb816a1bca8f4c5150a3626128f3c1f703ea46222f8ce8d087117b62f886270bd945868c2837f070641940079161031204428f2c1690341478e06581ca91ab074446a51e188ee11828d0c65723412ed65da8496a3b310e48ec8432a3bf01fc13551dd88c606ec21d46f382320dec2e886f288f311e47d3519f8cae127289fc015001e032a776c12b05e533ee33a8c6b071a060a65dd19f14bd18de1a486368d231a447af46758cea32ec67d8d2c976b3bb489f418383062ed267dc2bf058e33ea379c6f307a1476e3249190a3b3049420351d780060e0a16ac3f505a9475632d849ca3a7196c24a4cbb8cea31ca635ccbb18d5385628a858a835b06b41e84bf19c2a2fc2683c38f071a341a8e0cc150395162e32d858b093942ae07d81ca9c9f13dc1be406180860182723c12b05e1304e01982029817304c71b838b1c9d1afe0cf914c85af1afc16b4be381f6470233cc02b215619e41004b8f981638bc1c58e4683072e3c5d082bb17c506060c081a3030547460178200a39f05748e6c1091e85460e1c180c5051d34668db805b2305246648c82fb121926b64e282ff135933de02b821e98d7346463582bf19ed46f603c91bca3973ae417951c98cae44528e3c4770c4547160b98330a36f016c10e51ab80ae46da8cfc0c1233d2ed65c78bb497f70d6c86285ee97e330245fd8bf0982b06f48d5828e9803300460a838917f1470e02c842d0709470619082b0a337191431e919aa37f32cc6f08ccea217000c88551a5877613ba67fd1a513f60bdc5054cfd99fa33fc5d44cd3857e334a8dec18b015946ee1218528a3730c4c29451b785be087a8dac14b026610e28d9c3d900b60e0a8d8c43d202946be5d78d0b0716345267fc38b19fd469e8d3897ea35b1cec3a286bf0db60b5c0d2835aa3570c940418a5ea3530c9413651a786f626028d2c2fb060a27d28d1c1d7222946860e89114a33f01ec147519d866a0ac28cdc47b0c45465e0eb9196a333070c0724e1b871a0e3c70d51978cbe3ea67d48e76a32b07947714f1f8bf23c7a8c9c0150159445688a849ca323083c869518f8b9e17ba8c6c0511e15462e39e872ca31302f4147458b8e321cbc2c5517fa2fe26128c3c1b3037a03928c2c0510705460e2c29162a3030f648b1517f8a2a261a105c281041545f60ed80e49e370a241344061804e018255ec4db15792e4e78d8b92a00741ac80143d58a820f523aac4c70ea937ae0e98deaa287119c8a150d1857a43428bdd04b1b9d3e8e32e8fa29f57074c7d5474da0e21d328adc0fb22b545660e89158a2ab07548aa514588d24512898c4d522612c360158b0ca27700bc89d4ec9869e3b228bcc4d91d4d18fe062863e9e4b07547924499890612628bac24122e943ae3338ee2a0a3049c82850d7845e435a869c11f21d541a601990d29f4b10f48344e8788ee3e92535c1e314d51c360f6870c891b1234743517781de044280bc5db202d45d62728f38a2e713e427d8650a2e301ec03b8ea2a2df3d7c37a83d09ca7394c73284431cb145b625e84b50a4145ae28d85150fb145a602c8380a2cf06ec0da81a087fb003c09283fca2cb15041d351638a020e0a8b0c64f0c92123c094843922bf01540e55051842a0bc2779c23720a137ae1ab8ef30e6d378620b841d199132ee6f082bd057632ea6f0cc9d058e378233ac6751bd60b1c6504675857a0aec6674061844e19d4030515d8766089c55b515b838206fc361cfd50561124624880bf03950b5608c85d105ee0a6c21086c305a945662348f5ea2af0a6c1654faf8ade02d436c86d70d0a1bdc3978faf01a915f62be84caa2ab02cc7478f5ca2a707a433484a4a2a30e6429983c92246153a8a7c07b04d9453631e86450c45452e0ef87471fca4036246900ca29315bc87d51479d1205328a2c15f227d450e39f8ff1092d45060e8817ca27f07440bf4fc3839e194e04880b50ca63f0a89ec19900f609ec802513b8582080a89cc657209944de0798110a26b0814085c6a30d12042a899c199200942d616290b4a26308d410150a5846a4292897c07b04d544b60cc8b7e9d230754748512b855e0cc2894c4d50401449e29f826ca24b075c32f835b1db632ba891c58907e1403e80783cea24302d40ea8fcd9f9a035288fc4eb1d29447618f911b8b5e446607982b0a1bb16bc86e46998bce1cf434c51178ce21ba41cc51159e5617ba889c00709663a52888c4c10811443e0438549074d44362d782b0a21700340565109863e0d0a7e8c0b71fa1441e2ae83f0a20b0744881d0f91ebd44062ae85a0a06302dc2b99030a1ff19742b781d321fb3e041ad50fb8cb63d7487ccf6d0b2143de0528fb68c6f17e431b901aa1eb19741ac4f819f021b5a78dc5ad1e3543ce07a8402a1e30b1c10150ef80a20e0282cc66308fe4162876c1f5048d3b263308ec8a1d70c441784ba78946038c1f84b9381f23c425c7cb93057a0afc5c74b9397260b1c5d350e98bfe116a873c4bb043d439613584b90439) (ReplayFast.packedGroup 6 0x3722569c529087a077424590ef15a6062c7ba4ad3963e2b4c59b526b9b3236e42098c92a397191431c85a0a06b19549354f938256405c37291b72395069e08f82f28347094c32e857103460a0c0d381ab2069068e3598ef10d921b4418e81a31f254ae67e88fd70dee1ad295bc51d0a3e3b927aac65d1eaa0d6295ac0ab014638ea959c23f0a51441632d91049c9339b41c68e48a5630a2494552af9b9236941c48d98a55b30e41398d5ea4fb462c2f3468d83ae1a323a9c4670ea534ae2708d2aa4e3153493e52378caa48da7dfc5731f7d3c6e2a18f1a87fb174c1fe5131804e44c2586c4db161911e62ff84789c8f176c72351b78a1246da807c489201d36066c58d7f07123602881d27123a939fe69e822519dd34662818d189a87382c68082291a8516562ca91029a9f08a469a4cd79a9e08cc1168cd69a9f348c1128d4e9ac339fc94d8d6104e630ea27cc4f909ce1492955c8b507ea22f2954c05122c54a9e09981caa54b33ac6e182291a754a4e28c858a87bf14041ef9184a517013c7044ccf9cc6104c6674f279e4e4a4c63a4f27882210746364ed3a5163b4c79352a3a546326420b8c88a547106c20c8d9e9ca3394417e830914ed4a8605e80e4a53f140c10d4f6f8cb63dbc2c74cd999b2490294ec97d130e0bfc4bc529b9cfe09d46b052999b9e2f5c11a8cf0a52f466478752958a020f642c34f3ba332053a73accd91f253946548830114dd26ae4e189ab05fe274a6a2c1d703a224ea696cd8b1afe0e3c5e34b8997120e245c64d03871e0e2c7284cd99a62498a638cd1d18e210546944cd59d123cea652c4dd1a592eee6518ca9082232925dcc309060227d25dbc231176d2ea626f8dd29747135473a422f845e2ee45d98ba3045a2ea25dccbb9046608945dd4bb997722faa117c22f046e08ac1188cd8845f351466a822f1a05351611a82271a8934ae26c84d31a553b7e26a84db09c238da704c5030439301e6e9841d192d2ee61148bb897f33b7c26f84e11b3d2fbe5f7841d082638225f7cdf9082a37ba5d0cbef172a2e642088ba097df2fbc20e8413180d2fbe5fc841517dd4a4e2098d1ea52309d4641528f9ab609d46e252899b8e10746484f3d9e7a2f549448ba49e7b4a3c79e8cd0a51f08d41138d3ca51b2f541198ba4a5173c9c20a841d1b294a2611a8229176d4a1e6848c69082a344a942cbd7177b2e9413a8bbca5072f4469d822719d54a066d18d9707162f4293fcda317a20e346e1510389f23c325e5d05317aa2f2c1c48bc8a0a7414c1c6838f1b213e7621f8121087526b64d689d49cdf196c8814e5b9d120552717ce2f1cde104472d466d81d619b2515c2791f3916e62dc8a2a9fbb136c10140938a6a09dc0388fdd012549f626c8156895b37146ad8dc71b8630d46d1904519d632446ba84cf03e214d4014836509e612b4102527b9afe36041c58bc6a4f336746d4838b17ad49de6d18d970712370a93accef1abe09d46e752739aaa09d46714d5799ca09d46ab52718cb643e27c0c65d1f023e5a937c1cf249d47ee8fd814ca4db094c7e8526ba3aa145487c52698a2a164265fccbf082232c28a0c15f08d24502933cc351b8633ac6ad84d50cf1499661c85e51879434607490d0a4c719742c74ed39da6323a7b6cf6d0b1949866c38dc30bca371a627c38b189d292e32d8a4a9f63075c32f8fb0a4bf34c47c9467984e619e292ec069049d48fe00781748c9f193c326854304de48fc03f81caa4b73ae482151dd8ad20f441e78379072647727d3c049041911d623a8fa6947b02d40598a3ca08343148205259887a054292bc1d7093949562369204a467093c123806504413d5e327864d24663d5c11052538cae173488a4a2b81fe101a510c4730c45246e18282ff1441246617b8a2a9217242c48c89249217246c18282ff1215246e48d823aa4a3108c21d51a38b9e0bfc8d1524f8b9e0bfc5fd4e4f8092393a903c5c3240d49360ea91c8a34719648d1524b8cb21954491524987163922923c1cf17f549162998ec0a3bb191432491dc9bf737ec70583891be142ae327864d01ee42aa921ccc91a4e0aec6f452418cba0d6a91fc083246148f628a8674a47712fc2628586a473171c3115217a42e19d291bc6570cb22a3a91ac46915192fee32c8bfaa467015c90e4a758b9a173c53a52318a8609ba915c4e50b0147d6280837e83cf079c2525199836a46628d6c4af24551b4e8d691f48d771aec369522fa0a21d522f8d1f30be148b60fb827ea45712c42c34fed839e48347f6817a94e72a2454286f314e5487632786450c9a18f490e52299c6a39cc1c48e4c981f14546078e4b071638ca913c07900ee072a912c03d01594706327864d05120a2c8e04eb78c9e193490991df1d6d488e00180050195488607d83210555108e02a8382835b17341bd81ad084546d68c291b4a43f020c0e5521d9e32088290dc2b105e548662648406a38b07dc0fc8883238a219290bc5bb0bd93c7e2418f1f22b148568c585eca427150c134502383ee07d40fc9022a36714048d9521186f6127437a8fbea41f00441c151d780d6047c1888f0ea2c3078c2bb85790c7a192421e91b1094a475c8b0520d839e0d6a8fdd1fb02a5482e0fa8244a41314348f652078e7a17b2902c3052249480e25d84c10b0d48068b1843aa3ff12042ae914c824f)) (q (ReplayFast.packedGroup 6 0x358448e450b8cc6077423e8fa501a206841f583ad14fe0e9c25c84b1098214842e3850a94ff12342ff90b30c4524764c08985130e06b44bf433783ba11f406881bd0342043c23a891d066e477c81984b10a923f4a48ec26704de429c13e84b11fa511d623a891d01820cec667491d923a416409881dd06a6122c7ac4a759ffa0a542c291f494330db450c4a618816105c7314a39821e04341a98cbd0396059448b4475923a41640a1843d1ece043c0868a3907d607742458a610b0647d453a84b708ea149474a8bca94eb04340878a611ece47d409883531eb2286465e4a61a0d63a8c1488cbd1ffa28661b5916d1795247673a863d0b0a077423e80d1034205a451c8f01087a47d42b481630806459c0a682f5230e059c0de83eb1dba0a3c9598341067e28641078a7f17960ee48a68d610b76298453a918b11fa284c05a891c943347d42b48bcb077245346b085bb1eee261450f8a151432146c1fa8dba9eef32ec4c388fd1426282c28c90fe9e9708ec4f489eb035a27c276ec1dd08fa03440d0816502ce333a73ac47d01a207740d0816702ca06f47518ccf88fa198c1a0826d096213042ac8aa98bfa48e2545c23b0a362a2a51cc35303ba122c51c812d1552059406081ca9553077423e8a3902820f8c252863d0c76043c08683eb150e47cc877916d06d649da543d06b003e32f402782949473034423e81dd034228e425283e3087a0d045434aa3999e3d2c8df4a8b8a2a268a543c16902c6100c0b28167037a305454381f5009e3a8c8b28a8b15a60f1c01c801e95170ee430e8ed2947303440ee847d034206f41f6816502d2059c8b3863d052a3a8c02784a102a20f8c11e806d007228e4783826d0a7e0f1a51cc27d14710a5e0fa8296950f3c1c136853f09620ddc1e34a83801200440364a7f8556476c8ad4a7b83a639d253aca7515262a8c53f8aa905aa29e253aca75150617ac53d874515161b6c1ac4a83a49619645388a8723d62a0a53dc5eb0e761d1436386db06b229c480d8a7a94c308ec65d891514c229748f58a489977145490a892a8a173524311919b0a163b92569c36f06d60f1a54fc99d133606b44d14a73895e3a5251cc25f2051285e0ee847d07da0f8c25286410c7218ec36f91b11e06108c02a84bb01963ba4790492f83a63a02358c1d30cba3ebc74042858ae20a14358892b8caa49a248eca170de627ea381c3f506f639020d6c56f0caa14542c8872d0e661c0c0d64705823e0532085c02f0216080a314ce33081e389a23ac1f5097e12dc81c40d1833203441dd928881a311d482c843d08fa0fac24583bb123a4af41f580a30156416424581dd08fa029c04d8475087a0f8c1e083bb0942247438380d1147212bc86684b7096a3a240e5837f0c521c1449592af125b1454494cc950832366a382c37f0c524abc5e5814b00ca091c065828714e60dec47b892f0a2a49d2314c92d12524abc1bd8a7281a303441dd83eb015611d482c891d09420f8c21e809b014e022c23e81dd09164af451c84b5096e3a2486681cb015e41b431487049473247448f85c7219a130426384c90b5e16b42d48ea51d12040465e8cba923f12ec2e3470789ca148425d8ff681a30fac23a9059123a0eec1f185bb1f5a10f405180d10e0d24760a18141049e09142728f308e0f2474491891f124a15bc2e6924b0a2a179c3a18707035b1bdc0d6470587d628e438283e3114d28e61f188a48e0b416421e809b014e022c23e83eb03ba122c74483e307762a7c95e90cd0cb2072c05786048c5302d40e9860501a618a432c867f15461bbc7bb40d188ea3eb482c843d0156026c04583eb01a22a1c54985cd07d62a1c23e81dd09160f8c54180b506f61c147df8a39257e3694539cd910832322a51ac5ad0801034623a8fad146a03441f18a84946b11d47d69059087a11f40ee848b14e6195428a8a3494e715bc05a83c90146026c053808b113222545448a731d122b4c95e8351062217240e5919120a2032a51ac56f016a11d47d69059087a03442c88a8923de1cca068d2890b7611d47d69059087a026c053808b03ba195428a8a35016a15bc2c8872d0e661cf434290670bda034443f888105ea01748a34a358a2a195494484751f5a416421e8a350b76419c1f18a80946b195482c843d251211d47d6809b014e0f8c43e887b1d121d0439787430d0a02ac04d80a70a2a3b742c885690ade0f8c04581dd091628d41a98cbb257e02bc331860f01a2194482992c78b523fda95ac2451e6313fc2904cbb86a640fc0e58cbb04223cc2944c47d25452b4e1bd8ad2999f333c71c520fa512365a7b8c4bf241d2b4e3828f7881af3dc406b447588fa0fac0ee848b15a6129431d86390c820f8c1dd83af08ea14a493b80a3014e4aec9638185256a3c0c36f8f21259312ec21152b5813645a41c0805525694b1e8329169029d4a8e9518d991b9a107464952bd837606f40b48163080649ac95e8c8f258b10646ca4d4f9b16353c670527da4fa164290bc4191929462e28a8655242e462c2c852c38ade47aa95fd1f51ffa0dfc8b483810972015481f826d052d4aee028806c95a70fac294843d0146029c23e848b07c60eec5698bcb22d20dfc1c084bb001e015478892bb257e4af4960cd99071e2f4a95fcbcf071e365295ec09b0816103c58f92b519114aee6dd8d9b0816) (ReplayFast.packedGroup 6 0xdb41b88e57071239042098cb69caf397c2098cc89c57395c71584111cd14be612992f688bb05a422e4bf386d60db47198bf3071a385a97bd0571f923f42750c0c91d414bd68868eb901f63ab22dac5b508014bce4be8987060a25da81fc1d9207d4bc63808ea2a5df0784333830f1dc547960ec91e4a5db0f945d652eba022458c14a52e98ca2114c973c5b1080d478e18291969dbf0bc428285db0e5137661878f32834b173c0d24a2788da289a348c1d108d21a42695c3e721dd331e2a3832704dd31a62bc92a88a7b31a46ec453b8a7614f43284c9fa44e478a637ccc718de0af464f4d118b5a101a62ccedf1a5634442678d0e98a7314c2088c58a5cb14fc893826900fe0a52971ceb91d694b8605e8294a5bf02d47bc92dd8dea283296dc3011489467e0ea919ea5b315743308c80a5af047c67b4eed8bb63bb296acd7d057632626eccdd91a254b4e1e98baca5a312ec967c4b30a414b3610f8e9d00a63a8a226c44d080d4b2e236912481af074c04880d6a4b7496c75a4ff183a211a424d8ff108913e6e0f08f9a9fb3123c7ec52bf897612cc2934f59a3f208ea68bc0ef022204c47ac45ef806e345a285c6550daa1b5c39e872f0a1617ba95ec0b520d9112e7af8ff1089540de7cb815d206d099e15f8cf2824f099c1348015024d3db67b68f5ca43f099c03f921e9a6b08941138bc6976f2edc69a50f98ae2196c87c8a0ca56b196c7e78a0c93e707344f94bbb97de2eea093c4b909820ac409352898b72410a934c51704710a8607682a0a497192494582f0a49315bc3795219897e12dc290521581fa48647f34dd998d2376415d8cb4994b134c65251f3897e12dc291518d897212c4290429783ee0a5a8add017236e391a88ac3d323193b6e26d8aad16191cee13e909085af047c1a8865105e60cb48ad41a58cae146c1808209231e445439d81a505ad19ae77186670a5107c60f880710cd51c2e33385a08e0346dc0648bac8c4f283476d92408843189c31283f5084211243858700a3df0d4c2c18650944f074451350ff89fa0dfa0b8c17121fd476e09091b183b2053a8d3c40b16dd466e1208528a3171394290516589fa1ca28a3c4ed1d2a002426550ff82da007a231c1bd08c53ee60b98fb88c0f11dc22d46038c06181c2654a65954e170c53250ed89f6174c26550b3882e2dca82cc03d1d29414e14090a0a083050457d503982822bba814c14115e1359e24484850a660e526b2c23322750e5e03983969a2f03d400f42a18b4e0a82683c56f08da441223ec65d08f92eb602d8bac97032e041104c6998d20b1c15e8c9a977f35946b3838d177d2eae5d58d071a2d2ece0a5814319f52eb6284838297572ecc5d58389175933d61938ff298d331a415f8cf4818315ec75780c105213f4e25c84b10a4d3ea67ea82ac8b6316d42d886509f13174c32885b5087534262068d089a3b104468e40c1818209b27bbcf0b09fa108c02d8eae9ecb13fc10f4ef58b5616a43284ea5847e3ce273fc1d30cb241041ad4e638c020cc2706c0b71ec938162b982090e6d353e2718520999f19740eb8fa8941f074c5074a179c0a38342088df08cef438c33b8398941f3e2406a4a0d8cb641522b2c65520aa1c5c38c873d0e5e179c285c6310b2111f62b880b31fc10cde01e8f5a85ab12bc259812923b2101c007838283bb2f446e1838f1b2d034623e81dd01a20cdc16a843d1f4a15940df816507c63dc45068a0f030e142a507c36d00a201a477a4a0d83ba11f416a843d094a18ec8a9848b066e048481f8fa507da11d47c9831514d6054408792ba940b353c73f8233045a33424ffc14b24ed0b561f1833703ba11f41f5848b20b20cec50b82d50772187495148f786fe47d43a5c5050ca11b4e8b9852085ab11f4068848b03ba0fac23a833707da0f8c82c86630676285c0d08165199e05a40df83410e96459c19f8ad315520e9c1e38d610da623dc6a482d51e460bbc01c837720ea3ddc73184af18d6269c7c88d4f234d0b560a582d491ef13b474a85c7001212ec75242d59a920b52369c38106fe000c2578fd285ab0b5418882f30a52081c67d823b13ae23bc4f880b305090b5617a83150da614347bb8c6b05aa28545068a0521fe23da16ac37b13ee280c50782d513fd3dde4f589e513ae23bc4f889e9016615c437946d38492081c67d823b13ce27ac4f289f10cb217343694aa9896213045544a17828204c40a1818703960d4480c83b3040e09142948f3d15fa2c6458d82b5142d3a962d48ea49cc701947f384bf096e2a7e29090ec94ff4ad42944a17953e08ea3a5d15b24062f8a285cf0103410cde1f181bd0aca0cdc285800d07011596068847d03ba068423a843d142d142e82c847d1f4a03440de81dd03420cdc04083eb0282050c28583c71cc6093c12284ff216d142e0ee847d01a206f40d081430282043c19b808100fe00640868e9509ce0ee4257824f04fe1d2c53f433787da11d4065805501a2142c19b804b0aca4a041dc827e9dbb38c49248c0c8acb014c0de804b08fa03440ee81a10a160cdc08783eb0286159413f4e758716367a2b2c5651d2a39d2285c47507da032c02a8053037a012c008801308fa3e9419b81dd01a206841f590590286142c53f83b91ceb0914731c529179529fe0ee847d01a2068408783eb078e3f4c27382451e7a)))) (q (q (q (ReplayFast.packedGroup 6 0x223406783ef05a622442a685670cb61fcc1298fe9050507961f680cf82ce205c1a5877d0166033c44881e5011611149858885090a169444685f50f6607340af83e301a61a5443e867f078a1bbc98045f58b4a034444645a5888a4c2c44281e50116059c0678891102e1df405981d522aa034c234867f0f663bc40558ef90fe6094c2c5444583ca022c06788910efa059c40b846508f6455444641e583ca2234067889107c64c0c43e41e5819e22443be8167102e1114232915503ca11dc44241e58efa059c067889103aa205c2b884651ede079432d8f5d1f9e43ec2678e990e263bc439b84f51df214d4384875b06c6120476087b30bea1c722c5c33b10cd11163be81d502ce205c06788910ae22b4c2a68a4a83cb1df40ea80cf1122196c0b388170ae202cc2328f5d21f645bc38c8683071a0352067c167102e1df4059834b06da0dc40f2858b090211dc23d87b3110a22340e6815f090a16941f2887d26121c4c38c871b0dde19cc34183d1079e044c1bd88810876172444c86570e423c7c2228867019e024419c87f2819f0dac1b880cf071631222d2c3bf0b1715743be930b15a60fac442808b111a0f940ea846710fa162c3d9815f1769162e045877d02ce205c05587f306764bdc129886688bb07547478f5e879b1c8438d8494879704842d243c5822616920f2c167102e15c42b9889107ca21f20e4c3e710f9059e0b381c9078a181c19a801909860cf41368a630c9a02f452f8665232a07941a9801d097a05d40e58a4d23550f1697e81670f661b2c44681d10796153497d887d039202f41e6855d112215bc94987d7078a3eda1e6c1670f661b2c44683cb25f621f40e4815f08d207442a6848906d60db41b884970e261c6438f872f0eea1574448856f0cb6162c22e87a71c4a2d5470b8445079a0dec34b8693110217248fe47a788d20db41c7838900d62ff23bac46903a2125c38987090a9a0dac1b6836f1c3e38f438e83890c5e39542c5859d11211b2e1f681c8879707241f683ca8d8311cc98543cb8d82059c3d983cb039202f4986808b111a0dbc1b883ef077e224422d865b209a2212360c88d02ce1ecc23681d103922b4c1f784771122221424d815f0e2a1a2c77d883c88bb22443eb85190b210f2e0b387b3111a07440e4836b06de0ce443380a5078e119498487150d1647e441e416783920b4c2b381c9067e0db41b881672086220497d887d017a006422e86c10676297c10783cb0fad1b061f781c888bb0b4c0e443cb912215bc2a683ed111a196c2c787330a320dec37b91f10b150b4e1b5836f014612041e341678032130c0b3833b04d9059e0e484c7003a298c32282d302ce44aa169c1c9067e219c1b7837114c6191486f8885017a0a3c1038851107a406c36586c105a622620e4c45d0796072424087748f3f04fc33a47758032130c0058335067a1884136879f015a35823b4c655016a15bc28b8f048eb30b8410f46538c920a422d2c36d06e210f421a450f86de0dc40af815d0ffe3ee43f741c988ba0f2c3ba876908f605dc0e4866525f6293423283350ca611dc2878807117a229c04890570a273d4c8a2450f890607341b1865b1efe3d743ac87f70ffe1fbc3e68713016a15bc8a4815f0bf20d1c34b8f6f0a26143c7f18ff10b4a4912329c1cd098e12d426184bd1006228c329887088c7199478441c98032130c0e490eb036e0cd41368f688393199426181c9066a18843d341c98cca0064261836f06e20cd4309826d0392118c7b44775867a11723b8c85d208622c23b4c33d067e0064261800b0ed202b419a826d0c4235823b1c77520861e1231bc6570929110e0cf8d60879711742218e4b25de1dd43ca85cf1c960fac3c6865725f61e0424484c7003a0db41b7833f26161d8c3c48469233a0cd43b88779053618dc6ee83cb1bc538b61b583711cca39642058e2c9c974bec3ca916d0f2214543c0836d1c320dec3c28fa507e138661b5836d06e2392c70c840b1c85110e22e833f08854c3e98788c70cb6232a987c6550cae230a3d3cc81047e0302221c45d0032002c221833d01591e5e3d590430f75110e9828ad30ace4c2c263801d0c3a46743cb84430ffe1fa42358d771b9a0af4676444381220dbc1b88c3d185230c461b8c331842110c15e88448f2f0dbc1b8879f0f2e1efc3d381fb19da339c2218ce8a61b006426186450c0209b475141c9803a004c00c84c3097a03041368175043e3da40db81c903863b8c1708eb0a6170dbc1b890e8a60b19945264fe39f1a3f8c38e4475824210d222ec4750efa4bec43e836b06de0fac446930b0aba0f1c045845d0fe602ac3d9836f06e24c1c234930488bb11d41f5888d06de0dac985877d25f621f42ae83c7011600640058271015a11744428467260f07549838496a6171204263801d096a0dac00583710222171c769530988ca125a983c7190d06415a551c4c7003a12d41b5800b06e204442e38aa2a60b43a44424a19a06a226223ac47500ba2862981c36d08f63e9444081ad113111d63be847511214c067bc888088eb4bec43e80b508ea22340ea80d525ff1a0c38c8a0c88eb4bec43e856f016a11d406a86850e6624ac44c52fd8c0e221223ac1cd08ea1eca303c36f06e217fc30352fb8b0a0db41b780c907c139a61b583711c5532c61b58371196e389420a8cb0996f) (ReplayFast.packedGroup 6 0xd760b3811302fa0dac1b6836f06e20d74235847b07d6229c8b68515181e394c7198141196d0d761f18112868b0fd444d416782fa059c45e811308f60f8c8b6889f0a2a38641bd83cb1159059e1f5811382fa044c33083451176195c0b380490ffe157c1f7878903aa127438b873d06ba0cf405b435d82fa22ec32b836d06e23e7421f864920861684904885882cf195c1f2889f02ce0fbc3c44167a0aa1c4c38f8ef10db624bc0b3926d103d0d160898317003a004c00c84c30aba0f941f7834502ce02dc13780cb069a0cfc3ef8175087e078436f4345868a0fbc3c683e511461574330817d06d60db41b7837103a60d741e384650eea3f0c024843f1f3a410c324885d078a493a1aec3ef011605f41aa877c819f074400c84c306da0dc40b380cf04de19247ce87de868b157418b84c7096a0064261836b06da0dbc1b88467068a12041e380ab04da0d747ce85c71a910d760248d6d1a4209d4733434588ce05f43a9865707ca15742fc84850cc20d1c1b68371068a1e5c3db87bb20861eac1ae81670f4615cc1e6435d8cae32bc38b87130e7a1a5c8f6856907890d161a28f5102cd0d1623381d102fa210438a868b23f21d4c1f2880b02fa195c1a383450fe615cc2928f1e868b195c1a385cf1e3e15cc41f411382fa0db41b8930f0226230c45e875308ce22d48218861068a125438c868306c6059c05b882b0ae6229c1f38791067a0cfc403884d10a21f1a1a2c36d06e21d4c45a904310c2173c2fc848308ce0d1c1e64113a61e044c45d83450f7e07442368f290e2a1a2c8fc8844868b1f6c92b871f0db60d72089c5f902261214987817d0d320b4e2e1884882274c3c0be811305a60f9c1a2856f0ae2206c3a9846702ce1fcc1b1c2ff22490d16987811305a617e4242834708ce125438986970b9205f41b6837122da3e74339804901be411428a83bd1c590b4e2fc8485068e05f43a984670ec6173c16986970e2618da169c56f0ae21e0497d876c822705842fc834703aa450c0be8a0d0e261c240ea848508ce112c22483f702261d7c16985cf0d2e15bc2b8889b25f62072169ca0d0e321cbc38981d506c6169434b858f21f6172c29985110bc23b04313881702ce1fba089ca0d0e3e1c4c0ea836d06e20b4c2d286970b9210ec0898693016602d41a245a58ade15c41a2c7f325f61fba169ca0d0e2607542e786970ae20b4c0b382ff0c4d0b4e2e781d50a2a3cbc2e1880a82fb0d1444288c709060db41b8817d11964c3c2fa88990e2621e434b85c90b4a20bc1698795102e2242169c5a5105e226438c872f0e263bc430388bf02fa232c2fa8885261e231c1f388a90b1e3f442a68a1904ee413416987c88b4b05f446588990e3e1b6c0b388b70902169250cc885118e120c44c871302fa4c3c46585f5068a21e434b85c906da0dc444848b79f2e1f2243cc607117e2214463846710f222c679f80b690f3181c45f85f9066a21e21a2c3450696059c4174899910a231c30388bf08ce05f498784948b4b22144638607117e119c0be930f092a169438c872f0a9a05f446585f5110a4c3c2c745a5910a231c30388bf08ce05f4465836b06de0f1c04580a323a61e5438c81d50d06034c82b85a491233e74024417d8c0e05f444288c7117e119c1f288a906d60dbc2ae83c707de022c983879482fb22fc24087c902be221446381d108ce08ec084817d0d161c5424b488d86d60db41b892291cd232c40a08c0517e60e3c1c58e18910b1b0445f83e311520db41b883cb116e0dec1fa8e3f093e390423580d10f912206184919690fb0bfc8cb48678a360c04926485581be41123bec78d0efa02dc32c860490a30754048920514d2059c89c881e9083195c8ac483d8cca4652418c3891911209e6a98ce104ea363240bc1d5256914961b683710b9a173c292480f9aa633841398c2a8fef0bfc41847d78ae64842390c15f0e411a663b887d70f4e145434c477186da0dc42e685cf0ee116963ca88a9016616923bec0b501661df23f9c36d06e22154821889a8ec70db41b887628fdf0db41b8880f208620723cbc36d06e217342e787968fbf1ae402447db867e02da3ebc3450696059c41347cd86f63efa3d9c65d0b211e9e2b785710efb228c97d88268eeb12043e1475b90da3ee4456472181223fba354c6a919d51ae69478cea8d53356c1398c348383070432845259062410c42044f798a6312a222c4e118250a8616882a10d721aa42c540498ce6131c25a8049027e171c22240499b0e0dac1b692770e4219cc263801d06da33ac6d184e1006614941118241040234ec34d804909ee1a9c10682cf05a20abc6ba45258ce6004c25a84bd001601b41f7852487f3121c24283f883db07b401580731f8d1c861b58d968e3b0dac1b692768d97009c26d8aad040119ce1b5836d2501193627082008beb15c42b788a90b4b4bec417458b89ee3e9a222c36b06e231ea1e2c50d0b410a0e04581e58a9a4a6a067c493019e0fc40e4c0b71f76157405b84b5097a149c38540cf816e19940b383ef019e20ac417856f2069033e24b87130dde3efc1bd81c9019e146428a8a4d0fbd07261b68371119622d48218861034a29343ed40cf8ae6441205bc167102e072443e857303ca223405b87b303a2033c1f78a19112107261f380ce816f033c0e4858b02ce205c05b857303ca)) (q (ReplayFast.packedGroup 6 0xddc671475b896a33cc0fa8f3d083a4a940a08c648eab07d479e8a050eb604fc3aa475b83ea3cf4502813f18ed1c8608184b503f21c8433a822904cf099c66f475598ca08a464a475386720d043d6472183f207d43908cdb05763502390c1f903ea0b1c669471f8a2e142a0e0c1bf038102de0e880b68e3b15c43d947038b9e219a313c1d70c4d11f60e9847c8c0f470430345e78992179a2e8c4c90ba11936019864c8de7197c92b46c1a2ba2bf234cc5ff23c11a5e2708ca48d2713546b2467383a649020e4c07b039118de0058281023232f2303c5431d6d17d618292468bcf175491745e18b5a2e4a2e8c5d50ea9140e2818f568457073c804401d803a3344670822b1749172e0fb85a58aba3582295c1191066094c3f2416182c214aa2b9c2ff047514de00d80090221149632c88c48a2321940ae87b08a1f15c432d8fe91df11316817892f0f15130e0169088897b07e40fa8dd884af022c261411984ae07d40fb91890231108666b8d4287ef3ccc3e941298a2e164208cc257025204641f881f503ee3b2a1face6306850d2605a8a0e852f0a5c45c846b0f810a5e23684670f7906c605a83f4825303242c282968233034412b906b03ee07d414781b7037a191431e90110992006c00b84c502320e9c238845f094a10f4788411984ae479c83581f5202207dc765828f015e192481181c3037a1914264801b002204a4230840707ee04643bf878f0ee649243c1411984ae41ac0fb81f5051e04a400890110c8a06f48c08461015e192481181f9066215a425e84870a1e0734288885310d222741a485d10232057423585f9084206c2288c4c90036101c379885708d61c0a287c7b50de61ea225ec25720d607d480881f7051e12dc00481290c8a06f474a80110386132400d8461080e0fdc3dc88ab08d612f41e385670ff2024461b44bd84ae07d40fb8ecb11660a3c05791e7002e002404580ad20da0cf443f412984ae41ac0fa901103ee0a3c0578649204615a424f812887ef19249004129877e132400d84bf03ee0ef42388d61245a101c09482c98fd61fd437987f884af14443d082570fc20fdc40a84bd10460fb43b580910a1e12f4164451181a2208c25ec809097a0fdc8cb88148a1f20a41f192bd1031131e15d817a84af202425e83410f420ce4408815d04ae15841fb8815039e48b404583570db21a3c084817a8987153491642c987d6208a12bc25706821e8212bc80902120fdc40a8809039e20a432e84bd06b61b5c39786d10d8e1b5435e83391022057413884c31fda0c6c16482cb063218bc29b84df00e2095c35787232192498a261c3f7102a20240e788290cba12f41ad86d90d1e3d3c14d880d03f207d423284b50ace047c6a482f2897b0fdc40a8305105912d626484b70b8d1256045922c889347cc50243f78cca07847718809066a20441878313101a1f3c14d83f703f60cf43f043f783f2337a1b1c17306c50fd632c8a0e879b13fc1208f1c879710947fe43c58ade0d121b8c4190826381a1b7c57b24950db627084d319dd0dae0e881cf039a24821b1c1f903ee182c198435d839e07343bd43458cba43f2169c38d1bd9072613d8cf482fb2f9c1c48bea82270e2c1c78dfe81af050412740cf8b3a2f2a05bc46d23f101260488253184d007669a8bb680330e3c6b440138b860c1473f400b801600641a2801302fa0fbc98788c30f4e14542c8817d068a1dc4396873d05a6179a009c0130aba45b438e801d066a0db41b88345087e410c0be8657016e495c38f86db1cee0c143fb4013803a0d141b6837100923e7431d80cf08ca004a067c601098e12d491c40498ce62154024401d87ce0d14089817d10e21ebc435846d03a20074067920510690076089834510e205f42a6855d10ea15bc70a400b801600661a2811302fa0cec19f883510e2478c05b400b80160d143e181130f5e181c3df846700270cd4458400b868a0064005801d087e012413880ad002615748224013868a004c97d83f0802745b41a2930f0032002c0248271015a004c339806d04460174261836304d60cd405b80d724cd00761a2801909860db41b783712086048421d86490c8607241f892fb07c20d8c0de801d067209aa00ec4c7003a44aa0e4c36b06da0dc4090843b0c921194303835d039211941a284c7096a130c25e83cb1006143c1e243cb82fa19641a28f3f0f1a1c8445d435d867a02dc1388345022605f419c835d240a21c21b5c36d06e2048421d86430c76131c25a836b0aba48e21b5c607068a0fc497d836b068a044c0be88bb103e0fdc1e688bc86c70d14089817d10e221d43bc83cd10250d161e583f5068a1b040be837107c611ec1f58363113e229c8b6846b0a2a397a1a2c3f50d820f8c1a2889e87eb1b041fa847b07d64aac8b680d102fa145455143f5822605f400c800b08920dec1fa886d06720fb423d83eb0ff61e1419d916d116a1eec056851508d6024462d444986e20db471f849f1c821b040be83eb01a245b47218515117a11ac3e343f786de0dc43c48fb90ef10fd61b783710eb50f3628a90f8878b044c0be91cd06bb20d419c87e882cf410c21f41138c0e044c0b3835d08f60fac1b5c46b22da131c25a85c711190d761ae811302fa11ec1f5916d06d603443e387bb0a2a0dec70c436b8796044a1aec11306ba0f8c1b1c0d10f6d) (ReplayFast.packedGroup 6 0x1c843aa417f83ca12d408c81f903ea05fc79982f5062247cc12b87d50fb2074c1ab85710dae1cbc495425783f207d479e875b027e170c96a425583f207d428b879f1e7905fe0bf81e5808e046425e885f0ae2079442d81d52069079625e81f51f5a47cc3e98a831e79011e12b84b5023207e4023820904aa079418987dd23e60a046798cdf057e33ac0a18c64850309540f2831303f20a0415e916b1ba10a066be82c71aea050c6424255808e07e412a4257859e05fa0f5cc2118520af461e417f896a011c0f584bf096e148408c80b3096a0a040fc81f5049248cc02e82f5027e19d40bf81d31f160d5a12ac2d11afa0b0c66f41eb823202cc12a8209109e217c0e981eb0ae204148158cd920da09dc3f54255823202cc3ea87d903a607ac2b881052056336483682770f95011e0fc81f5008d07ae18182f70fa507960fc81819b1e338415e8d6e82ff225428a888e812707540694075974a40845e240479a66334415e8d3e802300440238493224501268648e9700e9004608c80490166011c00882810b1248ec049834d067e0cf419a86650f821ed43cd87ad0916058412987bd25723be42ff847307261ad4328915308b61bdc2138f790f71024e08c80490166011c008857103ee024c3da887b068229ec83682830fe9024e02480470022024c35887b08127011c35887f2809300443f087608023046414080470b1248ec00b8011019601240bf877f0f161ddc0c0876702ba1d5c0bb81190ae207e40f5833d06ba1dec3b785371f0219747d18e810212133c36c86d10d1e1bdc778817b1fae3efc7e8853909e6024c760802b053a319a0c0c15d091604642b8825325723f4433183930d663bc436486d10e560c747cb86250be617e43bd858f0f0e0d340f4854d08e6116c32891530c46109c2f0417f808e01240bf818103ca04640598571002212fc1c18255100211ec25e8fa5059109560e681190ae202444f98a690d0a1ccc495887683cb04643f889f310c9060608c80b30cba181435887f482ff0cf4023804902ee07e400881f5097e0414432887b107214dc0848c850536213c776838710fe0dec6454105823202cc2b88104820f326464282bd18c9041653d825720d9012619c8047009204143fa83350d621fc2082c0470092073408c80b3012229a483686810d16005c0bb8009015a07e40fb83351cc605642638838809305dc08c801703ee002419c8335015a1d9c3bd81e51f45011e3f780470092041419c886e820b1d4c7a8833d06722192024c049008e1fdc3f7810702fe04147d887b0820b075408c810504aa024453486830dae40bc43286012389041623481051e7e1fc20bfc119100221bc3e0809106c6073453488b90d02057c345829702fd041e02387ef020e0cd443741078fee01240238107066a1eb2083c1d50232041c12a809114d21a04345833510d24bdc295846d0212060212ac7ed06c61ff2083c105066a1fb2082c1d5023202442898a688093011c3fb87ef0ec21e2c3bb83630f0e11a419a8f3f0ef5011e3fb87ef0092011c3b0878b067a3d443bd404780920cf426281d5090604640598049062e1fdc3e2834b03d6157c24a85110f621d7443d8839245a022c069869525ee19fc34082551de21bbc3458e0d1fae05ec8a28047020e041433844958232197c24a8faa898b01243fb87c50fde22843e0833d1112157c42385cb0a4a13122e5c1f503f204640e685cb10b63bb43e645cb823202cc17b83570db21a1424a80d2809301243fb87ef02321d843bf878b0ece07440ae82531fa21ad4359871b0d923dcc312846d1ebd01263fb87ef0232012445088010f82094c0e680911fa23f245344049802e1fdc00480ad0f8a172c08c81f70f6a01243fa45cb862e0d0c00b8009015a04642e587f90d6a38347dd87cb041212f43f547f983aa1a1477b805f1f761f2a3fbc33f0fde04643f98fb111420cec1a0886f1002094c95c8fd107261acc23c86c9207622e23f9c11910f60cec1a088650fe2094c95c8fd107261acc23c86c92076220a3e6c8af0db21bdc3e647c58fde1fcc3e288a51182046419f833b0682223c4398805205e094c81847f38f1e1fbc46088a50fe63ec444747f382320cf419a880510e6024497c46718ce21ba403a47ef87d61e3c06887c5039a229408c801700121fbc0568805012229a433f86831de21b5c7e8825310e60cd4447853710960d5c61082c118311fbe33183eb0f1e0cf4425888f08f6078c25288c9087a170c1828e7f1165131e61084c718511fa6161823a8fc303443c547df8ed6053a3edc05922bd1f3e18281d30689181604886048f931dd40d047c78f4e06823e1c0870a9209aa063c0c7003d112e0af81d108951efe0ea8f468f7710cc80b85d3055d1ede92d8bad1c8d1d2e26587390a411406280874a8017002c80947b3801648522f7c00b0bdd1ebe00591468c07002c30147ab801643b20b8c00b02e11ea60058a868f4f002c7f347a380164ada3d0c00b14711e5e0058e5a8f2b002c66a457d801615f23c8c00b22951e360058fe48f13002c82e47858016400a3c1c00b20bd1e0600589168efb002c76c4779801639123bac00b1ff11dce0058f348e9f002c3a7477180163b923b6c00b1d151dae0058e888ec7002c746401f8016007a265c00b09951d7e28a90668eb707d479e84b70eb6))) (q (q (ReplayFast.packedGroup 6 0x1d6c11d830925b527ce1c78bd6925f49cc6ce492b8fe249e4939838b1779245e27d85dc91ef2e94672838b19c5232e6778ce50712338a464c27121222322418cc951062322a464cb17207a2b52018c03118c9231e26d8ba8918b1a0489948c383c243aa460c8491f6522fe2af8f44915f050445748bd8386154414a48bb810646a245bc84905e522d632b8f2d20a922ce21784949163152c26548af82860912456c8a3048922ae041826c9153157c77048a79e72416a452c03b02a51e5605080990f2914f626e84e124e234ba0c1cc6b0a7a0e2c0c148a389fe189244fc97112c60bec4b5469189c618643088690913b0a2412247ab8a961eaa44ac6431129226e6fb8bed0716380241ac8350d85226633091009113151c44448958a962122448c6610b41223e2b185591091223675a8ffc91130c9c13448858b623c42441c1b9038e039243fc4af0c4921ee97186e490f311241c24877802a032a43ac6710b8e12bc2ee48738efe08620edc1db034121c62798624876b0ed46a448538c26214a437d09f036e21ba070c0e101b2072a437d1df09721892436c5570cc2156c308886b90921252434c64306460bba433c35305223a8c02988608f5300343d4485f90be2e241c78c4e90cb11241c04863898e2812430c4f3043d217e6238c4d071a2e1a008ced10021217620c877690b71ddc20e8d4c8f53000c3d447fb9fb2175c26547b58ff62a42304cc6f0f6a33e46924331898209b2154c2a906621824265485983c2163a42bcf07078d215607c8f1090a7186c24a485190a2106420d8df890a337cc20e8e12909f105c653484d8a020e0a425c84b19662e7c1c58cb89097212c1c78389172d212e5ca838d195521262ec85d5099515162a28494908f0c4c12748458b8e0cd4258914e90870efc6a44841a5ca0a4241fc755020120e61928342906b0c940e548338c22186424a482f87ca0e0a416cb8518820e2c621469d80fe032a216c381230a10b434e81ca9057302c70d8bf707122ffa00ccbbf105600645e0482b87120e2c5e14829826204f40e5482380f202b23acc5070eb1207e10f87a70eda072a3d4c00f0f51206e03d881b200920760288bad25d5206e03d8513031e015c295481983b21b7a40bc6150ce120560a281330d01011e03f80469027051409981ca90230f941bf480d89e60882405c147026a072a404c7a703951fce079801e84cf1fcc1334807900e30942678c22900f135426d8c5e900b1dc431148038ade3e02400c2c1058a33ca301c6030fa51ffe3b58eba8ffb130415647fb85f629ba3fcccff13ca15cc4f3445f82e2117a22dc60308b51fde08d81008feb0c9413f47f3858e4b523f8cd571b511fbe6768d5d04ea372a3f6c4df005e43c23f5d0491b191f9601590e28fc309e42998eda8fbb021404081388fb7199c7cd44f99d5e13e414a47d98a6e0aba3eac75109f6149a22cc4590fa715141d347cd88ae07023d6c7ad11dd1f2630184608f8b17fc0ba47c187d614a23decdc5208a30d46d78ceb0056426a3ddcceb19220aec6ba47b9869a199c2af47b598de0b1c15d8de68f6705bc0b5801e8f6305a43d947ad93de1c0c4f247a5836e3ef23d0c351023e072a3cfc0c301720fc23cdc1df017a072a2f8c7ab0be11e4e14381ca8f1f0c7c75c44738cc611cc252478b8cc611ec252478783c6048492c477f80ae014c0e5477d9a324bc48db477b830a072a3bbc7770ef6330c20b8cac8ef7102c2068cb48eef32fc66547758106072a3b7c0b50ade3f823b3ccf30ecb374411a8bd88ec3373c6ce838f07122f5c9548da88b5716a42d585990b3e12523aec4db03fd1d6e4d3899504760bfc4cc444988921f6a280c4490a01011e22480468eaf11243e4474b88921d2a3aac4491f511d4e2248c9e8a77112429d474d88924ba239cc44925cd1c86224903e8da7112468b46c988924382361c449243d1ad622491ee85af112416b46b388923e2234ac4490d851a4622486d28d0711243d046818892489a2d8c4490b6119c62248ef48ca3112447b462588922e022e5c4491ee9163e22491768273112409c455f889245ca29cc4491d9114de2248fd48a5711243be40f9889203e2292c4490ee90136224804c8a4711247584513889238ea288c4490e7113ce2248f18898f11243a644c588923aaa25ec4491d5103be22480ee892b112432841cb8892072a247cef32519122e22487db07051126245848f087e2cc21fbc04f04823e121aec4bb06b90d8e0af869086bb12cc291434b8ade441218ec03702210b2613a90c8857f1394752429da2220e9a14bc5150a32251a141c4e5257e171a092c65b0b1d0466006806c820b27fc6c04047810605149534017a36e405a008c7bb024a10d2004c0470ede011c008801703ee002408287e5023220e419a833f0a561e940568091184d046608c8659047504663f28119016624bc36886c7050618143d242838fca046419d883320763e3c4214105808e0a0c425833d020a20e2023c04705070f94008428183aa195c24e87190d063a1212bc1f903ea0c4479942558b9a2fea0f2c5ff238d05fe0fc81f507ed011e25a80470f1e1e4c0bf81e50eca47cc12a41e582fe011c3c78793096a07e40fa9219049204fc91e417f808e12dc25f8a9f03ea11243b2404783f207d4023817f10c63ccc18887dd23e6) (ReplayFast.packedGroup 6 0x1f5483188c30ea21d6c3ea8e0b17d20e3c6f84dff8b6210026fecec5161937de1618edc9bcf139c79c47d59186379c2738d870faa1d6a6f3c8c31b0e1d6c94083e50cd5378e2bd800a8fab3ce43ea452b93a6270c18289a08a2714ac6f38a6f0a260d844be89871dfe35b40f187a11bc52cc6598929c9ad3146450f452b8a5635a41dc81dc9ad314ac2ce85288a57144c1b08eff1ada078c3d08d690a26078c0aa811d1ada054c85d852b0d71379e3e08512981313cc5cb443188622152335cbad1811144e33585131ada188430e8fb5078631ba335c4631bce144c30e84630cd634bc93089d3128e271c6f088ea914b00fc2c745139a5e054c28988a5033241146f6c9831f6225f26eec983232e25f2452c33f0a27118c2898ddd1149144e2318d2f0a26260c499897d1bc22362289c0090d72144c8224de188da3c92452cd2f1e1e047c6f045139ada054c289807b03be229243ec983130e25f443e89789bcf39e440d4605816a18126ecc4fd07c119ae294859d0cd5206e3ad8d868cd714a46ec8d2f0b1219ac6ad8dc519d6379c61a466b9bb235b47b4866b22b639e41f781532216206c3a884fb070a0eec940466b8cd637646978de09bcf14d46254de19bc2261c4be8de392f20bfc6c34de18eb6209a6eccdd90a5137760fb8d6d02a63ed4787803b00f61daa6ecc59d02a635b41f785130cd614346978dd91cf23774822898712fa260449985cd0beb17d44bb4ddda2b6405c1f28f769bb3054c6b683ef0a2619ac2868d2f1ad2260c4c3897d234625e2289c1f7007601ec849876b0a2519ae0f0866a9ae7261c4bc82fb12ed35b60db8f489ad31d6c3f5481b87de442c40d8f691f092ed65c38bb513cd27ee661834285f30c1c17c89fa85730ae411d4d658ce2171a697cd2f1b0d355e4c1898512fe341c49949a7934e072a6a6c84905e13026723837f22d214141784aad87de442c4174237955a08dc1198c089a2b2ebc1c68d149a8713fc9664d41892a14042ee4d3589ce3982604c231181134be5e8823119d510d62d78be288673ff43728e83086610d42838cf69a430ae466f4d1781ee0ac251ed04713a5283e51e8a0e9a033c9c9434cf98ade45ba0cbc2db0642072a0c6c197031a072a66dc107151532d6307855e855305ac1544bfd832a062c0e5489599962176930823a90b7192444a40f781ee2ff23bbc85b0eee106c42e4c6b98d632d266cc999232e268266bcc890816323a66ac2932311269e3e68bc281f703ec07b89a70559334e1638cea999720046708c87058e363a661c31f1ac132c62b3827f0672429a633d1bf1962319a65fcce1190e0aec6b74545a40619c22a0c5410a890a9e15382f2880711c42014801900231941618c98997b339c1638c8c84cf099c6774cb999ce35cc15e8db4996f302c1584267992a0b1c6e8410784ce041a635c51b18d62a4a65acc6b138932c68df8de1083239ca435c35110d531ee7888c7a995f3d9c7838ea084c7098c0ba4cad8bb23e42655c051230132962058e5c993f363c643841d1afd31e6275837698df371c6cb84171b8125ce4648832852f0a5c4b9851b128931ae28c8515138d319e71c841b1c65316e679841119d10a4e838804f20de02f41494c53992a33bc15d8d789037427c40d444b88d2112a5fdc11f24351a0e0ec868290df0a1c43742c989b60b223afc6550ebd002e835800a8e9f156c3a74ba997f62c6a2dbc5b717511e6e1a9879a989f195c794455ba3ce00222abc55b0aae0fbc00484ca89e7081c27944ad8c1212b20f6c36703d9312e13c8eda9893176c7c94c4798ca320c1398c18988708246f54c4199c6367413c8c2c984b319464b82791831308e6448ce3057635c2458c3ef001222c2609cd9f19c60b1c6444119800a04623b6c2ef23ee1db2453c8a70a4d304613f8c0b04dd2176207885d1c51302e18f827e980b38d4726838b18212efe5df8dfc97ff0ce41374bfd81f6072a5fdc3b3044a2bf25fbc16b01c125ae4b8830112d5259652a8a47047649bc4b24bf3839e493c5fd85cd13510ff615583fd05592fb6918800d24391d8e3b1843691631dcc4584beb810609ba42dcd4d10b63d343bb4be78c9e09fa5e1c0f90e712f063d18494977f0e2470740e381c6036c0e547fb8ff612525dec06b0491099e0818266977342ac1554bb78af64a7a5dac307170e282a5d4c32305592e7e80b8314972f1dfc10e4b9586461a524fcc9f9041227825c9c6570b863cac7944b898ce23fda16bc7a110920b5a5c3c303061208ea5c2d19714390d6632c83588f57190c3d54b8181f2101a5aac16b0f192cc65dc8a0b05fa27ea53dc34f14f52b4e8db8ede955b3404705823517d12a8e2ed843e953f081c10d84f3876613ca541d16915052a1e4f7919713cd01860308c78950746dc82d837e802f005c7764a7b8f66202a531ca631b9129be247904e94d3164c2034a6397a60e346d243ff87fe3ab252fc57b2515292e6bf8d890816361251ccc3d143333cc1398d6293ff338c6cf82bd1ae1269e1a781ca8eb7269c3ad49378076163a1c3c947126e0bfc49d405980b204841c34171810a05c41d348a5914a1e5a415c76b003e03bc0a845478a8e09a222bcad5167209e457e427790be006413b882a865f0d4409585db03960cbc24a42379a4608dc5d741bb837610ec22b84068eb7)) (q (ReplayFast.packedGroup 6 0x390c15e8de51a450af668a82bd17be0e346ed4de5857a3792693cd271ce60af46f44d45869a461c7678872998b275c4f281a513dd1ff660587fd18212fce4e989c313a20d64285c5150a15250e4a18d45232e26fc4e38c6b24a52aae28d85191555250e4e989431386274428a8bf2947b465c51e4b55951649d44bb48ab95163964736841519890a4e035906f1e3a0a4c3cd84b9115505be0b78b549ceb0d3c1dc87f501c539a67ca83bb1f6d399e91a89709ccb070c08080c69cc7115c36149f993f2260a1b6c36d19c613546cd4e55a55a33ba008d0170021394610790109c9b2e447268bd89b5715643fd47a78012007c3d380ac8fb336ac3ec4ca59b8e35d415e8cea948f14ec5234c5d882e102c6df4c55a32e27ba606c40f1bdd2ebe6068bdf057a2eba54bc483090e122454b4b959caa2952530cdb908223732464c2870d3921be5308ca48f4f1e9c08042a98c722e5200dc01b05510ffe04d8fa082db05b41ff44579192115a2a1c1bd10dd0a2e2a1828a88b3021422c47f383f21fca216c0510859207e0fa881e90eb18ec43a484584f621123d5c6490f5506ee32181ba820b04145e54b958c8a2e524d5ce51135521661a68858939f273c23489d2983b307462e841518a9397e4ee919713c137e660b8df88c4f253c4aa89570c4e233a72ec9e713de4b2c4a54e5b99a234fa145c28b23bd2aae555919715252ed631d8bb49cab07544864e5394de398400e48d583aa2352726c2c71749392e1448f8484333a0c750821899172e4464a838d1915334663b82c719a1392601290d09c8b36e464984151b99390e7248c0c9c8308443c24e3f857a35e26fac7850441344e6fa83149a07435425d90d88d2f06440c3804c89a3340c34b8d1309a2343a4d3c429084e269a71ec2dd064612526d5c34f0555334e6698c9083ff17140ff48659b5639d45ec4491892221925f2cbe518592fde1a78bf69c771d3c8504e3982864a8a5eec38917b92a0e7768a8285af0b5c18a474f9ece1d3a53aca75018a03241c04e3582860772719d2c11b911d3e3a78bad095e460a718ccf31a7e089c5ec4e2d80fe01540654e2b9e7a0b640834bb9a15a1d541468bb8985318dc14745a38b4630a22f5c6570bd521de759858f10ee0442459c5b1116538a65c882bb178936566ca8d9f081a3662713d26b081e4b12712d26b1c4736dc2058d969c3f0eb47504e1d8c2a386e2a285c69c33092418890a09bfb0924188880c9beb21240d34d47884a351a3a7cf67175a1d3c964828e854f194c1534d298c6e3a8a21bcced1b9208d45e9432d9e06192c21b42db8f063ed2153c74f051e070c153863683830b6c16e832d0382072a10cd1b704324a7c02983e09a4b34a424a40c78186031a0d3c1a7062926362b8856f1319346e2b88f548327346c2088d248313064c0c481ca9a5313cc2c348b39e42113c4598d0c9a3b137c2e28204865b072c1968d169a1317fc2da4d038d2e137c26a8e389803340c6008d089a1b16c478a4a6194c2343253bca771c5534266848d129a1b389c2068e389a0734a468e8d0c994b39cc71984111cbd29de652841714ed32966528e3099471b9418a4437824210dc31d8ca2996b145c2c64ca38c8619243fd4c01882e102c68f4bb58c86192432587fa81f703ec1574a77881a388a523c50109951f165da92f28437086c2798601040e0ecc10d821910e613cc006800f0f8925ae4b5899892db061c791496b9f622682421cc011a0638741c68e38870f382c78b424d849a0e1a0c1c55d03051f56461875a8beb003489342fda0c61d42126c96b06120bf44b641838306093446190630ea21d6c696818383060d042fa4183848a060a3dac7b50476295417f8a468d67048435941838bea09c4461859d0b124afc0c1801d06724464799875b0faa3fdc421889b19fa37f4416484380763a4c651481187b6122a3eac3e51329060e3d28eaf211e16743ea8fd30bea230c2cc859f003a0ce44fd8811108609fc13780150d2a3ccc3ad8182908700742ce8a7710861d4253bd2bf11861d6c156818387d6060c66c49fb996a3e0a408c4fd1022109476949959d663c2a43ec75b24f520666cc8bd3071636922fac8c30b3a14341f785f5003a09143ea92bf1fee20647238e16903326bc3ad8d6f19c2363c15e823b132a26646fa88dc8beb17d4791908f0f4a206470b81528beb230c2ce83ef0bea21f400e82450faa1d6c098813d06a23ccc16989fb25e521f60a985f510fa230c122875a90fb391c38281e3087d17d6461859d0a1a0fbc00e82450faa29dc098813d10fa0d44799875105a627ec2e4897d130e17d4499487d87de2c6c16987eb07d621f253bc59d048a1f546438d7f0826361493d842507ca43fa3dac7b505ee0c1453b4e1787d610fa70ac8490ea1383e3b58f168eeb01fc3ba475d89523b0c3ae4d73800e464a180c5331f3d0be66b982f904760c044f24e0da3be20d2705c0a701361daa700c13105a71a04802417d81e61a52089c2d3022605f26fac1d3249d37c63d18ec68e9b109c3a64ca9a25e1f0c1e34ca39afe363c2088d8497cb30e41c78b8290a3238c8cb88e6909f2144651884f1951205e47a919711f10b4e6fa82d317c9155e40b860d0a02155a5f4c6010685180e2a480870c061fea3eac7d520c62fa46f88ffd17e137c6976901497d3) (ReplayFast.packedGroup 6 0x4840ef8353254202f42ad8791103a0d2c66a825d0f1a03e421d863b0c86192426392e082ff0fb421f8121086a04043be80db0a8a0b3c1a88ad302fe1e441a5454580320cf43be806700c6040406d8019014a0fb421f8121028219041de922d14f60f9c1f785290c3e1d6c1fe8cd90a8a19d2320c0a50f2a41dc1dc8e7506ee09fc2588beb01c6190432386228efb0fb421f8019014a040421a81df230e039444180b90efa39b475a8b970972159c608477d803210d4080877d067a02940ef80e501760fb421f83b711060f9c1f785290eb6044c215916310a51df600c8435014a077c07280b907da1df43cac56719620f1a3bed1fb077241e413f84b117fd0dfe1c0837f000629ca2ebcc6b155628f221ac0190ace052c00c80a503be039405d80b907da10fc44183e7026e10d43cd810104fe0cf419c831504de12e410e848b1dda1e3c821454595563a246358ccf17e510d60de814b03be006405280e4820310d405e80b9038e070c0de801900d6077c1f78101029a0fb421f824f048a01848c684ff1d6a353c0798b7f182104061f6843501b20c4418980bd0172071c0e181bd00d610fc2a283b7077a050c00c80411cb209fc3fe8101084e214c19c92308a8b10d405f843f01b20c441898143017a02ec05c801900d615141108bad095e12e425d85071f3a1df402085671cb209fc2eb83c68efb0ee41d48e9504fe001c534826e8a8b10d405f83ef087e03641898143017a02e40e181bd003201ac5de918d0a8a01042b38e5904fe30441e381010baf0fec887454587de46341dc84d197fe09fa21ad0f7003110b628a85ec852707d414943f599962a2a149ca050f95093688f8e951ac212c48ef40cd83be1e445c04019803201ac1f7852907da00640a5806b019a09341a69071052509361f3824c85270fbc6b48e6d1662362a126c01907de01ac0668d69087e04d40a5824d01c6036c149424d87de28146ab40cd8032052c41e83e70032019c06f813508ae038c066843f01b6052c03581df07de0934149c1f5175a05bc3c8829306974a2475a424d887e05040a58a051cda0fd408289ad049a26ac7a8846d137a31ac1a543f588ae2074212842d1da6038630e8d60819b0ee474a8d61096222ea030c8ad049d00660668061003203641b081df23f600ec42c406180320eec1f780610a5203341f683bf07ce34b45e58e330cd639fc4d540cd87da038400c80cd061e0fbc030852905ea0eec6b483f5086a3cf21fac98712ee24cc5c9898281c3006409b80cd07de0184294834d01c20c3c06c82f507760f041fa84359d0604121fac34d03be305441a9275125e0e3c94240cd80c20c5400c813702860eec86680e107de14a41f683bf07ce10fc95184351dda2eb45e5406180c2091410383b30032036490581df126e1e52030c01907de01849688ff7066e050c00c80a1877e4a8a030c24f026e09241898061042200640ef820707661a040fa80a1003e2fdc1a14061803238641dd8bca80330fb41fa83ef00c214a48cc81df01ca053405f80bd0032477c25c84b1084641e45e5401983be10fc1fa83ef00c214a48cc80e5017602e4537814d017e02f40578883019a15142eb8cc5077a13443be8d6900321094437477d94de38748c0842b12e5175e1f780cd1ac2316400c898312fe24cc4c2837908da074432d8cf88a8b14a484383b7077200fc6b08b550fe635a44c1893308da349a1fac3ef00c214a40ef80e5017a0fd48ef84b905ea02fc211810503be039405f80bd07ea477c25c84230172130425885c720661f0c0fb9187076e3a543e48007080e35247ce43f587de0184294814303be039405e888307ea15146b083bd198a4a8a2a2c3f505ea01840ef80e5017e0fbc73981050efa3cf21fac1df02860bd403080e5017e02f444183ef077235846b481a50a8a0fd20d2c3ef1ad20bd40ef80e5017a0c3c6a28ba1034a3cf44c18b93130d0fd61338e5c80c3077c07280bd07de01848ef84b90962148412781df01ca018405e91df09720fbc25885210622150c124406187da01840ef80e5017646640a6843f017e02f48c38883049e09142868f0b212a13fc45190b71d6a410c2dc883d1ac2077c07280bf07de11dc40c88031f623402030c1df01ca02ec05e80bf0a7a0c4c1888143087e461c44183ef019a0d0c1fa86011da23e7431d86490bae37f45c488710a42133485b8d610c460edc030453d9e1638620abc53d02ad3a2e4cc8f3f13413a264e889c51ea22512742c875092939fe236824c9cf327bc4a58f5113cd329e6f98371194d1c1610383b30e0a3c8c3124be997d2188a401c955140e286c4018a109ce725fc4c18933130a35a46834e6d9c8e10fa70ece6d108625da48fc4af123d287650d851514393406236894e998b0fbc27483e71c392e8611d8cc512ed0ca604183290662345a53ccbb5087501865d080611a01151630b85451fbd2926940907b03b9026604c80a10ed5217e8c08bca85ef0bdc1828a788ae715cc524485da0f629d470c46798a52217200ccbab10be19e400c4d69a2fe47a46b44e6d97560064139885e9087044c5d582c31085252617a8104834b2524499895512b206944a64e59a30e0b6c0fb81f907ea37a62b3827e9bcb09240fa82da853b03f404284550539376e0fa8a0519961f424a1c75b128529b617d8a6c857b))))) (q (q (q (ReplayFast.packedGroup 6 0x3fd4402477da29e1df23c4c2070766183c7fa8d248f0737fc41f477d9176068205cc0b903951d1e1f1910e8e87365462e8a608d4319ac82142db80561a8416d471d8056009c5c1428b99ea0a2c24a45c589be0b0c2e282028cf342247ed90c88cdb23bc02f89768a1f3c4453b425381a20fc20e0c2530a1d03ee0e080fa8c83093c28946279da2418480f4609a0223dda2a2c54512aa18241f589568c1318244ac86550a2a189a304c54512aa15bc30446278a8a25540f18017119e164439986f70c4e254405a8f790b56254a313c54507c625522dfc5bf09ae3b02304c3e312a117ae28586728b9f078c2d5c43d0f1515162a289570b9e16ac977894e8b9f25342e78933002e233c38189588b9f15144ab8fbb129e16ae8cb85ab12b115164ac80170b12124c2a2894f0c4e16ae182894a8a8b4c144ac8017119e07548ea87190e5e1e743cc8933196a145c88185650ad615b426b8ec10b7e252a29ec60f1d090cc615582ad002a0cc2267d1f705da16bc26544c9a4be1c7225fc71d1a6240ba0ffc4df03fd12f66bf8d89082e363a25bd1ad1c3512d62cc8b8889230fbc47583ef096a0bd4461849111c512d61f788dd07de0fac47386570b8612d497788df0b9e17ac3a1871b1e520cfc46644b587de0fac4284491860a237223fc00d000a01b600b806c857f0afc09f81dc857f04fc6cb8ceb165a0afc326869f25021c9427e847f1b8e31bc2088db709222cb423f8dc7082236dc07a90b71b8a4b4422691791b5d12462cf8599116511fe38385ab1fed0afe6cb8b2d04464a0c15f8dc718de10449408db71a3222cc214c59f0a510f9e45d812f02761e4c7064369833200ec03d827b002e02b2175c49505ba1d5216dc02b04010a4e2c2827d242640cc1dc833b000a0054088824d8c3a083631092a283cf001c007806c83bf012c06541db9af22f1411a8cde837f30845c18235187105560aa8a1a834b1dfc3ac4193980e36720bfd1b7150505be6cf8bd9071e37420aad197141104764f98d9c81cb1254170880c81c7216c17940e18c62472206dc3690cd9036630c86111b5503364448607092902fe5c28a0a8177483c24f92a2817310a442a40a589ae133c6e84049899e0122051c4f50419018e0f287d30c45005e0318017014a01ae0a08b2c802f018c0e281df002e053c03590b102a1005e00b80a3002e018c0df81db014a052c035834d01b22ea422b847f1bd9029600b80a31106018e00b80a300c5019e0c384bc80c70fbc031852900d6018c00b83ef22fa02e405d806724321e02033c01700d60392031c017014602fc00b80db00c6061c09c4063817e018c0ef801700ce036c066806b07de036407087890f8e202c30f80a481c307dc14980e11bb5033605f8133027e052c0338063002e036c071818d0f121ec425b83771c4902fe0668017023a043c08680bf20f212dc16d40bf817e005c08e810d021e12d416d40bf802e0474086810f02aa005c8be82db017e12fc211415582de055400b811d021a043c16d81f503f23cf415e87d082df005c08e810d021e37920aac017023a0434087814307ce45f43c18de503ea3dc450288430fa1047600b80e5a30e12040ed40d98682005a066c0a3002d02f60c98d0a81330bac6568fb2812f136c5158b0c8033247c770401780322cb41f7809700d614a404b80db00ce005c00c81df0132048405e4099812e036c03380170032077c04c811f017b163c0a84099812e036c03381df0b1e005c04b801903be054403583ef014a20f404c40a5999619e204cc3ef123e187c67b861703ce28144a14097802e0064052851303be055404b920b013102960528097802e006494b40178032077c00b809720ea139c1dd90791e75025e00b811d0032077c1f7809701b604fc0998377039612cc25b84ed019a05bc68b86091155025e00b81df012e0eec0bf803f01b203941dd80bd0499036600b811d012e0eec1f383ed02fe069417a801903be41e42579087007e229489b8e5d08460af204bc0170032025c05c80bb017e3e5406c803f0fe60ee483c9087075212bc21182bd0f79025e0528fb4802f04741f78529012e04cc07180db01be005c08e801909220c3c099813f00c6077c1f79221099249dc3dd8e8325d62a2c41a8e5489930fbc6b48dc28923047400b80970266038c0318019068605bc0b9816b24ee12fc264840719460e1221acf0b2501025e1f7811d0a52025a12ec29702122a2a04fd0bd191d025e00c81dc802f04741f78529067a005c2b380df245a036c0ef8133039609fc041878d01f2047400c8ca31a5649da00bc01903be005c06c8097013e24dc3ef90651e0212fc43c9280802f005c1f7811d0a51005e7da817f1d66077c9508567023a00640de80b9017e09fc663801706be21345f84017825e00640ef8315002e12445f8417f83be006479d40178dca1e3c00b411d82fe0eec00c817f03be036449b806b029e419408e885d250105fe12e81df00d64a8400c91d7230e39a484a817f20f109761f3801900d6077c7db92a1017614f4940417f90fe0922080c9cf128d006600c8101086a02941f383ed087e097409083ef0a52077c0bf854506a239b43358eb5208607d41a580ff0e8e1e3453745458032040421a80a507ce0fb421f825d02fe0fbc294854520de28122a2c101086a0fbc2948a6e84bb) (q (ReplayFast.packedGroup 6 0xac26d867883e3019403487b283db136c26a8dce838b179464c41b9a0f212cc83f407386ce01cc88b406b83da2cf4035907703e207140dc8b1b03da2cf485c83b3040e192c1a682b8838b14340e28aeb15fa06e40f68b3d21722c6415d806b06a60d347fd83370bda001422b87450db60d647fa89e70c3a13420f8c1c515d62bf40f68b3d21722c6415d823a83db07c45959097076607b459681b91636081c325834d02960ae612481a683e3071420a8aea83db071457581ed1632425c0f841ed838a2bac07481ed03e3105459541ed87662cb40dc8b1b02962adc0218afd038a2bac15c87ed0d3601ac27382c709be00bc1a78353066e3a5456a8457000607b483e8b271646429c1b281f1162d0ae603590750d8107160dc88bf163506e615c8b3706a20bd403581c5037241d40a64351a12a01aa15cc34f06a20ae458c908d05722c6485187db15d50ae60358875210e2cf42f282b890eb2bac7e087db20ee01aa3edd0b51679138648f90988987005c1f8427d80ca01a400f406ba19a0d4c0dc81c50fb62ce413e8b1700d62b5458f8afd09c2233c016845704021a8c33d84c302ee0d3c1a6853e8fb72c7c57e84e1119e01ac56a802d08ae080434f8725069e0d4c3e18b17214e45e459347c389c200b4100869f0e4a43223d8c5ad20fd1ebe21290bc8ec72ed43b1477b878e0f9488741298caa04a2114c77b172241d4114477b8ef6139c114477b8ef608a664a822918c91dee1118f391ddd13ae63284eb0453088c11a8229172231dc3a6c0390f8513ae3a684eb192e31944a883bb18311d361d48c8c87fb003c003806c851719241fe41c7838e0a2a385c06b0f610b4e03582d28e07136475e41a58c96069213bc1b504ed033633180cc8ccf0a245f6464780a62322154c6470551063e01d80ad031e01ac3bd460383ae005c46a41f783ee180a2abc2231ca512b63a68884892313b46b2443192e635821fec64b10e90f9e8578bb8866719842ab4277838610c210dc01711b103362ff8a2080b34bbc0f0805907ce00e41a68fbb07de157410d85cb24421c2c65588c3026604fc3ed857920c6199c640907704ee0ccc06684ac87cf157410d870b00b232ac3ed927684ef0d341f78681006a077c0e5833d237901661f58277087e0162199c33317cd016610d855d0e1615dc2bc81e107ce053c02c927e87cf09dc9778fbb0aba086c46181e1025e1c2c5db85790ad2199c640834d07ce0ccc327827f077647d45f843e79e7a12448318c8107de03344628d6112f225fc8f5898084ef0cfc19a855d04361c2c090866719020784327916125de15e42ba857720c6230c17a83fd236a0f9c0a187031f3a09dc0828cfb0b5a1eba13bc55d04364bbc7dd870b0aea15dc3338c8111860bd419e8ba1126645341df83b704ed24ce2d687af02091c0e2ae821b25de3eec38585770cce3204381833d155a35845d047038aba086c1a6870b0af207842bb848b02b24bbc7dd8bb7067a2ab479e8d611266261c8e6898287cf40548328eb322c5086e10d823b1f764bbc1f7833d07ce25dc47789e50e060fac4f743e791860cf419a855d1f7607847e983e7066a0cfc1a683ef0b32151c6b0910b0f361ee61f28f0b1255151e134826d117a1dd21f3cfd309ce149c79c87b90182151c1dd8d608437166419a92ef139e4064461834d067a050c7dd8fd307ce030410d908519490826104829b1a650f9e1f38d4284373eec95f8599066a4bbc4e7901907de230c1a6833d05a604bc0a1813f067e14342ae82f50cce078410d86c31ac215144f585c9122e11d44d683e9132926b694189ac93d70d3424a860f1949273e7dd8667069a27ec333833525de0d342cc8755020d26b64c191a1130d26ae1f280ca857b2ecc15e49599b1606045454957983a255c64c840f18ad255e206841b183525562068b988e7731c439d8c75081e347a39dc40d083631b229fc567068509f629f827d0e7638324a9c3d3230923b600b88ec92a314cc04b494f860a27c24a6c7a900d9252e1d58ea092870ad46be493786220ab2473c24709e648ca46fc9e70ff231522c0c5811bb214820cdc19b1bf2384a0cdc19b1c0e10446f9419b982e10346f7406b91be0eec58f806b167a1044595819b2181237e1dd8b1f00d62cf420b8b32919f1b0409f8ba880d701ac46f88cf1635237e0358351069a1d6a467c3511cf60ecc103864b069a069a035c06b117f050c596406b80d62d2a456cced186e09e46e548ab8996085c70a48a5809604e2451d22b09ca16b43b9488393d223bc4f289f1258627aa43fcc9108323702145c07f051521e600b80091c1521be75e885d80e6422a3cbc017001214943cb40a7814e1e9a07dc53701f5216600b840708023c840f390648b8316f42e048518cae017c7e6483f836e070c0a8459b8b3622fa41ec4ed20b120d648f8382903b08fc69a48198a523ce40c1481180560b0c11985c509563e7a406c4df004e0b0c11882029007005c95d47d189fa4b3c83f47cb84821f1e027829e8f87013c03647b1827a1ec23dec017021a35ca3d8c0171c010216042880a8f3b06544088bfc8f3700d48de811901ba172a3ccc035237a44cc03b813885a7066409d812f05a51e560f387d88f273b3424a47918cb217a23c7d29f1d3a16820d8c7c513d208ec47789e70cda06c23c6c4b90962) (ReplayFast.packedGroup 6 0xd6e3ba8cf485ab115c39d8957192e25446464251949e295c52292c314a1025e2b1847b0cc613b4311835b0c0203448a681e506ea12c404b826f002a1ce4088846a812f0b54273835b04a20a1c1b2847b0cc606dc25283750c6e070c0de856309da188c0e4809f0c0203441a183eb229a35240f2843d0f0646441b3809718d6099a16ac47b0cc609440db84a506b60a1c27383eb0ac613b46a4837501a2027c89b81430ea222bc3ad895884a30dd4068825103c6163a128c6630966158c27681e508f635248a682d504a211ae27684e708ae13ac64a44579c8a103c20d8dbe845308a4404876686cf158c23d866309da188c1ad81c9013e18040688343012e26621adc09f0ac611ec27686630c461804068836706850c6622b8bd285ab158c23d866309da35240f28a75087a0f8c16a4251918621c425191d88457159c13f84ed08f6198c2b3922d0c1e3b3435a90cf096e13b4331860f0b8e16bc7668495051211ec1f5833d068241dc84387071e7a092404b8999127631ac4e0846b2485025e23d83eb067a0fb42b3827f04be0ce41a0855b0ce608ac1ad80970bf2239204bc65d08f6198c0e98e810db21bdc04b8941126a251c2ff83e3019a004c49e84ed1d9a433c49f80b523ba125204bc1d30cba3a0436886c704a2057481b83190be617dc14c862309da3b3448f84950512069c267875b19c2363404b8c2a845719742b3834111c224e40e68e810db21a3c37b89bb0cc6265c009822b136a26dc2ff83e3019a26cc27690cf016a47743fd4673937211ec2b3835b139a17e606684ed219e247c25bc3a908b50d6e2b3827f04a20d044d2835b0ace09fc12889a50d8e1b442fc83410ce612dc81b89468ce7490433981cf119912de182847b0cc6078c1f184a5087a12dc358899a86b71b1c36886cd0d9e1a3c4ea89450cb211ac39f81cf06b63d3c4e582f502061e1a035c06b1029151e0358546902701ac40948a580d622923cbc06b0f2d1f7603587dc8f3301ac3cc469780d61a5a3cec06b0f39021603580848eeb01ac3ba478380d61e0a29ec06b0a791e4e03587928b3701ac2cd48d980d62f023cdc06b0f350bae03582ea81f701ac07d419780d6065a072c06b01c912d603584b491ab01ac70d406780d6019a194c06b065101860358060919f01ac71e486d80d621b2464c06b134d23160358d0c916701ac459418980d6062243bc06b10ed12b603584ac82fb01ac0be46b380d61aca461c06b1bfd22fe0358b88866701ac19941f780d607da13bc06b04ed12460358490915301ac604488580d63502441c06b110921d60358d1681ef01ac07b418d80d6063242ac06b10a921ce0358bfc8a8301ac2a0487180d62f0a419c06b10651fee03587fa905701ac415485380d6214a414c06b1051202e035880a8d2301ac348484d80d62132430c06b10e1215e0358860908b01ac439477f80d61dfa40fc06b103d122e035848a889301ac224450180d61402023c06b008d1d5e03587568e9701ac3a5475580d61d523a9c06b0ea514ee035853a8e7301ac39c46d380d61b4a364c06b0d911b0e03586c28d2b01ac34a468180d61a022d8c06b0b6119c603586708ca301ac328462580d618922e5c06b0b951b7e035900c8b1f01ac2c7467980d61b7a09cc06b0271157e035855e8bc301ac2f0453780d614da07cc06b01f114960358524809b01ac026451180d61442262c06b098903be03580ee892b01ac24a41cb80d6072a05cc06b017119d603586610bfe157a334c051053d17462e884ca8aff03442a2409f813e0d821a7c419069d12de48781ad12210be603592030b6109a64c2898705f232ea0b6c2b50582328464d83891939036600a8ff50b8e05b41d3409f87d646e419e833507c611ec1f583ed013e09a406c914d0ac612dc03591270c8a192417a80090cd215fc52381048aff0bd4901874f020912de035866907c609a406c8645001a21344a440d980d609a41f183ed001212dc2b180d900d619a43088651129112de23d809f0cd2188c13481e90f1610f40a1830f9a121dda134c09f03d21e2c1f183ed08f60fac33483b90776050c311914d1a9201ac19e833503d219a421e8a4d061e04dc3aa826908621dd467a4269910635a433a409f867a0cd40f4878b07c60fb41f586690c3a050c04f83bb09da3a547fa902d000a09b46b0843d149a0c3c33c409f896e07a43c5833d066a0f8c23d83eb07da3fd4134809e896f01ac334860f096e12542bf8ea30522031418987588aff01ac33484b70ce2187419e833508f63c1c42283c6896f187419e833503d20f8c1f6878b08f60fac25b857f013e453c42b409f86260344334843d0286187419e8335061e423404f8679910635a433c409f9ac21fbc4978d730832102c04f44b780d619a425b443b80d621d421d81cb247e0e0a43ac1c324a1202620d8e448fb725f489289828e8b371c6758ca5058e26bc64846c1873a3a8233cc06b18a6041c30788a881c340d428a80e08bdb001400a85ec8c9701ac0ec88088bdb3904005448d93de11b42338545091a27b222bcbd90836105c5e88b91179242540a18bd5178e29bc12785e5130d0ece03584250bc10d9e1dd827e86cb3cf4502814b25490d6601c880286a701ac00b81470b950d4602c83148417010c105434f882e32621a6c06b1c190cde032814c8573))) (q (q (ReplayFast.packedGroup 6 0x1a6c74d83f2889306a423984a7071213645b58d670dda1b9c352866f08de192c58a804f02960a7c5a48449161511ce239838907162b2a239c4e90b1d108e2118b5a808b13a402281a9005a2d441c4838b16de2b141d2917516e22c4432586e10dd2359c23944a7875e06a2239c3af16c90fce0d483c1075e13ac5ad437d80ee01e440542318f8e0d92022c1a9077611cc0d48045099e103c278404588e62d4c1f9837903520efc2ad80ed0dfe1bec352866f0912121c0a08143157e2d0c580804504620ad4013837d094e080a2adc1a9007600b4242848709062d0473d911b226e410c83080d1154113c61df8b5689d30eec0d444cf83520eec57744738352102c23983bf16e511ce2058413071611ca23bc4e5205911ce23b81a9028211ca23bc1a9077e2b22239c3bf15f111be1c4864b005a11bc820917502822ba2237c64b07162ad4558846f07122b2a237c02d09ca0e9479c8143205a2b34559822315762ae401982b51fb91126111913a874b0f040d4438183522b1c58987cb16e906a622483ab03520e9420c841316e62db42398b6108de0e045bc446f83520e9420c841316da421401643a5874a06a457c8af708162bd42398af1070211bc57d4473853a1122237c02d074a06a457c840b210a2bd2224c45503520dcc224802c8767109487783db0765115630f802c88a713a430a85590a02132a211c38916f90e960168423074a06a41b98477089318741e34423884612142418489153a00b42dd86350c6618ac55383e5154a145493e44238912121424381e307c6108c2d58a94884700b40f184230b5a3c5421e847288470e9423890e8874b0e941f183a5075600b42448487084620d400b8fa5124e296c54d83eb013e2a6454083050bd5108e0688eb2874b11bc00b83f1074a12142418489153a06a41b992d30cc217fc280884d0846254c759818302d213121d2c3a5090611bc2448485153a0e8c22481a906e6133c0a180170282060c1f843a5875a112423784830912121454e83a50746133c00b8131027a0fc42788f9d08a61154414877f0196198429144f1890a120c2448a9d07462284224802d0c7619245da84e50b41133e2448483114200b480a8bb509ca2d7c1c08b7488df00b4237839d20e511be1e9844908ea0e741e983ab089206a4242848307ca0e7c5528f9d090a120c45c8373005a2ed4553814109ca14548d38c0e889312142438483152e0e7455043f9a2360cec89b4381871206a659083a916422b5c594802d076e421c1dc8b3b09121214241839903521bac5738b090e1e05e423741af89ca167c2af8526835312241cc8e9b0e461bb4352867d0c6a06a40d7862b09b609e458687e51fc23af2076c5a701da0fe2016c02d0702112426783b715c1133e0168449099e2b3c20d8b3e899f00b42248ad1099e2abc0a08ade899f00b42248381212a2b8c01f84f115ca2cfc242848307520edc56e8ae11ace1bb437586a50e1e42942378ad902ee44da224c3bb070300b42788b3f070211242678adb16b62d5c20d8b5315de2c042ad869b101a050c5a1455b9d360ebc275cd67169d133e224838109e22cfc20b841109d642cc5bd8b6d1612133c34d8e9b0716359c5b0829d16d1133e4068143168d11262248abf07022d5c59f841b20722d4a224c381167e105c275855b21650e0601683bf15ad00b61c08b3f091211242fc802d21662d5c1d48b09099e2da2016c5f907022cfc01683b70b6a0eac5a745b589122c04267c4d70b6900b631a8489035206bc315802d0ce60eac5b383990cee133c3768fe10d4a1934583467384f22c1a325c489090e393a2fcc5f9167e127c23b8485090629922fcc449166917de2f2881088932cfc1c084d70912105c206841b0bee11245a883a9160a16d45b245f7882e135c2448b5307522c1c2da8b6688930e0459f846509ae022c24484490bf2192c57383a90bed192e24483a920f212cc83f8b030b6a2d722fcc4f1169a0a741e3444989ae2c841d4848908922b9c2fbcaf30b6b09e474c4449a12a2bfc24482791d322dac0a0838d15850e062788b3a853b10941e98381152e0a742518448889f16c44628f21084e113c24a458f96b20e3455f455b82822b22278cb3f077a0ee459a8417164113ae20b841d15f1133e1cc8e970e0502160408084894b00bc89a446b802e0024087812d0c95117e00b800900d2019432544578ade3dea1fdc01f07f6117a1bfc48122990dd63bf885680330064134c661117d08ae3078494842f1c1c0fec6170969039610b82150ee2039204bc1fd07760f8c1f58269012e198c11588d484d30fac0fe809701a211ec04f866307da078c1f183bb077212948439077087a0dfc2dd87070b8e3fd433885af0ad200241ba88c1049e29bc3ad87eb04d10dd609b86071ac215147a58109191508a66758dc5186a25446d7420b9c8a115c647840d193107f604b83ed001211ec33181e307760ea41dc84a520f23a541bb81e50c464534402843d000a001c30085b50d2a07f411482d483fb027c23d80d10cc6188c300834304e207940f184a5087a16d41ba873b09e2008c1f680090f1a1f0427f8223020e07f434d86a709a2082c23544b7857635f2235c46b1aa231fc20a8d4a88d7136c100869f0e4a154c2998d388637057418d43759dfa32644aa8b9c86cf15140e781cd11e9) (ReplayFast.packedGroup 6 0x3ee0c88066818b005c004888e80570d04038819900560cec0c880c51ac2019c086810f025e18dc73140c580e200ac1a080c505ea0cfc06881431b8e170c05f40c580e20674015813f0682005c3368318805701c40cc8341067e05dc19d80c50f8a33846c78d8d185600ac26f82b91aa63c1c6c180ed90ba3a9a062c071033a35240c38191067606641a0801700120cfc6b087eb0eb6047c3d08127018a1a0a038c071085203ec24083410352188c091834101da005c004879b070d048e8b38d6103b20d6a07dc0710c3218442af8f0d00e218442cd40ed867e005c004833b00e203b40ec83410352034418a8fd3023e03ec273818d024635843cd88730e0224aa0c6c01706820cec0d4807103b20cfc00480ed062a3f4c29492bf023e06340d380c11a920d34221418d85b221d415880c1002a003c4d540fb823e4afc7e980091e72229c293884917f63ae427e8007002a079c7ce87de81db186430884e30b2a3f4c1758f391a25036e07d882680e306a4038861901b649d433083f5067e06a403886610c32036c93a80d105ea175a06dc0db0316065419f8341067601c431d861b0cc2005c0688f072106453c23c863f09721304076887502c303241f840ed820e03b417a80fb9f661d6a076c07b032a03ec143821f01da21cc003803d05be04ac2048a4a81f70d9466c40ed850e207a06dc0710c3206a41a0863b0c7a186c330843122f607640d081bd0652336a038c07103820cec1a081d9023e0d6c3ba9127070101c607680fb038206a451c8e55188e01c485a880f02961aa2038c1a9188e28e4167833b004605840838125058e334475c8c2119ba2e940f784f519d201c402180db2049058619f80d108363a2a076c0fb038206a419d834106ca04940768f1b1ac228e472a8c470c42058420d843682c3297c54540ed835207041b2812501f60cec1a081610346190c17082e9047629bc0ec809901da0cec3ba8287224e063431141a3835203ec4298833115a39f420d8c2482c30b9434a8495086200547f940fb838206a419d8341002e0cfc0688195033e062c07d81610efe382414687a082c3005c0e0800902c2223c419416181a2005c0d4819f03820d0419f833b032a03ec2d08623024a07245459274824b041c16c8cca81f7022c1b28125229a188c2d085f30bfe072414881c7020e332c400829901f602bc0d188e3136227144e081611315068e0d189cd13a226e43468992834743d436886c7034641b447041a383463b544c741c79332265c4d181a3131104961b2808b001215340e38999134223744cb812503ae210443689891f96268a0e3c1071d72082a0e0c017067e03440e08645038e1534139808b032a062c1ba8365024a0c5466541258ad226644d088dd205e1b6436b86850e5e415c092899b0af2268a139c341038e18840e081a9067609cc14e8f1b1472106c623429d83520cec1a0833f01a20d940ec81a102d2488460a840084e7459c6768c3704e635740ec8606838f0dfc0e0c1a906760d0400b833f01a21d5414e81c1074a184c2ff85fd07e60d940e382910803041c4cc89a1132e267c3468988838f190c44481c705290fce0d4833b06820fcc6b081d90ef90fce1a0833b002e03440ca818b229e21141d9cf6707e10e96068801706820cec0d4833f0eaa0a740e083818902188a0e0c7550a9a1844419810707020d9442089a111ba268c4cb81c113110e0654f8507043e17d4433429d8b421844083875b062a33644318a6e835306a419d829d1d72041a14ec481041506a61a0833f01a21f1454341238eea09b207ece2719ae49aa076c80f1caa179450c926481bf139433884ca808b062c3ce402d965e115402284a7005a139427e852101fa01141f78009094e13f401684e5035212242428483075e0fac1f2845b1539011602281a901be112402280df07022d8a06fc0df01da115409191a716f1048e1c080ec81bf03b406f838f01fa2dd2076c29d01be01740168487074a13a422a8b5916022d0c5ab823501da2d4421287af079610141258b0f02462d0416889a881db13a45ac80df16020a745a1840f15de0ecc0798b41056a03b437e9130876713a4577912d03510a761d9847281fb115401685ad084a1ebc14e840101fa3df21d9c0df07660e3c5ba43b388aa050c1c084eb16f10e061c780df87e6037c1c08ac708aa050c564841915610e060a58b2e81bf0fcc06f8b45157611545a3814108322bb206fc3f3008a00b406f8ac715821154564840b08322b143d88ab081bf0fcc27884d303520e0458380df006608cc1d986ed0d4a080489d82710f322bda1d9c1a9075e2d9c6b3846e870313c41f98045076640a4278804507e60ecc0d4841907010ece0d4802d08aa0ebc0a0814707820ecc2c7855b1e25163e57c840b15e9156e349869b1d3610645b48d6716f513c61f98b75159611545bc814109d7106457d43f3805a0e94275907707e513ae0d4802d107a2afa267c88d1c75129e0228b2488e713a4590444987762d321c0c3bf16c101162248381008a0e245ba446f87822dda224c045074b13a45a94381808a13a45a981a9075e0e9402283810dc21ba45bb8d6716cd0e0628680450716192c1c04423804e089c1004045805a01142d68ff7035211241e084e90845112623984e908920fce5ac814b16862c040a08aef0d26)) (q (ReplayFast.packedGroup 6 0x2e40e580c302c61c8488680670c0e358430f81691a2203440bb848d042e01f2061c02b0c3e012401e81d901721c840538341018635847fa877c818700ac30f81d90b52012401e80b90e4221d401983410c76029c32488bf0b42072c0b181691a2203440bb807d091a35a4629407d992633b46dc8d7703da0aec03e40b9837a187c0d04049868200cc05c810f021a0764015819907f2012419d8103014e00cc1a0802b0b76005c004833f01a2185c3078067030e048c2b48607039630a41798d61018e1f1406180eb13ce27744fe820913e903ae07588f913f237ac4f040eb9cee1b4477880eb11de275c4f48e0513c903ae73b86d50d7a0b2c16680eb0536276c62188f281d739dc3688ef10cbe27dc47889d90692089c39b40c38f8a25dc4c1897d12f225ec73b86bb22ad0126087802b03320cec1a08033017204340ec80a7002e002419f80d10c76190c32488bf0b42061c0e580af0c6e031c45486c306ca358410d898312fa26144ba897f0f8a1f6c25f8467131a4b7468d902b00920f3a05cc12f025a04c428940a78c3a00aa03ec0eb094900ce015861d006501c66bd8cf10576325a016c02d1d3d019e30b822a80c70664822403d8c3e459a019c06700c6192419d802b00660c44846803d03160664307861703b2005c00480a7017201c42c1807d0492382c291407d829641dc03e40b986221614281824900d2399440940a780ce018c0198311007a062c0ec80a70b0a140c12483dd1025029e01585ad00ce018c019803d031606640ec8017001201c42c1877909da029c05c814b051a0922053c07d2362476c08d8f1080fb461493b40718622140c124806502661d4a033c063005648ac2cc80638056185c45f81d9007a062c01583410066185c338860f092a018c0e5868106760c448468199002e019c0388f950492109c3bf80a680e307643408311211a0664034806502961e9c83b842f24ed019e0158617062214f2031c3110266048448b85dd0a0e0922019c03d03160664015860f0c2e0cec0ec8017001203440318495006621cc3d0867900ce01ec03e91710a96239c27d80de80cf183c30b84950ce21dac01a8917049d00ce3078617092a19c400481c300ee1e940a8833700d2007c0338071117e091a018c0330062338a019c033005e3222038c4f3041e17741f384270fed019e19b81510c1e185c3a983e50e0e2a8c4734063807a062c0cc802b03b2005c03181c3066e019c1ee875280cf15ec146922b048d018e07d803c80c3050c06b403d890200f40b2814f029607640d081630056183c30b833b23ca0d040688d111fea1df40308003008213b43c98ecd02963e743a78e1922c60f943834061890200f40ec802b23ca06840b18d1112d203f201ec1d90056005c004810d021e00f4188813f02863fd448f8067030e18dc0308625001a09242729085065a421c524406180c200ac01e8ff5123e043c08681d900ce18dc00b8009018e161c31e813f0f02014c25a824880c300f40158143027e185c45f849103b900f60c3802b0c2e043424081d9002e002401e8649117e0184127403d830e00ac3078617021e12041fc810d03b2005c0048fb3092a00f4030d0770eae1f741e3403d849e0184272857b25a21de2015c341090201c4031812700c6352419d802b007a3ae47d9403d80e2082a015c07100c6005c01e833f001200ac8a68d49031a034406183bb02c9030e665823b246e327c48587f90f6a07547d8919f14ae3f3c511407182c201c40c88187002e00ac031914d1a9200f40ca81a300c2091412784ff0352030c1ff877507420f840958384835300ac031803d00e235240ca801700121e020d1c0090f02030c09c419d8fe61db2038c017007a018c015800902c20cec52c8619030e06443088071048e093c430877f09e600dc062853b0ac60ffc2e8407180e21a420cac191030e1a5c828806082c3005c12980718056005c004866100e247fc88040718b3a37c201ec0630056120419d8341007a15ec0388165021a043c6f18d290c6e0844783846b033a16741274071868201c401ec01701a20ecc00b80090056018c240833b032a07640688f0708f206743be8165098209940c5803d080e058400387fe82c307640b080b8807b005c015806309020cec0ca8f07033a05940ec877d096209943bb8009007a0ddc707419d8332061c086810f0c6e04e41e39095049d0656031802b032a061c086810f0c6e04e4348824e832b120403181278056049c0b2c1d90342459c0de845f1e45049e1e192a280c706740ca833b0682049c031802b090245340ec8223034206f40b4816302ca3a8c1368f070982101c16a419d832a0cec1a0812700c600ac19f80d1062212040ec916703421b0c9108d61020e237a0a7d16703b2053c0d081bd08bd0656031862107724a8a0c6c8531be22242093c3bb00c6067c95140fb802e0024705887280e315740158017001201c40cf8df080e3198435f85a080c7050c038818703220cec1a0819900560cfc0688311021a043c0978067027e18dc36180631ac24254124862509761d1446f406380e20644086810f00ce005c00480c70902066406883c70102018c33083f080e3063407d402b80e200ac093818d802e0024068810d021e031c883412780e203ec1a0807103b2043c36985130d2e11aa091c5231151) (ReplayFast.packedGroup 6 0x21fc6cb401b8b3a006c10b83ef00121e8c1db8ec68037014400d83ef001232446cb920f082604b46db405180a2006c07d82450b3a0fbc0319095057d0146028801b01f6147c2ce851d04460fbc00482430e5237146758d3b1b0e368c04385331b5e1f7403280370fe617bc6ba8db7056a0a82043c3ef0b12371467580631b0e2af416182b51b8e40b46ba4051803603ec28f859d04460fbc00485891b8a33ac26d806300a21b2c55e854f17a21c9c12186a51b0e19341618d97210e371a028c52d0a6614d46d78d5b010e01441229079057d014601b85f10ec601442f7406380c64112096c8a304d1006e0fe801a8083374c13a8d628037006c09680412545006e020801b115d043689e841b191103a61df8c248083127c21f812d01d20fbc00486610f46043417a8183008216640fe8495084e3b4a086c12d07de00243d18661087e03a428f859d044616242cc83bf03fa12543fd842b0a5a043421f8495084e050c769412d825a03a41118589025e0edc1dd83a9026e2ec45c587e1180504de2ce88ad044616246d885330d9633b2097c3b70b3a372c096d0950a3e3a5400381fd08ca147c28e83ef0012167c2cc812d095a220c39c87c9084e1f32096c465041504ae29b8cb681d3385c2cc859f0a3e14741f7800901d216c4213874a81d3050483a80e91da5049e1df877682470f940ef40418b320102086c82d1136312c67e404181f6006c1f28bad1f7604c484a851f1d4a09042ce851d04460fbc00485890b3e127c227843f07563e7453c86a10f56191c4148189008209c441c40418a5a0434020927a821b097c07fceb30441006e1f28bad003603ec7dd90950a3e3a94120859d0a3a088c2cf859907d607f41e383ef0012162421f86b303ee132c13f8d610a5a0e8c25e834b008333fc02040ef84fe1fd44b6877502e9006e28f8ea501f604f41f5843f01fe0fbc08680ab02621a0401d859d0a3a00242cf8599077e0ebc1f28bad0d66132c00d882901de23240dd845b04c622c200dc009037a014c32387c91bea1fcc3d5801b1e4210ea086c131027a1a04004870b031e014c3c040ff807608540958eb50d021fca031c27100c6401c35c40fba12a0904075d2ed250103a614183eb258e14741f7800909ca19843a588d90b5a31a47ce40d991de27bc14089d6817301ec8134041a4f22af447b4033802a0a8c13740118066187c30b861d0b5e07e402082af0c4e00542e3878d09da005c05383c71ec20f54008853c8083187400b80b9008200cc30f840500fb388c6e040418bb6019c01990170dca3ae430f85af01fe101c2c983df0b8e13b40fc88a303b900ce00b861d0066001c86e861f014e02e41e380d90b5e2f8c30b860f023e036c0db83d7244603a403e814302960102074c2e50a45036e414880b0081036600b85af055e001c30e8032818710ac44240338172187c015913700663b4407e40338172029c30f83c70b5e2f8c0198e8707c60f4c2dc8166806740b427284b10172029c30f83c70b5e2f8c30b803306720cd415180c3119e019c25682e705ca3ab41d380810396051c251824b045e032e6618dec8187187c05380b9078e030c019c61f0b5e0ac497a803281871924015902d226e139405c80a70c3e16bc5f1860f03f20ce419a82a301860fac661843f01fa101c3d78ee907f625247239051009e1f1469640c3854646b41f8863709461e8205cc5af0172030c15840c78b5e02e427686170c1e07e43b98067055a176417281f90ee60bac2d0852720ea091205cc0b90187001c4b440b9818e16bc27681f9018615f405c40c38b5e0abc18f84ed03f2030a063c5af055e0c7c27681f90ee6030e03383a910b502e604b83f0814f00ac05383391ae602e430b83e50b5e0abc8858be30c1e247c7fb85c70186320427682d905c608744268753049e06dc01e40c38172029c30b802b06720f942d78d73055e442c3078ff70b8e418c27690d3109a1e6c5e540b98056029c19c8d730c3e2dfc41e80b91f3216e407e40b9a05a139441e802b014e0ce46b98b7f0b5e0abc885831f0c3e185c05c82d905ca1e247ff829f0a2603f46a38bca81730ce46b98b7f0b5e0abc18f861f0172019c2ed8f1101f902e62728d7316fe46b4614828f006a03f47ca87af1795029e30f911b07763ae407e407d8ca60bc2024c4f3043900f64059276806700541d384b101b100ae024802b006616bc19d8eb90902171c27680fc806700f41a0802b067602e403e80c30cc200f402481d9014e00cc015833f02ee183c0c580670af622a40d3875101b61d6c6c68d6f19c2321c65f84db01d21292061c07d007a01240ec80a700660d04015833f01a2185c307819f031620f406580c7197e030c61140cb85ea036c3e240c78196031c4f340cb904e24bc061c87f026e030a063c9ef199e27c203ec02b067600f41a080b90056031c03e84ed1d9901f601e818b033e00ac2d4804903b200cc07e8277029a01f40a840c7807a062c0cf802b0b52192402481d90066005c19f81a5062a171c1488eed023e1e84276868101fa28d485e800f1f1e032a061c123034d02e67fa914e80fb00d41a9403d80fa00ac024803d03b202e40e581630e4244341a080c300ce0cfc01980a70c0e35843e28cbf0c3e05a468880fd01a2069c83b8d191f3a3c0203ec341014e07640158049007a)))) (q (q (q (ReplayFast.packedGroup 6 0xc444554099823e02620b1c0170f35043e3ec82e5033d040e6438103046608b4631410398e6089463e41018772050412640ef81de3324659840b198103be31484191cad036e9328c2a817b02f44e9809f138e02f44e980d1128e073c06d89d50cba3a044e380db13aa197405e89d307da0f8c4758faf1391036e05e83eb13a502f607780bd0672261a05ec0ef0926036c4ea802b128e040c23281010b263e641c989c9017a02447c38f6b20ad040e06d89d50056251c00b8f7f11d503be015894703a211b44dd80db13aa005c4758f5d0e2a1a2c7ac40db8056251c02c8f51138d02f600b88ea815701ec912409b80560d0a010c0ab01361ffc0ec81850f7a1e5a00cc019004101be037891b123208ea037ca2914460bec51d402194e2295c17d8a9280330bdc2b94005800a050c01f800504e20afa003c91f03120772002c0370032021c1278707006e0064122803b0ace09fc0b18287002e093c0438271007e001c001800506c207841f883c9017a036c098843f01de11040eb839d084a00fc5fc81030042316c6714021844600ec010806f04021a6c74d83968207364c6d684111b6902f67758a48800b00ec2b3827f02c600dc00c8245041e227412784ff010e3cc42598103000a058453585dd10a5001601b800502063bfc0c08019049e00ec2b38163010e091479884b3002e00fc1f88e871e4209941e984f7017a38bc1808dae820700140c08019006e093c01d856704fe058c122810f04760a1c107850d007e001c081813d01b604c40ac80ef019a25947d88f4312c5058e00280370032093c12284ff007e000c1108eb51f6618ec3248189118a292486d8742800b00dc00c82450076159c003800518160aac65b820f04d1006601b816314de000c00e8f650076159c13f8e4b000e006413b8fb31d6a07bc86d8d4884ef04ac65b866106b9058e01f827706da159c1388037007600840038d2d17ca2f2c13982010d363a6c1408cb7181616bc155816f0cd60b0c1e483d3047617940b183991b650a0613b8037007e2f2c140888d1e650a0601b8277007e34b419e875a83df000c01f80370a5207bc0c142778076159c01b803f000e000c14182710a524afc2c48183196e3d940c08eb520f649e43ae88f684e7338c5d2838f19dd06060c081911a4233ca134c4c11821099609b8a7684c7190c434817d05dd097e17c840681bb44fc07c404d801a000c06e8017237a013212dc6590caa2822129c2bb1721092e0928e5a81ef44fc07b40d981b208ea02ac42521e6114483e8055105108ae127801b09ca29fa113c4ed219d087e04b8f9c841313f48e141f98ae227720fbc60306d625ba0f7c0ed1f0907b60e38017001e3d9400d84ff04420f3464381c109ce2fbc0f7828701f2321c5f7815303c641f40f641ef8e9e49ea0f6c137109d070e6538371181906ee5e38d6f19c239246c741b58aa206d40988d86836b15440e38c87036a361420a8d8e836b06d409081c3037621520ebc6c107e1071e27281c189fe055a0ddc4b30376006c79841bb89fe4b5a0dbc19b032230020d8c4b90962055a0d7c9d713de23bc87c89f08353139c74a84e700364afc7b181570b3e069432183eb000e3e7433a8406834b157c0ab406f803601bc3838c3d058630d40a18c2a80df006c96892190446425461684450d363a6c0378c3502ae13fc457406f985a138c2728c3b187a104420b8c35186630dc07a8f2120fe11342208451185e30c4299839b072a0e2c03783c917062e9c29241a38d4a47420d0c19710e9067e24a83230d29066630686150ce2114a0c8c2c3128505a64598a1682af149c00d852082a33ff412240df8b3a03b406f81510af61ea43c2803500364afc65b805920ea04fc45e8315114e1394907415180360fbc0f340df82a24594076801b00b215ec3d4813f0b3a0fbc004859f08fe0a7c7e9815702d209b40608caf1ac213fc0d880df024905a607681570036016409f82f507de05a40c881b107d22a1a0c8c01b0af61ea414f859d208905a600d8fd30b3e006c2bd83ef001214e40b482dd020d055e00d835101d90546076801b00b23f4c5cf859f003605142bd87a91e1644543a7860901920864197854681db167c00d857b01da054401b894c82a3006c07681511ada3abc7b48de707ca2eb40c88d2f0b3a055c00d851304e216248d78b8f20d23b141004191803609ec289415189ca421c40c40ed81da06440a8815300360fbc95f81e7107e3abc1e68eb518f5054600d857b09ca3ce441f829481db006c2bd853701da05442898d6d02a6096c1594151803615ec1f7879481db15ec00d83ef01da253408f81e7006e05440db87111ed20b9424a832b0d2903b600d857b07de00247e980ed052a060c0e184e71a9903b62bd82e305ca1254434817d02a5025626d827905b500a601490771b1d00a62dd83bb07721fac1d483bb0772363c64380ed188a380c01483b71c2205e404a867b0d461c3468240ed876e363c26b83bb190e30ac6c48d83005205e407641958e9a0d920c8d07502a5063e00b8008831b20143308520831713f40c4d18b00363e0a0c3c4db084505a606f81af09fe180406041678b6e48841ba4165883a366a0b1cdd30bca373a0b0c6631f89053e00d8248826f252c1f8412fa20604b650384c913c103ee50d8fb11411021e00d824e80a3) (ReplayFast.packedGroup 6 0x1bc6a482ef01fd01be25884e300160efc268827f00fe020c4148d8680170ce427384e3096612c4005827f00de0304120820f09a2429c00a8cb71d6a3ff41e3847b087e4a02037c33d0eb613fc25884e3001603dc13f83390cce0f3427384b30682006c075806e81ef427426840eb867a005c13f80c301ee033407540f7802e242c00c87b507e20f1c32d8fb1141a0e4c969839d113e1c4c38480f702be11a42238363082a301207bca5314da2a32061c61b0c26214c24f80c3026d01be00b801b09c6002c13f83390cce0f3427384cd03ea09c407b8d6d02a608442f680051056007c0f180f507e229dc27b8e2f07560f2474c8dae8017005c00580c1041e139c27184b309620efc0938d491f65002e022827b067212cc15684cf079a022c19e84e709c6081c0fa83bf229a350c00c890b01520274005806f030202cc142823a8017242c00c8f671d46002c1f880af0f4a03d47d2906d036e0942093c33905623ae488c8015024e134207bc04525660fdc0fa84ff01ee05549408ffd067221ea0aad0a1250103de27383b703190306022852880973b0c102404587de198400d85990b3a012c0d480c1008a07f41f581e501ee060c0f381411f3639b439c875b177503de330859d03fa07941f581a90b32006c020835104fe1dec551885281d71d1c1e340458182012c00d828307ca0efc0d4802b0b3a16641f786610036079402286231a92072414880eb0306010419e81a70552052407b40eb8232079c01a817506a5030602580c1008213fc0c481a90b3a19841f583e503ca2eb400d843f069601641e6887c8183006c2ce80c104fe0cf402584ff031206a42cc866107d60f940f28bad0ef6184c429843f0bb60d44263887c8183012c27f81890672006c0d48599077e0fac1f2827b1a8638e43db843e8097006c06083bb00961f1c075404b82aa03041dd802b07de012c150910b07ca10d2150c01b0b32030413d8291067205541a88c4900960eec1f290ff2501012e0d8802b0b3a16641f780090cc2006c08c81e7053e01ac01a814500b2012c2e5833905ae05d427281e482ab03041dd802b0b320fbc330801b02aa060c08c81e7053e0a8433a84fb0abe14e40ba88a50c1e483a150c3ef00360efc33481e707764afc2ce81891a924054287415581820eec076801b0f8e46dc94040c18362167400d815501da030427f8f911f0a144c00684d0818303040aa80ed0362167400d83ef03060464268805904d635840bec7c51b0d05560fe80c10b3a411415f920e8183166433084e7034a190c033866109ce069430086430036379c83a81b10b320a840aa84f901820cf40d3817d1f29055600d82a10b3a198427381a50c02190c6f381b1257e00ac1a88155067a09fc0d3803317f505561db859d0b3201640aa42a18cc2139c0d286430036379c83a81b10b3a1664289833d01da134400a812b05da206a14ec14302c10a6e0488fea851f09941dc83bd0c3a38e2140c6710b8d09de5e5810124ed07a60f48ee284d308ec3d6897684cb187431083b918dd097e0a3877504f9095e12b8bdd17c1095e1c5838f1bbd05468b28150849b039c085423380560c7205bc0b70056251205bc01711d2073405e8257137208cc4e8846d09321c5434580b7134508ce05e809f138a093405e809f138a08cc4e585cd002e23a40e690c70b86268a12bc233139602f42e6801711d207344d185c304ae027c4e28305218d095e05e89a313a211b490283351389093618289a28467173c00b88e9039a274423689a3017a12649028715138a1a2c8fc8335137108ae0048135028e01a403286c30f661a7440542258c8e202a035c06b204d082683b822a81330264837411189b62e8a07dc0f300560442009c0130a8a034407d8013067e1512009c01711f6089450a8209013e282450f801313e1082600b88fb039a286c23684970e2a1a2c07d820913e1089611285cf14350896015854508da08945049125129e287a112ca1f13e211b400b88fb03aa313c38a868b041347e419a8a0081bb037412f41efa0de043c04c416582ca32520aac045068504be28b886e821b40743a840e987a60f1a022cd490a71002e00f8211001501060228707002e1a4495985290a1a00ac02080e900560bd41f8901106260d9c0aa812f0ae2397a074c49f03dd010602280170d224acc0d8804109ce0ea41dd80971ac20fc480891df0b01010607480450e0e1a44086892f0082105c3f741ef8942076604f8be8821b01143488707229a005c95981b1021a128c2508547064e188a086c3f1202232a2074c045002e1a4495981b1077e127c6b083f111764044112404580360a0c00d81a902960bd402280e903de2f22074c14b003601140d480e905ea04340f78bd8821b107420b8143192503a617a8143093e07645e48bd9083a2e42022c3ef03521674086823302960114104824d1cfa22b40a1841d01d1093689e80a0846731041df8d98821b052c0d48045041216741f78233188204346cf4233829606a40228209036222ec1168609082e2192116c2870d9108262ce874f125501060208cf2808b08b42ce8d61029606a4119892b041213f402242338b3a35841f7910b0f7108b60d888bb044b477c36441ef8f8207620f0c1d510a107661f78059102e017c6ee41af802e06ba0c2c2570309067e7158a6e830b)) (q (ReplayFast.packedGroup 6 0x24a0e0c2ed0c06097c0fb40f5818a0f8c04440c58c3a0224067869104ca03141dc849f066a0702062c0c504ca128c0e082890976034429f8321091609dc067854d01e90a2606782650942153430880d10ac6156415f850101ea09de1dc826502020a3c42142198032212c12b80ef056e42020e0c56701120a3c1b081c1019e02242a680d101eb08ec10c851501e90866009896714ae0a8c52e86590c0903d607a828905be115c15440f58b1a1ccc34280f512c6293c4f381cd0535070630e81c083e3033c3484199849e0cb2062c28f06c102260678691051e03141238219019e130c0cc8e1f0ab2158c2b386110c32239c27982f3057e0f741d683c1052607c40d9808900d2179a0f8cee3013607c43d04199819e130c14780c5048e15642b1802b0ace3ff417d819910650866147824f0189066614782470a120afc02d8ffd0c7a0cbc75a82a51e120d0a062c0cf098614a40cc8365043203141dc827707b220ca0ccc0cf0a52130c05b83b9077a055c13b8d9b1b920f640cc84171ba10cde7498742866b4a8c199c00501f50cbe2c2921c865b498453780bc8657050c42542ab819e1e3a142c0cf008a224213ec2ab055a003c87341c5838a321a0cec0050f0a00540ce425f83a60a12102c2050d3e1c9484d90c91ab1063e0c7825e84d3063c13e4017802e09a206ec01701b902ae00b80aa81b3005c06c41f7802e07da0ccc18f0331075e00b81d68173005c05c4063802e018a194c01706cd03960c780e4864f005c71641f1831e07c2191c18f116d0b4e00b82d283bf005c0ef40e3831e038a18ec18f10090c6600b8b948627005c32342fd802e21da17dc18f17690be600b869c85ef005c6b94171831e05c2179c18f10d50bc600b882285db005c1b542eb802e409a174c01720090b9e0c7876a85c7005c47f42df802e243216dc0171225007e0c7801e85af005c46d42d5802e238a166c01711dd0b2e00b88f48593005c47e42bf831e132a15cc01711a10ace00b89008563005c48242af802e248a154c017121d0a8e00b89148543005c481429f802e2422144c01711a50a1600b88d68507005c49841e7802e241a0d2c0171241046600b8924809709d402582c8821b366c6778dcf1abe1f0c61c40eb878e15041f183a6815b005c1be80ac814f0a3c1a8906305e501ae0919276801b0c0c18280bc80130efc06780091d8e01148e54009808a0a0c1f7800d03ce01ac1428339221a1f1c08c803500121dac086805907d600ac3ad836519b20c7465f400d8cc2183c006804989ca0692006c60f019e0fbc053806b05120a0c330883d0306012454f8003001a418c3b6406b80d60eec14f406b81d600ac14180cf07de079c03587c700b20ce48869063034d0a7e141828901d60f9406783ef014e0d440bf8bca85131984067821719010a161f7879a8507006c06782831121095e12b8dd71baa0e345ed428380360f9411180cf0b120eec015876118b20a0c13884a90e4e1a941428bad2552053a142cbcb24ee232c0a0803104010a0e2bb801b07de00248858d73155a217c93b837d04f908ce11a82cc818f033c1f780c71d8d0896067906284330eb410c416389b21bb4393819a81eb074c0b4408381ea08ca03cc079010609fa091c3e5175a089206fc01b1b01008601081630faa048a010c02101be091a130c0cf22f5079633081e48457307c13c8ccc82c7008406f80cf05f9008606f827107de00240278163006a0a7c13082830aaa21e4010845f07ca0a1c1154283806a09c406783ef24ea24bc8de83890d721fc440583db175909861dd816283eb033c8e583b7019e41dc7634163819e169482280cf01be09c409a81470c0e224206fc16303620fbc00d811904e20f9406f4163803609c40b1412384e20984091801b02c5048e1388261006a0fbc8de8283050a202c1be81f502450a161388261006a0fbc00480210172033c41341f584e2033c0fa88270a86091a141c27102c6098606787ea84b7213c85e807e844b006c12340df80b2026c06783ef1ac21fac661832504d61d6c06f82251e65094695184031da5093607683f6848305dc12641fd8b0a0e0a0fac01b200232020f6c3e50a51070e7fe83850a0a1d42067c0cf0772070c2ce9276819f04041dc80ce821f332c0c080f3021d033e06781c3838604041f2828f175a0ee40c1416b82d6202a0e1c1ed25da070a0f6c1ed051e158428941ed8b2e200c01b83330b3a0a3c44a41c3851e167412341c1851e06020ddc2ab22260ab20dbc03f01f5044626f8110836b1ff413f82612151066e00b9150831b00ac4b84169a4be1632044c79f0111057e32e825b1415055e28a85190179055668a8d22826f00fc1fc412789ce0702016c5df0bc6179401640ff9f0e1bd47ae40bf817e038450392410a1602fa07bc791218a430a075c47700b2006c18a811f09ca229a061d29118c901fe0e18c8680df15bc7738f8c801713fc0ab800b047e0302005c4e703ea002c060806f041e084403f80a9013a007c0f680f5077e066a03fc4b3018201bc10782410036002c27384e304fe0a2493d84bd193e186c0b48017018501be06082410446002c19c84e3096612c427f806f190e01fc26880f7002a0b3c15881ba80ff09ec06082410016139c27184b3096249ec09384ce80df002c0da833909c612cc27f83412232) (ReplayFast.packedGroup 6 0x12ec65b40878056054c0498237010d024e00b801b09fe03b4759821c810f005c1f5801b017a024c6c3875b0a5600ac32b8603014e054c05c9017015e13fc09380ed03da06248d78df7010d02e600d91b71a32016c7fe8433085e0672057c01b07d614ac30180bd0cae1d6c5f89017210e0f9496c81551c860b0c04340a78036005c3a6824d25b246dc93b40938036144c02e8021015d007609e803f05f9005e00e80a7002e060c04980cb076e006c11783eb04c601644b580c70301024e053801703060ea400e822f0012033c114401d814e005c0c18009019e06a41d4801d0451005e053805d0172024c00b801b00b20ff40538009019e036205cc01b017202f401583eb00b2070402e80a725b2037c3ad852b1c8e195c1f2808723c60b5489089bc81bf029c6c380a701be01740ca83730282187c64f40df80ba006c0d540b986ca005c00d805907fa029c00480cf017203663ad811f0ea23ccc1b7863b025502e602e80a70125005e0538045017201740108017084202be00d83eb01b1005e00d83eb014e011405c8021002e00ac2a2805d028202bc06cc0bd0436260c32b912107ca25fa057c1090205005e11d897713de0b3400b81e10ea23ccc21080af0baa2f8c40540b9808a006c05383eb045e02e402c896a8173029c0c1801b0a26032c05c81b70301032e1f58fdf12d2089c25d85a91f3a000c41740b99996029e022801b00b2029c015834307d60024067822506ca032c0d340a78036016496c80b906a20bd405383e501b202cc0bf825717e22eac15d832a81b3029c17a810507ca006c1a882dd014e4b6405c8009019e09fc60581dd064e14445f586c8814f029c13183b7018d029e00d8351023e029a05cc01b06a211fc01583fd02660f9496c81df014e051406781a1032e204c2d781e502e902ce1f5801b047602cc32c919713420b6c02f8a0e810f26244ce899b0fae2682032c06512d501ae0f1814c80cb2e1c059403d90620b04082401b8012006a019cd93071e2f3200dc01b25b200f4067803300ca2f5c035838d1b510196043803d00ca00cc1118589017203641c68da10fc2339206ccbcd0fc22e9205cc03300d5021e019803d17060e340358c2e80cb0ea4019806500d70a148d9814e80cb00cc00d8bca8067019414d801b00ca00cc02e83eb0246008406f806b1196050441882c101b1019600d81f48067006c44c80b9019e09fc2ba85790036089403280871f660be4608831f006601e4886818f0272225205cc0cf04fe15e431e801b04c6239c043c13300ca051432782f9064a072a034c09101a500f611e801b019e373c015810d0b12088c01e853300d22af4138801b019e021c05c9274810f068c043410d8b12088c01e853300d206b455e40698036162411181a3007a1f8426d8d8b05820ad416180691d7a1c9c352864d0012318460f8c3f026e3132034c5890446006c0d1803d1b160b0c15a82c10fc2033c93a80690456318488e8c3e80d30da464a403d843e00f400d8223019e49d41d483af021900f60d1801b0a92021c12383e50752013c969831300d205c401e421f803636ca0d1c21f0776033c00d8589044608f40d182610fc2373a130c21f00360ea46d941a3843e006c0d183a918a1068e11e801b03462e340678c5f04461624299917b0d95068e11e801b019e201c62f821f044616248bd83a918a23af409f87270346307a11ec01b19dd087e00d8261047a0b4c1df821f18cd08f6130801b0446033c2c48271075e316411e8e371c42343c2998ebd0d961c9c5fa86a5027e4744659423d84c20efc00d80cf047a39c420c8ccd028639aa11ec0cf0036316413083af04e2162411e90bf1d7a09ec6b5423d84e2006c11187270d4a193415192ed047a2eaa151c01b04c20efc0a7813f054509860678261054a162400d82231b9e36cc2998c4b19dd0a9600d8c388547052c79b426180360eac6cd8dc904c204fc90b426180362f2c969814e835b006c13041ab812606541b98bc70356024c0ca8bc707fa321c1b98d87109e01fc20c87af177d06ae01b8141100637ea049c217032a0dcc5e38093193d06560148d7e818b088c83a819480532f1c01480938282361a045c43d1f8901be0158963012602cc52b823b0a2a01bc6838a5480df0b7c0d5823b012602cc52b86550a2a022c1e480c5016a025c23d83c7072601ba0d5c0930166295c0d6847b0476058421e81aa835b00ac4b182df0166295c04980b514aa196c236845c835706b45284093949e08ec15181ab0c5e00ac4b180c90b0a02cc52b865507c6295404981d707c2294c1c9844a83570b7c0158963039a02cc0d58a56854708ec0598a5705be288c2b8802b12c607340d5d03507c62952059c3eb05be00ac4b181cd0cc229541518045050a09dc2b485791446293c89080b300ba11b48b7837917960edc531409392c6295c1bc8a550cb60b7c18c8837107608ec81a8515093a15ac2b685650e2e1c64371872f0722163426e8093012216f4760409394aa196c16f80930356289a151c6570475087e00d82251132087c83b829a843f09248d98bcb24fe089c10f429b8036052c44c8579255249da149c13d05f90a263188344815b00d4056415f8b12057a0c7c135031d097e31c825e84ef033c6404263819e472a072c20f01c9097e322826283ef055c05b4093a5fe))) (q (q (ReplayFast.packedGroup 6 0x21c01980c518f2005c02e8029005e063c05e85e524ca39f402a402f80120054043803318f2231c03281411996005c6b0827f1ad209a4042802f04090056043802f0066050466580c518f2231c00b80e7002a0ff4085824702ee0ddc258809501320ea41024099877600cc04383fd048e03140a08ccb18f2231c1bb84b1013212bc00a80e700ba00a489d869b0d6e019404e8287246609bc60882cf216a0c5c0f98d7c813b00cc0438141199631e40328147002e017401480f9047642d4105926507620c046da4099802a09ac136828702d5025663c801704e209e413a82eb184e09ac45d82871015019604380330282332c0628c79118e325404a806504e245ec93a80ad0482063a032c087006603146e88141192a1fb434f872518f2231c00b841b1b920ec40324095806603146e88087028232543f6869b0d4e0174014874d06b234f46d3858b05a20b3c6bc84151da236ea019c087033200cc049c0930772005a049cdd10a9a0eec1db80211b92106c64a4033810e06641dd83b700660ee400b8021012617940e2841b1b11024e043819900660edc1dd854d0042024c61b841b1831024e04384d514de06641dd871d0a9a008466582030d3e1c9401982790e9212ac0ff4033810e29bc1dd8c3d07720ea40198016810f33ac6778cf3076e33b40438ce90126106c632409383720504672838d1749021e1db8ced081a33ca032c5530a6636ca018c01d182600c420e8c6480630024609806519960074669804104e214a4111828f002e2fe401882c704020d3c34d869f19263a6c39283bf093e0eac60c819b197901c600491bb1995019600e8c1304ce332c1c78e4d0296334a00ecccb00ca00740b7814b1b8d019600e8bf9199633cc0608243047e2f6469f8dc7051e005c6cf804104e2061c1a7869b0d3e373474d8725077e0eac24f8c3d033636d200ec06519960a3c00e800919e641d440e83bb075238c40198c3c80cb371c665828f002e33cc64c83bb076e30f46e6817902961d9c04a83a91b6901560178dd1014a0ea41db8db51b9a25440bc812e805b302c016404b824a041c18a835f02cd0116004833d013a02a4022861f0022085c7fa831505ce012c191836509da02dc05e805500b304fc71a40558a2a24a46e4404b8682011430b860f123e0cf404e80a905ce0c541708055042e187c17a804b00a101565bf8eb301e204ec291821c80a303f402883cb0209012e02280a912d10116022828f01824692022c33904f60cf404e80a905ce011402a8eb9062a0d04153804b077e082a02ac315051e069c1da80e280970a3c07d813b0646038c1cf82fc808b09ec0548045236e002473082f51d2a0412022cf67008a002474a80bb09850116004813b02861e2c261402d85b209f2013c0090985009601582928043009c01080250b7600b40db8143030100b601680270042009416181431a5900b60138021004a0b0c0a18009212a35fc208927b0fa23612013c021002e009c016804502de002402582230a51012e00480451b3e2c3435288650fa21d0c24f83ab02c636d2022d0950eca010e1d4803392a236d2016c143210e005c10b8a6f161a1a94010802d17922f545e587b1179e102c5e9849f0756058c019402d802e085c5378b0d0d4a0084016838f17961ec46dd840b1b92127c1d581631b6500b600b8b0d0d3e1c9434d84db005a3a9c6c9402d842e366c6bf86a7071a364496983d30cd634dc73d804301460b446b84027987a085c0164021802e09e401080271cfa00b68438be4804f008400b8279037e1c742dd81431856036c161801b007e171407d85a28043005c13c8217212a39f400d82c303d600848244025802e1c7400d90950752426c6188db30bee050c6c1401b802e135c00d8bc9004e00946c9804b213635541b48c40804b005c00d8bc9004e2c741d78c2d18823afc7cf869f095614c429787251a3a12a401681431afd006e00d83bf0036005c2088025060201541d580451b5901561d58bcc808b0e3c1c583011b4201546d9402598662e0c1c58be500aa30ba00dc5bb082e1d0c0048bd302860e2c6d2907f084a38cc0a8835c802f006c5eb801702823712010c009004235841388cc301360cc488c830d06b9008613882d28037005c00d8d9d210e374c6e290951b9e0e346d483b70372372c2068dbc8037002402e801706e60e3c93c8dc51b9e085c3e88dd3082236f200bc01b192e33c400b82c700e200446e940178042374c00b8cf1003a4a6464b8bd7004a373c36e86a30d12004441e8d7b1876432c0bc861f1b9500860048017003a4a6464b8bd71b9e0e346d48dc5082a36f41e5824903ed007600e83b71b95007664b82170836374a00dc017023a373c10b8192802f371400b8c9720ea373c00d8d8d20ee42d46e9401b8296371200bcd9d192e10746e982171b9e0e3c5eb8413071236f42708da8801301140048059002e006c1a882d905ea0f945d692d9020a02cc3a6927f01260af2004c059003600740048021010e005c8db866101260f942cc810f00c9007600480210036021c00b91b70cc20aac04983e5005601945e5801d0249024e10b80cb1795019605983eb00360192043c57b05090086330801700360ff452f81ef008a09da004c05900360024289802102f9002600b80090036033c04383fd009e093496c821d0132) (ReplayFast.packedGroup 6 0x18b417a875b1d6a0a6418d8339136100ce00585c301790096003897d068224ec00580b7017a031c00489c305aa43e44c592df137a1614064919f0e2e1cf43af81d524a6107c38a868b058a450414a89c11ffa038a00fc43d03c6048421c8fa508ea174c2388858803303a401340038012185c4b484ed044e3b3448f8003050207f47ce400f9996002e004800f0016001c0158544801708ec00780250016074400c846d09361c643978177000e0b343f387e313ca007c4bb8517196a04a42b2856d0ad6170200fc007003e402c73c40258016074400c846d09361c5c39e80250066002c00c865b231e0bd423140338a2a0062012c00b00de0bfc965401f8032001c28a80e68033001c009800f801e0cf4037400f9f62002e00582db0132003c19e80190f6a0434512823b00de074c28a84c880330cf4037800f170e2682007c00f000e0cf44f7400f84760b6c04c85eb00dd002e00389ee801311ec004856702c200240f8866301160a3c00383b90c3a02ec0a083e3049e29bc06f40098cc6022c004829d0016025c019400b87c6198c004808b012e183c328821712910026331800901163f1404b800b013e0f8c007860f042e1944123875b022605041fe825a801f0f8c04b86631f8a022c31180cd001e0f1c3e98459010220a4019400f81a2198c04b800907c6188c8a68fc50116072408e80a905220094019400b9e661d440088d488013034401a8009019a025c1f1811d00160184109866303c63f1492e80dd004a1dda004c097006a085c02686630c1e13cc004804f0422078c38240098cc600d4004860f09e6088410b804d001e078c045801f051a178403f400f8cc6183c27980090032003c11081e30116046c00f828d0dbe042a00cc6630c1e13cc10b8011006a002402b822103d20f8c5d681e301163f1485e80ef003203b41458515026a09a4291823b000e01e467f405780ae013c02d821717e2128c0a640358012198c06880350c1e13cc42b84c719ee3acc03540358cc607a40048d491d06025c060875b006a044a004c11f0011018633184ef0639002600482ef0022198c311825f0cc6188c2fd85fd03c605340568035030a025c2774035819a198c23f87c70e9a03aa004c6630b9235242ec85db006a025c7e2809f0011012628d80f080133ff47c185bb01a200245e5814107fa42f407740098012031c06580af039e00346438357218e050436a80bd178e1af4119403580c2176c10a80351a9213b402484e504460b940e18007119605b411d8017255e24b43ae4061806a3524272804c8093352401a84ed09ca0124026c66301ae3f12024cc871b1210646bf40359a9217542e34033861e188a000c18d00022a4404e865b00de00cc0ac81091e8100ce04e80011522046434c8e8707262a1423680fe800302741f18a850ade046405a8471006629f41a385ff01a225c40e6815d006a159c066806f009a0e4c7c3900f0de21be43458687021204640688971039a025c331809d150a15bc05a8897112605ec047808d009205840458a890ca247ac08a811700021b1406a805d00be212c18581430225013601a8567019a198c23890e90d3206cc0de808b0bc100d6068897102320734331809d07c62a142b780b508e2282c04880d30cfe1bbc1e8837b01162a22019c119013a182c0b983e308e22a1423080b507263e1c37c868701a20ce44b88a0b039a01a200fc6170a79001e00f8061006a30940038e7d0246106c1db88ac800f00d400f8007042e45ec0308c250c3e22b420c8c4109da025c21f8121009a05247668032809b41dc2768209016603c201ac61d07720184106401f877601840508035003e0eec003806104e20efc07e85ad009a109401385c7075e12c4750912e809b09c403190bc806b0eec138800700c2034421e82f704a242f41df80fc803f0f041dd892f00c2005c0618419077e1fba003c271024e0f040038035009a018c00f807b0d71018e01582f6800f001c09383c10d71001e003806104e2049c01580ab241d001e093802b04e202ac003406184e20184169802b0e1600ec17882e900ee04e432081f100c5018607a8127027a04c41388d6100c203040d88125115d0186093814102861fac00b904b00c2123c078412591760494414412781ea4112092c2870699048e612841d1881047633181d8821f0adc160801119bd04367288026821703f451a92a2820b0a3c1698d6106521514009850d05ea0414085810d078a4b2c508410d82163d9c00992cb0259042e0098a071a0e11b45018e6f1ece07e2082c13b02861e2a081c223018103e6843803f1eb600a2078c157016d0026004825c81db002410c40b7801202da06ec00901b9004e00480128033002400c40e7801206ba071c00903ad037e004891c81b7002450e40d980124b42067c0090bad032e0048296818f002463540b9801235a2059c0090aad02be0048a8a815b00248cd40a780124a52052c009246d028e00482ae813b002454940998012299a04ac009151d024e0048a42810f002414140858012079a032c009146101660048a3e80ab00244af4043a10e085c02c4033851e09c46b0860700cd00be6e1809319dd0076163801c80530eec00ac08700660054930805d00521fa401980c518f2005c04380431879005601981411996019400a81c5047500561dd801500ca)) (q (ReplayFast.packedGroup 6 0xcf406740258026145450582c90d623ec450983e301b500460078011049e09140e3800b000a0644023802880230044011c0430036002c010c00519490046008800b002f0014083821718a50056002802c8023003c00580050022005c00a8043175e010c0058005071e27fa00ac0170022002c00a8005071e308a00bc3bb00160084021828f0446001400b81eb0752254465c40218776088c0058011001e001c01191290d361a7c74d872500420aec147800709aa005c60c83a90012066c6464021800a35d2008c00b0022006c007800518460e3c714401180360a3c005801d0c3e089c7ef80090c2e2aa42d480110ce100760028106802b001400780251735004600180a71f3900160088015000e0014013800f003a0ccc05c802e803b00540058005004e003c7268267046a03c200ac015000a009c0078846802b00541dd8004802b00440028027002a00140db8021001600746484021851e002c0198007000a009c007801b062a008c0cf80210d361a9c1678005004e003c726826721ae092a019c005006600441dd804a80670014013800f049e092416c9221007e03cc01b803280970014013800f049e002c12482d9051e088c003802300421a6c357804b000a009c007824f04920b641478c0b0375012e04d804b062e005c00e8c8304b23062026c2d924420a3c0da822d04fd012e18f83308073006c0ee40378c6e1312002c02b006e00144d785b31da2006c0078f031d662922019c9af097648841108053098900160158005006e006c0078ed70066442408281dc80670ccc01b4005800a00dc00d800f0666144a002c02b001e0c44122820f003e001c01b801b0016003c12782450a1a081c07d80051dae004c0af83290ae200cc2c8402d9c7e3742007c00f005a00e41b9800b00ba421c09f8191032900e601c80fa805b003c83b802c808f0b1c25b402d801e0eec016800e806b31e46058311055a12cc1bb402d98f2002c0168017003a30641d483b712a200d2007c047001e052c09f87bb0015011e007813f006f002c0088030801f00dc00d800f00160604041861f00f900de023800f801e00dc07d400f8022003a023c00b007732fc15a82c1190900d66468db1083636d2016c223008e00d4027802d009a00041fe806d006e002c1818ccb21ba32fa01ac0350202099201ac02d044601340008007006a09fc00b8103002600ec6af8d8b18720c0c184873108fa0b22023c10306c900b602b8035008e012c00582232562013c3ac813f00a20a3c016405180ce041a023c04f0446012c023804d21ca00ac14388391025012e09f82f5044601340008007018a00d402e8de9002643d436a86ab00ae081c11c850d0096187c028404b827e0514025800a80af002c09f8365042e01c2026c00b03f6088c0268055867a02e2026c00b04460ff40608365009e01b401b84631a06314a01dc223017100d61118103046100ce2b8872b0e6a3bc436d873705960b241829240803f002401a801f006628ec01d834112b6002c19c91cf009900d6019801f146d00ce00480350066290201ac00b00560c141aa81c100aa1974003851500ae483436c871b0de60ac441288210f9e05a401a856b0ada16fa02bd19712b90156005800900b200ac02a9255012501360328a3305c6002451781d5003e28b4005830501c100ce00f8a3b005625846f0804c803f199400f8a4d006501360268007067a23b2026c29f0016021432a82b3060a00ac15c920d0db21c6c379403b800e277200fc22300760cf400f403b800e00cc026803b000e017c476404d91da07540e6857f13c100ee00389e311da004c019876913be00ec1f189e08077001c00988ed13c600cc28b80c106ca2f542b28dc30e9a05040b2401f800200cc01d804d00ae0ac428c80d10572030414f81cf06ca0c2412a91b7003e0a8202bc04d0066000401d800903a62904184871f2185013601d800900b100ee000803300762204049403b8002333c0008b87006700cc004899080670b5c05b800b017a170c07885648053361c00d8c86804f009c147802907520eec0608223045100a601380d90052030410b90950672002c49b810680530104013c217212a003a010c1110401006e0a0801b028629bc12780f10282008400d8dc90286009c8438d9b1796102c3d88dba804f00a46e884171b35008624f80890282006c1df83b7004209ca00dc007212a085c00d8141093e022401383bf0756005c1e4802117f2339c74c8c20803703d484a801b028200ec019802111ed00ee84a8217005600ec19b401b8282050c0268217212a23dc432927b0586006a026c14302820f8c0608bad0489006e10b909510ca006c47b4035851203da019c0890031009615d8bde8003031c0608009004a001c01a800b000202941838057012a221c445805f0066081c93486ad0d561d04396804d0b19015e0008035001600940638307233e481c38b404d860e1644318856b0ada16fc2f44001800e031c01a800b00122a4401281d5013a196c3b7805f00020d04505400180022a3404e865b03aa224c4b88e6722b21efc74891051eda1c54058808f0c5e1a2c225815b00e500d608c8009034a001c16580a3004a002c183834103820382019c365004b02f416a80b7018e00244e1919f0e2e1c4c003873d0d8e25f401289bf005624ec01988b5085a) (ReplayFast.packedGroup 4 0x2e001c00280010022000a000c4630001001698280008007001400c40018012005c003800105ea003c009802b00190006003800b0006006400080248027000405f401180020102007c001002500360008328800b000405c400380360072000c0010006030400c80f102ae0124043805f00420042000c00f0006002c00080c1003209c402a40038006006c00b40038006085c001800b004e00c2001c01f002a00640118011000a09241c684ed002e003400191b320a6185c0724023802a00860a58016803f002c083801500620eec00f8249009a005a00fc00b00620eec0838035002b002c00a8ccb021e003a00ec2171995000e001801e800b00141394019800a33ba00bc00519d500560028c64802300145d2400f800a3382006c00519c900060068000800b03d400b8011002a006c00c800b000a003c0c0818b2501006600780170072005200bc01101f20056008800b000a00ea008c023000e004400a800b0172005a00ac01d0022002c0218019000a003c03a82350182005200ec0190016007410b8005001e005c0ed823504a50066008804500160064021801b004100660058029003a085c005861f0012006401e4029801600a40218011004e03c400a40298016004400b82f50012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28179 : (runProg 6 (evenMask 217) (s28179,get4 s28179 0) p28179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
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
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h42 h44 h76 h82 h88 h90 h94 h100 h102 h104 h106 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28179 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4298,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,Z5360,Z887,Z887⟩,⟨(R Z2130 u106 106),Z6855,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7658,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4532,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,Z5726,Z1129,Z1129⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7067,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3393⟩,⟨⟨Z455,Z4802,Z455,Z455⟩,⟨Z1403,(R Z6195 u82 82),Z1403,Z1403⟩,⟨(R u113 Z2632 113),(R (R Z7233 u44 44) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3718⟩,⟨⟨(R Z696 u30 30),Z5202,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1813 u100 100),(R Z6714 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2849 127),(R (R Z7503 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4020⟩⟩,⟨⟨⟨Z35,Z4353,Z35,Z35⟩,⟨Z969,(R Z5418 u90 90),Z969,Z969⟩,⟨(R Z2212 u44 44),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 (R u94 Z3223 94) 126),Z7745,(R u126 (R u94 Z3223 94) 126),(R u126 (R u94 Z3223 94) 126)⟩⟩,⟨⟨(R u102 Z286 102),Z4634,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1259,Z5853,Z1259,Z1259⟩,⟨(R u104 Z2497 104),Z7104,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3493⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4855,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 Z1479 94),(R (R Z6363 u24 24) u88 88),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z7283 u44 44) u82 82),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3765⟩,⟨⟨Z719,(R Z5231 u90 90),Z719,Z719⟩,⟨(R u102 Z1901 102),Z6747,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2907 u88 88),(R (R Z7531 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z4130⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4400 u90 90),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1006,(R Z5504 u124 124),Z1006,Z1006⟩,⟨Z2295,Z6972,Z2295,Z2295⟩,⟨(R u127 Z3252 127),Z7783,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4710,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1302,Z5995,Z1302,Z1302⟩,⟨(R u113 Z2534 113),Z7160,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3575⟩,⟨⟨(R u76 Z606 76),Z5068,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6411,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u113 Z2738 113),Z7331,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3862⟩,⟨⟨(R u79 Z750 79),Z5263,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6784,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u42 Z2979 42),(R (R (R Z7557 u24 24) u44 44) u88 88),(R u42 Z2979 42),(R u42 Z2979 42)⟩,Z4174⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4460,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1057,(R Z5574 u90 90),Z1057,Z1057⟩,⟨Z2345,Z7035,Z2345,Z2345⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7839,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4772,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1376,Z6087,Z1376,Z1376⟩,⟨(R u49 Z2551 49),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3645⟩,⟨⟨(R u15 Z634 15),(R Z5100 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1657 u88 88),Z6587,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u102 Z2795 102),(R (R Z7409 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3978⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5323,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2029,Z6815,Z2029,Z2029⟩,⟨Z3080,Z7604,Z3080,Z3080⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4314 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,Z5370,Z922,Z922⟩,⟨Z2135,(R Z6875 u44 44),Z2135,Z2135⟩,⟨(R u127 Z3165 127),Z7677,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z244,Z4538,Z244,Z244⟩,⟨Z1168,(R Z5741 u124 124),Z1168,Z1168⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7085 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3418⟩,⟨⟨(R u42 Z478 42),(R Z4811 u124 124),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1412,(R Z6219 u82 82),Z1412,Z1412⟩,⟨(R u113 Z2636 113),(R Z7251 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3733⟩,⟨⟨Z704,(R Z5208 u90 90),Z704,Z704⟩,⟨(R u36 Z1821 36),Z6722,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2859,(R (R Z7508 u24 24) u88 88),Z2859,Z2859⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4358,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z974,Z5432,Z974,Z974⟩,⟨Z2219,(R (R Z6946 u24 24) u88 88),Z2219,Z2219⟩,⟨(R u63 Z3234 63),Z7758,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4644 u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1280,(R Z5866 u124 124),Z1280,Z1280⟩,⟨(R u49 Z2510 49),Z7117,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3500⟩,⟨⟨(R u79 Z556 79),Z4880,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R (R Z6371 u24 24) u88 88),Z1490,Z1490⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z7289 u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3823⟩,⟨⟨(R u15 Z730 15),Z5241,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6752 u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2940 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4408 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5518 u90 90),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2318,Z6995,Z2318,Z2318⟩,⟨(R u127 Z3257 127),(R Z7790 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4722 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1309 u30 30),Z6015,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u113 Z2538 113),Z7167,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3591⟩,⟨⟨(R u76 Z610 76),Z5073,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6483,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2745 113),Z7361,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3868⟩,⟨⟨(R u79 Z755 79),(R Z5290 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,(R (R Z6796 u24 24) u88 88),Z1977,Z1977⟩,⟨Z3018,(R (R Z7561 u24 24) u88 88),Z3018,Z3018⟩,(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4482,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1071,(R (R Z5582 u90 90) u124 124),Z1071,Z1071⟩,⟨Z2352,(R Z7043 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3300 127),(R Z7845 u44 44),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4781,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,Z6107,Z1387,Z1387⟩,⟨(R u113 Z2572 113),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3665⟩,⟨⟨(R u79 Z648 79),(R (R Z5113 u90 90) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6615,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,Z7458,Z2806,Z2806⟩,Z3988⟩,⟨⟨(R u79 Z794 79),(R Z5332 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2064 104),(R Z6824 u44 44),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3093,Z7627,Z3093,Z3093⟩,(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4322,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z949,Z5393,Z949,Z949⟩,⟨(R u42 Z2144 42),Z6880,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u126 (R u94 Z3212 94) 126),Z7683,(R u126 (R u94 Z3212 94) 126),(R u126 (R u94 Z3212 94) 126)⟩⟩,⟨⟨Z261,Z4544,Z261,Z261⟩,⟨(R Z1177 u88 88),(R Z5748 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7090 u24 24) u44 44) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3458⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4820 u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u76 Z1428 76),Z6271,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2658,(R Z7255 u82 82),Z2658,Z2658⟩,Z3756⟩,⟨⟨(R u94 Z709 94),Z5218,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R Z6734 u24 24) u88 88),(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7522 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4372 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z984,Z5451,Z984,Z984⟩,⟨Z2231,(R (R Z6951 u24 24) u88 88),Z2231,Z2231⟩,⟨(R u63 Z3241 63),(R Z7762 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4680,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1286 u90 90),Z5959,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2526 113),Z7133,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3536⟩,⟨⟨(R u76 Z595 76),(R Z4901 u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1499,(R (R (R Z6384 u24 24) u44 44) u88 88),Z1499,Z1499⟩,⟨(R u49 Z2705 49),(R (R Z7293 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3830⟩,⟨⟨(R u15 Z741 15),Z5247,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1955 102),(R Z6760 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2952 113),(R (R Z7542 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4428,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,(R Z5536 u90 90),Z1023,Z1023⟩,⟨Z2328,Z7013,Z2328,Z2328⟩,⟨(R u127 Z3263 127),Z7795,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4753,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1343,(R Z6035 u82 82),Z1343,Z1343⟩,⟨(R u49 Z2543 49),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3614⟩,⟨⟨(R u76 Z614 76),Z5080,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6547,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2777 u38 38) u62 62),Z7397,(R (R Z2777 u38 38) u62 62),(R (R Z2777 u38 38) u62 62)⟩,Z3882⟩,⟨⟨(R u15 Z762 15),Z5307,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2002 u40 40),(R (R (R Z6801 u24 24) u44 44) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3037 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4198 u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4500,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1076,Z5605,Z1076,Z1076⟩,⟨(R u102 Z2376 102),(R Z7049 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3321,Z7849,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z437 65),Z4786,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,Z6135,Z1392,Z1392⟩,⟨Z2594,(R (R (R Z7213 u24 24) u82 82) u88 88),Z2594,Z2594⟩,Z3682⟩,⟨⟨(R u79 Z659 79),(R Z5146 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6667,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),(R (R Z7491 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z3996 u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5337 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6843 u44 44),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z3097 u44 44),(R Z7647 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4338,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z964,Z5409,Z964,Z964⟩,⟨(R u42 Z2154 42),(R (R Z6887 u24 24) u88 88),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u126 (R u94 Z3218 94) 126),Z7738,(R u126 (R u94 Z3218 94) 126),(R u126 (R u94 Z3218 94) 126)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4548 u124 124),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1235,Z5825,Z1235,Z1235⟩,⟨(R Z2477 u44 44),(R (R Z7094 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3467⟩,⟨⟨(R u15 Z531 15),Z4827,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1468 u30 30),(R (R Z6350 u24 24) u88 88),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u36 Z2666 36),(R Z7264 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3761⟩,⟨⟨(R u94 Z714 94),(R Z5224 u90 90),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1894 u38 38),Z6742,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u104 Z2891 104),(R (R Z7527 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z4125⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4378 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z995 u24 24),Z5461,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2240,(R (R Z6956 u24 24) u88 88),Z2240,Z2240⟩,⟨(R u127 Z3248 127),Z7767,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4694,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1292,Z5979,Z1292,Z1292⟩,⟨(R u113 Z2530 113),Z7142,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3555⟩,⟨⟨(R u76 Z602 76),Z5061,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z6394 u24 24) u88 88),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u49 Z2719 49),(R (R Z7312 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3854⟩,⟨⟨(R u79 Z745 79),Z5255,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6767,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2958 113),(R (R Z7553 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4452,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1048,(R (R Z5540 u90 90) u124 124),Z1048,Z1048⟩,⟨Z2341,(R Z7030 u44 44),Z2341,Z2341⟩,⟨(R u63 Z3271 63),(R Z7834 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u104 Z383 104),Z4768,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1369,Z6051,Z1369,Z1369⟩,⟨(R u49 Z2547 49),(R Z7185 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3618⟩,⟨⟨Z618,(R Z5086 u124 124),Z618,Z618⟩,⟨(R (R Z1628 u24 24) u30 30),Z6559,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u126 (R u102 Z2787 102) 126),(R (R Z7403 u24 24) u88 88),(R u126 (R u102 Z2787 102) 126),(R u126 (R u102 Z2787 102) 126)⟩,Z3910⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5314,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 Z2009 104),(R (R Z6805 u24 24) u88 88),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3062 127),Z7596,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4508 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1095,(R Z5650 u124 124),Z1095,Z1095⟩,⟨(R u126 Z2384 126),Z7058,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3375⟩,⟨⟨(R u65 Z447 65),Z4795,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z6155,Z1396,Z1396⟩,⟨(R u113 Z2621 113),(R (R Z7222 u44 44) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3688⟩,⟨⟨Z689,Z5195,Z689,Z689⟩,⟨Z1765,Z6691,Z1765,Z1765⟩,⟨(R u127 Z2840 127),(R (R Z7498 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4004⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5348,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2109,Z6847,Z2109,Z2109⟩,⟨(R u63 Z3140 63),Z7651,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4300,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z888,Z5365,Z888,Z888⟩,⟨(R Z2131 u106 106),Z6859,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3162 127),Z7665,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4534,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),Z5729,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7068 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3395⟩,⟨⟨Z459,Z4807,Z459,Z459⟩,⟨Z1405,(R Z6199 u82 82),Z1405,Z1405⟩,⟨(R u113 Z2633 113),(R Z7235 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3719⟩,⟨⟨(R Z697 u30 30),Z5204,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1814 u100 100),(R (R Z6717 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2850 127),(R (R Z7504 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4354,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,(R Z5420 u90 90),Z970,Z970⟩,⟨(R Z2214 u44 44),(R Z6914 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3224 126),(R Z7754 u44 44),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u102 Z288 102),Z4636,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1273,(R Z5860 u124 124),Z1273,Z1273⟩,⟨(R u104 Z2498 104),Z7108,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3495⟩,⟨⟨(R u79 Z550 79),Z4856,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1480 94),(R (R Z6366 u24 24) u88 88),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2695 u124 124),(R (R Z7284 u44 44) u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3810⟩,⟨⟨(R u15 Z726 15),(R Z5232 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1905 102),(R Z6748 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2921 49),(R (R (R Z7534 u24 24) u44 44) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4402 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,(R Z5506 u124 124),Z1016,Z1016⟩,⟨Z2300,Z6973,Z2300,Z2300⟩,⟨(R u127 Z3253 127),Z7784,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4712,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1303,Z5999,Z1303,Z1303⟩,⟨(R u113 Z2535 113),Z7162,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3578⟩,⟨⟨(R u76 Z607 76),Z5069,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z6455,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u113 Z2739 113),(R Z7338 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3863⟩,⟨⟨(R u79 Z751 79),Z5264,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1969 102),Z6790,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u42 Z2981 42),(R (R (R Z7558 u24 24) u44 44) u88 88),(R u42 Z2981 42),(R u42 Z2981 42)⟩,Z4176⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4462 u124 124),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1058,(R (R Z5575 u90 90) u124 124),Z1058,Z1058⟩,⟨Z2347,(R Z7037 u82 82),Z2347,Z2347⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7841,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4773,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1381,Z6091,Z1381,Z1381⟩,⟨(R u113 Z2568 113),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3654⟩,⟨⟨(R u79 Z645 79),(R Z5104 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,Z6591,Z1659,Z1659⟩,⟨(R u126 (R u102 Z2796 102) 126),(R (R Z7410 u24 24) u88 88),(R u126 (R u102 Z2796 102) 126),(R u126 (R u102 Z2796 102) 126)⟩,Z3980⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5325 u124 124),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6817,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z3084,Z7608,Z3084,Z3084⟩,(R Z4257 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4316 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R Z5371 u124 124),Z940,Z940⟩,⟨(R u42 Z2141 42),(R Z6876 u44 44),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3166 127),(R Z7679 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z247,Z4539,Z247,Z247⟩,⟨Z1171,Z5744,Z1171,Z1171⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7086 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3452⟩,⟨⟨(R Z480 u12 12),(R Z4813 u90 90),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1419 u12 12),(R Z6223 u82 82),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2645,(R (R Z7252 u44 44) u82 82),Z2645,Z2645⟩,Z3735⟩,⟨⟨(R u94 Z705 94),Z5211,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u36 Z1822 36),Z6727,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2880 u40 40),(R (R Z7509 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4360,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z978,(R Z5441 u124 124),Z978,Z978⟩,⟨Z2223,(R (R Z6947 u24 24) u88 88),Z2223,Z2223⟩,⟨(R u63 Z3235 63),(R Z7759 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u102 Z293 102),Z4674,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1282 u90 90),(R Z5869 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2518 49),Z7128,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3510⟩,⟨⟨(R u79 Z557 79),(R Z4881 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R (R Z6378 u24 24) u88 88),Z1491,Z1491⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z7290 u82 82),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3826⟩,⟨⟨(R u15 Z732 15),Z5243,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6754 u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2943 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4410 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1020 u82 82),(R (R Z5519 u90 90) u124 124),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2319,(R Z6996 u44 44),Z2319,Z2319⟩,⟨(R u127 Z3259 127),Z7791,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z349,(R Z4724 u124 124),Z349,Z349⟩,⟨(R Z1311 u30 30),Z6019,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u113 Z2540 113),Z7169,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3593⟩,⟨⟨(R u76 Z611 76),(R Z5074 u90 90),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6534,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2750,Z7386,Z2750,Z2750⟩,Z3875⟩,⟨⟨(R u79 Z757 79),Z5300,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1989,(R (R Z6797 u24 24) u88 88),Z1989,Z1989⟩,⟨(R u63 Z3023 63),(R (R Z7562 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4190⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4484,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1072,(R (R Z5584 u90 90) u124 124),Z1072,Z1072⟩,⟨(R u42 Z2355 42),(R Z7044 u82 82),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3317,(R Z7846 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z415 1),(R Z4782 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,(R (R Z6114 u24 24) u88 88),Z1388,Z1388⟩,⟨(R u113 Z2573 113),(R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3666⟩,⟨⟨(R u79 Z656 79),Z5116,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6619,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2808 63),Z7465,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3990⟩,⟨⟨Z811,(R Z5334 u90 90),Z811,Z811⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6826,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z3094 u44 44),Z7631,(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4324,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,(R Z5395 u124 124),Z950,Z950⟩,⟨(R u42 Z2145 42),Z6881,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u126 (R u94 Z3213 94) 126),Z7684,(R u126 (R u94 Z3213 94) 126),(R u126 (R u94 Z3213 94) 126)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4545 u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1179 u88 88),(R Z5750 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2454,(R (R Z7091 u24 24) u88 88),Z2454,Z2454⟩,Z3460⟩,⟨⟨Z512,(R Z4822 u90 90),Z512,Z512⟩,⟨(R u76 Z1437 76),(R Z6275 u44 44),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2660,(R Z7256 u82 82),Z2660,Z2660⟩,Z3758⟩,⟨⟨Z710,Z5219,Z710,Z710⟩,⟨Z1871,Z6735,Z1871,Z1871⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7523 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4374 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,(R Z5452 u124 124),Z985,Z985⟩,⟨Z2236,(R (R Z6953 u24 24) u88 88),Z2236,Z2236⟩,⟨(R u63 Z3242 63),Z7763,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4682,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,(R Z5963 u82 82),Z1287,Z1287⟩,⟨(R u113 Z2527 113),Z7134,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3538⟩,⟨⟨(R u76 Z599 76),Z5057,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u94 Z1528 94),(R (R Z6386 u24 24) u88 88),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u49 Z2706 49),(R (R Z7307 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3831⟩,⟨⟨(R u79 Z742 79),Z5250,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1957 102),(R Z6761 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2953 113),(R (R Z7543 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4438,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,(R Z5537 u90 90),Z1025,Z1025⟩,⟨Z2338,(R Z7022 u44 44),Z2338,Z2338⟩,⟨Z3264,(R Z7809 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4754 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1363,Z6042,Z1363,Z1363⟩,⟨(R u49 Z2544 49),(R Z7175 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3615⟩,⟨⟨(R u76 Z615 76),Z5082,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6551 u44 44),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2778 u38 38) u62 62),(R (R Z7399 u24 24) u88 88),(R (R Z2778 u38 38) u62 62),(R (R Z2778 u38 38) u62 62)⟩,Z3883⟩,⟨⟨(R u15 Z766 15),(R Z5308 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2004 104),(R (R Z6802 u24 24) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3056 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4502,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1082,(R Z5606 u124 124),Z1082,Z1082⟩,⟨(R u126 Z2377 126),(R Z7050 u82 82),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3325,Z7850,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z440 65),Z4787,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,Z6139,Z1393,Z1393⟩,⟨(R u49 Z2597 49),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3683⟩,⟨⟨(R u79 Z660 79),(R Z5190 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R Z6675 u44 44),Z1712,Z1712⟩,⟨(R u63 Z2826 63),(R (R Z7493 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3998⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5338 u90 90) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2083,Z6844,Z2083,Z2083⟩,⟨Z3124,Z7648,Z3124,Z3124⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4340,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z965,Z5412,Z965,Z965⟩,⟨(R u42 Z2155 42),Z6895,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u126 (R u94 Z3219 94) 126),Z7739,(R u126 (R u94 Z3219 94) 126),(R u126 (R u94 Z3219 94) 126)⟩⟩,⟨⟨(R u102 Z282 102),Z4628,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1236,(R Z5826 u124 124),Z1236,Z1236⟩,⟨(R Z2478 u40 40),Z7097,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3488⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4836 u124 124),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1470 u30 30),(R (R Z6354 u24 24) u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u36 Z2667 36),(R (R Z7278 u44 44) u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3762⟩,⟨⟨Z715,(R Z5227 u90 90),Z715,Z715⟩,⟨(R Z1896 u38 38),(R Z6743 u44 44),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2896,(R (R Z7528 u24 24) u88 88),Z2896,Z2896⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4379 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z996 u24 24),(R Z5462 u124 124),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2241,(R (R Z6957 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3249 127),Z7768,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4696,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1296,Z5983,Z1296,Z1296⟩,⟨(R u113 Z2531 113),Z7144,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3564⟩,⟨⟨(R u76 Z603 76),Z5062,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z6395 u24 24) u88 88),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u113 Z2727 113),(R (R (R Z7315 u24 24) u44 44) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3858⟩,⟨⟨(R u79 Z747 79),(R Z5256 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6776,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2965,(R (R Z7554 u24 24) u88 88),Z2965,Z2965⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4454,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1051,(R Z5560 u90 90),Z1051,Z1051⟩,⟨Z2342,Z7031,Z2342,Z2342⟩,⟨(R u63 Z3272 63),(R Z7835 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u104 Z386 104),Z4769,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1370,Z6063,Z1370,Z1370⟩,⟨(R u49 Z2548 49),(R Z7187 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3619⟩,⟨⟨(R u15 Z619 15),Z5091,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1629 u30 30),Z6563,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u126 Z2790 126),(R (R (R Z7406 u24 24) u44 44) u88 88),(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3930⟩,⟨⟨(R u79 Z786 79),Z5315,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2010 104),Z6808,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3063 127),(R Z7600 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4522,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1110 94),Z5660,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z7062,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3378⟩,⟨⟨(R u65 Z449 65),Z4796,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1398,Z6159,Z1398,Z1398⟩,⟨(R u113 Z2622 113),(R Z7224 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3699⟩,⟨⟨(R Z692 u30 30),Z5196,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u36 Z1770 36),Z6695,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2841 127),(R (R Z7499 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z4006⟩,⟨⟨Z875,(R Z5350 u124 124),Z875,Z875⟩,⟨Z2122,(R Z6851 u44 44),Z2122,Z2122⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z7655 u44 44),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4302,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z889,Z5367,Z889,Z889⟩,⟨(R Z2133 u106 106),Z6870,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3163 127),(R Z7673 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4536,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),(R Z5730 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7082 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3397⟩,⟨⟨Z465,Z4809,Z465,Z465⟩,⟨Z1407,(R Z6211 u82 82),Z1407,Z1407⟩,⟨(R u113 Z2634 113),(R Z7236 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3721⟩,⟨⟨Z702,Z5205,Z702,Z702⟩,⟨(R Z1815 u100 100),Z6719,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2852 127),(R (R Z7506 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4355,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z972,(R Z5427 u90 90),Z972,Z972⟩,⟨Z2217,(R Z6915 u82 82),Z2217,Z2217⟩,⟨(R u63 Z3232 63),Z7755,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u102 Z289 102),Z4638,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1274,Z5863,Z1274,Z1274⟩,⟨Z2503,Z7112,Z2503,Z2503⟩,Z3496⟩,⟨⟨(R u79 Z551 79),(R Z4857 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1481 94),(R (R Z6367 u24 24) u88 88),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2696 u100 100),(R (R Z7286 u44 44) u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3813⟩,⟨⟨(R u15 Z727 15),(R (R Z5233 u90 90) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1906 102),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2926 49),(R (R Z7535 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z4134 u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4404 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5510 u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2312,Z6980,Z2312,Z2312⟩,⟨(R u127 Z3254 127),(R Z7788 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4714 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1304,Z6007,Z1304,Z1304⟩,⟨(R u113 Z2536 113),(R Z7164 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3586⟩,⟨⟨(R u76 Z608 76),Z5070,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6475 u44 44),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2743 113),Z7340,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3864⟩,⟨⟨(R u79 Z752 79),Z5265,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1970 102),(R (R Z6793 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2987 u62 62),(R (R (R Z7559 u24 24) u44 44) u88 88),(R Z2987 u62 62),(R Z2987 u62 62)⟩,Z4178⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4470,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1065,(R Z5577 u90 90),Z1065,Z1065⟩,⟨Z2348,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2348,Z2348⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7843 u44 44),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4779,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1382,Z6095,Z1382,Z1382⟩,⟨(R u113 Z2569 113),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3661⟩,⟨⟨(R u79 Z646 79),(R Z5111 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6607,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2798 102),Z7444,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3982⟩,⟨⟨(R u79 Z792 79),(R Z5327 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6819,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z3086,(R Z7624 u44 44),Z3086,Z3086⟩,(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4318,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,Z5391,Z941,Z941⟩,⟨(R u42 Z2142 42),(R Z6877 u44 44),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u126 Z3208 126),(R Z7681 u44 44),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z249,Z4540,Z249,Z249⟩,⟨Z1174,(R Z5745 u124 124),Z1174,Z1174⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7087 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3455⟩,⟨⟨(R u76 Z486 76),(R Z4815 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1425,(R (R Z6238 u24 24) u88 88),Z1425,Z1425⟩,⟨Z2647,(R Z7253 u82 82),Z2647,Z2647⟩,Z3739⟩,⟨⟨(R u94 Z707 94),Z5214,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u36 Z1828 36),Z6728,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7510 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4362 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,Z5443,Z979,Z979⟩,⟨Z2224,(R (R Z6949 u24 24) u88 88),Z2224,Z2224⟩,⟨(R u63 Z3237 63),(R Z7760 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z294,Z4676,Z294,Z294⟩,⟨(R Z1283 u90 90),Z5954,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2524 49),Z7131,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3512⟩,⟨⟨(R u76 Z593 76),Z4891,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1492,(R (R (R Z6382 u24 24) u44 44) u88 88),Z1492,Z1492⟩,⟨Z2700,(R Z7291 u82 82),Z2700,Z2700⟩,Z3828⟩,⟨⟨(R u15 Z735 15),Z5244,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6755 u82 82),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2946 113),(R (R Z7540 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4412 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1021 u88 88),(R (R Z5530 u90 90) u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2326,Z6998,Z2326,Z2326⟩,⟨(R u127 Z3260 127),Z7793,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z353,Z4751,Z353,Z353⟩,⟨(R Z1314 u30 30),Z6023,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2541,Z7170,Z2541,Z2541⟩,Z3595⟩,⟨⟨(R u76 Z612 76),Z5075,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6535,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2753,Z7387,Z2753,Z2753⟩,Z3880⟩,⟨⟨(R u15 Z760 15),Z5304,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1990,(R (R Z6798 u24 24) u88 88),Z1990,Z1990⟩,⟨(R u63 Z3024 63),(R (R Z7563 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4192⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4492,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1074,Z5603,Z1074,Z1074⟩,⟨(R u42 Z2361 42),(R Z7047 u82 82),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3319,(R Z7847 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z426 1),Z4784,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,Z6123,Z1389,Z1389⟩,⟨(R u113 Z2575 113),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3670⟩,⟨⟨(R u79 Z657 79),(R Z5125 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6659,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2811 63),(R Z7479 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3992⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5335 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6827,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z3095 u44 44),Z7643,(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4326,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z951,Z5405,Z951,Z951⟩,⟨(R u42 Z2146 42),Z6882,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u126 Z3214 126),(R Z7736 u44 44),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4546 u124 124),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1180 u88 88),Z5823,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z7092 u24 24) u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3464⟩,⟨⟨(R u15 Z525 15),(R Z4823 u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1442 u90 90) u124 124),Z6283,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u36 Z2664 36),(R (R Z7260 u44 44) u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3759⟩,⟨⟨(R u94 Z711 94),(R Z5222 u90 90),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1892 u38 38),Z6738,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2886,(R (R Z7525 u24 24) u88 88),Z2886,Z2886⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4376 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,Z5456,Z986,Z986⟩,⟨Z2237,(R (R (R Z6954 u24 24) u44 44) u88 88),Z2237,Z2237⟩,⟨(R u63 Z3244 63),Z7765,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4684,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1290,Z5967,Z1290,Z1290⟩,⟨(R u113 Z2528 113),Z7136,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3542⟩,⟨⟨(R u76 Z600 76),(R Z5059 u90 90),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z6387 u24 24) u88 88),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u49 Z2707 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3832⟩,⟨⟨(R u79 Z743 79),Z5252,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1959 102),(R Z6763 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2955 113),(R (R Z7545 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4440,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1037,(R Z5538 u90 90),Z1037,Z1037⟩,⟨Z2339,Z7023,Z2339,Z2339⟩,⟨(R u63 Z3269 63),Z7812,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4757,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1364,(R (R Z6046 u24 24) u88 88),Z1364,Z1364⟩,⟨(R u49 Z2545 49),(R Z7176 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3616⟩,⟨⟨(R u76 Z616 76),Z5084,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1606,Z6553,Z1606,Z1606⟩,⟨(R (R Z2779 u38 38) u62 62),(R (R Z7401 u24 24) u88 88),(R (R Z2779 u38 38) u62 62),(R (R Z2779 u38 38) u62 62)⟩,Z3885⟩,⟨⟨(R u15 Z767 15),(R Z5310 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2006 104),(R (R Z6803 u24 24) u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3057 127),Z7588,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4504,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1083,Z5640,Z1083,Z1083⟩,⟨Z2378,(R Z7052 u82 82),Z2378,Z2378⟩,⟨Z3352,Z7852,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z441 65),Z4788,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z6147,Z1394,Z1394⟩,⟨(R u49 Z2598 49),(R Z7217 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3684⟩,⟨⟨Z669,Z5193,Z669,Z669⟩,⟨(R u102 Z1757 102),(R Z6679 u44 44),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u127 Z2834 127),(R (R (R Z7496 u24 24) u44 44) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4000⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5341,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2084 42),Z6845,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3136 63),Z7649,(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4348,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,(R Z5413 u124 124),Z966,Z966⟩,⟨(R u42 Z2156 42),Z6897,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u126 (R u94 Z3221 94) 126),Z7740,(R u126 (R u94 Z3221 94) 126),(R u126 (R u94 Z3221 94) 126)⟩⟩,⟨⟨(R u102 Z283 102),Z4630,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1242,Z5828,Z1242,Z1242⟩,⟨(R (R Z2479 u40 40) u44 44),Z7098,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3489⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4851,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1471 u30 30),(R (R Z6361 u24 24) u88 88),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2680,(R Z7279 u82 82),Z2680,Z2680⟩,Z3763⟩,⟨⟨(R u94 Z716 94),(R Z5229 u90 90),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u102 Z1899 102),Z6744,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u104 Z2897 104),(R (R Z7529 u24 24) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z4127⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4380 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,Z5484,Z1004,Z1004⟩,⟨(R u76 Z2275 76),(R (R Z6958 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3250 127),Z7772,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4700,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1297,Z5990,Z1297,Z1297⟩,⟨(R u113 Z2532 113),(R Z7158 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3566⟩,⟨⟨(R u76 Z604 76),Z5065,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R (R Z6398 u24 24) u88 88),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u113 Z2731 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3860⟩,⟨⟨(R u79 Z748 79),Z5260,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z6779 u24 24) u88 88),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u42 Z2968 42),(R (R Z7555 u24 24) u88 88),(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z4170⟩⟩,⟨⟨⟨Z141,Z4456,Z141,Z141⟩,⟨Z1052,(R Z5563 u90 90),Z1052,Z1052⟩,⟨Z2343,Z7033,Z2343,Z2343⟩,⟨(R u63 Z3273 63),(R Z7836 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z390,(R Z4770 u90 90),Z390,Z390⟩,⟨Z1371,Z6071,Z1371,Z1371⟩,⟨(R u49 Z2549 49),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3620⟩,⟨⟨(R u15 Z621 15),Z5098,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6571,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u126 (R u102 Z2793 102) 126),(R (R Z7407 u24 24) u88 88),(R u126 (R u102 Z2793 102) 126),(R u126 (R u102 Z2793 102) 126)⟩,Z3931⟩,⟨⟨(R u79 Z788 79),Z5316,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2013 104),Z6809,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z3068 u124 124),Z7601,(R Z3068 u124 124),(R Z3068 u124 124)⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4524,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1111 94),(R Z5661 u124 124),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u102 Z2389 102),Z7065,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3380⟩,⟨⟨(R u65 Z450 65),(R Z4797 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1399,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1399,Z1399⟩,⟨(R u113 Z2623 113),(R Z7228 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3704⟩,⟨⟨(R Z694 u30 30),Z5197,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1791,Z6703,Z1791,Z1791⟩,⟨(R u127 Z2846 127),(R (R Z7500 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4008⟩,⟨⟨Z885,Z5352,Z885,Z885⟩,⟨Z2125,Z6852,Z2125,Z2125⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7656,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4304,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z5369,Z917,Z917⟩,⟨(R Z2134 u106 106),Z6873,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3164 127),Z7674,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4537,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z5740,Z1167,Z1167⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7083 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3399⟩,⟨⟨Z476,Z4810,Z476,Z476⟩,⟨Z1409,(R (R Z6215 u44 44) u82 82),Z1409,Z1409⟩,⟨(R u113 Z2635 113),(R Z7248 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3722⟩,⟨⟨(R u94 Z703 94),(R Z5206 u124 124),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1817,Z6721,Z1817,Z1817⟩,⟨Z2855,(R (R (R Z7507 u24 24) u44 44) u88 88),Z2855,Z2855⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4356,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R (R Z5429 u90 90) u124 124),Z973,Z973⟩,⟨Z2218,(R (R Z6932 u24 24) u88 88),Z2218,Z2218⟩,⟨(R u63 Z3233 63),Z7756,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4640,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1277,(R Z5864 u124 124),Z1277,Z1277⟩,⟨(R u49 Z2509 49),Z7114,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3498⟩,⟨⟨(R u79 Z555 79),Z4877,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1482 94),(R (R Z6370 u24 24) u88 88),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7287 u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3817⟩,⟨⟨(R u15 Z728 15),Z5236,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,(R Z6751 u82 82),Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R (R Z7536 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4136 u90 90)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4406 u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5517 u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2317,Z6992,Z2317,Z2317⟩,⟨(R u127 Z3256 127),(R Z7789 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4716 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1308,(R Z6011 u44 44),Z1308,Z1308⟩,⟨(R u113 Z2537 113),(R Z7166 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3589⟩,⟨⟨(R u76 Z609 76),(R Z5071 u124 124),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6479,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2744 113),Z7356,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3866⟩,⟨⟨(R u79 Z754 79),(R Z5266 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1975 102),(R (R Z6794 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z7560 u24 24) u44 44) u88 88),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩,Z4180⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4472,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1070,(R Z5581 u90 90),Z1070,Z1070⟩,⟨(R u42 Z2349 42),(R Z7040 u82 82),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3299 127),(R Z7844 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z406,Z4780,Z406,Z406⟩,⟨Z1383,(R Z6103 u82 82),Z1383,Z1383⟩,⟨(R u113 Z2570 113),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3663⟩,⟨⟨(R u79 Z647 79),(R Z5112 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6611 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u126 (R u102 Z2799 102) 126),Z7450,(R u126 (R u102 Z2799 102) 126),(R u126 (R u102 Z2799 102) 126)⟩,Z3986⟩,⟨⟨(R u79 Z793 79),(R Z5329 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6820,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z3092 u44 44),(R Z7626 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,Z5392,Z948,Z948⟩,⟨(R u42 Z2143 42),Z6878,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u126 (R u94 Z3210 94) 126),Z7682,(R u126 (R u94 Z3210 94) 126),(R u126 (R u94 Z3210 94) 126)⟩⟩,⟨⟨Z258,Z4542,Z258,Z258⟩,⟨(R Z1176 u88 88),Z5747,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7089 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3456⟩,⟨⟨(R u76 Z496 76),(R Z4818 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1426 76),Z6255,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2654,(R Z7254 u82 82),Z2654,Z2654⟩,Z3746⟩,⟨⟨Z708,Z5217,Z708,Z708⟩,⟨(R u36 Z1834 36),(R Z6731 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7511 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4364 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,Z5450,Z980,Z980⟩,⟨Z2229,(R (R Z6950 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u63 Z3238 63),(R Z7761 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z300,Z4678,Z300,Z300⟩,⟨(R Z1285 u90 90),Z5955,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2525 113),(R Z7132 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3517⟩,⟨⟨(R u76 Z594 76),(R Z4892 u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1493,(R (R (R Z6383 u24 24) u44 44) u88 88),Z1493,Z1493⟩,⟨(R u49 Z2701 49),(R Z7292 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3829⟩,⟨⟨(R u15 Z739 15),(R Z5245 u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z6759 u44 44) u82 82),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2947 113),(R (R (R Z7541 u24 24) u44 44) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4426,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5534 u90 90),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2327,Z7006,Z2327,Z2327⟩,⟨(R u127 Z3261 127),Z7794,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4752,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1341,Z6031,Z1341,Z1341⟩,⟨(R u49 Z2542 49),Z7171,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3613⟩,⟨⟨(R u76 Z613 76),Z5077,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6539,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2776 u38 38),(R Z7389 u44 44),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3881⟩,⟨⟨(R u15 Z761 15),(R Z5305 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2001 u40 40),(R (R Z6800 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3025 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4194⟩⟩,⟨⟨⟨Z194,Z4498,Z194,Z194⟩,⟨Z1075,Z5604,Z1075,Z1075⟩,⟨(R (R Z2372 u38 38) u62 62),(R (R Z7048 u44 44) u82 82),(R (R Z2372 u38 38) u62 62),(R (R Z2372 u38 38) u62 62)⟩,⟨Z3320,(R Z7848 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z434 65),(R Z4785 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,Z6131,Z1390,Z1390⟩,⟨(R Z2593 u82 82),(R (R (R Z7212 u24 24) u82 82) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3680⟩,⟨⟨(R u79 Z658 79),Z5144,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6663,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),(R (R Z7489 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z3994 u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5336 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6842,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z3096 u44 44),Z7646,(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4328,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z952,(R Z5406 u124 124),Z952,Z952⟩,⟨(R u42 Z2153 42),(R Z6884 u82 82),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u126 (R u94 Z3216 94) 126),Z7737,(R u126 (R u94 Z3216 94) 126),(R u126 (R u94 Z3216 94) 126)⟩⟩,⟨⟨Z276,(R Z4547 u124 124),Z276,Z276⟩,⟨Z1181,Z5824,Z1181,Z1181⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z7093 u24 24) u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3465⟩,⟨⟨(R u15 Z530 15),(R (R Z4824 u90 90) u124 124),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1447,(R (R Z6294 u24 24) u88 88),Z1447,Z1447⟩,⟨Z2665,(R Z7262 u82 82),Z2665,Z2665⟩,Z3760⟩,⟨⟨(R u94 Z713 94),(R Z5223 u90 90),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1893 u38 38),Z6739,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u104 Z2888 104),(R (R (R Z7526 u24 24) u44 44) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4377 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,Z5460,Z990,Z990⟩,⟨Z2238,(R (R Z6955 u24 24) u88 88),Z2238,Z2238⟩,⟨(R u63 Z3247 63),Z7766,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4688 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1291,(R (R Z5974 u24 24) u88 88),Z1291,Z1291⟩,⟨(R u113 Z2529 113),Z7141,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3553⟩,⟨⟨(R u76 Z601 76),Z5060,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u94 Z1534 94),(R (R Z6390 u24 24) u88 88),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2718 49),(R (R Z7310 u24 24) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3847⟩,⟨⟨(R u79 Z744 79),Z5253,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z6765 u24 24) u88 88),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2956 113),(R (R (R Z7552 u24 24) u44 44) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4450,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1046,(R Z5539 u90 90),Z1046,Z1046⟩,⟨Z2340,Z7026,Z2340,Z2340⟩,⟨(R u63 Z3270 63),(R Z7833 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4764,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1366,(R (R Z6047 u24 24) u88 88),Z1366,Z1366⟩,⟨(R u49 Z2546 49),(R (R Z7183 u44 44) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3617⟩,⟨⟨(R u76 Z617 76),Z5085,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R (R Z1627 u24 24) u30 30),Z6555,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u126 Z2781 126),(R (R Z7402 u24 24) u88 88),(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3895⟩,⟨⟨(R u15 Z768 15),(R Z5313 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2007 104),(R (R Z6804 u24 24) u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3061 127),Z7594,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4506 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1086,(R Z5648 u124 124),Z1086,Z1086⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z7054 u24 24) u88 88),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3372⟩,⟨⟨(R u65 Z446 65),Z4793,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R Z6151 u44 44),Z1395,Z1395⟩,⟨(R u49 Z2610 49),(R Z7218 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3686⟩,⟨⟨Z671,(R Z5194 u90 90),Z671,Z671⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6683 u44 44),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u127 Z2837 127),(R (R Z7497 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4002⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5344,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2089 42),Z6846,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3139 63),Z7650,(R u63 Z3139 63),(R u63 Z3139 63)⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4352,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,(R Z5415 u124 124),Z967,Z967⟩,⟨Z2189,Z6898,Z2189,Z2189⟩,⟨(R u126 (R u94 Z3222 94) 126),Z7744,(R u126 (R u94 Z3222 94) 126),(R u126 (R u94 Z3222 94) 126)⟩⟩,⟨⟨Z285,Z4632,Z285,Z285⟩,⟨Z1256,(R Z5835 u124 124),Z1256,Z1256⟩,⟨(R u104 Z2491 104),(R Z7102 u44 44),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3491⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4853,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 Z1478 94),(R (R Z6362 u24 24) u88 88),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2686,(R Z7282 u82 82),Z2686,Z2686⟩,Z3764⟩,⟨⟨(R u94 Z717 94),(R Z5230 u90 90),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u102 Z1900 102),Z6745,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u104 Z2902 104),(R (R Z7530 u24 24) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z4128⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4392 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,Z5503,Z1005,Z1005⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6968,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u127 Z3251 127),(R Z7782 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4704 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1298,Z5991,Z1298,Z1298⟩,⟨(R u113 Z2533 113),Z7159,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3572⟩,⟨⟨(R u76 Z605 76),Z5067,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R (R Z6399 u24 24) u88 88),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u113 Z2733 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3861⟩,⟨⟨(R u79 Z749 79),Z5262,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6783,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2969,(R (R Z7556 u24 24) u88 88),Z2969,Z2969⟩,Z4172⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4458,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1053,(R (R Z5564 u90 90) u124 124),Z1053,Z1053⟩,⟨Z2344,Z7034,Z2344,Z2344⟩,⟨(R u63 Z3274 63),Z7837,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4771,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1375,(R Z6083 u44 44),Z1375,Z1375⟩,⟨(R u49 Z2550 49),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3644⟩,⟨⟨(R u15 Z622 15),Z5099,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1645 94),(R Z6583 u44 44),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u126 Z2794 126),(R (R Z7408 u24 24) u88 88),(R u126 Z2794 126),(R u126 Z2794 126)⟩,Z3950⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5319,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2015,(R Z6813 u44 44),Z2015,Z2015⟩,⟨Z3075,Z7602,Z3075,Z3075⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4530,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5705 u124 124),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u126 Z2390 126),Z7066,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3392⟩,⟨⟨(R u65 Z452 65),Z4801,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,(R (R (R Z6179 u24 24) u82 82) u88 88),Z1401,Z1401⟩,⟨(R u113 Z2624 113),(R Z7229 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3706⟩,⟨⟨(R Z695 u30 30),Z5200,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1812 u100 100),Z6713,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2847 127),(R (R Z7502 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4018⟩,⟨⟨Z886,Z5355,Z886,Z886⟩,⟨Z2128,Z6854,Z2128,Z2128⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7657,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩,Z4296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28179 ok28179)
