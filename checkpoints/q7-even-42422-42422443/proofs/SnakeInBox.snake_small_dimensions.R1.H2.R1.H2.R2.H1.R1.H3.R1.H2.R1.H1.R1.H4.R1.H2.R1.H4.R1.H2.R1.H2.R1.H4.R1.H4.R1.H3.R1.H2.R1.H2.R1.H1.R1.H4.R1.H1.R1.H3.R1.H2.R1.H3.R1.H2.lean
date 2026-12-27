import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s38546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 765702102512386084) (lf 57349)) (node (lf 7046766629) (lf 1116994970222805008) (lf 936856481612562500) (lf 7046766629)) (node (lf 12175328513094792527882) (lf 8855446081551400173658) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528037642281) (lf 945870277333106768) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3383707) (lf 990882085223497764) (lf 11476787339)) (node (lf 7583686701) (lf 8043744272225569259548) (lf 1098999263142838360) (lf 7583686701)) (node (lf 102158438020456222074355730) (lf 122605479493652) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 666607518621007880) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416458901) (lf 1080958476085649452) (lf 6936804531906789441586) (lf 12416458901)) (node (lf 135801968418983) (lf 7895990184446622285868) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 105014769680426) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315707) (lf 882780299661443080) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237135) (lf 1008926176385433690) (lf 909828287046959160) (lf 1237135)) (node (lf 138551150198956) (lf 9298167915131978907694) (lf 138551150198956) (lf 138551150198956)) (node (lf 778319) (lf 122608163684412) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 828743701202665492) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597575) (lf 3408215) (lf 7231952429390097743908) (lf 1597575)) (node (lf 101166412497032) (lf 1008926169741606928) (lf 1098986069003403332) (lf 101166412497032)) (node (lf 14832771269) (lf 1004393985495842824) (lf 14832771269) (lf 14832771269)) (node (lf 13429734148749317144620) (lf 115461539430482) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11745222795) (lf 107214597963792) (lf 8117414160427787976742) (lf 11745222795)) (node (lf 11216124825265393434640) (lf 6862963506918730334248) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1744981) (lf 1004413778584485924) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 6272640657369000624136) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14698127515) (lf 1008913530592428078) (lf 7674728338052042227762) (lf 14698127515)) (node (lf 12416639145) (lf 8265069181109560524844) (lf 12416639145) (lf 12416639145)) (node (lf 67626072629275) (lf 891817741525762098) (lf 67626072629275) (lf 67626072629275)) (node (lf 141304224719069) (lf 945830694444744712) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 303139) (lf 954848888546885648) (lf 1098979471933636664) (lf 303139)) (node (lf 1614019) (lf 8043744288718243676218) (lf 1614019) (lf 1614019)) (node (lf 1153045214564843680) (lf 936856481008582724) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473693) (lf 8117450179329202356244) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 7305793448880598712356) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 8855193845887406506012) (lf 990900776652734534) (lf 8633859947400709554314)) (node (lf 131405666967695) (lf 122604674154504) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911023) (lf 12818677848) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 136350381572112) (lf 1098969576328986662) (lf 14161191059)) (node (lf 4094058533) (lf 7822239234749645635624) (lf 4094058533) (lf 4094058533)) (node (lf 64327403610133) (lf 1099000915631702052) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781943) (lf 7231925392399170682888) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386186389) (lf 1008913531397734458) (lf 97863514914866) (lf 103914386186389)) (node (lf 103916399583387) (lf 9298140892434703007788) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294557) (lf 122607492759602) (lf 51133398294557) (lf 51133398294557)) (node (lf 14093889000144529899614) (lf 7231862348601457147924) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 774711505958748292) (lf 1116985074618007568) (lf 9002902924058358759484) (lf 774711505958748292)) (node (lf 127007486173319) (lf 9150566958536455831630) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990891) (lf 1098986069003329604) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 936830093333495828) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 8117477209723059650596) (lf 11208417415)) (node (lf 12684992677) (lf 9297942725255005323292) (lf 990906274210873424) (lf 12684992677)) (node (lf 7584096337) (lf 1004411578487455764) (lf 7584096337) (lf 7584096337)) (node (lf 7852679219) (lf 134155384815720) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295408773) (lf 1116999920441557020) (lf 7674728333653995716650) (lf 14295408773)) (node (lf 11363716799950966112292) (lf 8855401018067335692328) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 134704470204565) (lf 122606687289382) (lf 134704470204565) (lf 134704470204565)) (node (lf 140754200477940) (lf 8117396129536604045320) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 270351) (lf 981901280086278228) (lf 7305793459875714990136) (lf 270351)) (node (lf 68723570860077) (lf 8265069182209072152622) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853149) (lf 105015709335608) (lf 14832853149) (lf 14832853149)) (node (lf 9445859000902036996286) (lf 7674611227969055965204) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8486322024707362447522) (lf 954858784151683088) (lf 990895279363031100) (lf 8486322024707362447522)) (node (lf 7047012361) (lf 8855446078252865290324) (lf 7047012361) (lf 7047012361)) (node (lf 16443547845) (lf 122608834904134) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 1098959680724336660) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90119) (lf 3342667) (lf 9002776810074652622884) (lf 90119)) (node (lf 3825541129) (lf 1008919572671741968) (lf 8117513256112264724548) (lf 3825541129)) (node (lf 15772278987) (lf 9298239996915272777818) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 122609505861712) (lf 1925227) (lf 1925227))) (node (node (lf 11611119755) (lf 3506559) (lf 1098968476817391652) (lf 11611119755)) (node (lf 385041) (lf 8265123215508996046876) (lf 120953527664732) (lf 385041)) (node (lf 133605361361107) (lf 1004393987374891044) (lf 133605361361107) (lf 133605361361107)) (node (lf 8389566549) (lf 6272631650169745866760) (lf 8389566549) (lf 8389566549))) (node (node (lf 87970997764232) (lf 1135001675037114412) (lf 828760193877082162) (lf 87970997764232)) (node (lf 9076653869361651826838) (lf 9150368781461153497132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882133) (lf 105014769844266) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 9002893888271801679880) (lf 2072701) (lf 2072701))) (node (node (lf 1826959) (lf 1135026965952036954) (lf 9002947957855609290808) (lf 1826959)) (node (lf 1564859) (lf 8043735279319965663286) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 103361073111100) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 7231970434992514236436) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3539287) (lf 828752498369429540) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 1080987063388209168) (lf 936857580050448454) (lf 90068884532266470469812234)) (node (lf 120960239354052) (lf 882780300131205128) (lf 120960239354052) (lf 120960239354052)) (node (lf 1957999) (lf 115455701016658) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 113262784528400) (lf 7674728331454972461094) (lf 13892968591)) (node (lf 133603213631667) (lf 8043555127638289121320) (lf 133603213631667) (lf 133603213631667)) (node (lf 48933972369429) (lf 945860936114782244) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 8117315064743311228936) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111115) (lf 1116999921649516590) (lf 882803390479368242) (lf 14698111115)) (node (lf 136351858475176) (lf 7896161321232462676012) (lf 136351858475176) (lf 136351858475176)) (node (lf 138003542139091) (lf 936853737799548978) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975676) (lf 74773770731528) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1368227) (lf 1116978477548142608) (lf 7674728343549600366652) (lf 1368227)) (node (lf 1613893) (lf 7896161339924160348238) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 1004418178778546244) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 7674737328758622568468) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 8117450188125295378468) (lf 11074183301)) (node (lf 3020251173) (lf 6715389547731715719196) (lf 936859780147445834) (lf 3020251173)) (node (lf 8781650092566125297862) (lf 860277698713649172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695761) (lf 134155384815704) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161240211) (lf 138551552344080) (lf 6936804527508742930474) (lf 14161240211)) (node (lf 7852154917) (lf 9150422822457658785832) (lf 7852154917) (lf 7852154917)) (node (lf 64327135043605) (lf 860288695038050342) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077785) (lf 7748434226463977652232) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10805813397) (lf 1135014320964337722) (lf 990889781804892210) (lf 10805813397)) (node (lf 7010609527555859234970) (lf 9150666019036560490540) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057693) (lf 1004406083345154104) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 738671708655091732) (lf 2105567) (lf 2105567))) (node (node (lf 1368103) (lf 837764092583575568) (lf 936852082492309564) (lf 1368103)) (node (lf 1035941177349128326) (lf 9298167932724164952142) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8929278100447367282850) (lf 1004413780866187334) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244337) (lf 8117513229723985657876) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3424633) (lf 936838888352776228) (lf 1122313)) (node (lf 11142328842320922066958) (lf 7822257242551085383708) (lf 1098992666073170000) (lf 11142328842320922066958)) (node (lf 15101206735) (lf 1004418175557320724) (lf 15101206735) (lf 15101206735)) (node (lf 16443662547) (lf 6051198663690790535176) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237127) (lf 963877533915988008) (lf 891806191687614506) (lf 1237127)) (node (lf 31339772796967) (lf 9150566937645734903848) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 105014501408806) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140754200477880) (lf 7231970428395444469768) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 778267) (lf 1080980471888609364) (lf 882806687940509752) (lf 778267)) (node (lf 1024061) (lf 8855392014166615818286) (lf 1024061) (lf 1024061)) (node (lf 123709890928797) (lf 122607895412792) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056893) (lf 6936777493816350752788) (lf 1056893) (lf 1056893))) (node (node (lf 1384489) (lf 1080959575597105168) (lf 1098981670956924988) (lf 1384489)) (node (lf 7047159877) (lf 9298239993616737894484) (lf 7047159877) (lf 7047159877)) (node (lf 1892455) (lf 936859785985917002) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 7231871364596804927524) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 7305712384087305895972) (lf 1106053)) (node (lf 101716168335525) (lf 1008922871206674448) (lf 990899676335767620) (lf 101716168335525)) (node (lf 120410416439435) (lf 9298276029010826690656) (lf 120410416439435) (lf 120410416439435)) (node (lf 7181262891) (lf 114356189388880) (lf 7181262891) (lf 7181262891))) (node (node (lf 1286277) (lf 89620666875920) (lf 7305739406784581795878) (lf 1286277)) (node (lf 3020234769) (lf 8855446047466539712540) (lf 3020234769) (lf 3020234769)) (node (lf 120410953375891) (lf 860288694903832612) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028069) (lf 7231862342004387381256) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 101165808386184) (lf 878304193596047406) (lf 7231970451485188653106) (lf 101165808386184)) (node (lf 8120639543) (lf 8855256905078282829868) (lf 8120639543) (lf 8120639543)) (node (lf 6510288981) (lf 860288695843356722) (lf 6510288981) (lf 6510288981)) (node (lf 68727329366077) (lf 891787499989942280) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270365) (lf 1135030264486920288) (lf 990893079266000952) (lf 270365)) (node (lf 466977) (lf 8043744286519220420662) (lf 466977) (lf 466977)) (node (lf 106389051217826615441096736) (lf 122608163848252) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3408145) (lf 846758100785922068) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 7305757420083579682852) (lf 2483101701)) (node (lf 102815948431499) (lf 1135039055815114768) (lf 945864779305205830) (lf 102815948431499)) (node (lf 61028197556295) (lf 1004411577682149384) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 1098993770618060882) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 117660831105040) (lf 891803992664358950) (lf 1204243)) (node (lf 1089973376620322978) (lf 9297933724652820332584) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135158341) (lf 122606553071652) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 6789167505832317108232) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569877) (lf 963877534855512118) (lf 891810589734125618) (lf 51131384569877)) (node (lf 67623924949035) (lf 9150539918246993887276) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 122607492595762) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609204125884) (lf 9003001974662858768392) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 3020234789) (lf 819747494782369808) (lf 882808888037507132) (lf 3020234789)) (node (lf 125908377182341) (lf 9150539936938691559502) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925349) (lf 1004423676336767044) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 891794097328144404) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 7674737337554715590692) (lf 2617319431)) (node (lf 59927477723179) (lf 8264916049926136627228) (lf 990902975675990090) (lf 59927477723179)) (node (lf 8781650092016033906830) (lf 860285395295158292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541456) (lf 122610311331932) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1946329107) (lf 878301993364799516) (lf 9002839863767970807850) (lf 1946329107)) (node (lf 7852236857) (lf 9150512894450206359592) (lf 7852236857) (lf 7852236857)) (node (lf 134705007206611) (lf 882810541465698342) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445950943320) (lf 9002812823478508863496) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14832378013) (lf 1008919577168183374) (lf 7231970454783723536440) (lf 14832378013)) (node (lf 9224227823600260169882) (lf 8264961095818015064110) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890978005) (lf 1004411580903374904) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056415) (lf 9002749779680795328532) (lf 2056415) (lf 2056415))) (node (node (lf 96218610196615) (lf 981879282806915088) (lf 9002947960054632546364) (lf 96218610196615)) (node (lf 5973270597) (lf 8265105231896812109908) (lf 5973270597) (lf 5973270597)) (node (lf 7047258181) (lf 1004418178912763974) (lf 7047258181) (lf 7047258181)) (node (lf 3408183) (lf 990873288056700948) (lf 3408183) (lf 3408183)))) (node (node (node (lf 92368171745412) (lf 3187075) (lf 9002947946860493013028) (lf 92368171745412)) (node (lf 131403384938639) (lf 9297996768450533867548) (lf 115455969394770) (lf 131403384938639)) (node (lf 131956429430990) (lf 990896931314827284) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846315731) (lf 6936642379230459625480) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642899) (lf 783720904101576748) (lf 936842187961401386) (lf 14429642899)) (node (lf 11437512781245968695334) (lf 9298167911833444024360) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 103367511432038939215151126) (lf 860285396771553322) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615707) (lf 846751502642413576) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319063) (lf 981902379597906006) (lf 9002893914660080746552) (lf 1319063)) (node (lf 8389107757) (lf 8855401021365870575662) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 882808887433527356) (lf 16980353237) (lf 16980353237)) (node (lf 8657969249) (lf 801722103438393364) (lf 8657969249) (lf 8657969249))) (node (node (lf 57727112241189) (lf 963870381587218448) (lf 891820485338775620) (lf 57727112241189)) (node (lf 5973352457) (lf 9150566962934502342742) (lf 5973352457) (lf 5973352457)) (node (lf 6912794663) (lf 990902975072010314) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 8117315080136474017828) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3293523) (lf 801730900605157412) (lf 1597573)) (node (lf 828755251310133384) (lf 981902372551442448) (lf 990899677141106756) (lf 828755251310133384)) (node (lf 1712331) (lf 1004384089891045384) (lf 1712331) (lf 1712331)) (node (lf 15772246187) (lf 122609506025552) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 107213926793232) (lf 828753598149492774) (lf 1171471)) (node (lf 335889) (lf 9298239962830412316700) (lf 335889) (lf 335889)) (node (lf 8043744303020015894674) (lf 882795693293994020) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040563618513108) (lf 8117306057544056471560) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6107389979) (lf 963865988708352046) (lf 846774593460338738) (lf 6107389979)) (node (lf 466985) (lf 9150422824656682041388) (lf 466985) (lf 466985)) (node (lf 1794139) (lf 1004406082942500914) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 8117504215927661133832) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 794657) (lf 756690501989793808) (lf 990893080071340088) (lf 794657)) (node (lf 565315) (lf 9150593966940080570422) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 891820484734795844) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326229) (lf 7453367392674450538516) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3293533) (lf 8117414159328276348964) (lf 4630814725)) (node (lf 129205167055019) (lf 6862945485923151052828) (lf 990900775847395398) (lf 129205167055019)) (node (lf 100949364644900102929432590) (lf 122604674023432) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194287) (lf 122610311200856) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570453523) (lf 123158389325840) (lf 9002947947960004640806) (lf 5570453523)) (node (lf 4094107699) (lf 8264925063722461151272) (lf 4094107699) (lf 4094107699)) (node (lf 64327672078421) (lf 90166933577764) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130743) (lf 7674611221371986198536) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478164998020239958042) (lf 1080971125167358006) (lf 8117504239017405317170) (lf 10478164998020239958042)) (node (lf 11585104750433446215706) (lf 8855401020266358947884) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 53332555817045) (lf 97863514972210) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007735) (lf 6272631656766815633428) (lf 1007735) (lf 1007735))) (node (node (lf 95119098552453) (lf 963862685005709328) (lf 891816086218522684) (lf 95119098552453)) (node (lf 56630151012359) (lf 8855401038958056620110) (lf 56630151012359) (lf 56630151012359)) (node (lf 1925351) (lf 107764958199876) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 909808495569223700) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3195245) (lf 891802893421166628) (lf 11208302727)) (node (lf 59927477723173) (lf 7600842270470639566876) (lf 990906273405534288) (lf 59927477723173)) (node (lf 5436465169) (lf 1004406080929234964) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541456) (lf 7248609375) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10537312403) (lf 963877533110681628) (lf 846770195413827626) (lf 10537312403)) (node (lf 4093943829) (lf 8855392010868080934952) (lf 4093943829) (lf 4093943829)) (node (lf 134704470319253) (lf 936853736994242598) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445145505848) (lf 7453313342881852227592) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14832607389) (lf 1117005970372755534) (lf 8117414170323392626744) (lf 14832607389)) (node (lf 4094124061) (lf 8264979110216524578862) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 105015709204536) (lf 14832853205) (lf 14832853205)) (node (lf 2023615) (lf 747678907909849108) (lf 2023615) (lf 2023615))) (node (node (lf 127004935774343) (lf 1135001672419213328) (lf 103361073053756) (lf 127004935774343)) (node (lf 7047094343) (lf 8265123246295321624660) (lf 7047094343) (lf 7047094343)) (node (lf 7315693605) (lf 990900776048754758) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 990873288862040084) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1171595) (lf 3441021) (lf 90166933520420) (lf 1171595)) (node (lf 1071961176664227982) (lf 8265096193911231774748) (lf 1098993765584797778) (lf 1071961176664227982)) (node (lf 102158438020456222141603906) (lf 81370840555540) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2007157) (lf 7674512142180183867400) (lf 2007157) (lf 2007157))) (node (node (lf 10134659209) (lf 1008900885470511148) (lf 93465736839210) (lf 10134659209)) (node (lf 101717107957911) (lf 6715398563727063498796) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 1004410480452206634) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 9002857859474782650376) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269911) (lf 1080981571400237142) (lf 891813888269008952) (lf 1269911)) (node (lf 139100906021037) (lf 9150566940944269787182) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826911) (lf 1004417078730031164) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 6936804515414115024916) (lf 17249050865) (lf 17249050865))) (node (node (lf 57728185999399) (lf 954865381221548048) (lf 8117477227315245695044) (lf 57728185999399)) (node (lf 1663051) (lf 9298167937122211463254) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 122609103372362) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 6936741473815424745508) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 8117333094534983532580) (lf 90117)) (node (lf 31338833158153) (lf 954876376337989648) (lf 936856481880997956) (lf 31338833158153)) (node (lf 12175328519691862294538) (lf 9150593986731289870426) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584161833) (lf 1004418179583852624) (lf 7584161833) (lf 7584161833))) (node (node (lf 13624270987) (lf 3408255) (lf 9003001990056021557284) (lf 13624270987)) (node (lf 385065) (lf 8265105201110486532124) (lf 7248609368) (lf 385065)) (node (lf 120410953392339) (lf 1098983322371915796) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389599349) (lf 666607518889443336) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416360585) (lf 1080971124496269356) (lf 7231952437086679138354) (lf 12416360585)) (node (lf 7010591510958326464662) (lf 8043564137036567134252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1004423674591936554) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 8117450172732132589576) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564823) (lf 1080983768276009050) (lf 936849883469054008) (lf 1564823)) (node (lf 138551150198940) (lf 9150666020136072118318) (lf 138551150198940) (lf 138551150198940)) (node (lf 1843423) (lf 990896933999181884) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 828743702276407316) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3424599) (lf 7674674287159932289060) (lf 1204363)) (node (lf 1400875) (lf 1080983764853276688) (lf 1098986069003436100) (lf 1400875)) (node (lf 1712325) (lf 1004403881100640264) (lf 1712325) (lf 1712325)) (node (lf 13429788193594314407980) (lf 115455096979538) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13892706443) (lf 102265520603152) (lf 846767996390572070) (lf 13892706443)) (node (lf 1466419) (lf 7600833269868454576168) (lf 1466419) (lf 1466419)) (node (lf 51133264076883) (lf 936853736860024868) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135043461982748884) (lf 6936723444023752441864) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12550627475) (lf 1080959579020197934) (lf 7748515314347014651954) (lf 12550627475)) (node (lf 136901614297257) (lf 8855364991469339918380) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357961242) (lf 1004411580500721714) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719037) (lf 8117513223126915891208) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 319523) (lf 981870486713761808) (lf 1098979471933669432) (lf 319523)) (node (lf 1630403) (lf 8265105217603160948794) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 1004417079266902084) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 882786897804951572) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1220741) (lf 3473761) (lf 7674728330355460833316) (lf 1220741)) (node (lf 8633913990596238000266) (lf 9150341751067296202780) (lf 9003002008747719229510) (lf 8633913990596238000266)) (node (lf 131405532717255) (lf 105012488142856) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 7248535640) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 136347495456784) (lf 7231925411090868355114) (lf 12013723795)) (node (lf 4094058517) (lf 8855256902879259574312) (lf 4094058517) (lf 4094058517)) (node (lf 64327672045637) (lf 860280998456541222) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 7305712368694143107080) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230805) (lf 1080966176089964602) (lf 97863783350322) (lf 121506572230805)) (node (lf 102816351084699) (lf 8855446056262632734764) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605853) (lf 1098983324385181746) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 7305649324896429572116) (lf 2105595) (lf 2105595))) (node (node (lf 8412490009117514285188) (lf 1134999473395925008) (lf 7674755365147364638780) (lf 8412490009117514285188)) (node (lf 127008023044231) (lf 9298140911126400680014) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925315) (lf 1099000917779185732) (lf 1925315) (lf 1925315)) (node (lf 3309867) (lf 936830093601931284) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 909817291662245924) (lf 13355901063)) (node (lf 103365704237220) (lf 6863008536317934354460) (lf 990906274479308880) (lf 103365704237220)) (node (lf 6510223377) (lf 1004413777510744084) (lf 6510223377) (lf 6510223377)) (node (lf 7718199347) (lf 134153237332076) (lf 7718199347) (lf 7718199347))) (node (node (lf 954848892909928580) (lf 1135014318951071772) (lf 882798991359115306) (lf 954848892909928580)) (node (lf 11363716799950966112276) (lf 9150548923247225389096) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1098999269653364932) (lf 990896932522786854) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153058410315284664) (lf 828737105206640648) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 778273) (lf 1008922875703066708) (lf 7453367412465659838520) (lf 778273)) (node (lf 68723570860061) (lf 9150512897748741242926) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 101162049855544) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 765693306419363860) (lf 2105473) (lf 2105473))) (node (node (lf 8486285992611741450374) (lf 963865983540641808) (lf 9003002003250161090620) (lf 8486285992611741450374)) (node (lf 5973352517) (lf 9150593983432754987092) (lf 5973352517) (lf 5973352517)) (node (lf 16443547813) (lf 108864469827654) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 1098959680724369428) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155655) (lf 3359055) (lf 6789203550022498926628) (lf 155655)) (node (lf 7046897705) (lf 1080977167783411728) (lf 945863680867319876) (lf 7046897705)) (node (lf 15772377291) (lf 9298276025712291807322) (lf 15772377291) (lf 15772377291)) (node (lf 7315742795) (lf 990906280049344592) (lf 7315742795) (lf 7315742795))) (node (node (lf 1286283) (lf 3539327) (lf 765703203097755686) (lf 1286283)) (node (lf 925743) (lf 8855419025868775440412) (lf 1098999263142936668) (lf 925743)) (node (lf 120410819158163) (lf 860280998322323492) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028083) (lf 6567779555349635563528) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 101165808402580) (lf 1135014320024813612) (lf 828760194950823986) (lf 101165808402580)) (node (lf 9076653868811560468630) (lf 9297942734051098345516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 122606955888682) (lf 6510288983) (lf 6510288983)) (node (lf 68727732019293) (lf 7674737322161552801800) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8191210140627507527822) (lf 1080987066810892384) (lf 945857082723811384) (lf 8191210140627507527822)) (node (lf 1564855) (lf 8265096208204882935862) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 122608163815484) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 7674692292762348781588) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 828752498637864996) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 1117015860944044048) (lf 8117504250012521594950) (lf 102816082665643)) (node (lf 1695823) (lf 1004410478170505224) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 122609640210514) (lf 7584211023) (lf 7584211023))) (node (node (lf 927837190347636870) (lf 116559171977232) (lf 882796792335859750) (lf 927837190347636870)) (node (lf 133602945163411) (lf 8264916056523206393896) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995625029) (lf 1004418176631062564) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 747672311913824264) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 1135002774548742190) (lf 882803390747803698) (lf 14698373275)) (node (lf 1531963) (lf 8043735273822407524396) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 936846585403932722) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345000124) (lf 74774039166984) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1400995) (lf 1134992876326060048) (lf 7748515319844572790844) (lf 1400995)) (node (lf 11953940565910645915652) (lf 8043735292514105196622) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942187) (lf 107758515585092) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 891794095985967124) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 882795693897973796) (lf 13221666949)) (node (lf 4094009387) (lf 6862963500321660567580) (lf 9002947967751213940810) (lf 4094009387)) (node (lf 8191291231262545068174) (lf 1004392886789505044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194665) (lf 120953259155548) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161436819) (lf 878294296783290396) (lf 7453313361573549899818) (lf 14161436819)) (node (lf 7852154901) (lf 9297996775047603634216) (lf 7852154901) (lf 7852154901)) (node (lf 102762974726248130400632852) (lf 1004403883113906214) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306077753) (lf 801715506368626696) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914654638229) (lf 954876383787122766) (lf 97863783481394) (lf 103914654638229)) (node (lf 9224227824150620029098) (lf 9298239971626505338924) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556701) (lf 882810542673657912) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 8117306064141126238228) (lf 2105535) (lf 2105535))) (node (node (lf 88859811084653856798556166) (lf 927836086473162768) (lf 8117504244514963456060) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 9150666037728258162766) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 936857586962661446) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 945837292588253204) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2751602697) (lf 3449251) (lf 8117504231320823922724) (lf 2751602697)) (node (lf 96218744414351) (lf 7896044218846057807900) (lf 1098992666073202768) (lf 96218744414351)) (node (lf 16174948559) (lf 105013293285396) (lf 16174948559) (lf 16174948559)) (node (lf 16443662515) (lf 6124985639985762959368) (lf 16443662515) (lf 16443662515))) (node (node (lf 1499287) (lf 1080956277062172707) (lf 891806191956049962) (lf 1499287)) (node (lf 30239992635415) (lf 9298140890235679752232) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 122606687453222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140754200461496) (lf 7305757404690416893960) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 188431) (lf 1117009268907638868) (lf 8117450199120411656248) (lf 188431)) (node (lf 4094009373) (lf 9150539919346505515054) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 1098983324787834936) (lf 16980386013) (lf 16980386013)) (node (lf 8658034801) (lf 7231925398996240449556) (lf 8658034801) (lf 8658034801))) (node (node (lf 2751782949) (lf 1116988373152940048) (lf 7674737355146901635140) (lf 2751782949)) (node (lf 5973254153) (lf 9298276022413756923988) (lf 5973254153) (lf 5973254153)) (node (lf 7449944167) (lf 936859779543466058) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 7305658340891777351716) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 7674647265562168016932) (lf 1138821)) (node (lf 92919941079177) (lf 1080980466318344208) (lf 107759119564868) (lf 92919941079177)) (node (lf 8634058124478159274122) (lf 9298276037806919712880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 122609505992784) (lf 16040943819) (lf 16040943819))) (node (node (lf 1417349) (lf 107212852920336) (lf 828753596807315494) (lf 1417349)) (node (lf 368657) (lf 9150593952646429409308) (lf 368657) (lf 368657)) (node (lf 133605092909203) (lf 860290893927120932) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028053) (lf 7305649318299359805448) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269787) (lf 927837191689322542) (lf 7674692309255023198258) (lf 1269787)) (node (lf 3825655849) (lf 9150404810258172526636) (lf 3825655849) (lf 3825655849)) (node (lf 66526963769429) (lf 1004403883919212594) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329235005) (lf 891787500258377736) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6509830173) (lf 1117024662070427760) (lf 101162049798200) (lf 6509830173)) (node (lf 1056825) (lf 8265105215404137693238) (lf 1056825) (lf 1056825)) (node (lf 106390194929471084095537184) (lf 1098983325056270396) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3457297) (lf 846758101054357524) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3178845) (lf 7453331372673524531236) (lf 4630585349)) (node (lf 129205167038635) (lf 1135043453861691408) (lf 8117513257211776352326) (lf 129205167038635)) (node (lf 61028197556239) (lf 1004417075240370184) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194347) (lf 1099000918718709842) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 119857706909712) (lf 936839987864404006) (lf 3422724115)) (node (lf 1089971177395601554) (lf 6862972514117985091624) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 46734814781461) (lf 990896932388569124) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 6936741458422261956616) (lf 16712130803) (lf 16712130803))) (node (node (lf 10478020867438799962132) (lf 981891933365026870) (lf 9002902918560800620594) (lf 10478020867438799962132)) (node (lf 11584825526706189451290) (lf 9298113870836938735660) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9224371956933029609626) (lf 990896933328093234) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 74774039298056) (lf 1056887) (lf 1056887))) (node (node (lf 3020201989) (lf 837761893560287248) (lf 882808888305942588) (lf 3020201989)) (node (lf 1026937276495052932) (lf 9298113889528636407886) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990885) (lf 107764958167108) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 9002902902068126203924) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 891802892078989348) (lf 4765048839)) (node (lf 4094009381) (lf 8855211860285916020764) (lf 945870276863344720) (lf 4094009381)) (node (lf 1712209) (lf 860288693830090772) (lf 1712209) (lf 1712209)) (node (lf 17181843694) (lf 1098999268176199772) (lf 17181843694) (lf 17181843694))) (node (node (lf 1946329093) (lf 878304192388087836) (lf 7231970447087142141994) (lf 1946329093)) (node (lf 3825508373) (lf 7896161319033439420456) (lf 3825508373) (lf 3825508373)) (node (lf 121510330785941) (lf 1004410480183771174) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950943288) (lf 6936804508817045258248) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12684861589) (lf 1008919579315667022) (lf 7305757431078695960632) (lf 12684861589)) (node (lf 1548349) (lf 8855256906177794457646) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 1004413779926663224) (lf 15101305051) (lf 15101305051)) (node (lf 2056383) (lf 6567788569145960087572) (lf 2056383) (lf 2056383))) (node (node (lf 127005338443943) (lf 1008900880973791248) (lf 945859281747066940) (lf 127005338443943)) (node (lf 7047012421) (lf 8855401042256591503444) (lf 7047012421) (lf 7047012421)) (node (lf 7047258149) (lf 108864469663814) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 81370840498196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3219847) (lf 945846087607533604) (lf 1138699)) (node (lf 855780147877691534) (lf 8265069172313467502620) (lf 1098993765584666706) (lf 855780147877691534)) (node (lf 1728595) (lf 990873288258060308) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 7231790284410349322248) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 878297596391964716) (lf 936842188229836842) (lf 12282159239)) (node (lf 11437512781245968695318) (lf 9150666016837537234984) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 103367511432038939215052822) (lf 1004406082405629994) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615675) (lf 8117414143935113560072) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319055) (lf 1008923975214694486) (lf 7674737348549831868472) (lf 1319055)) (node (lf 8389107741) (lf 9150548926545760272430) (lf 8389107741) (lf 8389107741)) (node (lf 139103053717661) (lf 1004410481660166204) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056881) (lf 801722104512135188) (lf 1056881) (lf 1056881))) (node (node (lf 3825541159) (lf 1008906378532012048) (lf 891820485607211076) (lf 3825541159)) (node (lf 7047094281) (lf 9298140915524447191126) (lf 7047094281) (lf 7047094281)) (node (lf 16040911047) (lf 111063493050442) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 747687705076613156) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 801730900873592868) (lf 1138823)) (node (lf 101166412513444) (lf 1008923970718318608) (lf 990899677409542212) (lf 101166412513444)) (node (lf 14832722117) (lf 860277697908342792) (lf 14832722117) (lf 14832722117)) (node (lf 1126030764498567338) (lf 1098992671106433104) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3154255887) (lf 95668450738192) (lf 7231970444888118886438) (lf 3154255887)) (node (lf 925737) (lf 9298275991627431346204) (lf 925737) (lf 925737)) (node (lf 8929188018558074372242) (lf 1004410480049553444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982863588) (lf 738665112659066888) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537361555) (lf 963877534318641198) (lf 846774593728774194) (lf 10537361555)) (node (lf 991289) (lf 9297996777246626889772) (lf 991289) (lf 991289)) (node (lf 51133398278219) (lf 882810542271004722) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 936823496263729160) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319069) (lf 774704900767711248) (lf 990893080339775544) (lf 1319069)) (node (lf 581699) (lf 9150666024534118629430) (lf 581699) (lf 581699)) (node (lf 1013431976714698912) (lf 1004411581708681284) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375389) (lf 7674728321559367811092) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122437) (lf 3318163) (lf 846766896878944292) (lf 1122437)) (node (lf 129204361715851) (lf 7822176177757792567324) (lf 108858631192646) (lf 129204361715851)) (node (lf 114912858300615) (lf 1004423672310235144) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943823) (lf 12818645080) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 131952334995472) (lf 91266445148198) (lf 10134659219)) (node (lf 3825623077) (lf 8855220874082240544808) (lf 3825623077) (lf 3825623077)) (node (lf 51133264076821) (lf 122606553202724) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880279) (lf 765686710423339016) (lf 16577880279) (lf 16577880279))) (node (node (lf 10478164998020038606868) (lf 1135014320695902262) (lf 936846586007912498) (lf 10478164998020038606868)) (node (lf 103916399648939) (lf 9150548925446248644652) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057755) (lf 122607492726834) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 6567779561946705330196) (lf 1007727) (lf 1007727))) (node (node (lf 125905692598437) (lf 981877083783626768) (lf 8117459208518689669180) (lf 125905692598437)) (node (lf 98531217821735768159698950) (lf 9150548944137946316878) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990887) (lf 107759388057668) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 7748569341049868779540) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 9002902910864219226148) (lf 13355786375)) (node (lf 103915460059301) (lf 8264925057125391384604) (lf 114356189331536) (lf 103915460059301)) (node (lf 62128917192783) (lf 882810540257738772) (lf 62128917192783) (lf 62128917192783)) (node (lf 17181843664) (lf 14966161512) (lf 17181843664) (lf 17181843664))) (node (node (lf 14295408787) (lf 981891931620196380) (lf 846770195682263082) (lf 14295408787)) (node (lf 7852236837) (lf 9150539916047970631720) (lf 7852236837) (lf 7852236837)) (node (lf 134705007206597) (lf 1004418176765280294) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955257345633878072) (lf 7674674271766769500168) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8117414157133615939732) (lf 1135020368882270286) (lf 846777891995222072) (lf 8117414157133615939732)) (node (lf 8389107771) (lf 8855274920576303972398) (lf 8389107771) (lf 8389107771)) (node (lf 139103053766869) (lf 101161445818424) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958111) (lf 747678908983590932) (lf 1958111) (lf 1958111))) (node (node (lf 100617059360903) (lf 819750793317302288) (lf 103361341489212) (lf 100617059360903)) (node (lf 5436399625) (lf 8855419056655101018196) (lf 5436399625) (lf 5436399625)) (node (lf 7852564549) (lf 1004423676470984774) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 990873289130475540) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1269899) (lf 3506557) (lf 90167201955876) (lf 1269899)) (node (lf 8781505959233624260750) (lf 8855392004271011168284) (lf 1098993765584830546) (lf 8781505959233624260750)) (node (lf 102157552558725185994768402) (lf 122605479460884) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867123) (lf 7748299118475156291592) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12416376981) (lf 1008913530458210348) (lf 1098971775352111146) (lf 12416376981)) (node (lf 135802102669491) (lf 6862972516317008347180) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951430) (lf 891817740988891178) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599003) (lf 7305793433487435923464) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269903) (lf 1117010368419266646) (lf 9002902921859335503928) (lf 1269903)) (node (lf 139100906021021) (lf 9298140893534214635566) (lf 139100906021021) (lf 139100906021021)) (node (lf 794719) (lf 1004418178241675324) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 7231952420594004721684) (lf 17249050849) (lf 17249050849))) (node (node (lf 57727112241161) (lf 963872580610506768) (lf 909834883848290372) (lf 57727112241161)) (node (lf 58829979639883) (lf 9150666042126304673878) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 1098989367538212938) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 7231889378995314442276) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 765702103586127908) (lf 286725)) (node (lf 57728185999397) (lf 963883575726948368) (lf 9002947964452679057476) (lf 57728185999397)) (node (lf 99740291233317385788735498) (lf 9298167939321234718810) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121032745) (lf 114362027802704) (lf 8121032745) (lf 8121032745))) (node (node (lf 11476885643) (lf 3441023) (lf 90167202086948) (lf 11476885643)) (node (lf 3154452497) (lf 9150548916650155622428) (lf 134148204068952) (lf 3154452497)) (node (lf 133605092925651) (lf 1099000914557960212) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528306045013) (lf 9002677715489687502856) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12416458889) (lf 1116987276527599660) (lf 7305739413381651562546) (lf 12416458889)) (node (lf 9076653869361651925158) (lf 8264925065921484406828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 105014769811498) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846250171) (lf 882780300735184904) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826967) (lf 1080983770423492698) (lf 936849884542795832) (lf 1826967)) (node (lf 1135011022429847708) (lf 9298239972726016966702) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1827035) (lf 1004423675799896124) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 828743702544842772) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3473751) (lf 828752497295687716) (lf 1597579)) (node (lf 90068884532267570048622626) (lf 1117012562409111568) (lf 8117477228414757322822) (lf 90068884532267570048622626)) (node (lf 1810641) (lf 860290892048072712) (lf 1810641) (lf 1810641)) (node (lf 13429788191944845590572) (lf 122609640079442) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745222791) (lf 107214866432016) (lf 9002857875967457067046) (lf 11745222791)) (node (lf 3959873587) (lf 7822194198753371848744) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369477) (lf 936838888822538276) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 7231871349203642138632) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 1080971124630487086) (lf 882803389405626418) (lf 14698111123)) (node (lf 16711622839) (lf 9150512896649229615148) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357895706) (lf 909832140035276850) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 9002956938666584981512) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 352291) (lf 1008892084880637968) (lf 7305793462074738245692) (lf 352291)) (node (lf 1663171) (lf 9150566947541339553850) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 945863686705791044) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 882786898073387028) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1351813) (lf 3490145) (lf 7748515306650433257508) (lf 1351813)) (node (lf 8633913991695749628042) (lf 9297915703657241051164) (lf 1098987168515031110) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 1098983321566609416) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 134153237332056) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 136352529055760) (lf 7453286339975785627690) (lf 14161207443)) (node (lf 7852236851) (lf 9150404808059149271080) (lf 7852236851) (lf 7852236851)) (node (lf 51132995510293) (lf 860285396503117862) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150697582724241866934) (lf 7453286321284087955464) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12684861595) (lf 1080971125435793466) (lf 1098976173398622258) (lf 12684861595)) (node (lf 138001260109995) (lf 9150593961442522431532) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057749) (lf 1099000916571226162) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105591) (lf 7674584206371291693076) (lf 2105591) (lf 2105591))) (node (node (lf 1026913085091496068) (lf 783720896249823248) (lf 909830485801779260) (lf 1026913085091496068)) (node (lf 1035945575865442498) (lf 8855446074954330406990) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990851) (lf 909835989198389318) (lf 1990851) (lf 1990851)) (node (lf 3326251) (lf 9002947938064399990804) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 909817291930681380) (lf 13356032135)) (node (lf 1433647) (lf 7822239228152575868956) (lf 9003002014245277368400) (lf 1433647)) (node (lf 7583965201) (lf 936830092729516052) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 134148204101727) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 783718705078321192) (lf 882798992432857130) (lf 5838921751)) (node (lf 11363716799950965997588) (lf 8265123222106065813544) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 990909030104334484) (lf 1004423674323501094) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058410315284664) (lf 828737105475076104) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 221207) (lf 1008922877850550356) (lf 7674728341350577111096) (lf 221207)) (node (lf 499757) (lf 7896161322331974303790) (lf 499757) (lf 499757)) (node (lf 15101305045) (lf 122607895380024) (lf 15101305045) (lf 15101305045)) (node (lf 8658067577) (lf 9002776801278559600660) (lf 8658067577) (lf 8658067577))) (node (node (lf 8486322021408760414342) (lf 981880382318559248) (lf 103361341620284) (lf 8486322021408760414342)) (node (lf 7047094341) (lf 9298167936022699835476) (lf 7047094341) (lf 7047094341)) (node (lf 15369543845) (lf 122608834936902) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 6789149506826970382372) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3440975) (lf 6936777502612443775012) (lf 155659)) (node (lf 7046766601) (lf 1117005965339246608) (lf 945863681135755332) (lf 7046766601)) (node (lf 14698504331) (lf 9150666047623862812768) (lf 14698504331) (lf 14698504331)) (node (lf 7315742763) (lf 990906273606893648) (lf 7315742763) (lf 7315742763))) (node (node (lf 1417355) (lf 116561319460899) (lf 7231925408891845099558) (lf 1417355)) (node (lf 7583686673) (lf 9150566931048665137180) (lf 1098999263142969436) (lf 7583686673)) (node (lf 133604958691475) (lf 860285396368900132) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641320661) (lf 6789140484234552836104) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 101165137297544) (lf 819750800632234030) (lf 828760195219259442) (lf 101165137297544)) (node (lf 1515577) (lf 7822239236948668891180) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1098983323848310826) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926889492573) (lf 891787498916200456) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1318945) (lf 1080987068958376032) (lf 8117513249515194957880) (lf 1318945)) (node (lf 1564847) (lf 8855392018564662329398) (lf 1564847) (lf 1564847)) (node (lf 53332555800657) (lf 105015977803836) (lf 53332555800657) (lf 53332555800657)) (node (lf 3318163) (lf 846758099712180244) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3391835) (lf 9002839860469435924516) (lf 1089541)) (node (lf 96218878664843) (lf 1135030259721961488) (lf 936857581124190278) (lf 96218878664843)) (node (lf 44535523139655) (lf 891817738707189768) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 115455969452114) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957257) (lf 116561319460880) (lf 882796793409601574) (lf 5435957257)) (node (lf 133603213598867) (lf 8855211866882985787432) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045651) (lf 105014367027236) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 747672312182259720) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618171440365453450) (lf 1135014320159031342) (lf 9002893911361545863218) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 8265096202707324796972) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 1004418177570586674) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606779068) (lf 1098953083654438920) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1466531) (lf 774711497837576208) (lf 882808886963765308) (lf 1466531)) (node (lf 15369674949) (lf 8265096221399022469198) (lf 15369674949) (lf 15369674949)) (node (lf 106994141370981130044981282) (lf 122608700555332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 8117459186528457113620) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3228003) (lf 882795694166409252) (lf 13221798021)) (node (lf 7315234859) (lf 7822194192156302082076) (lf 9002956974950468698186) (lf 7315234859)) (node (lf 8781650092566125297806) (lf 860278798225293332) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194641) (lf 122610311299164) (lf 7584194641) (lf 7584194641))) (node (node (lf 7748434236364146507923) (lf 878296495806578716) (lf 828755795830571050) (lf 7748434236364146507923)) (node (lf 4094107685) (lf 8265069178910537269288) (lf 4094107685) (lf 4094107685)) (node (lf 102762974726248130400518164) (lf 860290894061338662) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528305946681) (lf 801715507442368520) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121506840682645) (lf 963883583041880142) (lf 1098976173398753330) (lf 121506840682645)) (node (lf 9224227824150620029082) (lf 9298276000423524368428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861204) (lf 882806688410271800) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056439) (lf 738671709728833556) (lf 2056439) (lf 2056439))) (node (node (lf 88859811120682653817520134) (lf 954857684640038928) (lf 936852083566051388) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 9298239990318203011150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315726437) (lf 936857580520210502) (lf 7315726437) (lf 7315726437)) (node (lf 3424565) (lf 945837292856688660) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11342520455) (lf 3506553) (lf 936838889426518052) (lf 11342520455)) (node (lf 131403384971431) (lf 8264979100320919928860) (lf 990907372917162066) (lf 131403384971431)) (node (lf 132506252353743) (lf 81370236518420) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577880275) (lf 6272559592575707807752) (lf 16577880275) (lf 16577880275))) (node (node (lf 1761431) (lf 1080956280485314600) (lf 909820590197129258) (lf 1761431)) (node (lf 65424633258023) (lf 8855446054063609479208) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653250196) (lf 1098983323579875366) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056315) (lf 7453331357280361742344) (lf 2056315) (lf 2056315))) (node (node (lf 10551960966120767406094) (lf 1135023662652096547) (lf 882806689014251576) (lf 10551960966120767406094)) (node (lf 8389107757) (lf 9298113871936450363438) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 1099000916973879352) (lf 15101304989) (lf 15101304989)) (node (lf 8658034785) (lf 7305712375291212873748) (lf 8658034785) (lf 8658034785))) (node (node (lf 31338833174565) (lf 1135002771930857488) (lf 891820484265033796) (lf 31338833174565)) (node (lf 7046995977) (lf 8265123247394833252438) (lf 7046995977) (lf 7046995977)) (node (lf 7047274567) (lf 1004418179181199434) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 7674593222366639472676) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 801730899531415588) (lf 1204357)) (node (lf 101716168335497) (lf 1117009263874179088) (lf 107759388000324) (lf 101716168335497)) (node (lf 14027415749) (lf 105013293342740) (lf 14027415749) (lf 14027415749)) (node (lf 16040943787) (lf 114362027966544) (lf 16040943787) (lf 16040943787))) (node (node (lf 1417373) (lf 92369915805712) (lf 8117396146029278461990) (lf 1417373)) (node (lf 925741) (lf 9298167905236374257692) (lf 925741) (lf 925741)) (node (lf 133605361344659) (lf 846766896274964516) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641205973) (lf 7674584199774221926408) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3959660571) (lf 954858789453594670) (lf 846774592386596914) (lf 3959660571)) (node (lf 8120639543) (lf 7822257251347178405932) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 860290894866645042) (lf 8120901717) (lf 8120901717)) (node (lf 68726792364093) (lf 9002902895471056437256) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270353) (lf 1135039060579942512) (lf 101162318233656) (lf 270353)) (node (lf 1441222253529727008) (lf 8855401025763917086774) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 106390194929471084095471648) (lf 1099000917242314812) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490065) (lf 9002857866071852417044) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483200005) (lf 3244381) (lf 7674692301558441803812) (lf 2483200005)) (node (lf 129204227498123) (lf 6346436651858344083484) (lf 945864780378947654) (lf 129204227498123)) (node (lf 100948774286038799349235726) (lf 105012487979016) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194343) (lf 120959097602136) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 119859854393360) (lf 936839988938145830) (lf 5570207763)) (node (lf 1089973376418857106) (lf 7822203205952626606120) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158293) (lf 990882084351082532) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 7231889363602151653384) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478164982626875818004) (lf 1008913531129298998) (lf 909824988243640370) (lf 10478164982626875818004)) (node (lf 11585104750433446281258) (lf 8043744281021662281772) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 9224371956382669815962) (lf 1004423675128807474) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 1098953083654569992) (lf 1056879) (lf 1056879))) (node (node (lf 6778363941) (lf 927833887449874448) (lf 9002893916859104002108) (lf 6778363941)) (node (lf 1630279) (lf 8043744299713359953998) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 107759119622212) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 7674755343157132083220) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 8117459195324550135844) (lf 9597689991)) (node (lf 7315234853) (lf 9150359765465805717532) (lf 8117513262709334491216) (lf 7315234853)) (node (lf 6510223439) (lf 860290892853379092) (lf 6510223439) (lf 6510223439)) (node (lf 16175186128) (lf 1099000919389798492) (lf 16175186128) (lf 16175186128))) (node (node (lf 5704491029) (lf 927848736091652124) (lf 7674692304856976687146) (lf 5704491029)) (node (lf 7852204069) (lf 8043735271623384268840) (lf 7852204069) (lf 7852204069)) (node (lf 134704470319301) (lf 1004411579695415334) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950812216) (lf 7231952413996934955016) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14832345237) (lf 1080977171206242382) (lf 7674692312553558081592) (lf 14832345237)) (node (lf 499771) (lf 9150404811357684154414) (lf 499771) (lf 499771)) (node (lf 139103322218715) (lf 1004417078461595704) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 7231871355800711905300) (lf 2023663) (lf 2023663))) (node (node (lf 100616656707719) (lf 1080958476085461008) (lf 9002956967253887303740) (lf 100616656707719)) (node (lf 4765294601) (lf 9150548947436481200212) (lf 4765294601) (lf 4765294601)) (node (lf 7852630117) (lf 108858027212870) (lf 7852630117) (lf 7852630117)) (node (lf 3506487) (lf 81371108933652) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2885902347) (lf 3391869) (lf 8117513238520078680100) (lf 2885902347)) (node (lf 1071961176664260774) (lf 9298086840443081441308) (lf 990907373722501202) (lf 1071961176664260774)) (node (lf 50033618231379) (lf 1004423673115541524) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 7305577260705321746440) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 954870334929666092) (lf 990885382684606506) (lf 14429642887)) (node (lf 11437512781245968597014) (lf 9298239969427482083368) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 103367511432038389123694614) (lf 882810541734133802) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8255135803) (lf 846751503716155400) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564833) (lf 1008923977362178134) (lf 891813887195267128) (lf 1564833)) (node (lf 68723570745373) (lf 8265123225404600696878) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353181) (lf 1004411581171810364) (lf 16980353181) (lf 16980353181)) (node (lf 1056865) (lf 801722104780570644) (lf 1056865) (lf 1056865))) (node (node (lf 2751782921) (lf 1080963973643681808) (lf 9002902928456405270596) (lf 2751782921)) (node (lf 7047159817) (lf 8855446079352376918102) (lf 7047159817) (lf 7047159817)) (node (lf 16040911015) (lf 111057654505546) (lf 16040911015) (lf 16040911015)) (node (lf 3260741) (lf 747687705345048612) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 9002812838871671652388) (lf 1204359)) (node (lf 92919873962120) (lf 1080981565829988368) (lf 9003002007648207601732) (lf 92919873962120)) (node (lf 1663173) (lf 1004392885984198664) (lf 1663173) (lf 1663173)) (node (lf 13429788193594314408036) (lf 1098992666073096272) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301739535) (lf 107214061027344) (lf 7674692302657953431590) (lf 5301739535)) (node (lf 7583637521) (lf 6420241649148895789096) (lf 7583637521) (lf 7583637521)) (node (lf 8929206032956583854226) (lf 891817740586237988) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863572) (lf 738665112927502344) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10537361547) (lf 981880387217866798) (lf 9002857882564526833714) (lf 10537361547)) (node (lf 8120639529) (lf 7896134299634698403884) (lf 8120639529) (lf 8120639529)) (node (lf 67626206978123) (lf 882803389875388466) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245789) (lf 936823496532164616) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15100813469) (lf 783712100156669968) (lf 9003002001051137835064) (lf 15100813469)) (node (lf 614467) (lf 8265069188806141919290) (lf 614467) (lf 614467)) (node (lf 1153045214564941984) (lf 909834889686761540) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391773) (lf 7748515297854340235284) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 846766897147379748) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 8043537106642709839900) (lf 108858899628102) (lf 6862972516324592599178)) (node (lf 131405666967751) (lf 105012488110088) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943791) (lf 6980100184) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 131954482479120) (lf 990883184466690086) (lf 10403094675)) (node (lf 3825623061) (lf 9150368779262130241576) (lf 3825623061) (lf 3825623061)) (node (lf 64327403610181) (lf 105014367191076) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880247) (lf 765686710691774472) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478164998020239958036) (lf 954870335869190202) (lf 936846586276347954) (lf 10478164998020239958036)) (node (lf 103916399648923) (lf 8265123224305089069100) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555816989) (lf 105015306715186) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 6789140490831622602772) (lf 1007711) (lf 1007711))) (node (node (lf 125905424130181) (lf 1008898681950502928) (lf 891816087292264508) (lf 125905424130181)) (node (lf 127008023109831) (lf 9298122896727891165262) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892547) (lf 122608700719172) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 936830092259754004) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3309933) (lf 7674755351953225105444) (lf 11208351879)) (node (lf 11611234469) (lf 8855220867485170778140) (lf 114356457766992) (lf 11611234469)) (node (lf 53331750412305) (lf 882786897200971796) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 134153237332072) (lf 1990771) (lf 1990771))) (node (node (lf 10537312389) (lf 1008913529384468508) (lf 9002857878166480322602) (lf 10537312389)) (node (lf 7852236821) (lf 9298113868637915480104) (lf 7852236821) (lf 7852236821)) (node (lf 121510330671253) (lf 105014501244966) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554745) (lf 7748461248061741924360) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270363) (lf 963886881576763476) (lf 846777892263657528) (lf 270363)) (node (lf 4094124061) (lf 9150422825756193669166) (lf 4094124061) (lf 4094124061)) (node (lf 121510733455517) (lf 122607895248952) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958079) (lf 6567806583544469602324) (lf 1958079) (lf 1958079))) (node (node (lf 127005875364007) (lf 837765192095219728) (lf 1098981670956761148) (lf 127005875364007)) (node (lf 7047159879) (lf 9150566961834990714964) (lf 7047159879) (lf 7047159879)) (node (lf 7852564517) (lf 108864469794886) (lf 7852564517) (lf 7852564517)) (node (lf 3440955) (lf 9003001981259928535060) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1400971) (lf 3539325) (lf 1098968476817227812) (lf 1400971)) (node (lf 385069) (lf 9150539909450900865052) (lf 120953259130968) (lf 385069)) (node (lf 102158438002440724053245970) (lf 105013293449236) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121131123) (lf 666607517547266056) (lf 8121131123) (lf 8121131123))) (node (node (lf 12416376969) (lf 1080958476085461027) (lf 93465736970282) (lf 12416376969)) (node (lf 101717107859607) (lf 7600842279266732589100) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 1004413778987139114) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980598971) (lf 7674728314962298044424) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564827) (lf 1135024766928781398) (lf 909828285704781880) (lf 1564827)) (node (lf 139100905906333) (lf 8855446057362144362542) (lf 139100905906333) (lf 139100905906333)) (node (lf 778331) (lf 105015977639996) (lf 778331) (lf 778331)) (node (lf 17249018097) (lf 7674674278363839266836) (lf 17249018097) (lf 17249018097))) (node (node (lf 3825541157) (lf 1008908577555300368) (lf 9002920942854914785348) (lf 3825541157)) (node (lf 12175328519692063694914) (lf 9298239994716249522262) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1108016365720617126) (lf 1099000918181838922) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375433) (lf 7305676355290286866468) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 548869) (lf 3293515) (lf 765702103854563364) (lf 548869)) (node (lf 57727112224777) (lf 981897974504865808) (lf 945863679793578052) (lf 57727112224777)) (node (lf 14698537163) (lf 9150666044325327929434) (lf 14698537163) (lf 14698537163)) (node (lf 108807751488355205487820840) (lf 114355585351760) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624500363) (lf 3473791) (lf 1098968476817358884) (lf 13624500363)) (node (lf 7583686697) (lf 9298122869240100470812) (lf 134148204101720) (lf 7583686697)) (node (lf 118211795902611) (lf 860278799299035172) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121131093) (lf 6125057697579801018376) (lf 8121131093) (lf 8121131093))) (node (node (lf 828750302433935496) (lf 1116999921515298860) (lf 7674674294856513683506) (lf 828750302433935496)) (node (lf 9076653869361651925142) (lf 8855220876281263800364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401685) (lf 93465468461098) (lf 5973401685) (lf 5973401685)) (node (lf 16846119099) (lf 882780301003620360) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564815) (lf 1117012567442522202) (lf 936849884811231288) (lf 1564815)) (node (lf 138551150084252) (lf 9298276001523035996206) (lf 138551150084252) (lf 138551150084252)) (node (lf 1827031) (lf 105015977771068) (lf 1827031) (lf 1827031)) (node (lf 3252619) (lf 9002839851673342902292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3490135) (lf 8117396144929766834212) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 1135026961187029008) (lf 7748569368537659473990) (lf 90068884478223274941366282)) (node (lf 1810629) (lf 882810539452432392) (lf 1810629) (lf 1810629)) (node (lf 13429788193594314358828) (lf 990907373118521426) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892706439) (lf 113260637044752) (lf 7305793449980110340134) (lf 13892706439)) (node (lf 102816619585683) (lf 7895981175048344272936) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610195) (lf 1004417077119418404) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147507) (lf 747672310840082440) (lf 8121147507) (lf 8121147507))) (node (node (lf 12550627467) (lf 1116988376039227438) (lf 8117450195821876772914) (lf 12550627467)) (node (lf 16711622825) (lf 9298086849239174463532) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 1004413779524010034) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975708) (lf 990866690986934280) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1351843) (lf 1080949679992307728) (lf 7453367414664683094076) (lf 1351843)) (node (lf 1728707) (lf 9298239979323086733370) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 945863680263340100) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 9002893894868871446548) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1613957) (lf 3514795) (lf 882795692824231972) (lf 1613957)) (node (lf 1417261) (lf 6420241642551826022428) (lf 936859779073704010) (lf 1417261)) (node (lf 131405532684431) (lf 1099000913752653832) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 134148203995224) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 138549404860432) (lf 9002812842170206535722) (lf 12013756563)) (node (lf 3422855189) (lf 8855274917277769089064) (lf 3422855189) (lf 3422855189)) (node (lf 64327672045589) (lf 1004400584578973734) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 7674647250169005228040) (lf 2039929) (lf 2039929))) (node (node (lf 14832345243) (lf 1116999922454822970) (lf 990889781536456754) (lf 14832345243)) (node (lf 138001260109979) (lf 9298167914032467279916) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555767837) (lf 860290895269298232) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105583) (lf 7748371182666264117268) (lf 2105583) (lf 2105583))) (node (node (lf 1026915284114751620) (lf 819749693805658128) (lf 9002920938456868274236) (lf 1026915284114751620)) (node (lf 963883583311200390) (lf 9150593980134220103758) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990819) (lf 909835982755938374) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 945837291514511380) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7748569349845961801764) (lf 7305658333200028598407)) (node (lf 3154468903) (lf 7896026204447548293148) (lf 114356457898064) (lf 3154468903)) (node (lf 62128917192721) (lf 945860935041040404) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846332147) (lf 134155384815724) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237139) (lf 954870334661230632) (lf 882798992701292586) (lf 1237139)) (node (lf 1499191) (lf 8855419032465845207080) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 105014501376038) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905708437688) (lf 9002839845076273135624) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 221199) (lf 1080980466318344227) (lf 7748515317645549535288) (lf 221199)) (node (lf 499741) (lf 8265096203806836424750) (lf 499741) (lf 499741)) (node (lf 139103322218709) (lf 105015709368376) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067553) (lf 6789203541226405904404) (lf 8658067553) (lf 8658067553))) (node (node (lf 8486322024707295297670) (lf 1008901980485435408) (lf 1098981670956892220) (lf 8486322024707295297670)) (node (lf 5436383241) (lf 9150666041026793046100) (lf 5436383241) (lf 5436383241)) (node (lf 134155788124324) (lf 1099000917913403462) (lf 134155788124324) (lf 134155788124324)) (node (lf 3440961) (lf 6936723459416915230756) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 7231925407792333471780) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 981901273039798288) (lf 9002956971651933814852) (lf 57728185999369)) (node (lf 129207314800843) (lf 9298240000213807661152) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960523) (lf 114362027933776) (lf 7449960523) (lf 7449960523))) (node (node (lf 11611119749) (lf 138551552344099) (lf 6936804525309719674918) (lf 11611119749)) (node (lf 368681) (lf 9298140883638609985564) (lf 134148204101736) (lf 368681)) (node (lf 133605361377491) (lf 1004400584444756004) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 6936714436824497684488) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101165808402568) (lf 837765199141748782) (lf 9002839868166017318962) (lf 101165808402568)) (node (lf 466999) (lf 8043600165833586163756) (lf 466999) (lf 466999)) (node (lf 8120901719) (lf 1099000916034355242) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366109) (lf 8117459179931387346952) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2214830097) (lf 1117015865977405536) (lf 9002956965054864048184) (lf 2214830097)) (node (lf 499769) (lf 9150539923744552026166) (lf 499769) (lf 499769)) (node (lf 106390194929471084095537232) (lf 103361341546556) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3375377) (lf 8117414150532183326740) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 7231970443788607258660) (lf 1409359877)) (node (lf 129204361732267) (lf 1117024657037197328) (lf 9002947965552190685254) (lf 129204361732267)) (node (lf 61028331806795) (lf 891787499385962504) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449927759) (lf 122609640243282) (lf 7449927759) (lf 7449927759))) (node (node (lf 10035389081661512728584) (lf 117658683621392) (lf 891803991590617126) (lf 10035389081661512728584)) (node (lf 837769598262853778) (lf 9150359772062875484200) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995624981) (lf 90166329540644) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798679) (lf 9002758780282980319240) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286173) (lf 954870335600754742) (lf 891810588660383794) (lf 1286173)) (node (lf 32439015923739) (lf 8855392013067104190508) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191345281055680184474) (lf 105015306551346) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548161054572732) (lf 990866691792273416) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1351717) (lf 783718697226534928) (lf 8117450201319434911804) (lf 1351717)) (node (lf 14295801989) (lf 8855392031758801862734) (lf 14295801989) (lf 14295801989)) (node (lf 1892581) (lf 990899676537126980) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 891794097059708948) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3260771) (lf 9002893903664964468772) (lf 1105927)) (node (lf 59926403964965) (lf 8043555121041219354652) (lf 111057654448202) (lf 59926403964965)) (node (lf 8781650092566125265038) (lf 860280997248581652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584161873) (lf 120953527591004) (lf 7584161873) (lf 7584161873))) (node (node (lf 1220629) (lf 783715955829489692) (lf 828755797172748330) (lf 1220629)) (node (lf 4094107669) (lf 8855364989270316662824) (lf 4094107669) (lf 4094107669)) (node (lf 121510330785989) (lf 1004406082137194534) (lf 121510330785989) (lf 121510330785989)) (node (lf 66527500640313) (lf 801715507710803976) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12684894365) (lf 981897981551394894) (lf 1098976173398786098) (lf 12684894365)) (node (lf 9224227824150619963546) (lf 7822239238048180518958) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492374438441811996) (lf 1004410481391730744) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2056431) (lf 738671709997269012) (lf 2056431) (lf 2056431))) (node (node (lf 100617059377319) (lf 963864884028997648) (lf 936852083834486844) (lf 100617059377319)) (node (lf 5436399685) (lf 8043744303011894837332) (lf 5436399685) (lf 5436399685)) (node (lf 7852597349) (lf 1004417079401119814) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 9002956945263654748180) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11342520453) (lf 3539321) (lf 936838889694953508) (lf 11342520453)) (node (lf 131403384971407) (lf 8855274910680699322396) (lf 115455700959314) (lf 131403384971407)) (node (lf 16175079633) (lf 122605479329812) (lf 16175079633) (lf 16175079633)) (node (lf 16577880243) (lf 6567707497755597504520) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 1116999921246863400) (lf 936842186887659562) (lf 12282159251)) (node (lf 11437233557518980268054) (lf 9150593959243499175976) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 48934106587207) (lf 1099000915765919782) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615731) (lf 7674692286165279014920) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319067) (lf 1135023667417153620) (lf 882806689282687032) (lf 1319067)) (node (lf 8389107741) (lf 8265105211006091182126) (lf 8389107741) (lf 8389107741)) (node (lf 139103322218653) (lf 882810542942093372) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056889) (lf 7674647256766074994708) (lf 1056889) (lf 1056889))) (node (node (lf 22542605918217) (lf 954863182198259728) (lf 8117459212916736180292) (lf 22542605918217)) (node (lf 7047159889) (lf 8855419057754612645974) (lf 7047159889) (lf 7047159889)) (node (lf 7047274535) (lf 111057050468426) (lf 7047274535) (lf 7047274535)) (node (lf 3178821) (lf 747687704002871332) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 8117369123332002562084) (lf 1335429)) (node (lf 101716168319113) (lf 1135023662652096528) (lf 1098986069003272260) (lf 101716168319113)) (node (lf 14832771275) (lf 860268901815189512) (lf 14832771275) (lf 14832771275)) (node (lf 16846250187) (lf 114356457824336) (lf 16846250187) (lf 16846250187))) (node (node (lf 94568470102148) (lf 94568939094032) (lf 828753597881057318) (lf 94568470102148)) (node (lf 7583670289) (lf 9150666010240467468316) (lf 7583670289) (lf 7583670289)) (node (lf 8929206034056162730178) (lf 882810541331480612) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664461525) (lf 738665111585325064) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6107144219) (lf 954870335063883822) (lf 8117414167024857743410) (lf 6107144219)) (node (lf 66524279136297) (lf 8855274919476792344620) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120967257) (lf 846774592856358962) (lf 8120967257) (lf 8120967257)) (node (lf 114852675792889672658288700) (lf 936823495189987336) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509830161) (lf 1135043458626453624) (lf 1098979471933505592) (lf 6509830161)) (node (lf 1597507) (lf 9150548930943806783542) (lf 1597507) (lf 1597507)) (node (lf 106390194929471083827036192) (lf 891820491177246788) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3277077) (lf 7305793440084505690132) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3277149) (lf 846766895805202468) (lf 4630683653)) (node (lf 102816082649227) (lf 6420223628153316507676) (lf 9002956972751445442630) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 74773166751752) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 120952655151192) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570224147) (lf 123156241842192) (lf 936839989206581286) (lf 5570224147)) (node (lf 8929061901273685835922) (lf 7895990182247599030312) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076869) (lf 105014367158308) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130775) (lf 7305676339897124077576) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280084) (lf 1080963977066709046) (lf 936846584934170674) (lf 85837127663781805736280084)) (node (lf 11585104750433446281242) (lf 8265105209906579554348) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1810525) (lf 105015306682418) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 1098953083654602760) (lf 1056863) (lf 1056863))) (node (node (lf 88255274378863047984037892) (lf 954855485616750608) (lf 7674737350748855124028) (lf 88255274378863047984037892)) (node (lf 5839118407) (lf 8265105228598277226574) (lf 5839118407) (lf 5839118407)) (node (lf 1876131) (lf 122608700686404) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 909808494495481876) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3178861) (lf 891802893152731172) (lf 10134560903)) (node (lf 7315365933) (lf 9297933718055750565916) (lf 9002956978249003581520) (lf 7315365933)) (node (lf 7583965263) (lf 846758100181942292) (lf 7583965263) (lf 7583965263)) (node (lf 140753663541456) (lf 12818677864) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10182981046450943836164) (lf 954870333855924252) (lf 8117414162626811232298) (lf 10182981046450943836164)) (node (lf 7852204053) (lf 8265096200508301541416) (lf 7852204053) (lf 7852204053)) (node (lf 117112149942421) (lf 909832139229970470) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643491687329514818043960) (lf 7305739390291907379208) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 121508719730837) (lf 1080977173353726030) (lf 846777890921480248) (lf 121508719730837)) (node (lf 4094124077) (lf 8043618181331607306286) (lf 4094124077) (lf 4094124077)) (node (lf 123709890977949) (lf 1004418177973239864) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023647) (lf 7674593213570546450452) (lf 2023647) (lf 2023647))) (node (node (lf 127005875314855) (lf 1116987273641295888) (lf 990895278289256508) (lf 127005875314855)) (node (lf 5973352519) (lf 9298122900026426048596) (lf 5973352519) (lf 5973352519)) (node (lf 7315693637) (lf 122608834773062) (lf 7315693637) (lf 7315693637)) (node (lf 3522871) (lf 1098959680724205588) (lf 3522871) (lf 3522871)))) (node (node (node (lf 5033517067) (lf 3416479) (lf 990882084149723172) (lf 5033517067)) (node (lf 1071961176664260750) (lf 8043735265026314502172) (lf 9003002015344788996178) (lf 1071961176664260750)) (node (lf 63228026200147) (lf 105013293416468) (lf 63228026200147) (lf 63228026200147)) (node (lf 9224480056519836713138) (lf 7453151213295266594824) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 981891932693938220) (lf 93465468403754) (lf 14429905047)) (node (lf 101717107957927) (lf 9298275998224501112872) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 882798991828877354) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 846751503984590856) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826977) (lf 1080981569252753494) (lf 8117459206319666413624) (lf 1826977)) (node (lf 103916399599773) (lf 8855419035764380090414) (lf 103916399599773) (lf 103916399599773)) (node (lf 9298167940976811344028) (lf 1004413780195098684) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249050873) (lf 9002812830075578630164) (lf 17249050873) (lf 17249050873))) (node (node (lf 7046766631) (lf 1116992771199516688) (lf 909834882774548548) (lf 7046766631)) (node (lf 12101532535098593296392) (lf 9150593984532266614870) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16577781959) (lf 122609103339594) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 6567806592340562624548) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 6936804524210208047140) (lf 1335431)) (node (lf 101166412513416) (lf 1117010363385823248) (lf 107759388131396) (lf 101166412513416)) (node (lf 1810635) (lf 860278797419986952) (lf 1810635) (lf 1810635)) (node (lf 110016824881924623630630956) (lf 1099000918584492112) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5301985295) (lf 100066497314832) (lf 846767995316830246) (lf 5301985295)) (node (lf 925713) (lf 6715389554328785485864) (lf 925713) (lf 925713)) (node (lf 8929206034056095482002) (lf 1004411579561197604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498644) (lf 9002749773083725561864) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12550643867) (lf 1008901984982138926) (lf 7305793456577180106802) (lf 12550643867)) (node (lf 8120639529) (lf 8043708252224643252268) (lf 8120639529) (lf 8120639529)) (node (lf 51133398212635) (lf 1004410480989077554) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245757) (lf 9002947931467330224136) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1843361) (lf 927827290380009488) (lf 101162318364728) (lf 1843361)) (node (lf 680003) (lf 8855392020763685584954) (lf 680003) (lf 680003)) (node (lf 9445746397716005126304) (lf 909834883244310596) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440925) (lf 882786896731209748) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 9002857874867945439268) (lf 11074084997)) (node (lf 8633913991695816810658) (lf 8264898035527627112476) (lf 1098987168514900038) (lf 8633913991695816810658)) (node (lf 114912858267791) (lf 74773770788872) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 14966128728) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 136347495194640) (lf 91266713714726) (lf 12013707411)) (node (lf 7852204083) (lf 9297942731852075089960) (lf 7852204083) (lf 7852204083)) (node (lf 48933972254741) (lf 1098983323445657636) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 6789203534629336137736) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361557) (lf 963877535123947578) (lf 9002947954557074407474) (lf 10537361557)) (node (lf 138001394393267) (lf 8855419034664868462636) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605909) (lf 97863783407666) (lf 68725718605909) (lf 68725718605909)) (node (lf 974943) (lf 6936714443421567451156) (lf 974943) (lf 974943))) (node (node (lf 125905692565637) (lf 1080956277062172688) (lf 891816087560699964) (lf 125905692565637)) (node (lf 118211393151111) (lf 8265123242996786741326) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892515) (lf 1098986074036666436) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 8117504222524730900500) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355835527) (lf 3342701) (lf 909817290588504100) (lf 13355835527)) (node (lf 12684992683) (lf 9150368772665060474908) (lf 1098992666073038928) (lf 12684992683)) (node (lf 62127843434513) (lf 1004410478975811604) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 134148204068959) (lf 7852679251) (lf 7852679251))) (node (node (lf 14295474325) (lf 1080971123422527516) (lf 7305793452179133595690) (lf 14295474325)) (node (lf 7852040213) (lf 8265105207707556298792) (lf 7852040213) (lf 7852040213)) (node (lf 134705007206549) (lf 91265841168422) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303956283577) (lf 828737104132898824) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270359) (lf 981901277938794580) (lf 9002857885863061717048) (lf 270359)) (node (lf 8389107771) (lf 7822347324439237607470) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 1004423675531460664) (lf 16980353243) (lf 16980353243)) (node (lf 1827007) (lf 7231889370199221420052) (lf 1827007) (lf 1827007))) (node (node (lf 6715398561535624495238) (lf 927837185984806928) (lf 990895279094595644) (lf 6715398561535624495238)) (node (lf 5973270537) (lf 9298140914424935563348) (lf 5973270537) (lf 5973270537)) (node (lf 6778560549) (lf 108858631249990) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 81371109064724) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1663115) (lf 3359103) (lf 990882084955062308) (lf 1663115)) (node (lf 3154485265) (lf 9298113862040845713436) (lf 120953527566424) (lf 3154485265)) (node (lf 102158438020455122562727954) (lf 81371108990996) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867109) (lf 8117233999950018412552) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10805747849) (lf 1080958479508570156) (lf 1098971775352274986) (lf 10805747849)) (node (lf 135802102669479) (lf 7822203208151649861676) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 1004417077522071594) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315739) (lf 7748515291257270468616) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826971) (lf 1008926174237950042) (lf 909828286778523704) (lf 1826971)) (node (lf 103916332482716) (lf 9150593962542034059310) (lf 103916332482716) (lf 103916332482716)) (node (lf 778327) (lf 103360469073980) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 7748461254658811691028) (lf 17249018081) (lf 17249018081))) (node (node (lf 2751766537) (lf 1080966172666970128) (lf 936856480538820676) (lf 2751766537)) (node (lf 12175256455500754599946) (lf 9298276023513268551766) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121098345) (lf 945870283775557712) (lf 8121098345) (lf 8121098345)) (node (lf 3457353) (lf 7674611236765148987428) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p38546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62a3e3c8810f8d04d62bd8595026a4cae41f932990ee1e72991c0ed021d1bde37c86f70b91070e0d381c283c706a40f152bd83524af2226c58901521132990c7e9108b211c422531b808602ec01553078dea046419b485b8c661d823c6c5830ad216723c3c67501960aca3c1c6650b921ad434f46eb8b5a4c6c312461f8c72195a027d193009e3b7c3759025040e1e0c991917d0b964654305825525521ecc3c3885b0f1a192c30f478da64246543c69307232d4c8699086eb809e3b7c2f2931e8dcf1bac3a286e68f0700cc018878322d14c9e3bc8726a6474c8c20e9168a64b20043d95323809e0fb476f53218f1a179a98fc3ed22d14c163c3885b0c41013e027919480e7080412492a8809f013c98290250bca01ca98cc5b50b5e0f22982c04f0f1a06bc2f3930526314c762d6931b90ae21c442553058c164c1298cc04f00fe45f298ac20120494c1e3878427232121ce32487898c161882027c789204a1e348cb804f007a0b7c7c0404f8f124094027878d232e16dc2da802b05be0b244398f808f13013c3c691970b6e16d401f919500561e2432582470bca45a48ca85cb04c209748ab90cd0e22183430f885b0f0e1fcc1cc92fb1f020b14439c0bf22111e5e0cd810a8f13013c2db85b5007e00ac2f291690b5e35646ae83e507a6460c8ba83c90796025c21f92c502364c1a0dbc7f50f121e5c06b404f802206dc98c9157009e17948b480371f0209840a98096809f4c648ab85b70b6235646ae804f219a097c98a8242809f06dc8128059212607c48ca81a300b645d42f6804f04ce21cc97353198f1a465c98c82db20494c6602d91750bca4c5a0e6c097027e05240c541b780b2424c02d9175039a06dc98bc3d322d14c5602b805500221ee41a0818aa6274b3442b530f8fe62006432885a8f73053c04b41b783461e348cb85cb0b6e16c42f29025232a07c40db8247049e096416493152199073602d917507a645a40e687838bca4092330c267219907368ca805b22ea17b402c90930f5e1e0c3dc804f034607c40e682e7035e212c1cd878d0b96179c1ec91830cc216b4305841522f9198600e91970b6e16cc33082b322111e3698985e3204a17848b48039073206848ca85cb0b6e16d42d885af07ca0f4c1f6930f230645d476f8f8100b60f24215843b22fa1e3440090cd040206dc1238259058e4c56121915706764422400c60b00ee093c20092a91002180c3c188570c414c4e2f0807380e645a2988c20125511e363c68f81261f17848b491930b6e16d42d78d591aba0f941e983ed230645d476f805b079200f421f802b01fe02ea3c6c7b50f1a1fdc2f190250bc245a401c83992326172c1d584c507ca46442129182a60f066c0c5414d8d8603dc183407380e64c3c8be4073a3264c1c0a687ef0f0620041cc85af00e6009400d83d322ea0f2421584010c164652983cd591aba00dc0198f811dbe4bfe03d92fe829b0e642e585af00e6009400d814d232e178c8ca9193204a182c1e9930722ea0f24215840110021e0c3d788572552180c310414d8732172c1d584a125f6130c2588f812322462c98880250b66008c24e8129093616bc00d80131ab235741e484f90146062c0a680e2a61f4c3c988d17507a6464a987c5af004a006c1e4843b261b460c985c3e523254c2640088710fdd4c168ca85e5204a4c1c8c985cb0b5e01cc1ce842323061924982862125a61002983c24f00fa4332982c025003610ac21683c922e94c0e3258620a603200443887aea5ff01e497ec0ff01f2062a97dc5db006e13241d552f98ce61c1c15a52f78d8603dc27f52f588d64bce31b8656a5e318e413c52ef8df614c2976c07d012d16862c185a08c4f16dc2da813f02924b42311c6270b4a188a975c1010cb703ec0c546558caa1d1c32d52e98c16189205dc0bd0176062a973c24d25bd4b960d3821103811136321844ca5b30e3413b47318b12190c228472f8e5e1d0c39852b5835a4ad2003c00700064b62971c58908994b46960818a8f7f4b443df400590e22002000c005000217bc0e552e190e21efa96fc0050006183411352dd8e22189242ac0ed0315205e3c488168f0b1e1442a52db8bca4b2296cc60b08014b5e401886510294b562008807900e1f0a969c80125a321c442b4873a59e072a3ddc8730f7509ce1c68272900f1e3440352cf8f7621cc3e052cd90e21ee2965c3a107654b260d381c6a58f210c3c9c8630f254b1607880f500554b0e07980ef00554b0607480e700554afe37d81210a614af603281e48d4702fc159469d8d4616cc34e4ac586360c3c18c8ac4a57706a4135823ca5734ae425184b722cd4ae68b484ab23154ade327864d233d4ad605f866b05654ace0cd80eb021d4ac695892b3220e0b148c452b385a20ae489f52b1a226455415f91d0a55f0f4c1f683e91e194ab61f791b0a55306840db52a5835216ec15481e6a53f4aa4952929f207e0aec88e52a9a5520b4415c82cd20394aae3a58743023e0d3294fc2bf05aa4032492d29f124a0a2445e52a5a54a4aa695482c505b6402a954d02d0582443a953c28b053e2772952d01f22020b248af52a38c9a193c8f252a18c9a193c8a5529f85160a7c44e529d8e961d2494dc05d00c2062a94cc28b053e27aa94bc7490e8604ac2985295864203ac08652938086038a948c1990729) (ReplayFast.packedGroup 6 0x4dd243ac38d26d904d60c9813490e306a49e2486ba7724e7a432c76d2689216e2be93ac8df31be442d486380ee4b52423c38d26f920ee1cc9354905f184499e47b980761ee23f6c03b00e101ce2e98072844b06941124229834a08a2113c1a5044d10161ce84048b2b15ec2ca41cb8346072a200c39d08010eae1cc83aa88fb0e7c23e43bb87360eea23cc39f08f112061cf848088f70e7c23d45258afa149221bc581086d1fae3f687ea8faf1fb43eb416d908e05b23d1c8470f45204642388108fc3211c4174795908e1e523dbc7e10f6d003e41d800e907320ec41c481990762062407c863101d1ffe43187fe903b21ac40e47cd90d61f32411c86b1045218643b8874905b21dc416481b90ee206a3edc8770fb51f2e43b87ca909f2204427478b91021e2a415c8811055207e440881e9017220440547d991021f623e7c8810f9d20de4308836906b219441a480390ca200a3e4c8650f91212e438884a902721c44094741910e1d02441c88b0e8121fe441874090a722243a04851910a1d02427c87f0e8116b642785ac909b21342d6484b909616b23d6c8530b591eae42885ac82db1eb40b647a78f5605b23c5c7a702d9003e3c5800e8f3b064c2bd8595107e21dc3ce8115026e21d43798717107a22043ec82cb066d148e2be852289e315fc27844f58afe13d2279c57f09e510d62c084348873160421c43ff873a0ffa201c39d08050ff61ce83fc88ff0e7c23f45938af6164a2c7c57b0b1d16462bd8590a77706649dd5045871241121d9c3a107654bbe2c292eea70b1d3c9c2538383524e0a9b1c58726c53d2e1c48f4aa7130e9c9c453338bf64cca9a5c1a726954d360d3934ca6b718449ad53378cea4cda97dc39925f51e360ce878ca633016c98c52f9835a4be2978c38d25e14afe2b192bea5cb01249724275871a09d213dc38d04f507160d381c48383069c0e044518b12114211ec1ab047909060d58240847f06ac11f452d8b0a14b2209c3a508251a8e0d686a28897162422544498b121122227c589089d0c161c5830486130e2c184430b87160c2a24bc3a7092d0d461c4835086970e241a5434987120d220f2c1a903c907860d481e083cf06a40f342438356090a95dc08125750abe0d682ae856706b4159449f874e127a24cc3a70931077e0d481de87970e8c1e545038b0e140a280c5870a0113fe2c384fe86070e2c181430787160c1a15bc1ad056d0ac60d682b0856b06b415a4245835609121e6c3a307990f261d183c8878b0e8c1e243c787460f1a24ec3a7093913ee2c384fa89fb161c27e459d8b06167229ac5850a6914c62c285308a5f161429745338b0a14ca2cdc5830b3516662c185988b3f160c2cf53c187464f029dec32527794e061d39380a6e306ac9b853d38bc64cea9a8c1a726a14bde2c392f68f0f06b43c3414d8716053213bc1df03ca17d413b53d18182038a3d4c7a902d94f3e2dd869aa79b1f54413c847104d1f4e43587d2a79701740c553c98c72194a9e3c1df03c200442d781c4a78b01749df81e2a7871d84138818aa78301942fd83cca77f0294050802aa77b0e2c35c80eb060d4eee2bd87750b254ee69dc84a7098212f47ce53b9a77212d42588f9ea7733f1c264920689370e9c24d53b783220d6408a8136a76b12d490453b3899212d490548218eda15fc9d68475105620b44408877107a20849a2815f09e14e863b685130a8e4e849d8c193109204dc3d2c7ed0f494ebe9d789ad052a26fa9d7c293053e2ab29d6c1190dea11d429150458dfa0d2a7a3cf47208a3d0425790488b2f15ec2cb43b380820eca9d5d2131fa6131493e53a98c6a18cc2e453a7871603ac18153a5823600aa9d1c84110d321ac43453a18af6064c2a38592a69317949a4539f9f4e485c254920ea73b3f7490e84b324ed4e6e3a2874d0e4d126e33a849aa7330e9c1d084e8a72f1de439453959f2a475425991b48937032c24d53938ef2216c9bf85c8869b0e241a6539182de05e408347c58fc21f129c7c177030a041a9c6d37b2717066c0bc815aa713030424e5387a70e12ac2519046a70f41cc25b9044a70b1d1c396538380b207929c0c5850b0e125a9bfc5f90bea1d829bec22b06954dee0cd8106a0eb0e9c060849a9e971bf41a64f47a0ea3d1c2558f4aa0eb13142599074a6f318340d282510dd5216e3bc885aa6ef0e9c24d537581d60c228fed1f523fa10b4902434f87120d3a9b9c3890dfa0d3a9b8c619010e090a9b7c7650d061c5a13cc38d04f1071e0d385e3038d4db613a936b8c8218f42e45369a6d2484c1f091eca6d30fb41ea923aa6cf1d343a186e8a6cb3ab40fb8f32a6c703b427f53618712199c3358350a5ab0e7430892d526b54d7e0b7817902114d761c486670cd60d2a9adc1a500ee08a29acc1a704c24d2a9abc69d0cd213929aac5d707551fde41d87f6a6a705bc0bc810ea6a3179402681c4a69f178c34d534d808a07029a5c045038d1e663f08798a69301340e14f239e463cc42588f02a57b17ec95e534781aa04da9a2c5130b254d0e3b48394a5bb175496e53418dee1ddc3b0533f874616242c383cca67b01dc113533b834e01240e253398bba17649114111a09a1754827410d821a05c408853378196127a99ac3a300be02a41e6533385ee4af2998c02b25860aac183532f8b0e4b14996c02b0236)) (q (ReplayFast.packedGroup 6 0xb7c676555787120e2c15882af0b6600540e2555589c2554e02592caaaa317841d9554f8e961d64374554d8cd24e22aa5c18302ea042aaa4c74b0eb21b8aaa2c74b0eb21b82a9fc74b07161d64a9f8cc52a92321caa28ced057e33243708328aa9354fcaa3ccc505760b1c6648c4d0206337460f83f519cd55160c1817527a6178c0e2803f0211550e01f95418bc60712a9fc38907160ac415794b70b6619ac00a8c4d038a33b416f8c86aa7b0e2c1c6953b80b2077aa90c46d2a4154e61b49342aa6f1bcc427553586b6039435882a5061e0bcc9a187cf0fc554ce2dd83c92a5954c60d581a904e954bea97846308aa2812a97ca1b08b22edaa96c4930a0554ae3be86528cdf19cc33755298d5a0a9418882f0aa4f3df48c482df2045523e01593bf291d5496347869726d5548e96c8279045e074c2e455218f021682a8fc1790a69516604f9458aa3b03b4084551b8e8a1d5432954bd8a761bc43b38193288a0dcca574825832e0274a5e85968e6b0274412881f101e20f421c873529fd546609587070a61545e3bb86930dc952c63b394b0aa2b1dfc37255138ad254463bf9504a803067c3bd9400aa1f04543798336aa1b0de49b9550b8ad61dec1bc872caa131b0418555078ece14ec2ca5505833a1672a81c77f292954063ba94fea53b1d1c94e8278a9ff065c2318596a9fb1ac407282f4a9f70dd41b18b16a9f3152409c54f78a922b72a7ad39f0e3553cea79820d03fe40a2a79cee304023a3298dc07d03564c6aa78c5430a822f92a77d4ef233e1b3494754ef8d921b3c8d154d7822a0d8c37994d6949f293c5a0853d14ad293e29d8549149d2ffe28b850b17e214ec5ff54ed81ee140aa75c6ab0da953a606480c50315539e1c4811f0315539608f834e9797539422c84651795539651784571419538e3a18656a9c3037c08454dda9ba537e6068a2f08ba2f2aa6ed4dd08ce117c5e354dd9456116c50654db8c8602a422754a781ca529aa6cd4b7253d51861bd9460a9af1f6419c54d58aea1cb2a69c11f1e9527de18789f6a9a319ac34f47d5822e15049a3416d81ca1ac40b687d505e5533e05281db04f1533606d80e100554a5e3a19296a99700ec04b54c9890613faa60d4c1024a0abaa54c6432951531e13994c583020c2aa60c78729820ac2a61c5b326b11c663788718a92f525c09b54c18ce614c2a5fc0ef060552f621b94bb901e210aa5cc3030d7a0ad2a5bc0bf055d52d607b8500a96703b428054b18b2652be9cf871691071f5c4414b63813a026c5b154ada77e09e2206c40d09061d3429854ab874e0e9429754a9815209e29a2c0e901ce02449a254a78d620bca206c4830a5e13fc20692c4a94b11349b893daa94710340948532a6fb4df4087810d01c24b029bec06d00de4b049be802aa943101ca505431a8622032a50c7430e8e527e299949d82f64b8aa4dc7450e8e522aa4cc7a50271525e3d187dea92b15942ce549380864bb2a48c043012d5036a0681388f3b15243ce548f845a4b62a46c17b0a6550fe0e7827504e61d54a1f548b839e09e4a1fc18106114a5e095943f252d522624192f6a90f17ec03283caa7b702a49ed548588a61952a41c70504660d3aa2bc38928ad520601e936d005551fe8ee8f8d099246b2a3ed39f0b254fe637d93f8a8f703ac085547989c24b2aa3bc5b10b821a7aa3ac5b10481519e1189466a8e7208c4205471905a20faa37c1390f461fa2a36c74f282151ae40f883d0b2d51a60ed9467854e00aaa32c0590055518e08d811d0055518608f9372a8bf1d143a6872ca8bb1de4329545b8d761d82a2cc631086d515e380834d0cdf19bc3b054558092071aa29c049259151463f488450b2d513e382834ea89b120c298874d09fd512e115941102f64dcaa24c11506b204e2a23c18f288a4fae1b193eaa88b15243b38594a8871d3c1a754418a6a50fe3c3834ca87b178496548558b0e2152a1dc781272550e643087e48fff1ffc421543781ba03640155435891600aaa19c81110a550c641184f2a85f04849fc542d89064d8aa15c78510b150a613982790c7a090aa13c181020d5096237861ea8071de4a01542388de1662a10d2c30611507e04f8438a83b1c1c29a541b8a160edca0cc6b101ca13ca9f5c1150a92064c9f55417a65204e2a0ac0eb060d504e2378654855b1c0409182ad06a1504611592d8a81f1e1c1a8540d90561e6aa05c12b0a651e963d2887c8a4b0464292540982e6501e0c08108a80b01640f1540388de15ac2cc54018ad6167a9c9c19d27254ffe0908532a7fb045c2a193fb8de214929fcc4070a654fde9928624a7eb101c22653f382561c1c29953f18f2a1fa29f7c03f03894fb634b8726a7d74cac09c53e9821a03ac19453e7a64216529f2c62b076e10e29f1c3b707ed4f869b68070a7bf045c37884750a454f7631c92d8a7b7190c96c53d9833e16729ebc26126994f560fb8e9a8f431e4c3d053c5902e1fd29e1c6f10a454eb60c0810ea73f218441f53938ada167a3e2c7f70f551eb63e287aca6fb036c0855375909e20f29b6c05500ae062a9aac16d10a54d16045802aa67b00fc0e053318ece15242c952d58c7209d2445c0cb0cea0ad2444c011003a038a443c1a9272522161c693c2839b010c0e6488187164cc2313c0430c4d09de0d4827690431aac41048778716) (q (ReplayFast.packedGroup 6 0x364c1c78d6b042e31141f68e5c983f309c1c58389056216cc60f82d726b20b4462a4c1f87120e2c15782b10b6617041c68023048a307c6298c27005a1d4c3ae874b184a313c9ac872918aa31dc329871104ce192c5c24c2587120e2c15885b32aae30949ac82dd1add30969ac82dd1a8e085c61283ed1b0d307e6dc8c1f1886359a66cc25d190d310e1c4838b056216cc9ac838f1b19307eaab821718860fb472b45dda59a072a039c0730bb617546dc407387120e2c61685d71992398a017c2a3005e177c2ee9568805f01cc613802f183e0b7c6298e5c999b18343104c6787564c3c3104c1f87120e2c1588cc518ce314c64184b10b82307c6278039005a07ac1248c9c996f1fdc97d4c9d87364aa2629c38907163322616c2a32ad1309e1c4838b296d307e1c4838d2acd01ce1c4838b296e00bc03983e918d501ce0178039198a0e241c5838d05be0abc15880230b8219ac1228d0d1c6212cc039839b999a1ed2017c2a307120e2ca5b956905be316a016cc1f2ada00b465b8c1f19d2348401783d31a3500be616802d184e0e6c64e8cb70ba600bc20a92a91a7a34943d9864b0c164c12616c39b005a327401c84231a350e6e0168c1f19d20e6cab68d20982f4c94310439b996e0f6460f802d2ada34a2016cc9d196e174c0d0802d182e00bc0238423083a109c616839b0bda309c95487af0f66200462983d91bd2382c30592e910961c3c3318e1b1bfe178426a92ca98a732dc6168c1708463362616cc17083a108c017802d193a32dc2e98c1f19d2378c6e58dc50c92182c310885f0f6e4aa40f482072a7a30b2613ccb70402327260bc02d193a32dc2e98c1f182e314c67d8c272a7a07a495487b31002342267dccb7183e33a46cb4c53982e00b464e8cb70ba6314c9888c9d196e174c60f8ce90f6620041f283d31b961064ac1930298a732dc60f8ce907a6378a60bcc9d196e307c6748247047e305c12483d319f5305e60f957f193900be64e825518a500b664e8031007200b40d782bb0592305c0178c272ab6311260bcc9d183e1d2c1c58759071a0164ab781e71a96305c6b585af0b761384374869e9a13327465b85d31b724c0c306860b1b3933661ec8e14996f307c65b956f1ac2327415d8cd8996f30f465b8c1f19d2377461e842307b6383a65bcd091b65328e0ff92a8993b307cab09579193a32f4651957b1b65328e60f95770eba1d2c21186511c2a395c621864f015a344264ed5792ac237ccab08c1f19d232dc64e8c9708460f646514df3983e55dcac38db32afa10746f95587983e55dc3ae874b0ca633a43258d112af6108cac38dcb015a30b2abec75d183e33a40c383f908a21d2c3298db31bba30f42118e0f0c9a10b40568a0a9a2308441c589f52ada55f41878d10ab0f0f841ee8c34aaf3307cabc8cb719d23274a9e83e118354f1e0d493c69b2f0f846cb5579983e06a41c6838b278d558660f8ce92ac255dc65b83d31939558660f8ce91a1255e461e4d09983e33a41f683d51bb9314e60f8247047e09246844c17aada305c62982c71a21305e1699560805f00d40178c16ab0b1c3c97455838c163712ac0c5c1048955fe1238249047e33d2ab0c2bb2ada31426ceccf52ac236723d6c6110f5a4d6aabec389071627fc15289f4aaf733a46cb957707c2309aabcc3d307da30b266cd56d1a6d08fe1c4838b071a08fc66c823caaef084ca9e557585122a72ab9c5c10d3555c633480c109b24ddaab7c2152a7955b61c4838b071a0ac415785bb2ad700740f3556987120e2c6df8cc91a35559e03e8244aac30e241c68619010e0912aacc6110801551e108933a805f00c40178c48aa7f133c2ce4ce987160e34673c5fb00ca079a66cc5b90036079a66bc05b0795334603b8611080533363fb83aa998b0e241c58cc3819619d415b4c8787120e34ab04c4d809a17949654c1f99a2091c60f80032a8e321c1c4838b04ba09846748cc3199a183466c8c4d296e3314196822925c2339c42b8cdc99a3307c0169547190e0e241c592c90b66178c2f282b119a2331401b8cd7189a338e0a9837e983f307c6268ce319b23332671d547190e338c3a983890e9609849ac837f0bc633b60ac872699c7551c643838904c20e0266ec5cd260533661c4838b05ba0b0c6768cc5199319ac1584c1f983e33b41c58389296e33146648cd90712551c643826106fd336660f838b071252dc66287530e96336466b81570e4e0e0266cc38b071252dc6628c1f2a7e551c64381bb26b2335e6768cc9858a333260fd547190e01242f192c91992025460f4cc999d2551c64385e309421384668883b0fde1fcc970880126b2332260fd53f183e0c9caa74c1faa8e321c02480e30046178c964838b071252dc662838d0d3a1a7c2e082451986335c60f8ce70766337266bd547190e33a43a983890eba1d2c1308ccd0e5a0cb42128cd90cae193405689fe99933334aa38c870092178c964824707160e24a5b8cc504ba330c196860d26b6089466b95591992338c38a828b0c4533261c58389296e331426f8cc8aab31d4c3a5841f0e593326a9f869d064e0ae46645547aab2551aab2c04b2ab5337666883e919b9558e0aa9292aac301f411e47b18f621e143d988010ba6095432586210b4e181aaafc5e12abb011c965555b8bc251e2aacc38907160ac4a5b866b189a) (ReplayFast.packedGroup 6 0x32ec63d80c1093e17046c5c07f082532ee2c38585074a2ff471593371a7602cc2c4807f1cb6107c20e84131c9a36dc2d884c50bae00dc1d587f90f32035c09882c71b164d6465d4dff8b06161453f8bdf0a7a2f926f9c28b16f537a61a883828c330c9c37440878b0a162404386190825378e39285769b3b19ac15a4bfd91062ff471f4d978036025a620c5870b120fac1e3805b18812ff62778bfc9ad7178c9a54d6586760e0264ec5870b0a34825fecde10b0e16142c483c5078e16e400d8412950b0cec1bf49f180723272441c8830eb61d242128d6a910727c44418d650ea21d242c185870b0a39345428c7b1b2e2fb45fe8a830a8604c45fc8d8b27da4d641698cba97fb161c2c285831b2e2fb44ba89f111062a1463d8e4d094204bc5fe8e130846106472d8db71bee00dc2eb83ab0a361fe47158799266e035c0598d3a9b2f27c44418a8518f639346cb812f13e212842c1858917fa384c23884230832191c72d8db71bee00dc2eb83ab0c161fbc3fc87f3000a1e6440080d70c3a003429d84029b2f27c44418a85271e31ec7268d971aca06143ab82cf05ae0b4c15e8d8b1cc232ec69d86970d1e4fbc01f81c704260de418482b0950b39342c3858501be36746cb8de31cc21a4c71f8a850a7a145c5f84a858a2e2a126f1c7510e92372e33c87269b2f365c2c385851b9536766b287490b06161c3ab86e906362fda4f8c8830eb61d242c185870b0a378c6ce8e4d13e22fb46f48d251c56146c2558df71b6e10546b54de998f64e3c26384c51cc255446db49f19c9a1d443a485870b0a16246ee85390a8e2f5c5da8a811432117470984231b6e1cb44f8815318f536766ce8db71bc627c463d8d251c56129471f4d9d8eb61d242108d6b9c2619446b58d9c9bc737a42c28587179e160c5e887510e9239346ee8bd71bc637dc28d8e2b270219a43934de38832161c2c18bd10b12378c5d44de98b0e160c5e88589175227ec5e9845b084a384a6f1c4551c2537762c385850a7615145e74bd78b0e16145eb853917e5372e5f9853d150d365e2c385850a761524540488393f6220a5fec5830b12161ca9749fb8eb61d2432949f1899212cc7308d291c55220e18687490b06161c3ab85851b2e220c5fa8bef1c7e144428b8bd317f61b8433c86931ace2ff2441c58711060a7c14d89b89107372c3b8832706420a7c145875b0312161c2bc85850b12281450c89e313e2287c315827928221ab40e489fb2a521bd44414dcb8b06161c14f8a1a9b2f160c2c38d97166e0a545fa4d978ea21d242c385851b962ce45f78d971c26109472d8e4d04aa14e429d8cbb17a62ff49f6934a9b2f114c6cb4dcb852a161c6e2c29f139d36762c185870b122edc22b8bf49b2f384c6b5c4610b0e162422a8bb89acf06643ba86f10a760da4a9c94390e2d352e0c285830b0e05dc2c28d430a1e145c28a8bd117da042408780cf01be0c34541811703220d9c3b78d47872a1fa43d181329a8738fc61c83f307da38242118dac9a7b030424f4d258b0e16146924d298cd24e02692c0c1093134861d393369a2b016c1e3471b8ece1c6a688c77b0ade5412686ca7f14ef14ec53b4d098e0e04ac1a74cfb8c16319e2eb8c6699e311bca1d4ced8352069c10d4ce989aa0eca65fc77d0dd132f619083088fb71f6c19b4cb7996e0b241658e68996f39bc16f8e8a99671df43708ca98eaa1942649c6fb0a5932462dd81e4991b048429a4c8b85ee0792641c2f7056531f636194ec8f9308c409383488543072c15087c90f7907be01681f103de040c61e4c71a78a0eaa62ac1eb2551314601c85df0755313e3ba8594988b1dbc1ca8b4f0da90e6e039839b005e346c1638c5a984b33d4133802c87373094039802f07351e2e3c587e287370e6c6278c51098a13246998c451a85313e1cd82c7189e31c41648c451905313e25b8c6a873731241cd8c4f18920b1c6784c4984be321a1cdc39b18fa0b1c69e439b8bbe00e41278c4907363152621c0b9188531562ef8039005a4aa40f88c769893093c16385df007200b41d587f90f6e4aa40f88d36988b0e240ac87250705310e331847e984b01cc0178c251a2a0b1c62a4c2580e600bc6124c2d805e0b0468d4c2585b20b046284c1b8c1a18925a7c7eb10dd01ce0178c8d169e01cc62482c3192501ce0178c9700e6306c6484c1f86de2c6a5a7c02f192e0e245a7837f02a630946244b4f80e632445a78c1b189200dc60f8c2c983732b408183eb183530965a78c2510ba0e246168c870702322c3848cbd0bae18341268624985b21741c4824704be32f464585d70c1a02541c187090c49309601b8c1f8fee20ec65e4b4f983e32a42508389169e32cc0ac83830e4a32fc2648c4901824a4a60fc4a5195901ce0398c25183e0e245a7838302b232ca60fcc1f184b0e3c6494c1f991a2d3c6598725057e32fa5a7c4b7195901ce6468073189200b4174838907160e3415c82bf192632fc0a9838306fe097c6458267169e0c6c3498b5480e7033c186954a805f00bc0398c1f192e0e241c5838d055e52dc1588023189217043358245197e322c6128c4307060e040ac8c2d19661c3c65e4c43997e325c624875307121d2c3848c2d19da0dfa616c247197a1834613ccb710ba1892612ccbf18920b746494c1f87120e2c62982b12aae16cc60f8c2d26b2)))) (q (q (ReplayFast.packedGroup 6 0x33542f485af04264fba2f4cbfd19aa17a46638cf9199617b464f82811abe0b5c67745ed8bd2331c67c8ccb17fa335467982d5183233bc2f694ed1b3517b63a487570bc2138437494d08bd32ff466a8059030a1d5c15185e919960c1c0f282130576327a2f4cbfd19aa33ac2f48c9f1abe0b2c67745e9858e33aa28fc5e90bde17b469a8c2117fa31bc60c851f198e33fc0818cca8a3f17a42f785ed1a6a30845fe8c6f183233e46658d0b190233bc270851f19c131be2f785ed1a6a30842f48cd519e631bc10993ef1abe16cc67782d705ba0b2c6658d3d198d33ce16382d3198e33cc6654d5f8426550a6a5c1771a8335041404cff85760af467f4d49803a0aca6a0c0cf021134f63ad818919aa35d417b82b30562007419d92d903cd34d61fa952e998f161c2c48cc6990317b41408c1918de0aec1668d23190235d2685c2d505ae33fa681c21126a133fe1408c6e99f3384c66a8cf3842a01646454ceb8206306228fc3e90a3d331e69193c1198d336e067810a9863161c2c48cdb27823742610c5870b1230c49e08c209997161c2c48d512782332a672c2152705333e0f88207184131be2c3858918dd322603e8240990302fc63ac1532525317e70483d91bad31665d58545178513be2778bf0987713646924bcb85ee0ac25d3c5850b12362a140c39f11060a0421384251cba317a1cfc88305022f2c5d384251cba1d6c3a484250ca2109c4418bcb0b061d5c2c48dbd0a3e353c6d18649073e1b8c6e186cb29bd0e7e2138c891b520e7c0aa85830b0a515426f8de304ba15dc6b98cf92a7a1c249bc4bcb8b9a17442138dbc974f0a040aa80451106161c2c48ba701c6109c00e8103078e0ba49578d9a974f0a04644888309ba2e9c6d483e91c492e9e140842509ba220c5d38bcb1b9e0f946cd4bcb873e1d6c3a484250ca21d5c26f86e10b0e16241e283c70b5e17a402d935928a609746a58bcb1c32387c6bc8e6319fd2e9e14084dd16af220c174c3dd07a636b2140c7510e920a043938c410e590a0662c88830eb61d440c487490b0605fc2c2828105d230ec640825d0ca64b641a78c751a7a178c7269547174e39446758d911a163504133832d16ae14ec5ac4ba782fe1d441a781890eb64b645d38d351b0a340c672864b065a099c5ad4ba783121d6c96c85830b0a1c546678ba719e5320602481c71b612e9e133864b16ee14ec5be42e98eae1d245d386e905d12e9e02481c7174e36c2174c1850eae320418488830eb61d24130865318ea34f495a82e91ad20e3c6c842e985d21c541c78d5e85d306143ab83091a9234646678d8105d2192c3678b9a9b6331d469ece671caa1c546ca4c8199024f4c1098c85830a05dc0874c8198ea399c72a87151876365263acc750e1e1c4c61d8d9098eb39443888d85187709845d3c153070d1976159835085033164441875b0ea21d240bf8653050230ec32e8e5104c209743258d85069e0d545d34c3b8eb606242c28c0904ba4b646f9465d848e161c2c28c3b0c96193c6f28e1904c2097420c8d911a1637e45bd81a5073a0e9c99b8cbb1a7a35046de865d065a17443d64c3b8b06303c63a853901be2fa2140c75b0e92194c02488830eae071c14086e31876192c7338d690d960a545a64c3b99a6304a140c04925ca514c0e085b10b66179410b8d3d050236c41f68c3a98eb4c2454c428183121d6c13c85850b120a046c5955716f737e428d8e2e85032d04604828116f5316663a8c812a96321438787510e921c9c62c8c8111061d6c3a486532aaf192c5a59555852628c2988d3111531552e6b58c5998ea3204441875b0ea206243a4826104ba316439692d90ca61c543258b85051228c2a9ecc890ea205fc6d4865f0cc6370c68f8de3069e3932a97c5ef0bda3382a76c3e919c151e63438be8a87717940249478a78b099c150538183d24d426f2c5870b1217bc2f68de4a67f11d45d6531198124c2629e8c0ea607183498153058bde01440fd81ca9cc7197c38893789cc3174c9544de382ae160c2c284df1bc539761f683d307ca373c7098c329913134c6924c6f8bde17b464493c1193d31866308bdc9833220c60c8c6e98c32f8c29e8a7c98330fd41ee8c191c263182669ccd30d961b246ae4cd39c921b3c6b6451f8b0e16242f785ed19a64f046cd451d8a3e14749aa4ce18b0e162467093c11bad379667593c11bc933be2c3858919de4f046f34d3d8b0e161469e4e39910638e41fa83dd1876384c6ed4e5b8bc2554a72bc51b188539363358e3f817e0ad2718c2f7256938ae10b93ee9c37178c70ac03f259137de368886910a137869d186d89b6f4c2441d4c7b8c16205440b88030fea100c001883a988309846b54bfd80b64cfa441c8831b6e310471f4883884e220c63d8e2b1c2a398472d8bfd1bee1d443a485851c9a1c9c256851b0e1e2f7a441cc7b1c5638547308e5b17fa37dc44187510e92160c3ab85851c7e1b846f084dd1c9a1c9c28d870f181614346024de198f638ac441818502ee38fc08484ef1c26378269dc60b0a360ff263dce151cc20e842c38585266e32ec69d82cb18f5385670a8e2b09aa34a270ace3f0bc2220c0c2817709de378470995550211384e2c385891a29310662083d11bc1383e0c285870eae16249e083c50612382e2dd82b29977135c6924bfd8b0e16142c48bfd1c56) (q (ReplayFast.packedGroup 6 0x4c4c86b807d048209940e587bd10020fb466e860b234d4c4e2f782670c1a072c9898cdcab7b46cc81e82172b730fb477b5523ab72548aaddc43d263153ee2d885af29f556e62d8934d2b56095c125900700fa090413695acab5740f41268ff900fa090413695ab1fcd435e86b870f21b956de2ff8aaeab6b4cf475655b38092070258cc36714a518062d885af1d3a0164a028c8b04da42e480d9007065a2c5c3008b18ab634134ad7c3ed1d3956962d885af1d3a016464590b90536189aa91c74f0e8e109439695232b4a4d34ad6864b155a2d2c0fb87151fe156b67fa95ab83ee4ebaad4cab106de28d2ad2d34d207a3f9c32581f715594286850870f2149548e3a78747084a1cb42d985b10b5e548cad290b92b4f0bdc6a48c8aab4b189c30193aeaa47548c32595a3955a0a644ea55a19df21c3c7795523a69a40f209ac1352a46568412b9598ab431d3c3a395990c965684394872d27da1a442f1856b165e2d245a1851320d15686acc864b2a46567e1b48b4a8d4f181c35383e9109e219c36a559ba40a0fb478f5599a0de179410b920307da3c72a91d0350bca085c8d483ed1ddd53ee13681e30036090285cc74f06960d341368eb9810a0902313cb4b06b62c5a09ac1350c4e3ae485c8257269a40d275cc1351d722ab432590b9a69a41ba75cc1f7216e3fb484e864b0bc62d2c38890b8826b1d3c3a387290e5a4fb434885e30a6e15d42b5855f20de40d4325825714a62cfc5978b491686045c3b680d50269189e2d885af0c4e078c322940500ba0194225841d1cc5189e2d7874f04da189c1a5834f29ca322c03d8011012d189e9d7820d0c4e011401d8e948c4f09b4a9193af041a189cacc8eb90c9607048374eb994a653ec5a54627ab3609b4a9182710b6a1d743ad808b2b32189c75c559b8b6616bc17b8c8b003a0ada75cd59f2b363ae2acfc75d0eb60164015810501ce53a4acec11b0199566e78e8ec70c960cb458b5599838240d2a91d52304ae092c8795523a39e093486a47ad873a1eb2a47d531291d53e69b5952282db15fc0b654e38e9e538aa34c1ad28d122062e288809b0314e46c047b184021ec239ac4590e69209622e88249c63064ca7c48218a1a20823cec35f0f3937760c98e309a7b14f469e4bd79bba2f5aa78c5d725d121ce2e68872a9db14f4a78529d814a4a729f6c57127d94f9622b93e4a7bf15049ef48658af62192079c0f329d932f60758cbc99d31784674552d8d7654b2a87c3632a1d542e37e950aa88b064ca2253f98abe4fe2a17c19f264520be2b0942e834b069441752918eea4a426e8c4691ba10e7e067839eaa9b1364aa652bf8b0a4afaacbd0f104ce42d2acac3ef07b2414aac9c1ad035656461c0958f870e047c1a8558d8bca4d62ac5d4f303fa082c74d55898c1a089aac3c15701c555e605d80e2aab700f4aad54b58d8652d22aec55d2af1560e35682f2aaff0ddc1158d08aafb01f403c92d8aaf71654a5d8438aaf3120cab655778eee1ba2ab7d24f24fa146c937556d824214c2503ca0708c611645df4a079442115450354e183365382ab4c7550e9e19dc9d4556180c60f1aa99c01d01e254ca5e2d54b2ac211642328bc4aac3552c50484571451555e3098412aa97118c2308455141554f62f983c8aa5f1d743aa858701ea1404a83c05f031553b60ea8308a9bf01a437185e328930824a794435813a117421a5309a6123dc41608f48a6130b641619014a5cb130c2648fd89cc75124731930907c24b92731d4491cc63bf41ec8f04a893537c984944925c9537e7318efaa8934c241f991eaa5cb4b94900530987ce4c229e6d3cd07a60f3c93453cda48a0f9491753798bde072a899d133058e0b7c89f51339f8a0b247b74fb3a2660b241638fb2a2673db416f9132a66f4cdc8a682df1ee54cde16482c71fc14c261f683d524594b961f983db23e1398e7318f1b07a63c2a731c3e5079e3c4272ad37f25360792728c66f0569392607286b1061e0a9427893cd294d38c629e8592991f14346474df3906a20526f2c57b0afe2fda6f1c2a505c5376e31d85c89ba3154c20394a10b3e05bc0b985331b931d3c9714dbd80fa090a6d8c7470e9e1c9a6c5c7770dc1361696081069a7b045c69e4d818a0a216ca3885909ad3065c22e95069a7b064c09c4d3583225122687c295053e274a647c76d29d5021e6fe80871a1d317e16f82cb191d09de13b83dd1a6a09dc1da842318bd34d617482769a1b161c2c28d0b8cd2127a67fc66b190533e6335869a99e7554c60c4cef9a1a29e2675c81f10cd33562f18cd499c3178c0228cd584220712304c84b0c122e9a665c21300e1331e2a18a82990308aca864c6f87a609da61dc5b3038930c626384bb1c91308625d84af1c4909de13b8c2107ea33823afc0cf030a05dc08445ed86f61caa2f4c0bf01c509de70982771b9e160c2c489fb08e109de70982771aea33542f68d5f193e17a416c8c188bd30b041668cc71c62332a13bce130c9e1d24229875b0cb233542f685e90b7216146af8c9f040209dc60c8c3b1bc62e9c6188ddb1b92146c57381d7042a4ad466582bb198d09de70985ed19aa357c64f80590bd216ec3af8189058e0b4c6638ccb05ee0854158833b04ed2ff60a994908bdb384c2f68c9f19de0b7c66a85e90b76306416482d5198e332c17b86a28bdb) (ReplayFast.packedGroup 6 0x5556136874f0eb61d1c3aa8381070e047c0a79555110956965998683166156860118096ab3f15c43935365ab324d3410b85e326ca567c14f868313ad567e2f185e516355666193934caaab1c341a854fb851653c614f89c4a6cb193c3a7874726261c9c2129598a0c30a7c34489cc9feb08349b24b1ba4460fb479b48598596322c767400180023fd442c8b1b04ae40ec12b87470eaa178c371915b052a418258dc0011fea216458d94f12075378628b8de10b2d53c61c79028a13315d407150558e8e1d543744c95839e32f258dc7470e9e1d542f187290dc632545a58b4916360e3c38891a09637178c58d4c95a6261d1c2f187550dc632543269098992b456c64a831b169932562f1864d20a9216664a85e32076095ca7885e310b240eaa78cc950bc619348368425192a53c42f1903b04ae1d3c3a3872d262553c62f1903b0e2a41fc2f1864d084a41b2a32c3d120f132563a787470e523254a32825729f653c45a554fb992a53eaa91c6ad0db153ee2f3864d084641b2a78c711210d519664a903a8f8b1f1497d540588ba2c8a87fc29f053626b264ac74f0e8e1ca42f2934d042e325412b91e723623bd414a955504ae1c3c8ef842521830f9c8e64c958e9e1d1c39490c1192a43fc3889312a1ff43fc98953afa746165a989c29f13b143fe326926921821c54212928aa183479c9a690c116961a0c86bc327169143062f291b1269a085c77a803323ce19348e69055084a477c20c84c3238a20ec98794f0a17343040fa8f34a1331c54388928b084a49a282ad1e7239a1c3c21291de9feb000482a8ff4a0cb0e3c8cf50558bc642127fac00123ca42143a787470e520d9464a829f06d2276209ac369161500062d88001026a3fd412b824d20aa178c80f8ff900fa082c120826d04364eba82ac13500023fd412682570c9616c43a787470eaa1ca43719055207e407c7fc807d0d96082c1208af304da086a82ac7550e8e1b8c325905520c30a4c18d8a2ea0ab179412b864b22be45441498a310e1e0f948ac842522a93fd63258ff50bc6415442c901ea0ab178c1058aad04360c3c58881cf206727541448b069feb192c3a3874f0eaa1ca43718b4b16922c6c1c78711192a40b258dc6830636457a09ac001026a178c58d4135826a000458d83651fe9400e16890fe9feb1d543a386e30b6a16cc3a791e922ba1b2c1058ff5037a0afc16b911b1f2602fc71f82b301e600ac093834f046e0a5413e8b829feb0a545794135800204d458dd03d071e40aa313c3d3209904d63aa87470bc61b8c3a78729026a189c64a83690bfe2d32550c36906aa2c6a313d1e922ba1b2c5a4828b061e2c2458981cf10ed04d63aa87470bc61b8c3a787291fea189c09a8aa12b6e2ab2550c1f70416426209ac5e30eaa1d1c3718ff50e9e1ca42da94fb069e049c091813504160834772803f28c9189e313829b15620d6c5504ff5a3d24574365820b155d3cc62d985b10b5e1d3c85c82f70566007409181e704da0d3a5e6c355162d1ef6344868716991c3606182b28c030da4558413595620d6c550811f2b5100063a787470002193c09a870d0f7a180412b83e5205e17841d684270e5240fc81c870f17d212e481b46018c9e1d3c3a386010bc20eb43948b2f16960fbc344907c8c03193c42c86008f7b179410b8bcd04ae1ef25e6c2170bca193c64a87bd87ca0fcc774470d8c9e16c42d7874f0e8e1c3481e87bd0496401c03e82410c8609b410e83e5209a1784213841d0e52422484090650e262f3421690591633016c1e447bd8c9e1c3442c903c8e1b179410b870d06ca325209ac001026a4d343de82570c9e2166acf874f0e8e2c6439647bd8b6256ac32785af155a07dc1068fe71d1e53eca028ff904ca183466e885725c20694819841d0c030f9481741358c9e04d481e86010496401ca7d95ac8c0340f43a78747155a07dc1068ff52b4a18043488728826b193c09a83650e9e1d1c2f18729155a189c0fb820d2b6a16cc2d8874f29f642e41a782f70d4f031c15941358bca0f948d940018b6204d4a9186a71e62095c12680011ff2108c03e902f0482190c1368859043900060f485e50bc6084410b84250c9616c42e584190f7a000477491b5235e469c869870f0c1601f430e824110ae099496693048003192c2d885cb07da3be47768ef32b423acc261860b00fa1874120885710ba099496687f7000220ea798c1350d4e548c2d88f31207a108c125904d200e01f4120826d21ad3cc62f2821706ca1c32353c6a72a452c662ba8b18992b1d3c3a385e30e52567a47ec43d2a791a9e35381e90b621d3c3a384250846106439688fd0c96189c5a5832b0e221c5464a904920c2182c66e885725c24b349ad83ed20063a6403e821504823fc4132864326f24c640299054992b178c10b921d07da3cc247ec4230d4e23f48268c9521af08741e995bb20b14286250869c992b0854ad7490187c2416247ec5b30bc6085c211890107da3cdc16e82c51d0623f47674901a4460b741628fa5225623f619086a290b34c641e990308f7b426c1f68ea28e1b56e48d946a783d20c342e5874f0e8e18a4212842308321cb4ade864b120223f45a587bd192a40e481790330e1e1c2c386860b19ba215c42c878507da3a3c10a8fe70bde1a9c42547bd83d216c42f18211042e568485085ef00a2))) (q (ReplayFast.packedGroup 6 0x56420994e90a6157be10581f31fe557b64df89b52bd3116c4de55aba00a06f400095db0442178c10f85b32bd256acae755e984421794af4821eabd74adc8c3864b230957a673180652a7a190cae7c2952b9d579e03081e4abcb0c3c56155b1ab624212aeec2cb1e71416e834959520f140461d685e69e87416c7a182cb2021401680280012bca57727fdcffb20993ff67fe824d20b157963ae875b0e8e00ec08280fd2bc611040c592cf80f64b3aaf1c471084a1672aeed0052bb60004aee81bcabc3532c0ac8428abbf222c18555dd842a4cf4a2895cf10b2190c99e875d0eb61d1c01d95b901fa062c2d0826f178a3ffaaedce8903794cf610b933c9ff709347fd55d9abb2576c1f883e31d21576e82183eb1d29576674b906907ce411aae8d5d921094f5603281e29d0f4f5474342fd80c20bf2a6fce9703ea3fba802d4df200a06f2800d07b049a4002ae3d0790c9641ea802c2952ba216bc744821d21ae573c13689009d130a54ae349019d122404126900507c23ff2aecc24d20091f2e3e587d09d133a741268e88abaf32dc74f55d59ffe09b46444fffa0de09347ff55d1a8a2573cae895c6aba70e545a786d8aba3190c10e81d104da54f4480824d200a3ffc1f98e88a8f31a0ca3c52af9e524abc780485982f6216413955cd9e2a3cd41e98f08aa0b0cf415a54dfa9be00042f187472a5254141c354df800206f4a6f95cd26991e7e3e6879eab9f0a4c13e89e8ab9b0d4c1868327052628a4517819904fa145c4f48f370c86552aae3c293051e26faadac5590906138aaaad2690c9649aa9b2c64b24053ab69b28eacaa531d3c3a395b4a9e7496c325925ca9bf0a540de52e59f464b947f053658c9e19347ef4ead9f86192c7e041bd800206f4756952906a6537ca79905516921dbc034821b13aa0a240ca8b070c86073c5918b1108b20c541ca87e90f2a4d92a79caad20aa2d2418f8b49155a181481454df84422ab4a6f8b49063e53caa6fc7470eaa537cac555299d5a0004a9495552b8d572e3b286830da955561a9832716921dbc18686290eaa03f403689d50512065458383950c861fa4591953d1022027422c85012aaa10e2ae4d07903ee3fbaaaac3b71671365e0088d96aa5300040de8ead2b8e0c9c5a4903307630c84588821d03920c343a781d104da0ec40c8819914a62d0c688955487631ab43b783530b6a0e543f387e90fa61e8c178952905462c5c1a8811f024e04ac091838714a62cfc01587d5165e0ec434b85e6ab8f3ab4ad15061a0e20afc8094ead837a418475655c586360c3c5894627a10a189c82c4ead9d5a1d1c3aa831b0dd256a2ae1c33b1b794b3e0a2809683974b3c0e542fd85fa0792a28d5c30c9a5142ae1d0850c9e41ba9f1d3e32b863a441e88e92ab870f7c1f59040aaab16ccaaa5061837a4182ae0c0fd0a0151960cc8f36a1af10f403283c8a0c3435cae0864d0c9641b4add905720c21784a32904aa0c3179c8438421075a41846d89312ab834214327906f2b7641641ee907aa1af53ec87f821d03a2190ca9e89010c963a6c82b83d5209617841d6908721ae53be3438b1a920342144808e9ca8a3192c83647fd8d56143c3fe53e39d2e411c1ea90528ffb0edc9f184f3103e1ff2756d02b0c9640a23ffc7ff0b2d0bd6433886f0f9e1fac17a815f072921661a08085285106f60de88590bc61d3c3a387551d5a1b8c5a4831b28a24682756c1bd000221642f195c116924d3410b832116221ab475694ef13a93ab65a4830d06a627543b78195072a1f9c43486d31d5a37845a154ef815a53bc79a4ead8e9e1d1c75655c18bc656f63a387550dc106f60de88592b7956fe3f58394ab7b178c3aa87470dc61d3cad4831b23421a1c3418b1b27da4c4a0dec001269a084410b81bd2b7954162b69504ab7b53ec3a783210b6a16ccadc95bd02121a8c0a9949106fe4bb403d8350ab7b0604960807d04e556e60b9814f25da09caadbc3b709e5435e19395a890b321642f185e50e8e1d5432590d70dc62d24adb831b2b7a192c18d89d505122c1c32195b922e23b9c036953d07a645eaadec3ed22e256e6364804eab6f178c3aa87470dc62d243028aac9d5b1a1c3418b2f1d5a2d2aadac56b0e4d435e0008859269a192c1938b4906422c4435690d6ab5f066428b8f36a1af1dbc9a682170c960c341a989d5051206541ca87e70fd221a43ca90d6a6cb027405750d7a9de435c1fa86d4a1af27545838643164602742f185e529de02bc1f28f0890b3178c3a3875510b2435c371919f26ca56b618d8b48a6cb435c2f187550e8e1b8c8cf831b2b51435e9b2934d0bc64a3c86b94ef8e9e1d1ca28c6870d062cbc9f68b4aa6cb4d342f1928f0e9e1d1c19395a90d0e1a0c58d959f26252c6e14f89cc90b34d9442c85e30eaa1d1c3718b490e9e1d1c18d8b1b23452166000936510b14c869dd932125213cde3ba945125212c6e34186871696567c5974859ab5a2d244ea85af0bc6216410b830d0bca0d4c3a78747032a1dbc1ca87e9108a53bc58d86c90d061a1c2cb8b4b165e2d0c756c5670e4d2166ad98aad038207dc1068011007e3cdc75688591d0556b64ea8299064e2ab2a77c0ad07ca3c1a9b2d36529dd56ae3a78747039e55542128726a9df178c3aa87470dc656a4a77804f0d964a1aad4c29f13ad1976011807b0cb9) (q (ReplayFast.packedGroup 6 0x41f2b31c2cb20294c5698a9192967758dc5a2850b167558de28b850f166d58d6b1a850f0a0e2cc2b1acb290a2a2ceaae4cf5b03d63d32ac5d58b2b9158ce9628500ab170804ac544f189e2529c23982a30ced562e0f590baa89319a434f47338a1a165c42087d310d253f40fb95228db712149b146d78db61ccc36b50f38e4a1a727ffc899112e172209ad4492b1500067ff8293026a000431c94132c8d3ffe09a80010c72504c3134b098eaa2c641e283c926c6547400e952f09a6050c0714b0593ae0a245844627960a274a148d0f31ffd04d600086392c6604d414896368c332c643134135ac6609f41498135000218e43a387552c6a18644f55633800218e4b198135000218e43a387552c6a598c144861913ad598e3a387550c322c22b30c7470eaa1862b19c1e92c6658da57ec35306d22a841b38a571912539209ac13504fa2bf2b22c0ab03152bf60008135290a0c6c57e874f0e8e0a24ad7835306ce591257ec31b051227641b495ae826b04d400094850636145cb064135800218e431b8afd0eaa271422e81350c6e18e457e89c508ba0c6c3a787472b5e0d4c1b3872d0aea291a09ac31b033258fc09a86831ace3cdc58185130a1a2bfca168b00acbf4fb45b344cb8d120354265565d8d0e1a0c56e565b88aa272ab2cc841107e21a443086d50e724dbab0ec5012c3a13eab2bc0810481595614193211555594e6449000aca3496c8ff83d3245143e629a81790a0543ce12a90f2a00343e4800543181ca50c2b27c6f1022e593638b87a5026d43ce879824920dd50c61db86b1286143e6124825521f1592e1b493209d5708040f58eaaa1af435c58c821ca79b4f3491083d923e93fb67f6906d03d642d27f6c20103ee3fb27f9c20d03ea07fc7f956498bca178c911564784fa279aaeac7470eaa5752b22d4d51335590e2b193feac830a2457e563f85122c2a582c289160958f69f68a14ac772d441528b588f9f0c3411042ef8f9e0bba19ac023003a02aa177c7d905de099c19a5639ac6658d4b1bc28f05062712b1ad633135a09f44d7563385320a4caba563181ee0c2ab17c1ff1e9951f61b990fe8e3751f438d54f58a9251141b994f4ac1714ccb0553b1a7621652b14c4672c5158b6a0289d4ac53116c4e555d7a656164a7d9c20d03fe3eca99bd3371f673eccb149086a26744cc8388f450596404a65bccb72bad58ae02d844aac530b2c16f90189d9b3a6c1648eccac4f1d9c2a28592ac4b154c2cc562382de14c2a18d431087158862a4836f2641587e2b28b1aa9f7573ca7d561d81e21272b0dcf9f1f560f4c7e95619a0620f4c817561788c22c143218b2188ae2c82b0ad3cd2409583eb07820d04023a52b09c01107915846299852d024a4ddab07d06d03fe3c6ab06c36528c94f9e3ba93e72521582e9c49362ac131dc42cb4fb3a66e3d327a1cfb31e85581e2aa8532ac0b159c2ce560386ce51929b4c16b08714abe9b492aeac03573ca7d9032800316dc00055ff8a2e57f622a9464abf700e41d555f9a43e0f748f955f78e2a1c448ce55f586ce4c826c2c5b70b6a3612af1c26703494e96095812309394b7e07b8308a5a311844e945dd8bba1eba873c5150d021b6a5e6c29f13951e3e231876d2be918861bd872c87631834310826f90ae217c97087b725be4aa2000c7470762573c3218bcd0b6a000480283b10f1e573c1298255049201b49d286430e8e09bc5e28f31833e16823c7d5cf049209540d78f31049209540d7878f043a09b487e83f31d7909be01d875d0eb6473c879807d04de1ee49684f31884608741368b07a1fa3af41f690e68f1f43cc136821c876318a43aa83b100d23cc44ea8289032a2c1c3218b23013a1164057878f101610e41da83b729662ce2798c3b1200a1d1c3aa94fb0c863cc464a8bcd2bc54e9601d807b274a532aafac1970a2e165c963d2c7015d578e3a387552bd61ba4ae24f31a9f6190c3a38f31020a578a798d4fb0c8657dc3aa832700da03f4ad4953d0a0217fc6e2850f24b50ec68028001035e57d44ea8289160e08844ea86430e8e0ec45e6d5f908e10ec63218b2308b20c9c5a48321162216cc1d8821d1e622c5c1588bcd054a444aafad5f529f6190c23887472bf3067caf155f5a00a00040d78221200a00040d7821d064e56a42ff94fb0c8657d4afbc46508ae272aafac64303a23c6c92d953d2be70f7c91655f1853e271aaf0cfd3058e4502a82c0c72a09576e0c8836f2685575634a86e0aba320b43f24ecf8eaa52ca741ce83058e3b3aad1d14b058e3f7a789c11729321c62742ce851e563c4c1e88f069d0b3a148f983df24293a161ea83eb247932de0d78cb71d0a0b1c768413dab463a0209dc13b02ba04f2addc035255156e629b872cab5715ac5a555a3858e3b32a07c115274303549d050ff8a925114995813ca00b3a2487f95a29ff7134cab14859a7824cd413941bd879202941394001800206f480295ab2bb621647fd4ffd97ce0c545c64ffbab9e086c13695d1281e56ec7fe83d308463feaa07d5cf043609b4ae880590c8616c42d795d507920f647fe48598bca178c10995cf10b200ecadc86430e8e578a42cc8590c8616c43a787552be2060413780a10612532caf08159082636c4ab6940f070157c63ae875b10b200ecadc936d0c8616d42d8874f04e601f497695e10056) (ReplayFast.packedGroup 6 0x5906149889cac6f0a4c4f3562d85260c544ed480f8a2e203ab0fc4e509da19a434d5615874e0e84271561382f60d42aebc6cb250156e62ac852cab5709f414989ea8f4b1bc42a181170f49567e2ac9518a98f1524aeb8e30a977006c0529428a92b0a4c514479f822a1a1c06a8de30f3e04ca9e6c04525d9432686482570496433a864d0c9049a4572952c24d1ff13ffe3a787470e5128d614a82931175242e14a8293117921b60d581a9035a531a0b3c1672cc228d22b7c3670fa90cce22a83b71216165a0b3c167160a15bc3a383330e83067ca4a43338e8218d431b80010ade40cc3aa863310da28d40b3874f0e8e189c9e68333064232f407994151ffe0c6c952866b28ca0d4c3948aa0921752eca0f433382ce0ccc48553cd88c6596a819c6350c6e1d5436d80ed120e14049d48b01803e0f22199cfff066658b2485c9cf05122c02466c53d2be921b628b96370db623e22b7c167160a059c2b785152b5515be0b388cd0e8256ac31b8687161215bc18d886c8adf1d0451a88cd02ce18dcad58687161240cc18d8755282a03cc65e819f02ce00043a3846f0b3e3ffc952866b2b3e15bc485961ea0670c34190886c9613067c31a86370e8e1d54a59859d15fb584c584486d8ede58b435686d510da209c57e96410512580c5804afd9396580c4e74a4983220d9c1ca4909a79a5852466c8cd02ce2c12466d0330a2a059c313831b146a1d048198687119a581c4848a490eda059c3a7874715fa0d4cb1686ad0daa21b442295b9277558b657c8289138d2bf6a429464949318dc31981670e9e2c9c57e95fc92131d0431a863300021d540758321060e24247ff866b1d71242634e89090552567a51ac1672c7123363a0903302ce00044668a34948f19e439448cd86361a1c3b6874f0e8e581c4668a9d1492295c35686d510da21bc42287eb27764a4429b83530e592336b0386870c6a18cc3aa80eb064232f4183882d01e6291c54e88cd0b92242c33592a52c3f0dfc8af4a47870e1a7452b836722bd28d60b3831b146a2a741418a46953b151cafa4a35946a2a742a383672ca940ce0b395aa9d4f07fc75347418e82059c81956078a8a592aafac31b2be957c60c8836f26862d3c3d346458b7617043224fff8c6a18cc0b380011ffe57c414488f0abe318d4319816700023ffc9d488f3851223caad5caff051227323d2c1370f4a4dba75cc5751b61242e52583530c661d3c75c890b06ce2332485c75d0e9e1d6c3aa93a9110e06ac0d6890a94970d9c1aa8a4aab3f0e04550915e9d730aa41a58eb90699376e3a787472b3d242e6ed830a9213242448585c8aa2b152cb26480f8eca203aa7dc1990b2d53be0bc92ee901f064c4075497822a0d749a34ddb82f20d426e2c68f0e4d2f3624484070a5921fe2ff9522905b06a40d68304901f0dcc2a486832cb2164a3c6c82d10fd1b662ff86d88f17543c1b18115292d1d06323816729f5148631f8dda866706643a041678c8618e40b38b230b02000447f890326d659b43a3875513aa02742908c951622065436d8b3901ca0ccc5a48315101e2d0c0cf859d2c0a1e342a88b4b14a62cfc1b79343022e1e2a407c9d5032a58b43a043338e8e1d5419947418eea0c54286859709e22102290c6430c72059c59189d5013a59b432086290eaa2cbc5e68521192a0c9c58894ef08b22ce428394308a43190c31c81671646027400088ff12064dacb3687470c521d545a48c95033e2c442d08315032a1dbc35684530e822ce428480e509e214843f3953916951d060cf85a108a616742c093632966123c1da8b3f0872203c3a086f12b55343e2a98b3e901b294c1b78b4a8f4f1d9434086d48a431aac2c0874f0c5213c440687a710a210dc089852107f2581c59f4bcd8c72059c59786431646275404e800111fe240c9b5966d0e8e18a43aa8b432c5a2f3464a832716221b94334851128624d8c59c4bcd8c8618e45a1962d13aa2cbc5a48513032e1db42cb884110d21d5464a8b11062a1ab434386d49637241c2e441679a1e059c58d966d0c7a190400087552ce21a34193951496372f34b3681671a1e190432187551636141c19394ef1b893f367e684a51f492f36b3681671a1e19043218755179a325419395f129de0f146e283b7061e45d2b0bcfd50c963f4a996d2c12659343e0b387471a1e067cad4859d0a2a587a687d66d0c7a190432180010eaa59c4ad48c951a1d53bea598b19285d343eaf886ad0ed617fc5e6831b2a4621b4413829f2c06273c36d94ef1a1d580e07295b69a1f4d8c334928489e321a4278867929d5059e0b38d0e939307440334905861e580a0b3d66d0c7a190400087470eaa59c40b385110a2e2c6cad48333864e1a3437241678002190431e96710c8618e423882652c2e59b43a38755053e0664b048841107a208c3ec880b2cd2059c482832726c619a43724167979a073c1919673060a50fc1e289cf054619ac1548223076e4f9491789c922e6059c1688332acd30994b0b81992c12210443487712cda1d54ad485ff2cd23254af85673839e0c8c96f5671853e3ffab37c4ff09f603d41e44907874e0e8c27d49059396271ca0d89ce91f7241448385c891f323e447d85c8acdb18e4802566b90224f927d9cfb3196d59a618a9522accf154c29644f18d6203943a7875510461f4c278566585ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab4186876d0e9e1184b4689a700ea1f9cafa88690a6e372c36a47c382c20254007858b2d1e066419096a1061a1db42cb88490f861facb4647c3908221a443f47ad8e9e1d1c13087288f3b088410d805910cd1e4614f96a281a354a479b4075ad3e27a2007c161012a058494c96710c6e18d43a78755001e1954229841901a233b403a819716c6297c377822101a601a4036803b282a02bc44096790f2202342128263265200ac1a98d3d018e14cc1448b788ddf1d3c3a382610773109439640d38442086c03681e680eb33b40b086550eaa01d40cc89f701e632f4a0a841908a618dc31a875d0e9e1d6c3a38755079202340498425110200ac44380c7054e032c9f68533140231f450a8a251b02287a068d299001e1954186807514be1d1c94c8637032e058432a841908a618d43a78755084a1cb41a9826121ae03442a3853d1e6e592ca5985b327da58445ee40d182c21d1c3a7872d06f20d4c0cb87551e6e592ca5985b327da58443ba8a872b7d01d6229858b0e9e1d1c4d481990eea0d9c5248f370fd221142ca96930a8e58f2007c161253259c431b874f2d4e0c34676800f032e2d8ca428a5f170e207c3b38549019e1e74963806927220884130825d069e0a245ae400f861a162c123875513d626a4519931713ee06643ba8367197a50540e494850c6e283404f88c3117e18a440f94452af61e7406880d305ae20f441f8a0129ea1f1c405932910c20aa413494591c621c5c9d4860d00ea08a437785cb0f861eb41dc800ead4f4a64b538197290a297c5c3944510925ad63f59538ad4f162c519931703321dd4a9c87e9108a52142ca5671ad4e23129e5c75d0eb659c49e581e694bf0a2452f52c7a58e16525c3c289170d1e863d080aead670a2c4ce4881905a02340498880ad63032c24e4b55861e2d524fbc31b13ed5abe1b786ad062a574ab50d6a113e95ab63418687142d5aae0cb876d08c63782b54c36906ce26aab53c28912515a9614588baad470a245a956a18516276ab4fd69d051658844d3569d93da0a2c518443da96610f42d0569b8b3a5a6621285a0ad2f0dbcae95691ad325a5c4f15685ad225a12b4cc2892d315a4614f9690ad330a7c5b85685ad0a28a2b4bc28b143940ce5b7903316cd5a561448b7eac97144428582892c955a4e3aa88c11456231428593a90a22287c36d8a14ad1f4a64b47829f0a2e5a461448b7cad1f5a3c28b8a28ad1f145cb425299ad1e4a641448b82ad1f4a64517568d9492269ab45ca09076e286ab44d68705122982b43c36713495a1614589e6ad073a5c1ed9052ace71e1cb3956818182138a6e2c74f0e8e371298bca2b146615244d451478cd24d3a87cc74f0eaa43e2150d175262e464a029c05305411ffe7ec907f058e451a1fbc7ff07ed59fe3b78394879b17cc1e6567da39e192c8e6567b9e9e0b2c80d5679a8ce595430a4f1dacf2193c3258f1cacf33c6c3268f32acef19ac159567585923dd2ae9c76f2ba559ce3a7825f069a1852b2dd1950c96464ab0bd5c72c2e0b1cb2d567180c2219a78bc48709fd3c3678b967107e60f6478656719e520f6c91d4f179e2e48a41f0925aa9e753cc327864d25052e5635586ad17295786af09078acdb485c1649124acd359a41f483f51dd159a68d883eb1de959868ec91ad07da3bc2b2dd1410c96450a30ac6150489596678b91ff07da496ab2ac023056959062f983c4a21f0b0c8875637a2be3de41659100ac6703cc440562d920e58cab01c35506ce0da453850ff94ea43fc4c74a758a2e29d25b2c5150a1e2d941458bd2abff143c53a89730a2a53345e850ff8a1625ea53ac50f12e9299e3b781990b2e210443486370e9e18a41868f3714ea0d4c9cb867929d61b54356836714cd2e960c990fe85eb0bd4ae54a87822e04545d24a75833251942cb88490fd654e40cc836714c229d41998a86ab831a5c6d84d4783220d9c6a355bf83220d9ca378a48aad30d9c1aa8a6eaa5354a41458a6186ce0da4530552986ce0da454c53698eba1d3c3ad874726d1219e3ae874f0eb61d1c433547da43a4a2c1e99242a72749041ea9218a6d3088410e832110cd45ee335934e9d131524afa4afd80f601e40c5416182c2059c57e86391d1143f60238096a1d726f422a89b49d7b031c19e82ae97f7017c1e44afd82c258e251ac6ab076e4da42794901818231d2414c9010492095487e90eb07c23af23ebcaef0a162b8a278cb192b8105863eb8167052a0a4c51787552b9e32544fa86431052000451a890b26d61ab418a876f1416067c3a3862913be0d9450e850f02c213c422987e714924e4c4d3482982ce1f5cae78755192a190c1498295145e27d45059495062a0d94aff4161a862580c0b095bf1051277e3a38755296616742f98afc90cf4dfc0f348518a2e142c5fd481f832651f23ebc16700021d5431b86390c6a18ccb1b95ab16120f143eb832101d620b4183829304fa59044ef89e30b920edc154866b06ca0c6c8bd91532a520e023ebcb090c7218cc31a86370c520a4c13e962d0ede276cb2089df1136278c35685c90b02143c072960309e220a440f88510fae219c17994eb054619e4ab4952913da1bc43d389e509122782a94c6792a51594e22985a0ac9b114ca00564b96e640cc5b556378c6618e40b380012b56592cb1b934b0a2e594ab25c27d02cd) (q (ReplayFast.packedGroup 6 0x14762be851c881b52ac20655378be61722a91c76d0b2542ee0f9820b21753fc60fc82051fe1425684a919903e2409aa7ac979130a11d44b451eba9ea47ac1ee9200a9eb0fa41e8922ca13f47640fb909ea9ab02141a180c7025951668ec83e52359510602d953ca8170f441f483e324594fb643593b9097e12947e753cb879e0f948de53af80b234f29cfc1790a6120d641a87f2a4f349e42598fe0a6d314542878bd2a62f0c4c18f8b988beb17d40f052c785060a6c5be50cb8c161834865527b955e0c5454f50d7a3063b7c1f99192a18359a4b30503389860eaa7f9c3ed07aa49127e4c6050c062f9a7bfc0772ab13d6625484bb24ed3cde26084b9094e3f22755c1ab034e098a743cff31d563a1a792c5db210d38c67bd8f8709623dfa6e5c5d70ba242126c0c5d30bb2177c90f4d3d8bea078a5eecbdd099212cc8c74bdda2e212d48b34b8796f225ac283897a96f3143c28a895c96c72bb41458ab88faf1f5c287851715bd2d867d183e71d012d765ae8ef51dd20f947774b5d96b20fcc1f691a896b343048d84b51a582043a5a7c4a5097a3c9258dcb1b242a488c253920c96372c6c25284bd24f52c6e94384b124e12a1e33a96b094df1dbc5ca86d494b7296c529835714dd299e3aa85f32cde590252fcfc909623e8252dc36b06b22c5a506c0cb09d1282637881170a86148a2f8c0c10ced014e2f8805294031a0c343828916d910f60cf87470eaa10f245fc1b900de0882353c34f0d4e0d2a440c6db163521fe28788c28fb7142ca3242ef8fc61f640b282ee866f1db428693af191d0b86170958282cb059419b47c3853e1f0a3e8c55b0e4d1f1e34085130a8a52c23cfd39f26dd1e765a786d68f232d3cae5461586fa1d3c3a394d485c31f6c3e8418d8f225a82007c00f012a0582007c8bf282622fc31b818d06421d540078161135218d432a82e104c2088458c94b308461854144831b16de143c150461594365a2c18d850f22e90b860b088bf001e29640c68755064203cc43f8ced282a2204b3c93a90376098a0c6c8bf0c6e18d400781610c521d5432a845305c206340cf89a90c2a0d4c130879d061a041410e90d7039252cc3b783950fce1fa43e988110f3e280414494fd16dd1e7e4f38a092d16507a30ac2e1033e22fc00789a902de063432a84190c6e185450086ad06221f1c3b7874f0c520a24b44839516c22e043f185810f3e213a3e3c6550e9e1d1c1dc479f8de61bc45ac944116e918560b082e1033e22fc00789a9031a5a1c4f989f72cfe1dbc3568a670fc50b8645f865508de0b8217acf5904ce3d8a170c8bf0caa1064007816113522a1c500831105c20d4c130879d011a10943e3811305ea0de41888637141a1d3c3a381950512296cb1d8b5902da1e7cb2f903285eb1d3c3b7838328160a2452d8b8116ea150cadf42e18e8e22fc32a874f0772003c0b088bf150e26a450083110d5a18dc3b782f5035e09743a78629032a0a24b44967f16c22e043f387e30b021a0ca9b87cd05c22d64151834a85eb1dbc52c8a0114be195431b86350f3a098c03e86150126108c3e381232582435c0bd802b00da019c0e483110d5a0a24b448b812cd20bd2543c8bf001e26a432a84530c6e18a43aa89a513ce28244fb876f14921fa4408941f076a52ccb454a678c521d1c31b8a090b02213c32a84190e9e299c1dc8a2c94cf1d3c31495370de227f45108d09025614d403e967294c3155c9ff4a5f916e0a2448f4a5991720a244904a0d813a026c5b04a0185122d424d4d69514551e961b987a4933f045cadf49058c9e193494748c38d061d940ca831b2a722d3ca7548bf8e8e003cb42819f2d3521fe022806f26d1207e16c8fc48ddf0a7c37747c385122e12377c28916d113c68c286c9231103468c1925f0d96496a03aca1305162782007c161012a003c28b807501a252143e18197001e1db42cb884310921e4c3f5881f015e01a411084f106361bba40fc637013a026c52c831b14911f0e0688075001e058404a87c28f8f0c8431b86350eba1d6c9e5821d00da03f4b2247c38a2e0c343a787470f861954212872d06a651923e1c30d0ddf065c1448a611e6d034603a948501a109a67bc9101058e407a068c00f0a2e058404a8075001e058406886550dde0c6c13444f180ea0584377865481a3003c18d84f1043601d431b81c902c2003c3b681990c520342278c075290a003c28b8161012a0c3403a800f02c209a432a84f10dde1f0a278c6370c6a1d5427887c684d3066413447c78642299a3e1c76d033218dc314821d03920342134d6a91e6d03462cb88490fd620f43e38a491e6e26744cf809f06a609a4111826280eb058404a807508c6003c18d807502c21f0c46188bf032e003c3b6859710861e4c42487eb103e03443c8887f00d202bc04d8a4914b921fe3aa941502c21d3c110826104ba21fa461c58b2d1d21fe3d6866b10fd22fe14f807582c202542c5968f00e9221e0dd822090ff4a549a9834f1c7d01d603a831b001d01d63e18ced0e8e2494007858b0e9e21fc23089a700ea57d429b854714264fb46e28521178921fe0cc800f0eda165c42487eb2d1a596c3e1c00f0b16058418683210f861e44b47881f812a118c0cb876d0b2e210443495230bfe0a244828a5c81a3065c06847c3801e162c0b087c32d1e02543a383212d42) (ReplayFast.packedGroup 6 0x16042be8bc0a1f343e422446ff8dfe1c0c2e456ef9c96130c26396eb9b6a554c63c4bc38ef2195a5e0cbc10d022f0a6c4c3ef07ca36acb758e471b120f946d586490b9e1c3cb74841d1bdd5bb60228096adbf130c71b56d98efe16629c4cc73098238da6f9c4b9098e31b2308c5810afa01dc30884049bbf09946734d079c8e5b5c6838e591b130fbc7214d078bca16cc2d885cb0b5e15f42bd84532dda32e471e83f107ae30fc6ef804116320eb4683841b080e392c38784b917be2f643bd85989a0f37d430583fd100a001440b883710ae5b7c6c48df31c52109c725870f2da24ba42638247049e31e4683938927e636f26f9c57d0afe197c6f996d90902392c25a80b12b0e31e2b76c3ef083a19242e58def2dd21c3cb75c4271c6d5ba630583fd25a61872419c3fd10665b42b73cb19186d5b962c0857f0af62edc6f286372c955b8e3be965cadc311145fd56df84b24b72b6ec60d27ed5b6e2699388ada315f42bd96d0adb315f42bf865f08f15b5eb6b83e507c638f2b6bcdb507de36aa6f9c57d0afe197c25696d71be611e2b6bc57d0af61c3c256854cadab01fc01556d380fa00aab68c70f0a995b3e03c96cd80fe4b8a1fec5810afa182c1fe56cb8afa15fc05a847a9067001441956c9818200aa723ce4707de397ab63c78125e50b862ba82e0893314ac24e84990d7652ca201c60b080531562ef8c54a5b7013496d56c5a8e613cab61c7710b294f9e0cc93e6ad8300fc665c05919955afe34586910a415af61c586b90ec15aee03296baad4f067c2cd529b8d6e1b8a872d29b03cd437eb5382df05923daa75ad0df21ca0f8475a56bb8bf60f22b5cd33707ba3d0ab5bc6bf0a015ac61d38487277d5a9e7a082cb201d5a7eb4f8274ad4719bc15856a1ad4225bc3438996ad431a24341896a8cdb19c43368760ad3f0284121465988de1962b4ac6670cca1d821bac18f06ea04e2b47c5e30d412f3637f8bcca95f1bf41a8461f8efa187a6aec7670a8a1a2437994af0b1d35666ae8d5903155a2e35a86b30b915a268c59197096245a2aefc6c32bbd59a61928876acbb1adc3705643864e086ab20c6b9192956de3b895b68823104422855dd8eee1c9aadbc19708ce165a7fbd5dd1fed56b63a9839b02aa054c3964d8b8d16362aac9c6b70a012aee2d785b32cde587424e801d07910a2e1458abb051226fa377d2990a2a01d63778074a8670f14b2094298bee1d82685d65d1a154fc610b9350a7670c440c6532f88d2166a5b2cb6525310a2e14f828b135d4b96a4382790c86590293cc77f0b39047606e80d9071a4efc0c5811d286d482ea98802b277e016413c419d833a4ecc9724d0b95b61a2457b4b9593822bce14f8af2964f07ac0fe9096964b06a413d4b1d802e007c03849c980da2722580c4ed1a161392537c4690899298690c84af2415282e2dd869e93eb209c4088a3493970e941d084288ffb19a424b423d847a0a7c1498b2e89eb28bc1498b48847b284c14a89cc833b49e4910416bad16025404580910ada33c40ce85830b3a166c68887630e8a1d0c3a5877f08a611a4211841914c205ac1d1823d258213d42d785bb0ffa01a468a805b26c64cbca1b802b090e2a1c04c817b02161a640ad830d042e0d4c99b89cb141627d44eb8295145d27d6b5685151fae4514163907c9397282c50985ff14291ff61d1808b012208f4960968f0ffa017ca1b44f58746022c048823d25822c645fd87fc847b16fc580416b8e8a52cc3a587430ec613d404a89cb02d616dc01385c72b26127c34d92af2cd2138c1b2963482d70254045809125822d4408494e10ffa0c840a980d9027e4efc11e834f2b9e58d455091ad23720f540b5423d847a595c1a685c10d45272e2da85c50d364abcb0a8b869217141c4b547fd8116590c08444f58e8a52cc3a587430ec60254045809109ea02543fe8095011602444e581792d2a564c48592c093970254045964329ce042c10a94292b9d21fe355850f2b6d1ff60348a6f02d727d40b587fd013a2c74593887f16491ff64e589d513ae273c2ff87fc93eb27d44e589d513ae27444e789d90b0218ac9f286f10d5650ca537c3531542047cb4a49f594160a7cad644f58ec61d143a394b300da01a404c817b030202ac64a95312d3e0c340818215042e056c13a835307020cec11c84f513ea282e0ca80af27e20e524fac9d513ae5a844e744f58e8a52cc485968908e60a541498a31141628bc50e8b9513ea1a0c1db850f01ca29bc67584f4ad43143cb0b569f8216054c06c80df286e1a742da85c526960acc94f5695a5fa056ab49c5bb17f55a3ea8e956102115a36038805500b6113ab45ccf1012a4012b44d2c10486322408f94e7253a4efca1b80cd0676056ab43c05b00e10bce56d85ff15b10b861be872e82bb057c0ae82e082cb1f9c3f187d30fb2059417956798ae21cbaaefc0f7296a4bdc9ea95deace71d3c3a18652ace303ac185427784ee220ab30c19f2cbf1dfc2d0564b8efa1962b21c095039958f6305825519b958ee94283e1247d54de1d19536ac0b3004607854315214b1e5788543147d2d8e9638b62ab9707cc10590a2ab0745941f49184904314e44104dcb8bbe372aabdc19f2c09507e318941eaa671aeca9955598df6590a36dc6bb0db54b7e36192dea7ab17ec9ea552d81e254b2a69c37b29a5))) (q (ReplayFast.packedGroup 6 0x37940cd856317f20484062882f17721a841b4897e977315fc2bd866b0cce4ef41a68b9317460d7c1528d16905f128422184470af615fc2bc827f0afa2fb44ba89731bca066c2b180c506a625fc35086670af615fc22384430afa20bc5f6497f84fe15fc2bd84530bc22ee4b728bf50c9a38b42598dba818b066c2be857b0afe2fb40908de504fe15e4229866909364ddc35093bd018a16c4b728bf512fe1c1c1a6835129ce0ddc05496568ac7048437d96bf0d22556495f8563081e55c43c1815b0ec24d6420e95ac977309fc2bf857b08a61784b728bf50c9a36ec63f8d8f2ae2055c71684ab1c9d25fe2bf857b17462e4c15882a51a72192469f44479ba2110c2be857f08a625fa221c447088615f42bd8a259442119497a8c008887110c0b996528caf1d3427b841a888f110c0c3857904fe111cb4a818102f61284229840727f211241d183bd0cae1adc3b084ff0e0614a44afc48f0851195e250869d04fd111e22181810eaa111c280448f8bc24b2c00b85c8888709fc221848f0eaa195c483c66926c5195e3aa863b094209fcb0e96d70bc24b2c00b9536891f128413f857908a64b8c227848f077a5b5c1d285e12596005cb7c444388a6110c32b448fad2a19a4332818309fd110e267827f08a6110c3348755120e18ec31f848f0b91133e13f85e12dad110e3aa8bc109fe110c5e7448f8c6e15ec6e8898b08ca22da13fc45304fe123cb12827f091e154c512845304fe123c4af874517722f1c3c087431c8e16042cd816f0a66133c5d7846514052896229827f091e257c3a28bb9178e341c96585530022005c2cd81710a0228941e44bb98aa253245d4c1710b3528162dd85bf077a37ca4afc48f04fe16042bf895f140a1dfc6e88bba940b114c247962504fd257e247827f1c8e16042bf845312be28143408ba90b3216842aa81730cae2ef25d4ce47140a1a04247827f0b0215fc3bd96f0940b114c247827f0b0215fc5e38ba90aa216643c08bb908ca28125e3c48f1ba209fa4afc48f04fe114c3a396248a4f049401544cf899e12f425c84a71b5e149c6d344cf9b5612c42618e230a4e38da247c27f1a0e16042bf857b099e2edc4a88953178e257c6c48c2f0766156424186bf08171bfc24785c9081614b2617cdc907ae0fc46174dc99baa0f6c61b4d898af616042678bc70afe52cc5db448f891e36225e3c57b0b02133c4a8857f176e28946e48bc71b131aecb374a2584fe362468386bf1c7a28941f88c3f076601042ac94c902f210325e3c57b0b02133c4a989510afe2edc13f8d071c8e0f2437f85c900223724b3786b7178e3b3c20595b89d9f15ec2c08bad2596145471184b11b5537261e48011163209fc683848325963724b7383e71b5537ce2908449089e103c0c096b70b91257e4af8dab079e37524afc3d707c63662267c4cf12be09fc2418d891a0e28941d98c3f07e238f2267ca251b1238f413f840712be341c22983d707e237cca468c2f099e0eca6f9c27f080e15fc2bd897312be362468384531be60f2c008805f25965bcc9714df3874e18fc1e092e3187e028c1d980412869257e13f840712bd37261f883e31851257e229827f293a15fc2bd895f1b12341c72396eb0ab22f425e7c1790302372429a495f84fe114c5e0895f0eaa1d3c221951f09fd257e229827f12be060432b495f88a62f0413f84ff0e9a106c32bc40725c5106e0bd84450a6909fe2be857f0af6114c13f841b17da257c5e784ff0e8a288423286571801257e20d827f12bd2f3e2be857b0afe03b45f64bc189fa13ec0c08755089d257e2be857b0afe2fb43aa9362883715f42bf84530836257c4bfd66117e1257e2bf857d2c9a106c5f984531c8e1a045ba8bce883709fc6c48d071c8e5bac20d4493833e548220dc49308a609fc27f81710b421d1cb2f859b03025934723856512fe4b8c20d8a248927114c2c0857d0e8a1d542cc85a102e6124c97185651755124e13f84530e8a16840b884fd0746166435f86b70d7659346838e470aca15f44bf895f2df109fe13f845309262dd62b296a6944b362471e83e31b69124e13f8e470afa114c24985990efe1e043bd8a24892709fc2298f3104fe15ac5ba8d891a0e391c2be84530e8e1dfc3c0897f09264b8c23296ef17b52dd6723857d08a605cc2cd965f0b421e043bd8565144b124c2328bdb180e1a04604497f8b0215f45e08baa8927283c5128681144d09fe6838e470b0215f42bf857b17da2efc76783bf077a13dcb7d8173030e028c0548a2116ea1194600827f008600eca8e427f8af615f44bf857f17da0e9c2bc802b0926121c06085c917b237cc37c93890aee025413f8b3cadf716042be857b177e114cb7d92e30afe2fb476783bd12fe0e9c6c48d071c8e10242e4848517b25bbeb778e3d083612f46da56fb8afa15ec2bf8bed1d9e13dc4bf8581177e0e9c6c48d070e8e14842428bd90afa15ec3708e3d0a2a300a767c57b0afa16045df857f17da0e9c22996fb1d9e113ab7dc57b0afa25fc2c08bbf0afe2fb4683845303025adc28087550d761124b7cc4090b915bae2508e29096212d4b7556f78892112c3aa81810a055236224844b0e9e5232a4ec52d0a5e1d3ca4e541d82565072b7ac55f0a59258e2ac8962ade715fc2bd89730b022edc2be8bed12ea1d3c29084892b715bc66e88bbc9783) (q (ReplayFast.packedGroup 6 0x1f060f785a7084e1f041a9838902ea05f40ad96028f830e241c594b71a5e1f041628e448f8307bc2d387c1287632b23e0c389071652dc1608d2e8f7707bc21385a683df07bc720422589b24a4a0f7c38907162e4472281ef199234ba0f7cb911c8a00b40c1818702ea05f45d18d01044a1f043dd81ef195a178c0228c411afa0ae40e28d59042e38ec61a8267260908965d18d01172239140f78cad0bc62e84306802d04a20cb4133822483df0ea40d7839b1746340412780390bae060c1c4818702ea05f416082bb1afa35640a9838303de1c24b6e92a8974731246be8cd9058232b25c9c38907052e465c884b11c42132463580c1098638d4250956297232e446808c4919b235f416d8cac97232e8c5c98b911c412e8e63583a9005e0b2c6974b93998a34bc1c48b93195a0b146be826119c52e465c98cad0bae00b42398b9117520eac13392e725c2215c5d14ba98fe620045d1c60d049a4b745d0d3591af92e4e1c4838b05be0b2463594b71a5d2e460c1875909fe16bc71d83ed186a0f4c66b8dd2964b0a948804b0ba8d6506a57cc58728b52a46241959e95071e0432c448b824a122c2974a81807a5b2240dc81b107d188637e877b0c4128966258c5f198128662d785bb0d4105761af815c940b1ae4374497f97ba38c24b9c755275e0c224b1d1b123520f648d2495f835e437c89682c71f4d241e2e88f2490df19343c4447f88fe47b2417c1ab16491ebe97b92bc8e7f52d49ea92de8e430e343c086390ec10b8e18d83690d060b8a38dc77d06461ba2381c6b9060d199635c88768caf4ea432945dd87160e341528af88b4f00bc68d85a7184a36e41c4875d0e960e2c1c68db30ca6192c5ad82a516a5169e2d3825d192e31246168d6e8b4f321c6dc838907160e3467a8c25049a2bec57c85a7296e195a2d3c5a71ade0e2c1c68af907122bec62d85dd0caf0a9468d45dd8ea60e243a5838b071a330c6298da51b7e0e041bf84b50e4e15cc57f45a7871a0e2457d87530e960d4c1ad832d1616346c6298728828700f4abc814325f916962d28fd5242a12cc93845a59f9a12fc254920c8b472004666459b8ece1c6a23fd23f096248c2188c65f08fd072e18885a50b46072c1134311a5520c443d785a725c2089a188c5dd2551057637982a506221ab40b2815d268516660cf810a82bb0c44152815c8af315240c994b08a4f14fc42d440b8d2a1a342e4427f871a19043b040c5881609fc22996d7018a154c2bc85e10b3616640b7877f0a4e19a426a8698818b09fcb6b85e1081603142c0857d0afe114c5da865709b615ac0cf85a12cbe1d1448386988caf114cb53840a8af31dec2aa85988a4f14c43a18598899f04a4293440d80765b52205d6d7099e55742bd80c50b02133c4a989510afe2edc2be8bbf04fe136c24183af0816103435f81792991157e076841b83360422207d4990e2d03162678453018a106c207827f29421c842ac86a088872a4423289a48837106c18d8443018a15f42bd855f0af230143bc864d180115e620d865710de1fac0b195388abf106c32b8443018a15f40b1857b0af2157c60045798ef215e4602465784fe19e439f87370daa0fbc3694579ad6a21ba2afc41b0bfe3962221c0c50afa15fc3c0844317de119450c4443818a1dec20d86c7081e1d1413f8453099e1a64b6b84d509b62ea427f441b881e0314229855f0886106a2afc0c50afa15ec601877d180211945104443861a110c3a280ed033e5a9c08596db26c5106e0628443081e1d1413f845308365984b53877b26c613442678698888715f42bf857b17da1dfc5f8441b818a09fc2be857b18061b7c6b183ef1ab5103e062841b0ef61dfc207827f0cd61d1433c873d0afa058c39b857f08a6110c5f98bf12d4e14dc2af848f061a0c54a0a8b908abf15f42bf835306de0d6c54092ab1741123e38b94392cfd110e062827f0cd21d149b1441b881e09fc33480c50e8a15f42bf857b26c62fb2207c27f0cd203143a3874308a6101c224841b25c5031613f8453018a110c2af840f0cd219942bc848f179e13fa247c57d0af6123a2bcc40f0abe110c062857d0af6101c247c6db17b1103e26784530abe1c0c32b848f088603142bc857b12c6103a32bc3a7074a0e8c87c440f8a4228146f986ff0b92103c97181870cae1d82381c48f0886031413f857d0af62f6426d96d6891f15ec24784430afa2892247c55f04fe114c203949d291a0e9c3348483077a123ca4f870312bd123e13f863b091e5b5a2afc55f018a110c2bd857f17a215f45f6827f08a6101ca4e84d50851157e221857f0af603145e8857d0ab22fb2221c4531e61031622984430b3203142b58442888f0c54af840c584fe128406286c70d39110e06286c7094209fc34e857d0af615fc2218bed04fe114c2af857d0af615fc5f686fb0942101cb0886692939031622184a104fe19e439e857d0af205a40b187370afe15ec2238bed12ea25cc6f280c51506035441783532a2a2fe437d96bf0d161a443928b932c2255c42078c1512fd2e4e37d96bf0d161a4439292ef2c2205f4207897f8f061d82417c4470afe110c2bd80c5150603546f284a104fe0d9c62b882f277a02fc949482f8afa15ec2bf8bed17264ad468b82a51746158e09587070699031622384430afe15ec2bc827f094215f45f6897512e6) (ReplayFast.packedGroup 6 0x41e2b18c3a5074e2584a2294ab26f214b44b7816f0e861674a12562587420e8cb0ed21124720f4c93e561585b60b647eb5197a2120b248cb5611a5f214b2af8c0df09c957be8ab81031f194e1eacf83a11b6745a40818f9e82af00a41d08019074e12849c38db301c6055c83b558780520064ac355b987420e3c8d64c178062176460b92a8ab5b0c3408655a9874a0e9c82f851b20e5567e1d083a3255d537e35c871a9d4f537c0f58ea6aae7177c954553d87420e9c9dc921709673f5c2599272a94318e432987450ef2325449d473597e218e491983a3074e256ca9e893b0e6a25f407694a10ca554f62e280290642073ca1f93a704560ad2a9bc93b18fa25f2a90c46b280b0e8c1d29404a8e315240c987670a0a4f7ca388592aa3f11bcb304f439e86257c1e99336a04f236c81388e2977b1554a224bbb977a2eeaa8bc75504e952863a28502a93f24d463e8974a93b228463e88b0a9331db428b858ea4830e841d183a7248247c42559234a8ff51fc4c78771132551fe3b5876d1319409e813899091a3234463e88d8a1070e941d394ab0a5a05ec3a792d8a04f14f44c45017a106405c15f9026a88b0e941d38c92a7d74faca2248db91b6150c2a4898091b7237429d88daa84b50942a5854912c9509646b854511b9508e3c09424939711bc4e553af81aa1a24a8a419d8b8a00a42da83a100320e9c071869f0339155e2ab9378a713067c93c53658d2658529adc3a5074e1becb7a52438ac24de2919c64324651cd61db941b0a161cd2919c3a3074a02a42284f23a7124d6c9d79439284617142da94351e463e8634c948c9e470e841d183a728fe3e84791924326ca12c41ea9232a4870e841d19242a91b0e841d3946a9f430e841d1947d1f423eb608186e69f430e841d38fad241212d47d0547f8b8a16d43504fad87460e9ca3d83d3246612cc7d6547ba4ea12cc7ec546ba4da48442589280a8b70e8c1d3943b81da13f2921d24307aa4872a1cc3a70a221454283898f184a25d2a1ac7790e5a1d3c32954238b8a16d42e185bd2846025445c829311f1508e9bc8539012a22d414988f6a75f4e249ad83a5074e23749d785450a72238c64988daa75f4e2446e935b1126118c28893af24b1501631b8448a75f4d6c9d7938911ba224c0cb851108c616444218793005200641d183a7280a48cc25980e31f59501623588d5013a2374231819707aa02ba9d7d38911ba4d6c28883a124214e263c09422a6f30484a55536587420e8c90c8f0323df0f848f748f391e6226413e889c91e70a4c479535b91ea235a9abc3a3074a18a43158451129523d64568095052623d2982c969052e23d296ec3a3074a026c04e92dc8e6302a439852e7925e31f44ae52dd92961cc448b52bf85b64052955cd9d1116031c977528d8b5e16ec32b52719fb64524165928ca47f0c94a3d520da57a52a28b3c31b155d44060cd94e6a1f311acb5d50dfa1be2bbc28a8ad6a1bf145c2888adaa03b0d6c3e35019a31241c416691d09fd35aec7f2c46b0ca93f36a4394a91a293e4e3be93c89eef3e4c81e82df23d13c9679282db17753c967928f51058a3cea792c2c305ba407278bd45923913c4ea54953d04f119b655e828913811276336849c9d9f016c3f64e898a2e3a22723c2891571391618d93209c83145c18d94649c7717dc3618cd69c6f47fc92f84c91f7938d60c9853d27610fde28b860507ed38c63bf86e1195a1ba262dc5f70d6e335a593cb272bde316a200c42b080138b631b944092bf437c4af4e0593720a7c7024e23912a0a244724e2195fa5912702cae1053228726f9c6690d4128c67eb8f4905923dc24ebc29914610a3e4e0828f13ad379635c95169ba72754a028b429b9716c4ab94dc9959e11745764dbf934e0a2452e4db981964bda3dfcccd0f7e06926d9d04720e612cc7a44da58d6e3c5a6c0cd811b9641342e6904a9b1f1a2c34885c89b13362432793649b134804326921e9afb41e4365907c9adf55f4a654d6388124b8a69ccd39172934fe0cd811d021534e614d8299145d13d627a82952b5134be95e82789a37284c14c8ad89a2f51fc68b8f89097a3e5268bc4bf098246d2683d2a32cf934063a1834e99eb459c253917099c73e9c25c8fa099b3096c99e4cc5998a3f5425e8fe2998b12fc26492868013093400442278356016c1d1803b2da50026133860d26f200241134cad842e550a654cfa30982488264bc2830532278263fcf4d05864062635cc6b1fd207dc8254c6b840207ac8564bcf8b822f3a62fc29b05060a644f446618cc2424a0e1c2130385316e5938fe503ee40a2593c201164d315e81486c92059314e31c800e989701f41314c358e8a32a2617c20b03fa41e2616c88b029930960768c158d6e13fa600c40b2cb92fc63bc93c897df059c3294bdd8d8658c24afc95f209d2f3e11788748acf159c3bd859c8f5f1ebc9e04bc788765aea5e0c5e10d412ef616482db05be3da25ddcbbb058e0b6488e4bbb9f2a0b047bb4bb9839e09e25d4d1e3099246ba5d1c6b92cd11b66355850f0db1189612886250f7e4d6a5d0c5431e252e462d885c10d411f0614d829f13851eee9ab869a83df39043e08cad0f7635f46248d0103de169c01684231c0a0ec612785d903d6099c32683b08f8307bc2d387bb2b1a35f23ddc7c106a61d4c3a587bb0e59)))) (q (q (ReplayFast.packedGroup 6 0x224e46d88cb0db226344498021074200641d183a50bfe398c9168071076e254c919800f0891224e72288da8db3236c7228f6511b63ce445a81510db223344494f6591b615c47b246d9825e1b627b2c19702a21db4a7f88490fd60c6c3b683370cf21cbc1a983949c8b114c7224de188aa11844ab48cb8ef655ea36cc1510eda53ec420886903321aac46d831b1eba1b646f086790c0a3d9446f88cb20bf1de4813cc530ca53d961d083a701be15ce2b984ea9ebb066418d83369bbb1db46ee4f398ab65112722c3a1074a378e2b884288f170e8c1d386ab0f1523e679c8f5d05923d9246dc8db132e17142da869b02a20e841d3831b2b3e0f3c27488f9048e0d9406f838722ad29d653a84611329236e0a888db1a23091c1e74c7190921fac5c3c36906364a425bcc45307420e8c48448db86d2236a47cc3a1074e040c27448db8b8a16d434d8b7907420e9c46d88f90a6e138a47cc15111f209f44908e451251236e2e285b50d362de446d88f905262e1a47cc1510b8a16d42e185bd11f2391447d48db804a170c1d083a5074e14dc27580df11b650741219082970f054445c9321063623125bcc3a1074e15942714a7588a61154a02895a866718c4199499f863e58824bdc8d102a248a4499c5ff1bed23461d183a70d561ab4a4f487b8afe15f44b8486387460e9ca4e47dd8eda05441d183a70daa323c3c5c6ad2a6d1d8e1d183a70d561ab4468459592e231f44994151a8b605441d083a70b2a218c4bd938911ba1d8c27184e50f1619e4067899106e61f74813898118e21e8c43d88f68fbb218c0a8897b27121d8c3c589910b2a23741b983a70742139406784e30cf2171401483a5283a14b44a082b5277a24d4152950f0fba1f346f1830d26cd1d8e431815112f64e244b285070ec525ee4bd8b8690c7142c3b1478b82a24d923b1c59502a20e841d283a711b21d8c4ae84e309ca19e4067886312ea064c4cf869312fa15243b383732c9e25c4a0e893f1c9a1e2c9de82a51261267e3b1895d12f743fc431c3a702a20e8427185c50b6a067c93c85670d351d8e2ca88d902a217142da83a5074e12842888975033e167493c87630e861dec0c8897b0a5a25f434c897106de152c3408f592c9d16562ca8a7502a25444839850702a2544453a88628b2b29d42ca899e94eb05441d083a72be1267ea1c816b12e905460a88569884a19520a8d45b02a2142c2b4898d053e22e2485c30f2a711656287890a8ad356a4a2d81510a6e29d48c585530ad615944c3899712d6045c0c893df06de50320a8c5370ad225d43ba8151287225ec18d859511b2463cadf93b112f916562e285b502aa15cc5bc41518ad225d429b85c5005205442ca82b31262267c1aa8367127e534c46c4595864a3794839415192ea14dc2e28029074a0e9c4be836920be25344cf8931277a0ad4a0e897102a223642ca857682a305540a8923e933f417c4a6830f08aa4f9a2b4d5a90a6e25ec3b7831b0ad234445de88d9133e25c22b4c97b0a6e25f48c788d90ad246e28c7c3690d060c6c3b783a5074e0644adf848f0226045c376853512e133d667a84bd094a463aad4c4252cc1561e0bc810aa8732574289897aa763045c2ad8970a7330fa41e891bca70f0fbc8f8526f930250744a052298c5618b44a99233124146e64ae897b0a2615b44ba518b8ada23825bcc69b273129d6a2d8a750aca2de2839d43912b9417e45892330512246a2cac45506de1dd40c9811727621654067883f2732218433c88f698e3064408b813691ef1bc43b4871690c7142c4b2471b82fe1d820dac0390bbe31c20abc15705460e841d188f705820b1c164905f036a218c38d961a90c7567c8cb81031fad06d647b82c7079e06d40d9815720e6218c1d083a5074e45a48c5917d23224ae4638507387420e941d38f9f09ca3edc7e38fd10a3612acb18505fabde567a638cc711cad23de33283a320a60e84b22904682af19941d083a5074e0afc15c82bd057640dc7a4904720be41cc83e81570e3641dcad48e5718f641ea38dc4df2b0d0c1635c83048ccb0f3c12385b500324b221e7c3cf0b6a00640e283cf2b3e00941d083a5074e085c33291f7240e45a438d91ff2372532c21293792422146c47b51b984c256e238dc6650742484c1d183d923d919961e7959f042e0e841d182a1071e24941e785b526b10f3e332871b079e10948dc43cf87460f3a8dcc3a324520f4c92d5099ab3e008400c80709b6759441e7c3cf07ca48ea23fc3a107460e9c23f83d324de12c49424925a3720f4c8ec44818afe15f424047a18276063c3d0471b8742411cacf871b05760b1c6d948638206567a38dc3a1208e449438d921705be0b549c3471b8742199438d8f9f208e171401485b50566218c67c82d3064a45a2431c3a1208e199439282d923591c6e2e280290b6a006426f90990d411996acf85c507420e8c1d283a72c4a59748f691f7240e411c28d86652c62138c27280f9020613f48b482cd057646b489295051c9a52ac195833b12e2438c1db88628ccb0e9c1d0920700420064acf8071094212b490b84af1f3e1994892810305764ae2332d59f020616d4a6892b50cca16d4a6892b506021c6cb208924acbb58941d183a72cba12ac91883d324dd597600c80212b3e01c40f4965d13e3177c4f8565d8746594e829964587a6) (q (ReplayFast.packedGroup 6 0xc5c4b783a7074a046449e941d12c21334216815112ca14ec279cc71067111de33f867b0f8910b618b96a10b8a16d418b869916f10d8618b96a086731db42c7415f8482518208cc15f02d604620afc477099a0c5c28188d70d0217142da86650d320cac01483a100320e9c071835f1039046623b8503099a0c5c08c88dd06b6235a08cc477062e0ce49bc811912ca260429f815e82330ce49bc8477099a0c5c1b089610a7604640ae892e867314dc2668477062e05442b08119085a259419c892e885b14dc2b084cd08ee057c1adc6f30332407219cc35b062a4c820afc477099a04640ae89348233133423b87650de60c5c0a883a3074e31f443d85250f2625944b0895d0232149c4a5815f0fbe1fa44298631122e0d6c948831f06720c344738223287d057e42288270fc2164c2c793fb02be10b4279452782a248cca908917115a25a4adb862d26e914961d183a718fa21ec26684770eca1bcc2e285b5062e199434c83a50d020d844ba88d11302149c23a87e1249a48dc42984312452254ca90898c86c311dc26686f30b220d840cc87c688ef140c33284cd062e0e8c1d3896f11c611dc63e897d02d626444109243131111de332850311c6216c42186651276140c47186d5099a1e2c18b896f0af61db444e8989023214e436c883d1056213c292852308ee256c919876288ef11dc30785390db22104434888f072e0e841d1862f08620d5c18a87dd0d0a12c437591f29087199428188e32486210a44ec6650a06490c47148438cca140c471884310b705ac4c848438cca262449d84cd062e25bc29c86d910921fac18a92908ec71d8c49646d98eda054453a858e8dab0e941d386ed0dea32344c445038daa199426686d91322064c0a8876d062e25bc2818593107e4ca4a4b47638c6218b44ad952113291b6626686650daa1d8c3b786d88ec70e941d386ed0dea599c4c446d9899a199436a831712de140c3c583a3074a0e9c36c895b246654842348dd1125a2654b7b887b131218b43b1897c8db3133433286d5062e25bc281878b0db226544e585531312210ca11892c9087160431888530fc2210a36cc6650daa1b64464484390b6516c4be46d98b02133433286d50f1618ac4298811013a516c9f2897c8a071e2c0a883a3074a0e9c29b85410a8e26244c894ab0a5a37444e581790e9a1bb44ad88c9132a140c2c0862b08be1dac4be89f510a51b5609784cd062e0e8c1d283a70de61d9436a8537284a150c2a589cb12c21e4c4568969295614b46e8817902f61d344a592dd26ae140c2c088532cd6257236ac363099a1d943798665062e054436c87932d421c5c43c886906361b5236cc3170b8a16d43328699099a0d8c340812f06560e841d386d9103b0e0c9ca46d9862e04bc40e4665a6b60c5c332884308de1b643c6c8ad053e25a23b1c78d10b51b663328763113a15ac2a083170b8a16d434f86d8913b22744218665099a0c5c2b5846f28b605ac46b88df11b217fc1db9240916b05ac46a489d90861d8c33284cd02a20e941d3889d0ad611bc4ab85ff2add227642184690cc9218e23a894c90871cd43324793899a0c5c1d183a70f251d8e3328735099a1d8c4c2831712c219942b58469129e17fc92083b728b625c23b1c66508de1cd61d083a50ad610a2332c1510cca0f3c14988b48ccb1cd433288b902a20a4c1e74665862e199447a8151099a0c5c46688d68ccb0cac01285c30a721d8c2ba8095048605441e7866521ea41dc127927e8ec714e426686f50afa1de40a888430ec61db49dd883d109e18a432948438a7213340a88ddd107e4ca469a4735899a0c5c0a883a3074e51fc39a8969131a2614410853912f231f449c88430b1e210443486ad02a20c5499086d506ae0d6433c890305c2237a421c3a3074a0e9c22996f71bc11cd639a829f11691cd637a87350afa51fc266831712ca1a1c4bd4735a8fe0a7c39a47938d561ab497347358dea15f4266831707460e941d388ad104214e445888630d5a1cd4427883d2932114c22d96f711511cd6315862d115248cc44e459587460e9c35586ad0b29133626687348b2305441e744cd91b6263c0a883a5074e1334a0e935b128e265c3b385910ac223840c98363022a531a2c8c8db131e13349ad8997062e25ac2a281510b8a16d47d044cd899a236c4c7831712d6261c29c952112b205441d083a50852114c462809d032e16444218793015e01a4acf44cd862e17142da84cd0aea1a7c18b896b02a254f418b881d8052006407144cd862e261c2e285b50d32265c1d388db131e54844ac88c508ba133440e842524ad207618b868912d51336a90895911b6263c6b48841103a1bc418b896b0a7223a446d898f032e0c5c4b58151099a12c41b494b0899b033c18b896b02a21a2426648e9862e25ac0a8953c91b7504c39a48938f023cc239ac8c5053e264a36cc151291916f67818f0f07a63cba18bc5c30b6a171418b85bd0db223ec46d88cb131e1c24462829f05320a244c988ef0e6a24a236cc3170526231218bc31728b61b6445888db053223a4173870905120a7c48d94a112f10c5e36c89211126516c46d89310d5a22c418b88e9053e417c4bc43178c0a0c5cb5549219196236a449c6d928b625d236cc8db11261de436c88cb27922962449c89311b6232c36c898d117211c4919828d1241) (ReplayFast.packedGroup 6 0x4efa23fc5432c9d10f621e89de88ef1af4b1943338a160cca22dc76521cd09be2ec826e886f13047ac4393832215ba198d3db10b10cbe2eb861c8647026414496a501310c16144809885db0c84181429d853a09f613e809885d70d541878b24853b3aac04c8289112d05b60d681a906460c1209bc0ed2b2502be7a782bd203502660578477026e02642928470813302bc176809908b60cbc22e85251175026617680af053a06b40d481ab2a624b5413987550c521d3c45d809902f6060443683510ee205b414a889682db0664451889f0af60cc4175816d118e0e4c18793e70a76151421b416d83320df4448830f054a04549f3816d0a8e14f445784379156532445942eb835a06a40d5911321aa0bac84e4331812a133214ec2ed053a02bc198829f0656069c0d5832f0a4a23b421b835304c611fa21bc09d032e06a40d5953104e61d54314874f02f606044368937086e0c3467644378eea4a449f387e90a6e204421c8437076a0fe4280853312ee260c35880e50a390cc6057829f035a06a40d5953125aa09cc3a7961312850cbe23b81a903564b544aa42ed826e02bc292898b053e22da175c32f06620bac17693548a4b06a40d592d4853b02bc0d481ab25aa0a72291c5132c4d140ea57837e853b02bc23b829d0a06116c45d845d12a9140e0d381a91fd90a7609b898b053a22da22dc137015e11dc281845b116d140e09b80af08ee119c22f895089e7404c81182bd1e89133645183591121116e22d88a688ff23fc1ab894288ef02a4321882e826f02bca9881a9035609cc0b987470b3a02bca9881a9035609cc0b987472d3104ce952903c815f02bc4788293113502be0d381ab04c6226c057829911c902be23b889b026e24ac3bc92f51226027404a88cf08fe243c08a83530322069c0d48459099a1fa43d18795026602bc06a8069122a08641938741124e390448f44cd899a11dc1a992912826247a09bc0950e1224ac4678383026e0e5c48e447f835a06ac1bc9044826f064423f87e510c21fa43f087a30fce1f4c266836f0352045c2a186f109664dbc09b8523124e0b2c2398ba3184a2434a538918899b06a418d830f124e2e8c486447788ee248a259c54311ed11fe1b481ad03524d0c186830f274e243223bc29f113510ce16a9016872f04ac1cb4431849a4f12216ce3b10ed0fee31c8972879f4ee443593ed09650e9e0208070874b12f42539208874712e425b84a3241d0e862a0854b0a8e30121cbc1ad03561c1c1a84393913e231c4519535115d0a2e62f828a862f00640c080a3014e043c540810a833b0da41b38a7e82af346c14f829b136d05460a88ee907c246c20a8c3d507a63bd2014c0190d1a1a54a7c402587c2458200cc3170b8a00a4159802502a2055c0ce8019064e44221c8ced707a63b8a1b0c3d507da45e218bc025064a0e8c00c815107420a820cec151213100860cf856b24f100660a88019004206741cb8025062e0d84237861e86c3054468883ce862f0e5c9198393072200941d383a5178a0c5c14f8957184a59041b04317a4662f140128151074e22a445c88bd184a5904b0488b1062e22821e7c3cf11320a5445e43cf853e0a4c48143a5872e3e4c012439782a23444479436182a224e44c68b0b12f10c5ea39941a833b01c4acf415f8e9e1caa08cc3ed21d100960a88397079e091c097819d06c20464266831702a20e841d285750852114c0128f2306f6250418d960c804b06741b080250b8611c4919815f08610e5e0a8802500320f3c1238096833b516c1b08735033a0e5c1b08bbd099a0c5c1d384690ad611bc4a588b5129e255c2a085ff24e90e5e0ce8361177a0c5c234894b10c6253a0cec361177a046418b83970ad611bca7a816b033a24f4456950b2609067626685ff062e06721cbc3610232009400c8397076e24fca85856b0c42025a1cbc3a7074605449184361823213341d183a5074e0e5c2198361085a25244c8941d1312516c4be847507f611bc4ca85ff076e48d2216c4cd02a217142da83170d320e5c340928706c20e5c08c83a5074e10b429f926f085a14dc1cb853f0e16152c26686810eca10cc2c0811902a2272c23b8595130a18ac4994477874a0e9ca0e855711a510b61b4842d072e17142da83170d320544014801902d6038ca9e442d872e1334340876506c204640a883a5074e2504468941d13021bc438b887910d20c6c3d3436182a21334216839706c21514279436186c20e5c2168119099a05441d283a7129250744c4853906722104434831b0fb910ce1cb84cd08ee1a04219895a88ef0e5c2e285b5062e1a640a883a108fe485a219d233125a5484464828d132910c608c894512220a3445243fb885a05441d083a32ca10e5e18b8397129648cca908917115a0a344b44397885a0c5c1d285030a4a17142da8699072e5a8492543978a4e10b4266831712de1d941d383a5023224f4a0e89610de2140c292857d0f2622342e285b50d320e5c1d183fb086219fc33d8593244e146c915856d11ae16443178433109611dc3f788ad07560dbc01987a08b230c5c1d383a5023224f4a0e89610de215f426687650f2605444298827102228d42c84593862e0edc2c8d45b12b910c60a883a3245e10c41e98df68a4f0c5c1d285030a4a17142da869907420e8c1b091fc8a4b0c5c237878c8a07))) (q (ReplayFast.packedGroup 6 0x22f64538371095e22ec6948c41195522ee61888a6916f06c41fc83711a52310444f41b182ca160c2c288b70362151429f8293144106c645388b702ca0dc445d84bb095e06142c185870eae16141498a2d14360dec16981b113fa26f472489f306420c1c6908d569177229c45b84bb06e20d4c2c185850b1214e41698a0728c922de0b288b3116e229c0b283710b0622e43ecc35305a60b1c94887e30fb24c1c1498a1706f627e245bc1650b0622dc45cc293142122de0b285850a76228a453c8a7183122ce2c288a38526283a37ac5830b0e145c23ac50f17a105964538165114614fc37a85370eb61d443a48583012a274c5a38475053e2d0c3938d2918d213146d484231785229e0a9837091471bd42c18585012a2cf237ac16506e2151429c86f50b0e16145f9837d16691bd60b285050a720dc41a986f506fa16142c48b1f2bfa16142c48b1f0eea06643ab830f06322c3c5548c9506662c0a37ac1650a7215142c28095168105962c28165012a2caa310c1990a1a1aac3c841659146059404a8b3282cb160c1b888a3114e0d4c0c4858706f60df458a8b290dea06643ba8165161a273414f8289165e2bfc14c86211549229e596837d17c9228e2c1853b012a2cb21b8c585012a229c1b888a3115622be599853b165522ae2a285391681228e0bf853702ee056c45388af06e22f5c1b28d250b0a16246bd8d79084610646b98d771b2212ac28d8c7b17562f7c621870f1a32365405f92b50d3a0c9470783b71ae90dc645780950b061614459847506e235e421184191ae6228c6bb44758b06161c2c28b37167a11d45964371914e22cc1b888aa916722bc453853702ee05fc0ad8d25012a160c6bd8e03116e108c20c8da916f61c545a38be504b2130c65594551c6522be453853702ee05fc0ad8d25012a160c22e88af1af622dc4598b2d06e22f9245bc5830b0a2cf41b88c049167160c2c4853f1792116451648af914e11742c185870b0a16244578bbf267e2eda457c8a708ba160c4578459142122be22e88ab0b0616142c4853f140d22ae2c185870b0a2fe4602847517c911762c488ab0a7214ec5d9845d142d22ae2c285891156117462c48ab941e151451348a78a6e1d443a4872c9147146c2558bd882cb1ac418782a502ca0e52450cd771a4e054c1638c62913f328428d8caa8ffb161c2c28d25193a1ff45124897803601c244acd31058e32c2277c5870b0a146c27745cf8b9e174c66048918eaa54aa35dc3251409171eb3d82df2ce916de1448299157111569ea94b48867097c0a792ec872f028c05387d086471794a2943058d7603c427e42ef8f021d0200bc017013209942db4017834e06a445c8099002e0a24460401786460e5c17780170c6e0a741a986ad060a10cc45b81991c82145c22987911786231a219c01709260c8a1cbc1ad03520c849d343778d56143cae942ef860a227a13ec2df1ecd007e2a188a0802f0c1400b809504f9005e448819105de231c3b488a7002e0a741a98433003e0e5c45986f1022e4ebc455856506ed10ce448819105de231c00f839711661bc42a181170ed20a741a981ad034e56fc207830d0cf210ca177c017114e0bbc1bbc455116d0bbeb26801682db306c9698cd0803f0e0c14e401781320a240b68017053a0d4c04c801f0b7e224445388b703261dd41e48e410666230409b88ae84fb09f444b416d802e0264144827d053a02640d681a9116e225c141837706fa225445188c70de60bbc44f8bdd02da22bc46086831eb90bbe14e835301320c3c15282ef2521005e1919403002d16de1418e22802f05ac2db85c7002e547c34d48b9843a069c0d496431639005e0d681a7002e11bc89940178f02009c00b874101c522d638581089163018ca8348ad8336056a454d03f05964032452c0a700551f1e0cb87c68ab7120ca64855b29dd228608b93c32ba2576a44ed3d511371134b5d489988be57a235dc4fb296a1aec159488f9e5648541f3925c9033206442e488d8eaa1d1c37141718aa216740b894c890f717cca14479186361e44a9c4019803234fa43cc0191b1d21d600c928c90e30064a56486d80322f3a435c0191801218e00c8a8088170064205440d8032103237fc0190dfd195e00c8656899f0064267485b8032482a42cc01928c5214e00c968a823b006408e484b80325082421c0192d7d20be00c8b50904f0064a33452180321482410c0192a49207600c948e8fbf0064a7c47dd803250da3e8c01929991f1600c931a8f4f00649b547a180324d123cac01928d11e4e00c94808f1b00649be478b803221c23c1c01927511d8e00c88748e6b00649a0472180321e0a37bc0190ded1c6e00c92c28e17006496046fb80324b12015c0190055172600c85c88dd700641c6957d265a532a36cc70f0c451b5634485450e2d16863a285a08d3305f438d44b386de12ca1d2c4b9074906d625581b48d0b0de4a25467f86a63c9233dc6fb0fa1199601c8c548c6302944e4443d833e10f223bc5c708ed09be127826e8c5b00e4ab9462b8eea53ea310c6391771177e2ef89068c3f160c390461d8d66362a307c559179917160628c648b8703146d045b5818a38422cac0c51c19164e0628d2a8b230314652456f818a385a2abc0c51bd515060628e008a4f031470e4525818a373228ec0c51c0d133600c82650132) (q (ReplayFast.packedGroup 6 0x43ac22c8463159923368f5965081df03bc066462b88c218aa464c173284d231e1c580eb031514d6a4d93c88253008c09492f90a692316ac7834a91830c9c1fbc77f140901ae3b6819700d60fda083c38d01da066c08e8855020e01bc42c48a9977622a479f48bd846e049ca2192d8917707fc1008f3491730cec445452989ee14a429588b78362021c47e48b38ef615ac2ce48b1833e229e076810a9147133413d48a180c201740c5489f819619d4641489584ba35aa442c66f027e062a441c4df2ac521ee18792908ffb1ff443d8fcf09863e7243dc4ab095a3e9a3feca5f1fb91fc6042818a8fb30c9c0864087810e22c23e2c08710f51eae04396a28dd7021c3754793810e388224ec08709391e1604391008033021c00c427f810e09fa0a1c08702851d860438e50823b021c08e475b810e2bf23abc0872d291d2604394328e6b021c87246f9810e4f8237ac0872d7919be04395788cb7021c97e4609810e39522e7c0870cdd162604394e68b0f021c3e24585810e53a228fc0870f2513be043945688cf021c9b6445d810e22120e6c08703990e7e04386f88733021c9bf4371810e1cd2140c08725fd09de04392ea836b021c32d40bb810e02ea0d8c0870ec1062e043818a8167021c45883c8810f16242c380b31a2a06c404383a916ae375a0d8c88307d2021a0bbc36f27cd021e0438e39084e05da0d0c467159905de0bb8dac816b142c5ea40b39a86021c71c80b5016630ac441842107de30ca0c4c1171c69061612e8c890b624d2a0bfc25d269905de44183e90de9059626d9550816b0fd444140b387d2220a043c165030a05dc66d817f02ca1d5c0c280b504ee072418488830166174c0d0851f010e12842c38c1909c255c495a8d4f1aae344c1cc95fb036a198c3f786091aa505fe0b28757030a02d413b81c90612220c059808702fe306427092b508ba0aec1f48d1e816b06c405a80b3010e14dc2c3858505aa0aec0c48d44836302d405981651ada06c41648d128363021c29b85870b0a062669084e2816b02d40b2875b0e92108c6aa86510b9d02d605a8c1902ff0b4c05940b58362384c059875702ca1d243718cbb1106334c0bf82d5016905fe0b28189030a05dc0bf8d511aae356420e84ef1aa506c60b280b30362308c16a8c46816702cc1cf817702ca061408540b59bce220c21183d91c3d02ce0598371193502ce0d88883016600dc14080b48167220c0d880b3016b307470983d3193d02ce4418c6f05020e7c44180870752059429b81c9016613ac64e938f1c2602d41e98d22816b059415e82cb1ad902ce0b28757030a0c2414088830ba2021c25083ab0ff21e641d481b1016604c43c280b507a60af46118e131aa11e161cf80870a6e161c2c28d2109c902d66208d188167035c05880b3016a3434b3b8d2c836301a40d8475f849e306a3a8c0952c01117615d8d3085d309540ff8c16836332140b2c88302ca06c417483ef07ba1d7c70984231b9d0ba617484231c110ba61f983d908b906c60b281b1019e021c29b84e50dea32741f4889482cb05940438c1909c20ba437a83ed07d2117622e8c388deb0ba42c385891b5a366c1fa8d15185519f6081821c8b0714ec51e43118806003418843718eb61d242c185890846329c3288bc482cb27ec0d883710cfa220c0b285830b1211c20b2c5830b122f140b2467d910614dc3a887490b0616144fd84230e4e173c6538e1904aa192c3878b4b181e302404a853d1531173e2c1858917890dc644185cf19820dc46e189fb0b0616242118bc51c3d0dc61008087094257ec3fc87b70c5a095473342979356268c29d89a4836306140d882171a9506c604385370b0e16141cf81b10bc64d440e28015160107ee2e88037075506c629b839f010e4d4427641659cba368a043c08704ee059414b81c9030a05dc084839f04390596441818502ee35040fd408786e2021c441816503621bd4174845d9c26375a1b8c277110607dc3a487570dd20c9c14b40878362021c2c1858518c105960c2817706e20424aa88164852f06c404385830b0a0a5a1b8ce5b02c907ee0e48ccf03f6307214bca3b15ae14f456a41b182ca0a5c2f081b1095e33ca14bc1b10956128c6d641b182ca34a40d88da9096e38920d8c1651a5217840d8955318d106c60b28d29184105960b285370ea21d243934165810e06c40b28dfe8363160c2c283a1036214e429f8a94836316142c183a1151e15145444165810e160c2c2816514ee29e20b2c5830b0a15242a18bd8810f06c414b80871bfa22ec29b875b0ea21d243938df91106194c387864b17d1021e14b81b1114e05940438537012205941238ba70b624b2414b87490ea21c9c20c88bb194e117433e408785be021c1278e66852f06c44538d29052e12bc2628ded083a36a214bc371114e059414b867d11661f641b88c410362328420c841d194e326c1f288828cfb05942c188b8852f0dc462081b102ca091c1a9870917222e9c6508df9049e33f4ae188a0836305940d888bd052e22dc459429783620dc43fe81b1117a0fe40b28297113e22ca14bc1b1117a05942c282970a36228a14bc53706e24d64441851f27ae07a42e587490ea21c9cac681b1117a0e7445381651c6638bc6d4870f0c164bec4b68a170fe21fdc3d587850cfa0a5c30347fd8b0e161424b94c30ff9) (ReplayFast.packedGroup 6 0xa424b1c37b129325249ac4385868205141c2496197c62fac2a48a7c92bb2a6c2a28a9292b71324263921092b312fc26084bb2439240e3e283c887ab240c7d18e8107aa3eba481c90307da0f4c73a49039ce60f847cb46c18d821af42e4488f84ca02641c6823706821c2c0c546eb899e14ca14ac2650132190431e840b2b790a4614a888f04ca026408382470076240c10d81d112b205640a793890522415437546178c2e06c24acc2650132041c1238d6f00021e9c446868b070d240e1938295848e058444782650132041c01d8d6f2afa216c0a7801d1206086c0b586eb05230a54054826b2a9611c41484903911e091c0b08d6f09ea0854a54816b052a11c45e285171205223e1108327111e08741328099071a041c12381612afa25640a28153105209ac42a9487116a011c4aa4959871a041c123809706fe011c414895504d60d0442a9486911f08841938247020e05cc1a9816109ea4b642198047033e0a5428b888f08a63902447d5d904aa223a14ac2952929255e163910c90534f6cb5d882892ab4f8c12a8e84929b331490a49498b6236f24a0c32702c124fe36e86df03612486132809904d608dc48f46cba0f2411c1e9905284af3a5c83c83ed208d04ce06684cc820f04cc12381072699092e23583c8820f04cc123934b1ad616c4000810719122484864893704962524ad586cb23d2093486e424b8496095c8014937aa565802490c24702664d2c2d8810719124b6c10b89210496095c5834107820e091c099934b000255f42d792db1282084ca548279163224dc49f4941848e04cc9a580012afa011404b92db0b5e041c4a6838d053a087c490815103a209ac4a083ca929b084410b94a904f22fec0a8410784ae091c099934b000255f496d8955020e084c13c8937071e2532083c24702664d2c000957d008a025c4aa85af25b60a7410f8e8503a25aec1e580a9020d25561238133269600042d792db0422085ca54827917f63a124a8c0810155253e8a883e922ad250e4a7894323ce1b348ec49438d961b3c8ee49318e961d743294921928624c449083ed12a1254e9cc91b107ba469249fc963279647341e991b682333ad449f81191d6d24fe1e983d51d75248649091e487b70f6c77a893f1ddd0f6e4a991bd07b647324a9c953127f0f641f98eea82a3054449f91a492a70f848db4951849a43624a7d15f22b61b248ab494da33e45bc1f291869293436412691e492873bdc1268eb29263434c12691b2925301ec04b489b911a54aa30cc4c323cd09263bb87288267091c30c8249026601f444d89311252095c211902f295240ec49783d3126e40c4a208278926f05ec49b94ca9263091c44d8133084601f41248619053a09ac1368949205e250c74783eb1261252612b89298492226c211904d210a0fa4498489b826601f430c8247129224a444d94a9299605ac4a5c6551789251e00e885a913718644a482491136095c81d83e507b2251a44dd08507ca0f64826889b20b12526124903504ae41ba494c2491251251e817889b206124a64a38257125240ea4a3ce9d20de0fcc842494582f605cc0ad49338e9a1d0c3714931849241ec12b903682670924498813284a723b47a242498c3224cca54825304aa479412490db00fa091c4a2842323660f4c1f691bf1dee510411394cb04f2046c49bc425126d25168f291cf07de476a44dc41d1135250e01d80592996066c375493384aa094c12490db0c3209ac8f2807d071a0a741238933084646cc1e983ed237e3bdc03294870076532c4a0c859127924ce12a82530492436c30c826b23ca01f414e8247239e0f641f991bf1dee5aec49994a4927f46f41f68eea927b066c42a493ba2be0b7c7bc48df91be474249cc20103fe3bd249bc03b02e6133449ac0d902b524ce01d94cb123f1c2c3c244038806215a30cc91f0c3224cc12b8935084656c249ac91f1266095c84286191d3a0fcc8374933923e40ec30c8e8f1266108c1f6902e9267247c81d89290c33247c499824b04ae401c1238c890b72580432a846b08461862499c91f048e40f41268ff9191216e481d96010caa11ac2118b192c3124c61258257200d24be81d83ed1d1d24b608280fd0eb524ae08280fd031524a681a83f31d1d249e23583c49247479477b842312430fb48d9491f923e09541248253048e436c8f28c890b72108c8d982472c020fb477b846b08462c648d983d3237d247e123891d8caa580248dc2f719cd246616b903e922f1df49b394df0732079a48ac8590315244e05f802a881f045c378840e92230154b15490f8bc213546f9490d8c96498a483c0170f2e025a481d25d04aa41a23cbc70b0f2d23fe267853091f752cc59d48f784ea580247ac6ff0a5923ce16982d720f916b62d68cc291e3039c06648efa532143cb4848ed85a60b5c83848e98e2a1c4c93548e78506279a2a6c54d1072217236cd3250db1100e00288130806003423d48e58df613f2471d06924be0b2489b48e185122ada46fc2df1f15237616f91dc91b7173c15948d98c2e104a426c7150c4518963068624873b182c1ce85d50cbe4c743c445ada7e63482188c5d50c160e7428d865f109a16b440188170621235e0d887271725235651882df058e4512469c8d305a60aec7b748d39efa0b1c88348d1824e1b96091802a8d671b9435982b2919f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9434186d294f356f41944a7795e20dcc51f4a758df613fa538c25d26ba5a3a31ac7830c6921d63bc88750ca618cc43c95bc85234e7414893b50ff902d628885170169297e0ff907e94b31adcabb439f99da1de4498951b10ea226c1cf887880a7099c02941b3836606c251ec77d10e91e7634185170f3a2e1a51ac57114631de43964a258cd20332508d3e307aa0b640a84a0780021df45f7433f867e0ac2450c8a103c5277e4ef85110a2a2d12502c359183d27f63bc8bc30e9e1cb24fdc76f0ed22d32107c36906ce295a101cef123b20fcc8e441f983f2083c81d82031de9083e102820f1d1d07e68ad901f040e3b4a0f8c1f1203e3f9c0fc903a83e307c410281ed214527e626484b52355140e281838686270c7c1898b1293e757044f949f5839207841ccc02d073127ce6e2878293bf2cc428b8b2c939755849ea95090789272632892f32aad115622a8bdc935714fc59e41f1a11e07c48ad44cf899e14ba4d1d4f71475265e24d83ce932b0d3c09188db0695264e2a385451489166e2a4859a93234c5c28b850b06262e5a466c8cd132236cc8f683d924252646a0583d7270d263e1f1930a892b1254977498b8712062a394c29d10f21ca229cc539151d10ce219882e86d70dac828906907be3a524c4c70b005602ec085436bad060fc41eb8e9286af0dac1ab436d8efa1b843ac877d0dc25b8c1b64749a3663bdc1f691e486db1d343a4435786ae0db453848ed864e0882129c25311da0b547e2496382d60e1a483c33b056217046de46358c361722219c043021908664ac8fdc838f09b410c4161a622152429d8a8a820f36e40a640d78e9a263a000c00101ae091cb1c40018002035c083824712c600ec32a893100da05840e390011322262a0e3c01700fa10cc385863482c3091c083800112c600ec10b81c711360584483808b1311241e5fe89068c6b11ac31a498b92c6035c12381611315264619389178436016448b498bab56145c541898a922f086c65f8759122d263e30d86c092f71d3430d49558d6a079a31ad2cf0f2500061238963002e195400087790ca6058431a863310f209362128db08003258c083824712aa09343be865300024d62126c95512c6195406b82472c7225ec10f92db131e43e4126498f848e263a4bdc0d712c6091c0b086532c721d0c4aa8655020e0e0496d8991118a0934235832112f526461238955131f041c06b8c890b624d624aac0d7048e258cb1c8655043a11acb5d842312a926360a6948693170a4cb2349898ca61de41c34987985a4bda4c2c0870795260e01180aa93031d5c34f85af0d8925f645081de92f725ec9648011002a382c1e4497b8b5e16cc6a483c892f3004400d94752591258e06b95ce888f55ac15943858d5a111a11fc23f02e6595c2dc873481af035c1c289630c7220a612a87ec870b258c1c292d5070a4f6c06b82472d7620a49a4824c92ef1b040d8488f871a09d496c805d111d25ce02e81e484ab006c12a4971a05a402c1658f3c8f731f44084438592c64f243bc86550c72035c1c68107048e01f41c287b912e625c23dcc7b912eb00ec37c4971848e041c4b1807d0c722ff44b8940904f125cea67842327ae1954083824708d625541e483c72d7616e4ae18bdc92e3035c4b1810727ae195421192bd12a9255e81589571f09258e12380d72009251e3bb86f4911f0e640f247f98326063c4de479985fe06c2182c78706090d0626287fc85231ff4264939c81af0a445f8829101ae4b540e781d327ba01740c0863904ca0264123834119ca00646b743418522035c9ee92d500ba02841328099020e091c1c387dd1192084441440d785222fc406b42558022251a0d9caf90d7e172206bc963052218e41328099020e091c06b803f0426085c43892f1004600740b98181070e1f7408540d792c60a4431c82650132041c123838707020cec11b834100da01bc0cd870b0fba216c44780b1019a25c4b588fcd094204bc32a842301ae06cc12a95f9242906ce4b5904681af25cc12a81b318a21fe43cc80d71faa3f7c1ee8fb092e725acb294971848e041c1c0838712c601bc49096430d3a01b411b826501321f7419d82910caa108c4b7d33712be0fa446aca3111aa598c83e496da0860fbc825496b92d641041ee904a92d70fa41e8905692c70a445f889630522099404c8107048e4f241c38381033608dc1a0929d0fba04340838247070e099404c82912792066c94e87dd0422501c9784969942a0c544f7496385222fc410e8107048e0e1c1c08921020e091c04883869283285c50a89ef02ba27e2148c2470522258c4b6896b04ca02640838941043e074c0e8896f12e24b643a78001111a1e9c4b4866b2b2125c646480a104ca02643ee496f848e058496c81730142041c022935902a63612126c119049a3a124b6c03f042609d400092c892d7091c1488963020e0e1c4a0821f03a625a496c80a12dd925a6132809902c218f443c888c9283091c14889630422250413a4705855a0d4438285c8892f0ab41a88707092d25961c687c52669258e1488107048e25944b1896912ca091c14882650132041c1c0823712d6087c01f806d0e1600624b5c23712d2259414882650132084c0e887dd021925a64b2819b048e0a441328099020e3364108832702c209e40c080a5023a04224b2c247279a) (q (ReplayFast.packedGroup 6 0x1574220864491bf0a7c4db43a59de646bc1f691de87470e8c1d246198c3246c21d1c3a311ea130c46f48f5874623d490b49a393462b5a54acc2525ee0ca20d9c0ed09fe1d140d946719a122a1c33843a5a8d60e9490e84a524ed19c61a583490ce24e92544cba91f1d14fe54a853f151106ce3a68755036533ce35182b301ce0422676ce9f058a3a2a671cf4d05ba421a60ccc1912d9337666e8ce3058a4afa671d145058241f266ed1dd222a0b2481b4cdb8e9a1d543ac81b29317262c1594475816a11d246fc4ad240d207e46f881f20e20b747a24cd98632459a669d5cd1fe647d41f0922099a30a2451b4ccface64e5a5c7c31b061e2e3a51fc54b147d187e10f861e998721dc56241898eea062263ec76d0da130ee61d82d7057e3da261dcf95057a4472277c4ef18fa30ea660c22b25a900ce01b80331ce12e5e1878b969977021c0c580b3014600aa5ccc30f06362e62360c6c110ed1fc6385937a810302043f84c3b89de30ea1c8c0152b410d863ad9490804b00941b0839093fb11bc2b589fc98b31ad462c460186ca1802658c42502b51c4eafb91a30e26466a655ce7d09923cb2197c32f1075329e16d9170994b51944de4025a2da009476a4ca18596440a637c60d18cd31a637e837e98070b1416e8f66865f4c3c19749918a86300a2c1c5490b05187e30f951b0caa32846529487255d187eb39951b1942072401693530c3e31840868c9b2a3632fc32a8ca1039a31bc31c9411194a1f5c09a8af9282a264230fc781033e187c6344ca5a1f252ca650d51b197e21dc5628c9b23264c7c76f4c9f8d1e1a5c2e44c9da7ce26f264dcc9b22da0fd476a4c9b87d20fac7714c9799ea5a22646c63916ad322680782bf209d32168819021059245c263ec2330b912af61448abc846b01fc11a861a98f718e44384c6f958a1cfc18c87d68db300c42ec86d925510c4e189927a98d30e644504c5fad76317a619cc33220d3196025866e95830c3c5604c6387ea3bea0e6c1cd20092b7e025882e839b043463081cd27ba58e2569cad315be141c56b4ad38a16144456941cd8356010c03e8c870e160732630c1732759317e96f83c52ac217dc184427b8c8609ea62cc6b707953156b2c8c551e520f947804c5587e60f9c9094c479b2e092a621ce9707c2414a13dc0a904f530eea2785c886870d0c0964c3985b64552619d1890592408a510c543144130c6a4392f7257a13ec27e85f92bcd078635b8cbe81eb1cfc0ef93d503c203d4b5b4c2f818e0d3a49dc93b203d30b62ae82b498571d54a624c238a42112229cc3a10a8a14e2610cc211f3d2fce163911091f323e45f982c705be431a610d047058e44925ead51917a9086610c8958983f44ec163906c983b51641f192ac98330fa48364c0fa0f63f5416391429813444c1638f8a903f0b6c40f48df91be40d2602c88b0cfd3006824921d0592449a454c8a905b60b0489648a9a09e0b14807467f8cfe22a254ccb3320750f3632183cc8b3f109c2cf452b89da14ac274470582461c124b5c14f028a062a06bc75501ad1ff62d793ce8abb030c54c43418e9a1572148c2910ffa131c1a046cb92d61b2a5fdc77f0ef61a725f9cff7201107ae0f590b085432ef41504bef9f0640a4163910a97cb4fcc4454bd7acee19ac4c5c0c70186262c158452b8a56127a5ead56d07051b8e3bb86e297a30b2489d4bcf8cd61a825e6c40b10f215da30bd3ef0bc61b9a309c6130c2d265e4cb88d48923124460a42ab85560c2a46cc8d92aae1bd25e4c6930dcd2efe3488370941b02fc5064bbd977a45b41e89178977b0f741f4916092ef0e2c4bb4bbba41a536a5dcd377079d2ece1a19581056d2eae9098fd309924a125d3c74d0e861b825c9c7550e9e19dc29048f5895649ca244c48911e922666179314834357b46e495ed113206825bdc7a704f12de68a9915b07a645425abd4cf10392d46360884a96830c7ca6e4b37a3ba3e3426391d6966b4f542fd8330932f12844cb4b3396660b641608f72966744641638f909657418c89a82c71f71201e0d2880719a105862c581608997152c26546d58ece1b52014c01700510c5e0b98316823b066c08e4a4b86ca292a107c365041d256e260895a920f097c483494984be252211fc26b047d01ae231806a8ebf17643af4871aa6221c2594c00117dd21b62d8886c963f000466e47df802e1f7a3b1c0170ec52be60248af8867f19cc19f4b1d84ba4f3258ac193266122f605088bc8ccb0004332463181d218c2589c0f11b492c3e19d85b304b616c4b2a8242873307241cc47bf8bae1efa24cc0c909312a961af8d5c904f06b441341678002059a4e6caa505322732583c2d905b63e1a10cc4b704312566583895919c52c36044879696173d8c26490fa960f484490b84c71f3d2c067aa82c721190ec61d892148c6b005c31a4aff8102021432d4219897a08621d8d047215647fc1d890e295ab325c56a4afd84a6549a56ac9b705122ad244bc013112d28963358a24905b0da456a4307860e20b438d4af9987638fa1a0c4af0682483a56ac3671529123e3b2848e909720b44254acd84b637a255bc23106a12a66063818a88eb11d45f14a8fa2b60834769443180a217bc2184a8ba11e07dc8ad4a6d86ce0d545364a81855e54cc1584a7fa6123e3481b82c7222929f6b5c88d48da7) (ReplayFast.packedGroup 6 0x35468cc8ee107c245da52fcd5114bd385e70b8e1d07be38621a1cdad0686384483c434398860b2476583e1225d021604283429c3b3b3479a4e19a0ae491416491309c2f0f741fa8c431d860b2478a4e13a50a384616491408ce719cc6794c4398860fd41ee8e929a4b3cd474082df1d352a2e0c5855d151507b683f81ed2179331e1ee91b6951b293c5464c099812404c692903497ff03ac0844bf993222ffc2878bf9198e2fb25facbf50a1e3032296c41d0a59383e0008b3a9c1b42047ed82c72291382e0c080cd114938268da911105963e22703c045038938063b385969ba72aa4555853b15612c0e1448b029a93352410681f71d513686011848714e90c16a5a8304960b00045824cef839e52a2616ccdd0d462372454c8a9185933ae0b39601071a06c2647d41919d6323a42cc0170056216404b48db9b42236a4b2c96504f1329e03c80aa976f45c4164910295e33cb476582c91d2d28fe2bd857f0b022eda2acc5592945264e4c98a3f15e1297e52f8f2e84ff21e4429827e97670e640f34bb1819a05bc08547c99dea07d485146e586921f243724b7b8506278a57fcaff0fa12cf6100820d1cd125461358950896b47748e984b51f19285681c91170576456222fcbb1142a117c5f34aa1a4563c641f0926090b321640664a9b859a329a442c8851ad510c60fa8430801307dc004488195962202549d4d912312a2e0428bb28e0b005c5bd449b804e1c12064c49b019112561b28aa0824b049424a41df80ba077a538c4df21e512460788490847f05ec11f4a3d8b7e28f2436c01710d9244e0d6891293031d144c0488584c229c2218c64b0861103e2a1840e862312b4188479d80862212394c31b0f3914feae58a8a80a7000402944978eee1ca2064c0c9092d14e667785390a7d2a365a38b3d0a8629424c8c99115262a6c29d8a8c98174c4c5a54b219ba658a459049919322152429e8c0a985f0acc61782b09bfb0a7c4cd4cdb82ce23da61cc9d3053e2d0a583c2b30562031c9b9493b839e4b7a425d4cf03b61d544254919927637f458389191e7d2c1e16882cf1ea124ee49d8b07205a0b7479e4acb8e8a336a278cc3920320b4416a903486bf0d7c565835d148903460688e0109e1380e3408d389873406461c90229c031b3436792689bff08ac3384dfd85a60b3416a8f94987730ecb1b48a38eaa228a6fcd19d23221b248cc4df7809219ba6f9c55d055d237646e96152cca3d226f6c20307de0fc477a4deb9f1e40e416f91e291bb3e3446e90369bcf4b8c225863f079519d633a80cb140537266e484c7095a3eea6f0c059074d37768e491cd0d9247426ebc19f0ab9348e95e87311a45029e22693d5014d280e452852125c5115e50984571405373e99b913307e632da4ebc4a9098247523e0c7c113ae2bd26e6cdc924aa12d47df4dc99f8a495c25792649b8b3f4494084b524d9370e1cb92e29b7302fc68941df84d6077a6d9c2ad070536b6b1d8f2c84db0744136481d83a220726d4d6bb089a352a6a1c81d03cd322e06088e492a70cf41c1492592a624948d64c83802a320c2dd8c8a8c8b131c6a145dfa376477c1e991ae822319142ef81109b4b22942274da39f120b7c8da4da187120aba6cdc22d1821365601588a52d9936467d182c7225117ce2f98cd69b1f2294206844a9b173b3ca2094a9001d3616b0190c09adb06f46734d27a3f249441e9922493972f744e544e389c635b424f4d199a32349c1f283e71e691f0e3e1969c837b4f6c0de4d7ba5ca029405483c69af31d8c1568c109aef074408e4d759f363f041f68e789a933cbc0fa90bc837b3524b5d85af037935ce78482c91d8135766ae81328ce70abc339834e9adf017c0554d6dad0213b2258cf2d09623c826b4d6852532144c03a4c0998120b641608f6e9327264c4d14c13982647747eb82c3228935763b1848d182135663b1952d18231334139426d84da20724c8c9911821355e0e8802a9aab07dc1068eae9aa7064c2cb496195ee2bbc2a48a4292bb25844ae85470a9630426a8c20d04023a62609cc1305ba0b2c88a4c139ee20b147c647b9833e1ee24c1c8890cde260c0714a3398260a7c5194d4f864a4af246fc8df15b1023e044808f03361f7445a4d4ba90e4bdc6734d3d843a0c846734a3986aa28e2053c44b0892029c69e4d49a7b65aec3b1969304e5351602495470be106760ce96030ce20a426a1c4c31f1135067ca84c5236934fe0e7821c826709cc0bd818102650aaea8b82aa9a6b07240164d31852a09d22f8c2750ec609cc3aa874f099a02fc2f848bb91763a7c10690869a5b0a54686c4cd25b131569b1875903650aae3b1827303020aac266469998aa343434c83e907ea3bf234ccd0d24020fac78d434785f20bec1a38699031534ae1c4960286bf0dcc1af4d2995ee0dcc5214d279e120fcc9104d2585863d12691d3d503be17d402e84509a434ad43c384e486bf0d7c51c4d1f88c611844df48a58146229268dc05d089d048e822950d024659da68cd59b24d1057e3a3815e9a2759c419444fb89f64abc688c475016a14545fbc50717ed30f62d381ef07d60fa461e4d0d87e20f8c1f78f0499fb0b6416d8fa699eb285c1b789a0985b40bc88882c923692ea6a5b86a30ce653921a3c18b068e30b247aca7b08ca2682322c5df2671110615787ab0562))) (q (ReplayFast.packedGroup 6 0xe2caa481870e9605d4299c4230b3d061e45587530eba061c0be87592aba108c0f7841d084e344429992e3157522ae49881830eb20e3426b81ef09fe23ba1c5c75d0e96194c45589ab195a55942d3838b071a07bcaa783e91df635824d5d565187922ae1c688ab12eb24c41454503990e05f40a9850291571e1408189b48f0b00b40e4821a8e271c4c8af91590e1e457238bc8ab13562d1a376c38902de05ec08f8df68c130d24a4182a90b92075c3604601864e1b9a047c19b0f0a023c253ca8f02150d1e3be951b0dc103a626d8bc0811f023c193819b023e0e244ba408f83361e1491f808f094e534a047c08f03361e1491f841b0c020d1c07483271aaa28640f28e86811f1e140478327200a2e9c30083470f0a0c9c0cd923f023e0e243be86091d0d18063c2808f2b310d1e3c2808f064e4d343c2808f28120c9c0cd83890c0256f437683470efa4012376cf210c031e14047841b01ce0c9c186819b247e0e2433c967729a618047918001135a2ac40ca876926861f9443086ed127e18e4aba46ed95621bb438387170a6e4e246e94f23864e1e14802808f883603a400b808e9e431e1465b933707ea23526aac0171dfd2a3e00b87a08f0b036406e8a8f064e03ec3c284cd012a58e2547c0dd01b2047c1c4819b0a3e3554547819b0712047c06c80dd0a3e4acc373936726c21972547c19b0712047c06c80dd00fa147e00b851f105d173e1939004868f173c1a348db91a24dca17dc74505f6236a514c29b1451211ea36884684132a3c10582091de93c664668b190d31346ea4394db1a353c560b98f0f8302042a77fc0df0f42106a449c8931a213bf60008b050a2e189a77dd3b325313bc636487b09b6745346d9913f07de45126d9d14d1b66108c8964eeb80b21fb276bc05900e13b4e06c83909bfb108c32a4db387d245125fec03b259e2ff46aac0790cb534d667e8f351e120fa47964cfd99fa0fac1f6928499fb48841fa9216994b355485c4c9d8ef240125eec88b17b91c86a3b869f0e4219a453a4c039806443c7c34c5784d6098a5dfc0d92b392b0618c8ac094af33f46d14a558d16195a529c72f0e5a282c2f186f6906b20d41d5475f84de1d7a528d50308e1127628084fd0e8a1d34299849c949b00f408541eda12a3fc40f646cf98ae1b3c3669086936b34d410e49b180da1f724cdc20f12850d1e1a3898a930316cc2d795a6926f1e1ca8c94c090eb059c49b4811839200b40d48bbe8cb32044526898114a237f4529878102ce1962408c99b10ea281c52a82ef102121d614f8a5290232944408851710e9268e9c487250dcd264e0cf88b29303162c408851110eb266c0cb887514ae380442487eb1bfa294c52b8a07170e295243acdfd14a61de4594481190222942435c69d0e3e2602408c46313351aee6d983868c53169c4f880728c2b4ae48b5918d094a4642199c9931345027e00b951b013e26e4a0989bd0c2a27043be8a3d0ca618cc43589b70a2221d465f830d0665185630a89b72826027c4dc86552a3603b4a6494b313760c6c4de84531d9e53844cc83670a7a327230ac31b282626f42899413137a19542298ca52c1a18544d64333938626dcb0389bc813f1954237809f138226f43b6862913861de432993c90c6e0ccc4d74629937a027c31089c0813f1df432993c9135e3b5c4e1809f137a1d9c31b8333936a0664199409f90221df49e489af0ca618dc4da809f0c5219542299513136e141ca1886bb1361204676b877d0ca618dc4da93c9135e195422988111da53b5e00b88749da726644e1951b0efa576c18686e890231fa440883b7283d185630a8369138518563bc865306ce18544cc4adf821a067c56f4ed182a6010c03e825f012d05c62a8848302e216743a696229d9b06c417d87aa972f141c5cb4ec383561c2c1218241099a1e1268dcce71a36079a75bc015003a01c202ac05501553a8e1f58ea29c1705ec7054eb5877a2202751c3d11e213a6e75a83dd07ea3c52748cc431d223a6a3ccd4a90c861e62719cff51c651f263e4820d03ee3a8a75ad24507be3cd24e5d3d513953abe77c91b507da479a755c5750e5d3aa61a695669d3b182c6134e99974e09226e6c4270e5d368e6d1902e888f16bc2d984469b9337246e64907920e35b2749c25f1ad93a461ef90569b67097c6d94e8b89ce10842744e75a3be475c1fa8ef282db146c0b64acd959a0e1a738c1410369399e76782a0870b14541c24cf38dce55dc3504bf78f8a0f2a30ec3eb07d23a6a253c61d19e511d62538efe816b4abc05a84752bfe2fda72ec21104ba09ca499c9330491396e37e82489cab1c44728c60d184d3926b0181509c1b0b4415c912c8fff383432587fe9c8b17fc36b42f39f920bca2e3c5c7229e42241638fe29c7706a4032802a930326040d84c698e4e31a43974a0b8b5e282a583c66b160d38e616591e69c6b087ca4381509c673ccc0fa90be8247048c9ae869a984f17546134ced99da0b0416d8ed097e72fcc8174b9b861e0c6c5cd4e2f9e3e3a541648ec69c4b3b3c46648d399ae0a82451c8a310ed13ce46984f298ff0f7488f4a99966631fc54c4e239d220fd48254e2182fa05ec2ae96769c3f1c2c3e8810a9c331d643a5875d0ea6235a042c38b118e157404241ed83da425235fcd1516321afc9b14e178d9e575a1a1ce170685) (q (ReplayFast.packedGroup 6 0x1cc0c584cd017e036c0aa81bd0716084c0e98017189a06cc7319603084a11c437b872d17f61cba1c5c25d025a019c05d8043002e1c2c039818b037a098426680db287e4f6c0dd85f104ea356482a869d270a22cc2128bc51a22460c4fb829f17350cc6039813f029202243ee80870c6104b612e826100e6010c096933b020603ec08093510b5e1d6c1c5879d02f60f141928431012a1e2c4c0805d05fe2284060834926c60cc472488b3016910c609683c5064a01cc08080fb07161e74033825d008602ec13a84cd0eaa36e21e2c073025a040407d838b0f3a4cec2d793d304ba25cc1e28a7904e90f1603380ba871704b412e804301b60e2c03593c71a5a0ca2035c04301b6019c12e806a8717010c06d806704ba01ac0968073020203ec3ad80170fa2019c0ed80ba825b019c12e8261008604b405f8af91c0e16cc159838b069e1d3c5ab80ba87170e2c0968043017e2be470385b30566019c093879501750e2e0968043017e097470385b30566019c45180ba825b4f4c373812c82ab1b940528846825b04b413093d300ce09749a98c61069202ec69c92d9128602547ff9602825b5b04033825d00863adc035cc110175019e12e82610086019c0aa86552ce6546c1a5806b27a6226c9cb8095084611bc212812d2d825a1ca5996030a7e250c4b087d72c3901ae0dd865502aa019c12e8261002e0254046842308de1064212846b00d60e2c3e8806d03b2087a1c5c26104ba019c0aa80950caa108c212846b2ce60d2c51896032a3650540398043036603fcb6092d5130506ce10f8d6d02a101aeb39834b1462580ca8d80430c6a01ac0d98cbf0d3906ceb0187d10db601b471a406bace628c4a8d889b0cee0304071802b12861b6c244806d13220f14035915882ab040c096c26100ce0974b39834b0caa0254212842314623612033c06704ba0984021812d0366195404a842527a62be49a88e070bd25a1c68485b3060a138a096d35304c202fc12e80432ce60d3c15a82af02aa2be2035ce3505a2334a033d6730caa02fc12e8261002e01cc02180fb0202040c3ad802b025a4f4c99d8af926a24e5c2d989811a1253941a786a302f60c94a09842500ce0ed469a90c12d5220b40358d2913223522035c68300d606d61b38a44825b010c00b80bf01f601cc080875b0056040ca8d865504ba098410883210d4619cc3c385bb02f613fc49380668177097413081af019e0a2c05d82a3017e04b41868217064e0c840809299001e0634a5b92b50ce61e1c5d482fb0dda4d8cb3c96910f8654a4a5386830f960b92096c0bb051604b40d9c04300da060e0468912825b02fc14581bb04ba098400b804326a604b415a82af02ab023423b412d869e182438086a2817704b405d8155051606ec12e82610306107400b81b31df6559439787130f8506ce06b9414830704b405d809502aa0a2c0dd825d0516010c0c18419011a0a2c00b859f1df60a846b6821f00da218c3e8861500e904b605d809502aa0a2c0dd825d04c2005c9c486e726ce4154ab281830832186c04688532aee54a40964183802e01cc0218699119a01b407f808d08521e344c48445130504b63e196850516005c06784530832108c2388ba500e6010c860806d01fe218c4c487d1099e10fc29c85de817702540aa80bb2d0a4e2400b812d2a525a9c145821704c2108c860412d84c21dec4658a5281770a2c10b8211061a02540aa81bb04ba09840d780730086033c07d83270642040494c875b0c520e2c33780bb036a060c822872f025a13642708c93083206ca0c1c18d25321f0ca9481830d06048c86e91e9214a479c77c829f086118a639087c32a521a0c3144721a08a1cbcab486790c530b943e687e725210e2e2c5828b008609840aa807906420634193929904ba05ec1a481bb002e060ca2f872f0cf20e2c3908d692d2253cc2298f5c87170a2c193800f042201e40b9817b0376097400b80730fa2021c2fe8c9f09c21bdc0d984190c35060e3e1815d254d055614581bb04ba098400b804302aa109c0be81831106137c011801d0dca10941c5459f81ae0c1a1c5c075002e0e2cb48850729e655a478b438b984a1c820d9c5330515060e145817d084e055412e8261002e010c0c188890dca10940d9838b0a67085c34c438ba5620e2c70695690c9a45ba1c5d15122220afc8da41b38516180403a92990d0e2c6c0d991d5094a47720d9c07525321a1ca949569280219346b4925e8307055413081832cf254a20c1c26104ba0a2c0dd856502fa107c0398183036659e43e141b38516003c94c80170d06477428180ed036625ec27f41838516109c13086e7042e4302039c0730e9605d4b4d407380e624c41c581830eb20e340be81ef09fe5514281d6852d22143494c417d81823fea039c07302a60e2c70c4073871601cc729850302fa000429985a70c5212f40f74073871a24c40be85a70a66140c039874b07161d4c39580012d0a1f0c2a289f08a0705f4017893107161d4c3a5838d0a061cac3e1859f1ca634cc1628d828b3f0da46c9870f1b19140e0be802f04c2140a299c1e9030f24c41c6828a82fb24c41c6828b0e9605d429981ef030e0e2c3a9817d0eb2010c2cf92cb1a2216cc20e84272c15167e0f781830ea61d743a5817d0eb2135c26e84ff0e4e14c406f8d2b11ae2fe46c14187864e) (ReplayFast.packedGroup 6 0x3a923e4ce8703d24d4478241fb9d0e07a409687e10f9207ec41888ab1d0120c674381e903ee22ac73547e19d0e07a49eb41fb825a000474381e903f601147199541194a05fc3888e511d7507ee09680011d0e07a42e881f703f61fcc400817f1c664c0c750412d80023a1c0f4820d03ea01149eb90a3217e0704aa0817f194a422c388860d025a309c7ad4231835600ac11892c88f0b1e0ca954759842226040e2474b8e9631048d4474b8e9632b434c474b871e459238cc0bf11051bbe7c886ef1f161aa42118f888ddf0fbc7c646cfa5c24b3400446a99f220fa47c645dd8c3e0a2a127c24f1999117e2618410885f4b444ea42b9859a0ae41678f3a872b08ac6bc437588b211945d740c588a605ac5ba88f50d9e114ca008b75018a11945f440c58d9e063c2ee84532cc22dd4062842f17ce1d941b7839502ae3ff46778374885f119436740c58d9e17742298b75018a1194367845316ea2f6c6e8837588b22eba062c7e510c21fa43f087a30fc6114cb3080c5022e1bc42a193fb14120dd41fc844d08be1d942328967175e0dbc259842f0e32213c354839c8d9f114c5ba86ef141e500450b816b1342177422b8a6f07f24ff441887eb142e268467a86ce8ddf114c5ba8dd108ad1b3e0c884532cc24d0c0ab896919de115a303c543022e0644a3745dd88a62dd403a45a7a8462dd4b638b5e869308ac1a4817b108d0e6e0168dd6871b1b3c6be902483df01b403788d0830f07446084107820e38ea0bad2111e4e0fb493e4073882a1142016c38d12ea00b4039838d064e07bc49886ee805b01cc016874b02ea1d641c68187064e07bc498929911de145c9b1953f2d0901ce1c689750f0a00b403989310b4e31341c6874b0eb21d04374968507364a622d3c327071a4a640168c4d071a1d2c3a096850737145c0f74073a6a200b2017d42b0c0d00b601685a707d207ba016c073005a361c63b802f058634da1c4c06d00de00aa016c001005a0e241c6802f1a6e01cc624839b1a0a098413385dd15f503a633580e891af2b2c53a48a389aa5122450c8a11146592470348a39146235c7d282dd2365235e45088ab825a56ca450c2171e0e228490f48a3a43e4f5c10b8f0711430fd490a489b8ae251da2a7c50d2a45131e2c6854e891327e49ca4437891210dc26384af24e51266b4384990df121e643c899d0506266243cc29919a120b60ab8c7b15a91f2e4ac895b0432131494044bb966e130425d91e28f3b5a1c49244e39aea2d846ba83f309c50cb619686248ebb054466982dd07a91d4e0ab8e030f8108a6970832b04511cae039879c8e430a7446d47018bae1e2237dc0151b41161e0398586850301cc14042fb8eaa0bea376c0e7177d049e0938ab68dcb05bc710467780ba25420cec353033919d601d8d8e89df0a74277467387122652258cb4f096118fe0d6867486c301cc1b046358ad61cba318c8792bb918a662f94b48c2b1dfc37483f712a91826b3980170ef21c9c34786568b7f27c4610459f8096135c9e841b586d206d22b3c4ff09fa17dc1e4453f80022732271ce8107ca39ca267c03b064e01c224ec4a117710f0616f9220877b2dd41d940a3889a247422680a302fb195414540a38caa18fc97180a308920ef41e0844d0a7e0ed42fd85f709c605cc2dd85af093a087408188ef02fa01d434f83b3132d05f647785bb0b5e05f433c869b0ace32f4267417da53223bc2dd88d511ba05f41bc87c3197a2dd434184ce893b085c24e453f8c7e4b8c22485fb030205cc10d80670215138e0b985bf0b760c9c10d95770dce1e34b4744cfad225a1494c818d1df6323a24ec21f093a0c9c477449da9e606e42df825d04c20254101952911b655a2244c4371b8910467eb84111f4e0fa47f0441188463f842088fc488ef106432a443190ae217c00287b7000e398220bc2651a9510461f78fd6878b0954038438b882e1cc2198c2bb1b6506ce3c0902682fb0c84158416184360e64069415582c2581205ac549144101ae01580870df654bc24e406780ce514c2d8806b163a01f40218ed31d8501ae05a8067269a005c03580bb811626c2035c0b50116019c0a4813f00d64b6c00b80730fba021c95740b580d6019ca2985b30b5e4d3496d9455002e01cc0218929072252446cb80e300f201fc13b865b016a055405d95b506621b9c1c3820f23ae250c4c841558086019c96d8073292224a403c865b036501ae03394530b6616bc9a692db28aa005c039804300d624a41c894911b2e038c03c807f04ee196c37380b502aa05f42128e0f287603b427f83c90eaa5b3a0aad45525b6514c2d98155066331a4b3c939b0e861de41bf865d192a58020aac387041e430205dd2db0852005c27183cb0dd61d0c3a78653082211c205ac565285e1d0427187430dd501ae0458149027e019c9a6801700e6010c06f8ed30a3e05ac3d0879d064e133477e406780ce02ec035812d016a085c10881bb04ba09846a2827502aa109c0d9c4250d3105569c283270d3901ae09680b5042201aa05ac08d00ce02ec096825d002e010c05a815502f602f46ab8272816b005c0968067017609749ed81bb04c2010c0b980ff033e09cc96c87df03a21d543a7863d20aa1f4401589130182315433b93c10d3a4e1421380b482ab005c096806701760cc4021870b04ba50fc9ed81bb04c2)))) (q (q (ReplayFast.packedGroup 6 0x27e4293861107d200e463c883580ce32e23fac4191be118462ed88352da101f603f807d0c2116466db83fc8987109425ec5270b22130c2e184bd0a39130e21384c28b23130c2c884270b85164626185270ade175441b859100721fd41d548378986149c2b780670b8a4bec3fac7ef000a0ff420f85568987149c2b785950986283c2e196d1106e1fd462892fb0b22019c2e24a0f8b2a130c2b78527083a20cc2ab44c38ade149c38785d50986170c2da841d0aae192cb744a058b0215ec51f8483175927e61f48e588c2333dc3088d9e93c312f4b6f4529840227c2293ce650a4e397c2118dc10002192c29489d787fa4b4c380493d8002328a294c4191bf507569b194b3033e1dfc9c485292cc1018603081d5127912d637789d7096912ee25d86ee939b4fa420d49b589261e049e480aa93633e5c1ee8fa29157005c037806d11550f7e95783df07d23a8a1efc9b107be0f7478249b198c647c2448cb8f0a2a2e5a207c18f081d065e0cb8891064e2b52448c197136a2da43b6c891197d169e076819b11562934991419793c2169c5af845916d626c45b3876d032e145c2cb88490fd601d414c8ab518a651745c38b6c9363504c03a45a780ea11ac2d38b6713c22dac2318e410c6e2f0c4d845a7936a2da4236842b0b4d26d614f89e093630da45b649aba8f22f9a4d0ca3b15ae05dc56e49978bb24fdc954477b8ef64f624b8c059043512b60b392d92c0110de25684371e6e1042439c80110e525560e9895484fb25c413e841108af0b1c6d9427d859209f21bac37508ad26560c88658895b10dc6e28411095a3f1a19fc2f7067d26465b18e47013d12667a68037209500b60168498925b00b4496492b805a24aa035c02d00d5147e016851e931300b45fe4081805a0202435c02d10d526160168ecc930700b45fb4799805a1e624bec02d1ce125ae0168c64927f00b46f9493d805a2a2a481c02d15fd22de0168982888300b4220485b805a32ea2aec02d0ab92156016896a8c2700b430947c5805a26223d5c02d13091e4e01689028ec300b449f475b805a25f23abc02d127914a601685288e6b00b445b40b3805a02ca043c02d010d1be601687c48cef00b43d5466f805a1e4a0a1c02d0285196e01687608bbf00b43ad4587805a1d5a2c2c02d0e6915de01686f88ac700b43374539805a2152248c02d0cb5119e0168584874300b42334371805a0dc213bc02d04ed06c601681b0831700b40c542b787ea57ca0f6d4c909064e7a0f2c69d03bf14e40f680430bd2079412f825d03be088407f806d26ce161c1d082b683bf14e40f680430bd207940f681df04be12449b382b6892307b429c8888856f010c03e81ab005602f45c88ea883bf14e40f681e504be09741158f931c9a4ef415b81eb026a077c02c80ff0b0d0ade0679603056e107c212844d2cc2341c0d08a4115da2e9457a42b7a7120ccc50a41ed821a01f40d5803b0e1616640f2825d04be0adc5c88a190d3a4ef401d853903565544248822b0ac6034c5e682412d0e4e0c0f681b50bbd12460f2825f0d3a0adc12e8b91035601f401d870b0a72559cb01955114324ef401d810b20aa05cc42d82790cee15dc21284911a363c6233bc6770482285233bc49119ae249215bc69d03ca097415b822b0cee0a9c75b8a1901a519de01d807d035600ac02c8ba32ced0ade335803b0d3a01f40d5867700560adc02c8ba28cef1a7475b8b9119925904ab343a181520e8229cc09503c90e86016817b0cee086c37c42418a7253b41d08bdf0a922f620f2c07d0d3a28645c8889512a236f4120808f2926365ca6588c9044207940b3827888bf131422f497b81aa1a1c208497585760b4c7b98f6b07a63db24b9c2bb05a63dca4b4c2bb05a63daa092c02328ee1a7c092841292cf0b54208496186ba1bba4adcd1f137a119457645cf8b9e55da4aad69f0e09254619286b9197e254248ac387011e0e021abc3571229254680296412c0124c62038730924f0c941fb491d8532276248aca050cb123d61628db305ba3dac73783ed1ee50b1616182c50821220e009888291b708440dd81b9072922ae016819b1229220e0118d9a908f067c3c6481d903a21c20bbc54902ed20c600a82a7060d1f86b178e808f930104b43420bac060d2410741f58dee186a0f9c017161907ae01681e9025a07d40f98103020a082c0bf87c903d631ac910803f1c5616cc16582dd22521f848d841eb884607a409681f327e2562c0fa8ecf03d60f5c7f647e1aa0a1be23e4c1e91f464d44ae44589897a12fc208417f83d204b40f9810303ea3b3c0bf8faf07a23f4a0bfc20b03d207d400085892b164a0c94293d702fe427c72a90f68b1304b41d4820b03d207d476783d1248a07ac9eb82dd1249082e0f4812d1d9e07d40f98cad03d6562c10583d118d5082e0f9812d195a07a476781f503d6562c1eb84231fd907ae0f5905683e707a45939351041607cc0f48e670259082e0f4812d03ea3b3c84b90ad21620f4485d41fb8b1252ea0fac1f70402082c0f4812d1d9e07d40fb820103d23fbc85783d326a242aa0fac3dd07d23fac84893f1214d04b60fa8e8703d207ec09687c910621324022954119491f2609681f503f63a1c0f480452a82329403384c91d0104b609681f59d0e07a43e4820d03ea4d4485647c99d0e07a43e481f726a2) (q (ReplayFast.packedGroup 6 0xc0410d42e1802e1e0a112c26501321e9a08dc11b04490a469c6938b04772514455411d81f60472005c00b0f51057e005884e828b1c8c38f81b08237057c0cd823b028a046c04a8d6b05221c8c2c3871f03620b840c5837b02a651741e394090336177c1908cc9064e054c00b821500de01b40158859090e51dc6de88f6878f046c39185870e3e06c41bd8321064e025443586c50d2e16e44aa960085c30c9c19080fd01da1b142fc821c852308ec0a9819b1e1e0ff411dc57528be08ec9c2945d027e037406c80df023602546b5819b0b9e282c148832100fe056c26685848523147c11080f90bbd08ee2ba819b128a4e2c455810882bf02540b3415b843a03f408189451156087208dc2e10235056648983068237046c1e396008237046c1e3815a8237066c2ba8159044a0df445f815f103a046c49a415b8aea056411280171b62056c13a92d903a2060400c415b844a05642ba815b0e5e066c9b8955902a636f42d885c1269608ec453849f04364aec233423b82b215d40ad872f02a636f411d83ff0ae60a4411e43ff802e011c3cb415b833615d400b811f28c20dec11b83ff02b64a743ee43ff8dfa17b21dfd3c112c90eee217846308ca2d0a0acc3bb02d60f1c755837d06f605641ff83bf11160004b0080a91642139c11e8291084637221dfc3ff1d560df41e383bf077605ac000960101522c84238913287ff3aac1fec0170f4221521dfc3bf078f1de475c8652877f3aac1bd85751b620894108894904ea1d421ddceab029615d46d882e101b203744be84cd28ba58021b1ccd912a20c641878a9e844b025410cd005193a2ca2102c9d305322aaa0f6c6451a8105a610c89590f96117c7e841638ace0f1a03fc0fb02021caa03ec77d0d22005c52a406b92122c6468c400daa364864908800d197e1df43708cad07ea3c0a006c0672ce6486490d8001001a381c2f1932700d5003603392192436000462986530ef200343dd806ba42213b410c921d0d922cc45f582610e2246ba006d2110bc606ec27682192b4a4872005c07d00d601fc006807d02c630dc005803b001a5a1c10a8cdf195e05a49808664801700340058dd482c700346ad800d186e01f40b185d100fe00346578039040a05a440487b725520b4c12382cd18da26246bf4169801a147420c83fc82c7003471e407f80fe01f205cc98d1ad901fe03f85b500ce106463c8df5006e109472c8e4b098a164203fc00d0a3a10646f78e430002192c4eb407d801a14742118daa80d700341f68e3c801b003403f85b4801b003403584bf006e106403e807f87d201aa03ecdf50b223962035c00b02d2003425e806b00fa30a401d9687000201fc40487b7017232646208cad1ae20e3c6a640b983d200d47308db480ff10142e1407d80d60fd46da406b801a108c21385950b0210741dd856f0aae34ec96b84ae801b00342e2800d00d6052403e8023090212f411280b880fb052402184bd01fe067c080801700fa00ac0609565017101f625e956506c6019425e85c30172187c33484d920ea0efc238406b801a0d8c00b807d00d604fc04387dc80d7003400b804300fa1c2c0338363097a0d84123807f0902170c64c80b90832101433484d920ea553406081ed1b3e00146dd806b0056215c2ec92e9077e058a05cc07f0086170c6d38405100a205c05c8d1d098617a203fc427084a170a03ec4bd00f201fc03d88c70a724ad4ab883ff084e01f46d386111a390ffe2c0857d0afe15ec2978bb5265e2fb21b1c00b02d336642118524801b12f4006866902d2136483a8363033e07b407685de83db010c25e84d9002e03040f6802a86c712f426c80c107fe0d8c0a4929287ff12f400b80c12a9a010c0058079114a00ac502805f096e14942128dd886c712f426c836302f21caa1b1c4bd09b219a429c9074801b05a423c83e907d60d8c2da8e29001a30fa031c063003a010c09f814910b5003600b80430502002c2c0857d0afe106462887ef000a204c23d800d01620ffc015805b1b8d11e61f4883486c7129425b8541084a389a005c363001636d41ee8daa87fb390c1fe8dee880b10642938dba8017002c1ddc4bd0bc2557421184d50a81002e00583bb084614721ddc00b06c636aa005c3630016128c25485c508f202e42c98423084a36ba005c3630776108c00588151006109c2ca8581083a10142b74479902a200c1b185810776108c213856f0b2a1074202cd3b0aad0eee1ee8db480170d8c25e85810afa15fcb65847b08f2003400585ab0b520eec3fd8803080a1714ab288370b85171662e84230b890d8e1e883628b2712f42c987190b290d8e1e98e3c82d30fa463c41638af616045d684bd0cd219e439e816902c61cdc09093a514e60d8c5ce4611a5ae02e20eac6b703a907b60b5888882e305c43a281ec86c70d8ca8a44c3897a393495a85810afa15fc2bd84d92a324bdc5f68469176907b63a181ec895f12bcb654481aaca12f205cc6630172120225ec4c3084612f2293c3fd1b3d130e26184bd0a4e18446dd8daf0fea20cc41bc4191b3d1fd630884c31b5e149c25c8daa8c23130c29389e1098612f43088e4f106e31cc0338cb500721fd241bc4c31c9e12f401b87f58b221fd2308c527106e00dc3088e590a4e00dc30883e91c8520de41b89f9007232bc0338c6c93f3149c3088e42906f) (ReplayFast.packedGroup 6 0xf4c31691750f662f1c400870122f9070e01f81c28aff15fc004821b040915fe2be8edf0012013c70a432f865e4c348b443d9806e0862197c655230600242be8edf009e00041de83ba80130f648b4930d001240941ec9169232a091c44c862d0f6620042c39193065e58f42bf45878b0e002410d458787b215f47338ede87b3108c0049025232a176400b82470afa3b7c027918323262264046841d22fa58f442f83d90f6e45d4add805b07661f4410c432fa32645d41ec918308460a82004c57d1dbe00fc665832f2326460c327800907b24c348ba9169084e098404a825d00ce46448ab8661037a08640988a5c865f4654b2d842304c21064212825d00ce45a48ab90cb2322086438a8037098a0cba004d1950caa108c004841922f900268b482470c8e1c0442b92cd25c215f476f96c1212609748c980092199161601e80e28b0359845e2457d8afa464a2bfcbc722f915f62be83ed084645a22bec06921ad15ee64b89f08aa324c4238414b844a4b620a0c1410296062a0b8c55102e115d60cd80df2a3915ce076944c8adf56a49c4443f8f0e3a2a0b1c43f02c503be17b80ee8abf18dcb46455785b20b6c208454185ee241a198c2d5066114fe38b88af165914e683482db24bd11b68e7870f239502060408d0c874f005406686ed11a20e0a1b1cf9319850c7e8ad83ef22ad0c4e6f081ea84333e0c10c83131ef5086610c84231ef90866229821886270fa47c0428f9dae07aa10ccf831efa0fbc7c042058432081212ac255074d081610281672a564012102c001051e2ac41028539200a155c0008aaf135a06546388522851f14e480280010aae0a3c18f8541040a144cb03420580020d8c102853f0a72114c802800106262abc558846d0ade1962236c001156211b42bd8aa688db03ac000948925ee52d42368aa886270814075853f00020a3c2a082990626273ca4492f7296a2744236c4731d9e007ca708658862700042b986ab000205ac32c89950c0a143cb4b4205800227ec29c8453062615d42af846d051e150414c89cf0afa08140b58659132a181428796ae8afb0664399446d8abe15d40008313155e2ac455380e508da19642bdc16b0ae71884102446d8a72114c802800102ee576c10287e708da208c43f8aa28abf0004189853f0a72114c80285730cb2157c2b78ab08abf14e480280010abe155a2bac001153e0a644e3457381be066c19488a68abf14e4229963902ce00042a081770cb2037c414855e8adf05dc2abc46f04091506000891c851f0a6414745398caa4012293c6dd028a1a2c34887a68a4b1624585451d967a1f82267c51729fd1326931871124c9130eae086088017505c00544bd82de561a257c5b711ce26f2024c0492d1e046c071438b871611c224fc53b15d10fee00b80ed26464d8c085805b112e218a1b6c1951889018e503834700c60c9c3b64063802e28f43be86530c66102c21296730c62546c7c9808d01260254237842300c60db42fa81eb066658b4569961c86db005c51e877d0ca618cc20584252ce618c40468093012a11bc21180630e360c9438183fb0cd617a4b47813506664f8c6a882d307a905d602e8ca6825b007432d406386da01f425784bd002e018c211842508d611bc09684af09865aec03e877d093e12f4b478ea7043a0ccc0ba44c38efa127c00b86950cad12be23596bb084612ba25ec05b099d018e0cd8eff0f42022c0848a1900c61f72096c46b2d7611bc211877d06da127c25783270dba3b3cb3996bb0efa005c0d887830c7257540968ad50a222642257ccbf18b6187a1b6c46b06d912a630e8e22894b1d3435b8982893f161c334863714cd0f0e2fb83c30df600aa240c86d16a1101620280b488f73d24264907c88f313742708726885f10bc2858517143e0a245b9445f815633e2217c42f0a1e26a2217ca1b05122dba209c45f13e10a5e12e92da816b0a5c05a8a270a7a28b2202c00119e202544ec89d10a76189a1ffc9f708c62e621fec2d312cd018602e8060878f176c819439b853e5aca1ccc29915790dee1a982b501ae0a6cab442b5a00a0a2c0d6c22b04c5035e1b38a388157035c055872306f22ca206bc11b01560de41c8866b05661c8c38f80d7060233aa06bc3790676336a055cc410cd61c94391871f02361c2472682b5003a0e4412f80d7084602ac0d6846f08d21e4c46582b51d6e222c1bd813517963a1a1bdc8df1e8e0a2c08c8e8504ca1d7a0d6c0ab023619ac15a80d70832108c1c8825f0cd60ad400e87230e3e3adc1bd81ad130a23f41ef437b8e4606f439893c908e106b633582b51d6e00742ee81258732078a055c66b056202ac5f88321073e003ca2e40ab81ae19ac15a82b1003a008c62081250602073c0a281ad08d202ac1cd41ad835a11c4421800e824b0c8410d40d7823619ac15a839104be0ac439181ad024a178420e80d7028a08943c1837b06421ba4007437b8bc2089414541259882046c33582b50722097c39284290e464aac01189c90cd60ad4011872525560ac4391871f035a0ff41e383ff024a0dec42186f486f719ac15887230e3e003c1bd8144824b008c20988d90b6204921ffd43f0f32555c4c243fd803a3adc1fe93db05150ff63c98e62878f19ac15a80230e4a4aac15887230e3e06b434b83c70a4210244bb43c78826555c309837b930a))) (q (ReplayFast.packedGroup 6 0x59cc9ff811b0a7e019c6fe8d6b09d6172c1dc87172a3604bc10280630162032c2438c95124257142d4933d043216ac01b81b7075502ce1268655084a011420c967327fe059c678811b000237f40338357118a35ac059853f077213ac0658d0c816700041268cf10caa018ca8d846b06ae047cb39834f029e011496485af016623ec2128dfd2c390d5e1268655084a1064b3993ff023637f4033838106ad0ee600083b90bd50d5e678811b00024e2c4a293dd0bd60d5c1dcc405091614ecb1f435782360814455849507490936000865500c60114976809712521094319846f049a59cc2f58efd29460e1c527834f06ae475a126d6730caa1de4a2e83b9188209321b2c36706ca196213fc77704fd189e31382208ddb0cc48cb46e98022212a127c5d9049d061e00881868dc71ad437446c5809e300a35ec17f18d51aa6018893c8ceb008c4184027804e1bea024c4d9009119b669e82208c4f3e4c48b460f86622eda2f5c0010c4d12ae7128698895321445fa449f9d3636b2245c001160510e614c8b7a886b114c6f642578952095a0d5c1ab12050ebe15f82d71e750e6610c902905be468215ec4111b660af413e4363a9520a2a05ac0b508ca05520c9c1931fb23e8c2558fca83272984262947a821f005c2298bc5080e043c1d68428821f101c245860f14060ebc21440a992ea1b2a017cb95021e00bc0008aae805f00bc57b80a9159219945218b9513825214a2340a98cda00bc57b822b172a02a49ee402f93822bcc3328a4303260d8c5648359005d0d8e0c982050dfa0de451a41938b16437c3328a4315b6151c10289c103264eec41f9329292e2b241cc86390d09043ea098aee805f19541778aef021e27043ba94ff107a202c23194650732000423589c115a2027418684630c8e546c1b196bb29662b8c1db923b086a10e491e85cd0f1217ac017410f93820e641778aef0fae118c32a846b021e4f9c186951b06c65aeca59410f95de2fc4a8d8af7285a127a054c665148627040548ad108b20294a118aef02ee0c3408787ed1191199604a8204821f06040b9830d0c72010c1e2810e8ab71adc2ad466380ce1bba330c9f31785196e194819f17fd194e05381ea86ff0e0408d837e8c9f21cc3d9464585a60b34354463785ae0b547a7463382ce55f4b76461d90221b8a23acf0108ea3c22309d3a70d7a38fa308c31b16a917e64d9829f158d17d6a8d8d128be7521c1ef427f8d2209fa2f6c5752c0117467e8928105be41da2e7c94d198a3e9426092228b8b0cc461945c38b5e16ec35a8cf280e7005c03984708b6f178433582e0820f4b7c083962c866b18e431b83348b5732848b84341868250b22d4c205043a4b6c6bd83de8b2f046c0d64575840a15d419384f48aeb15d42cb81ac896b000425a89c68aeb03841868205000216a41b4929103321fa44228523047a16ac10a85750cb20eec0bb45ab81c20004a548b211c81165e000876f01c20c3408d8659132a0eec28b859710921fac52445a981c2000431089cf053e2ce2070c0011871020600b80e10fa2036c04044bb9136517a252c777290e1294408929a896b0a7c58841ad8002302a0adc6831c8905263de95a4805b108c0a4815b005a135435f8b7505e606b20adc4b50206056a25ac02d096a108c5ba44b582b64fc40a482f30846207a179c453129507c68ec91db23ae192c0aa415b82b61b9c01684db271205240ad81f10eda11c20f8c02d0292056c37384db2db207c45e28c35197d07c60ad802d02921b9c26a86bf0359056e0ad8067005a056c26e84e10e5e05244a184d700820a74179801b00b601644b888e503e22b4457b8ae3076e47048df870f23750bce016815b008201c414e806d05021f420adc15b0292317c35f8ce90f0e30ea0adc42302b606b68e68cc72391056e0a4802d0caa2dd45e24149884600b414e815b02920eb4020841d084e148448881ad09ce123424288a51bcd06b620e89110eaa135c5c99363017e17cc33a414982b600b414e8041084e10744888dc30892365427384870291056e0168041053a559467485e109b6107448880c50146335c9b18755053a5b3c6ca8a7511ae2c4ca2f8dca8293028c66b40c59846112c334866b1c1500b60ad85c50b6e05243779551189a00b425d867f11ba0c1468880c508de0bcc2d5903a805b01040ad85c50b52041407e85b7029255446268421005a13f425a80c591ba207c44980c51a21056e2e285a9020a16dc0a48041259616ccaa8821500da109c1908c4d02b619fc61685c3060a0ac400081ad2c6917162d481050292010496585b30b5e554462687c900b62c6410a83212952109c0ad85c389761cbc33f8deb126e0acc4c580750482008c4da45c1864e1f222dbc5a900824b2c19281492aa231342d985b5056619fa2dac3271d6d16ae16f91e68b5331340a49551123105260209551189a052408180e30a0302fc94f4149853a052409f808b07421f72134c6ef04d20b4c15e900c80e7229403943fb81da0fec2804595821a0a7401d8796872f0e5c78a4593a7a6550c0864591891658422c3c4dd2aa515fe2f088a28093030433480488afb178c70340eb81d61c32197c0092b06263c1f7916c83871a743448410809f0b44167841080130cbc211804f0afa3b7c004857f0386409419791692326465400088992cb6) (q (ReplayFast.packedGroup 6 0x161208bc41d0846112205bc3350ced002e0058ad9016e29040b58aed022e2b9c4df812115ea1bc409c802f06d21f1a09cc12115ea02dc520808f158e05ac576800b15b2256c2888aa4824302dc2b94117816e290409081170ac2101208bc00b15b202dc520816b15da021c0cd811b15ea0d4c102828b2afe2b1c379835b0daa00bc43e87eb247e21ec56140b7816e2b8408b802f0d56002c56c8509137e063c34383670636311208bc13b00162b6405b8ae102722bb428289bf02be2bd43b3837328e21a2408b8ae70af211cca0e873b07f2101c4128ace82bf04ec0058ad9016e2b8409c8aed0a0a151c4df818f277600041b3883f155a4ca414593470226320209dc00b15b202dc570813915da14142a38ac701aa155209cc139124e579209cd3890a6e067c0058ad9027222cc57a413986ce035411b40b7816e067c09c8af50276309435b847307f60c3400f81d515cd04ee017831b137e063c09c8af500162b642a5868106de123c39c8515188904e64c980b780162b6457685470272057c57680b715ea04e4612800b15b203542a380010aaa2ab4563828b06f237fa09ccaed0016144456c40b795da002c56c80b7005e30942398511022f2c5440d84ca816f002c56c80d506e6151c4df818f10ca20fc994813a8017002c5768117005e145c09c80b715ea002c5768549022e057eafa802e8273290408b802f016e2bd40058aed0d060c6c3108d6715c20d0457341178016256c1028117012a290208bc0b715ea002c57681770516045c9f58ac6822f0c341028017022e50440528f1501421f4208bc63d111a190420540b7840a002c57680b70d261ddc08b835306fa29044ad867b15ce14f41c9932b0abd045e2b880b70d261cba05bc11b0016256c0178aed148202761b38e408017232c4df800b15ea14dc0b58a410a860e749c483b9118600ba005c28b137e05ac52088cb00160a4c009400b848e2bd41b78769094226fc0c788eb076e2b9c08b86f1081e2e8409c879b10564ff450483f914de2b3c04e815f016e002a1dbc56502e237445708acf1af60edc9c4802f0a1e48e22b9c11b14810e4e520839315b2232c576857312b64f9a2b9c30d06360c3c0178de51585157e0c8853d189d156ea08828a8aab4edc99593ba87370e6c6df4551a54e2d6c14489fe8a8b010c29dc0870bd10cd61578335127d12c649694ca8837021c20d44a78c96122e0008012890350fc116848088fb114c4ad855f119d11d6943928f07d20fbc911842324d50db6373802e860709cc6158274844731ec0138d7a81bf1d640088c828027081400983212c02088c5a48013040a24ec59c850f040a004c0e7816704f2060418180df168627540ca948b0e9a1a94a1f949b04462d2418d8791169605ac1b28a85148e0db2111c0df168608144608013840a004c193822301be2d0c5a4876f02d619640c88013061a0d9452488cb08ea1fa459785550f461f5459f447581be2d0c3bd82238446004c06f8b43040a0c9c5a5830d16222d24341815d02d6067c58b89950cb20e1ca9c87e50b3a218494b84b3167d088e009853716960c3406f8b43040a05ac1938995101a2d24341848f0de2343a009cb11061e037c5a1960108ea19640098b2f044611f42b580df168611d4b00865900262cbc111877b08fb033c32c8b4b101a152c11bd5db0fd21e8c09d422388ea196406f8b432c02004c59788b11672141c004401381be2d0c1028167002e211c465801300462d2c68695db044608dc3f194d7162d11d606f816b1685037e23a80df12a20c3c588447596920c6c06fc58b08fa11d459780df0cb214f42a48b3f169658042ba848b094e2a442ad8a5b2b5e2d2206fc475165e14dc08d8b4b0a762cfcb00858b0aea037c253c48b167235ec2a893f522e60edc591448b88a64fd459044758a8e151423a865888fb162c1dd93e706ca0da423ac11b16950ebe6d8945c857b30cc2e2906084fb09f415e82d5075d11b63628c3a8133099404c88210289101604388ac877314dc9c488cb27b200bc3c0850f073a14dc9ec878102d60ee42a183d993320a7c52043b993860a7c57a439d873a2b9c14f89ba873b05c4702415f8cbe17541ce87890c5e215c0af88130d5e11f21c0c60d163e1b3c42b43618d560db21abc10101f60d82126c0870336129a121c46d23a107ee24f836b05b60f6a0dbc77d19661944346869505c1061692f906905b647220a7c0630ca905262588474827f008c645411d8a1a53ac9d1854e81bf04842b940dd81ba446416e8db281bb0b0c71c40d9899a0a2a059cac50011021e04a8087040902c6a5c8876810f02c406f846b0166040c06c80dd033604fc13b84cd194e108c04383de81bf1954058c0952c0202cc07d80d901ba066c00b84cd023a02c40fd40bb8c260c22059c0b301be066c110821f189a4c8c2f940b3802e02ea058c0171aed0036126820502ce011400b808b01660034015814f12f100366fe8655084a018c058800d0166546c126808b08d6046c1028001008a10640338647003a4b246b581850b5e16c41e482431a4e51f40a484a109d6121c0658c95124257142d49271267a182c1ec8c668163059c32a824d084a011420c967327fe022c678811b040a005c1dc80b1029f00ac0e888708163093404580b3008a4b242d8824319e2000432a84250832) (ReplayFast.packedGroup 6 0x55949a882bd04060c2486f8184861300bcab284dd0e5e0c2429c80870a2e29da184cddd005d0bf647484c88407559417e802d04050bf65d38249010e06d215ed661005e55946ee96a70ada264c0da41fb81a20af4081956509ae340c20e8da903f50af60688d0300964b2c2d782bd01a2012c96585af06120bf4a4395651d32040c043842715425b6419942fd85fa0ee460a430981a20c2432a800b29e6109cb5390de8613012c96585af1a060af60439293111201fc1c8832118ae079a068d56500ce13c2018c18308fa00c40689565057a0024ac684d324bd0af6068925d02060ee492d8655094e3c340d4c3091a95034604382bd0d8e012cab280d102020ee40d492cb12d616bc1ad943b1a220dce21396a686b75b846d441a980961374b5380db035250ec9b192f700ca17ec3aa8c351a8617b20d4c0db09ba5a9c0d4804b0fae195426581d1099a00ac03d8276857b55940d48533005e0af468182150642195427a929903a20d6c2d99553011a1f421adc6a306e60fd48368bd124d10af6299802f06b6016407f956501f2013402582bd0bbe244a299d5651f5a559437396612aca012c68180fb02020c9c19283b9182a2b4c95e80db0a66123c1a1453382f613343ad45118dfe23fa0d1c221005d0146ab286e6806311f40c181a32aca56340288031216a563485b81030caa08740e5c64b001500c6018958d2aca0fd402881030caa087478e800a80635594ac6803100a219f41024031aaca563412f803080a31b9c068821b005d00c6123906d21e2565c28881031e36014401881cb00ee10749244511a4d20b548c245098cfa086a188c5cd20dd068e0c181a32aca497a0d1c1832b1a068c89b82c920d1068e92d90b30bde068c92e83b924a6012c04385e909ba4964188841d248d134e16a90688997140c5b284dd2d4d123e13b83251d7911f60c193812c1e07a41898182889f592c2db8cb2885b0bdca9d43ff8086244a13dcecf27aa17720c1c65504f60ffc0c1825d04be410c8d48699020610b20c1c8cd037a060a137c26f049d0ffe8b2827b119a060c1c791a90613097c0de418387fe410c0c191a906120b348b2430987fe060c8d49043061210b616c8f9a86130ffc13d8183189646a41849043119a005c1609121123602fc1c4821c83070ffc9018309119a060c21682150cd910b613d825f21c248041c090a8830709ec1ff9043061223348b2822100b600ec16982bb1f36060c89043ff84f60ffc13091a887ff0c241ff853322c90ffe168874b24090c2646693d503d63624005427ba406480432a84a6809b1794715827b00120c243738c4d009a069c5ba96c103d6123c23e8655178a10b43aa8cbd07fd10b61cb8b75089e10b41ff448fad8209ec26582e5a4b643bc859838124b909ee26583090bca38ac02686552d8209ec17282730be23c5213dc04d0bca38ac18486550dce31345ba96c103d6123c26581a7178a09ec1cb84d30a06136e36d8eb50a42358a269c6e7001e113a267cb410341132e96d825b0bca38ac0448309005a195402696c1189a59e41cad603072a54a2247c47d01a234e2184c5e5009a4b2c6af85e509c24b6c71584bd012a0c249b3868d17922e8c23992db2b1a097461743098bca4fbc96d8e2b09c212f404a8d5f09aa136c02681a7091e0234ac6825d07121c2ca2f88f106122c1a247c5e519f21a6c3338473876e2b341a6443d8b123d04260904e88670e0cb018924876f0e0c1db40af815e40aa1b8c2d305763dd21adc10d00ce0882172c6e701a24a62171ce37073a48142608f9a858b38241628db305ba3daa087c10f01690afe15f841105b639a215fc2d905ba3a7a151d015057e41f211bc84306e1075623884252711063e0ca8191134d04fe73982c71d8104ae00b8432803f055c245801f032e0a24509401f803e134cb20830f1719007e00f8bd302562f9c29f87e9108a04fc509851114f6063c5f0850d0a9e14dc265413f82562f9c00f936902562f9c29f87e710d21dbc00f8bd329d6264c4d5412b8a2229ec1b3801f17a6284c0958be108c61f6a095c021064e007c09f8be1033e4e24b30877f0dc608dc21082a0803f144453d812b184a11cc1ad8be9027e007c5f081d517b504fe5f4851114f6123c0bb412b8a2229ec5f3876f0a7e1fa4422812b033e04fc5f0412b97ce14fc3f4812b17ce1dbc4228be10a2229ec09fc5090a2e354a095c12b11662fa2095c51114f60dbc384843d019e2f9c29f87e70f9a51e4171869d05ca0a8c0d780cf0a2229ec509818f0f4a2f6c00b813f26460c845c6815d173e04ac3838351068608ac336413f81da01bc090813f01820a4c2d09362887b2f9c29f87e9108a1dbc50984cf17c20d044588215064210f45c688b317d205745cf8289032e08ac13a44cf899e284a29fc76f0a22292453d4511812a08f2284c48f17c1132e5f084cb29fe284a269c31b17cd132e3ba876f17c24e245f3448f88c6284a207c14507050fee21a82028773021c2cf43b7ac0600b21cec5891c6d0e4e02d898283871c240e143739d2a3c7c16f8e2f0d4639e21adc32714b10d060cf951c84073bbc8e683f504050cd644e81ea852722242b180e30182058a11bccd726a61eaa0afc53f0ba1022604380890b2904ee2f18bce827338ac19285af19c904a648992f90dd6134c0944121810e))))) (q (q (q (ReplayFast.packedGroup 6 0x496a1a871f015604b45f882450ef20d3430f812513ea004400d951b060d0d3600b804708461984a1e412d869a37f4096434d834e046c1228eb709623bac1658d9d0be90b2e1bc86fd146104b612281a706521de497a8bf1059616bc1a6938514621bf41ef83c9025a272a1a6c77925ea02ac19489cb07bd0b2e0d3877925ea2fc41228017286a02ac32a846f0c12195c194951b0cd2272c27d42bd849a225ca654245a8ba314c0d3c06300fa538caee41a5a8ee1a747a58244812f098496d8067001a310404b82190002004caf5842508320af416581a7069a45bc8c08037078e1fbc9708363034a433a1b1c261001a165c58e434d8002129c8b68e9d22fd0b2e8d184a72341069e1308097001a000400995eb084a4b6c0228419057a019c10c870f22de460401b83c70fde4b840d290cf0ace0b2c88641a5800206941329600812f098402281a70236025a0d3c1a7069a09840b38001269a084c006804519b65804ae28567297e21c21a6c2611229069e130804500ce069c1a6838701161fc21a6c2610236011404bc09700f22c7400684ac850f000495b801284a7094c05584f284130fd4056417f884640d40168e8f07e602b6029841900a602b421191b0815b05fc0298425015a13fc37740ada3be4364056915b23ca00dc262883b0fe620043f792e10bae47140298001069a33ec0d291e704ce0a1c85189f119c240ea056c209218208248d880ad0c8a40ec37782d723ce386c1238d5f2146479401b91d9097e20ec3f792e100a6106444a91c52bc64362104c0ad005a56b2056c067041202b43e742e987524302104c0530412108c8d8817f04c608120bfc17f00a50826056830d04124f4c18682fc815b00b48d884ff00a715848f280ad1dea014c81d8d0705d2182c20e91c4815b2d6477a4053815a014c0338362815b47945ae8e250002341c8d88b5d0bae084c85180ad21b23334133806710ba1efc37787f7238a00dc1d5841f098a477a056c0010caa341c12e801280a7019c02991b1071e479c6568b5c80a74734016935125b6340c32a8ef503d2341c12e90a3015a4364133805313d206f48de438f8dde0b7c81d856d071e456c10b82cb2232195468380df03d6002a2b6c3a916b90e3e2b6838f0ac115b637782d3207515860168c1d239910b60608120871f00b41c791b086db00b43ce42fd92860db20bfd1e50bae10948ef83a902fe479c30c834d261e0bf20bfc001084a477c27f86ef098a225481d89f10c8a2a640f4817f1272456c3358205085a08ac5e544ff80ce40ec8f285d7084a0ea449291df09fe1ed43fb8c51096e476227fc0010d5218b477a81e91d9d0e3e03386ef0bb64bec3f98801069b0004212841923be4714ac291e485fb314497d866320750ace036801700de02340158655084a1064a8d967304620934a5982a10866234433a82b30d76097c1a885ad0d46139434e856085670e3c492423184623f9462f42318caa11ac98c82fd163216ec2dc8d152d7638b4037806d049a005ca2e967304363854159856d2c0623443538231069a02fc27f456d805a253c8ad42fd88d62c642dd85b91a2a03b498c96bb05fa38b4037806d00020934ae2945d043659cc159856d09fe03fc0d5829289ff38b4a2e8b191a2a0bf43fe85f701da13fc3c3846c8adb27dc0de82890c210ace00b838304b623441a8865d0566032c46b4567961e4b222b0c4ed02d22e3a2afc19b002e1e8433742fd98b632fa121c2fd0485155600b86eb27fe365a2a7c0870502532a247c48f1e19150e2f0845e8623174c188453f807e5a1a06fc21101bd100630584008a73114c61a452d8b7a4e4c1f691ee891f0adc78583dd1e350e9e00b86c0857311ac68a426984d20ae410c82d90586402a1b1c04d0219014606c810100a1036602b842701b255941d3872f0772040c043832726a24e241d48ba7084614b41b180d0874f015c06c8087084e55945d395dd07722f54081832726a24e241d48363084603421b1c95b016a297a06cc057064e109c9c483a708e203649de84151a460d8a1d3c48f00ae0c9c9a880d9277a005c023828b177611ec102913304be50f4293890f1a5a007407383a6891f015c193935101b24ef4211848f17760a2a247c47b1811015e211805700960104086410f802e008c00e8e1e80af123c08780d9084e005c373905509c2042c086805701ce01346ca847b20d644e41638fbe821f03642139389002e123c5e486e709c2042c08687a1021e0134279448fa87a1b9a06cc5390096021c2f480d90a72138437340d98a7202fc19282af00960c9c9a880d9091e0ad229cc4270a7248fc29f86e7064e1e1c273843702ad14fe91f8bd68a7314e41938f148a7305eca0480410aed14ce7d782c7226114660438101116d137660f8fc089030eb44404159808605620e3c01d00da20740e38186837306e40dd81cf0901122624486ee887b10f47848e7309823c02185c30b0402135e5d58589195111ee2298580887b1624655430b887a11ec823418b983241a20a0c18b0282254c18544d38706580c37744cb82d2055a264c3791cb50e4662f8ce686b7146496385830a7a2912184c4dd0e5d0af68cc864b2335080e2ff8603005d03c600e80f10acd07ee6218e9120f10346018818308fa03420c2d63d238503460688103030a07ec033821c830b) (q (ReplayFast.packedGroup 6 0x95410283bf05c6345c0ab84e9079a09740228d2d1a624f6c2438139278213ea1e6c2b518090b8e1df820504be0984049842505c6055c274830b11aa257c1f191328617227c0658c1085c70c2c2e783f705c50efe27684ca84ff0954081804304fe030419280e3099a0d041ef82951a5d09fe12a810306820f7c6a7814f04aa040c13f93d306f61b741a083df0086081444183af077e0a5444483cc877f081413a822b081e0ac213fc34107be053c10295bd04fe0efc3d7877708f609d213fd5bd174e0d041ef814f040a52a49ed92bd0456251c13f44fb884a398a1dfc6e1174e56f435b83be88f708ac13f434184aa0c941a08255029e0364082841d0846113423d848e89f30a7c4dc43f78c9a002a1a0c14f00a24af4a54814f1d9e0fdc23883411af50fde0a781eb00163ab406c9409033609e427d829501aa055a1b8c4150e6211c213fd60307060ac212ad367040a09549ed822f29521b9c13f83f7045e07741b843f784aa52a4321814f257a20a4086805107bd0956373820520aa4d9c12a877f07ee1b8c447822f04fe0dc61b881e484ab053c238905504aa3b3c63096bb04f1095682a814f119a014412a810c8563083427c42af855e0ac400e8c9089ff0a7c4de44fb853e266227cc00b015a192c4918d06841b00cc10680ac89ef021c08644f3807e109c16f906a89df033401544e5810e244c01580bd1bd1136e06a86ee89a306544d244c585823daa25fc299145105762a887c3253205740c644bd920a555225dc655121a002a00bc0170f09120600b84808373005c0dc44ad802e144224ec01709b508de00b82368713005c1c44129802e04a2083c017020d031600b80c4872f005c1cb43c3802e0f0a239c0170a4d10fe00b891e8877005c42341ef802e07ba21ac0170c6110be00b88d6885b005c468440d802e2b7a205c0171c3d0f4600b8e0a84ff005c13f43c9802e1baa1e3c0171b490ede00b8a02876b005c3dc43af802e29d21d5c0170f890e9e00b8796873f005c45a4317802e0c5a00cc01700310e3e00b886286e3005c2054363802e214a1a6c01710850c6600b882e860f005c290429d802e1f42134c0170f1908d600b86f6844f005c385402b802e00aa103c0170b9107d60de88cc83e70d6c575858315c9077e8168207234102be4ab8371015d0396b0d89b107a20fa47d74097873601d42a880d512c1013e1cf905e809b108c026403f809e089c82a86e71c3654ac033803f012e07cc2f196c11e2a09e425e839b01ca067c718877f01b21ad462d84ef124a0d742a840e5844e5b040338f15009e415413c81df0dce386ca959691007e07cc1cd96850a160394abb869318b6313403a80d52c350396027822720aa1b9c70d952b00ce00fc04b81f30bc65b040728395038300b449240e583be019c113803f012e013c3738e1b03e6178cb608f1520aa09e45d181c1076a08c40c6839b2d225a141ca87c303221ac4072850b005a3074b628e0083bf089c02786e7012e019c4588a59184a077c09b404f8382089c0338f15097a00fcb60804f0bc6386c11a829d253207d445892df2d0a3bec28b800883eb5b0401f8067044e12f478a81c1009e178c70d829d04d208d404b81f510ee12ec1d3429d802e1c14441870b144a0e22134c23500ce089c01f8097009e386c0f985e3038201b425e96c1002e1a746e587fd269e45ec1ca88810796199c2398924846b070482f81c12ce6019c113803f009e386c0f984bd22f611cc159404f8382025c1138067097a5b040008235009e0934a098ccf2ce61954a8d823110ee52cc21780092b8a0acc626843f08e508d60e0806d012e089c0338f15007e5b04789827304f2059c7ff81f304560edc219404fa532250c027800911de145c45896848383025c11380671e2a5b040f5803f112e07042c982fd0b2a06d406b8ccf1ffe156a113d6c100ce00fc10b8cad1c564fc408282350a7e3adc2d98577065252d41134235ad82019c01f8217195a38ac9f8810501fa16d429f85b30aee564c113c49d0a5620b204bc09704c24cf20facefb11de00220f0c9191d9e086cb5d85fb046a3b3c0f881e1270a0a74183843b04d2121c34b8c9f044e07d2134d6bb046a12f40f093f9150e09a2183cecf00de08d40f093852d76016c14e8d95019609a211acecf03e20784a2f936283c33b3c0f881e1053a086cb5d8235072e13942f0842309b508d676781f103c2309434e41f1a90e086a0f0c8b103bf016c0ef869d0ffa13440f883c883bf33a4334805b053a077c70d86170bc65a3c9b3905503c213442438389063208d475a41df80b6077c4a8830683e313dc27c94c9090e016c14e91470fda0d3401d8227114a169c1188263041e07c21a6c05b228e1fb4183814d130e24ec77e803b104e098a18cc471081a10a2183c78704d1077e14e803b1896098c015848703bd0af626c842c80670af401984231dd100ce0198e8f015a08040008ef7057a18b43d98801083258f47764033815a3bdc000864b00663acc12e800d002500ce0338ef7015a192c00086ef057a10942118ef31dd213140198c6e8597129c05642bd886a3bba122c6550015069e16386ee825b5594860412586320c6c01740b18ad20ebc12281251d6e04b415e82cb1dd6225c01d80170e1602c408d8bf1034e2b14a2e89f30b0a086456a80d510f1) (ReplayFast.packedGroup 6 0xcc86083f5025a39d4191817f23b61b648ee40e18ad2015a048c0570caa1094102801901fa040c045823b0961022e00c820500ae1954a8d967302ce517419381b303d200041c3837f010e047c2358091042e0854036806f084a022c21184190abe00ac2aa92d51aca0384250802704462cec2df86ca81c3277c34e815e8123006410280570caa11ac1bf816728ba0e1c323832103d2003404584230122087421f96bb047e05d474293e3023209941374057840a00642f6816b064e13d400080130bfe015c10783870159015e00c89930bd90066102827f003204e40e9895102ce038408d87770c3a1d3402b83531496125c11c867280af00640b38205027209fc0e980e10c3a1d340e884a52a56000400980570776051c0d695eb119a014496d8252835b0e2c238843508121cc20a3d45f0716341a02bc19f1346015c49240e18032059ca958951096a0004009891501c2083c056864b061e4572076c92507264302070c019040a24540b3952b0002004c043808f03360a4424a81471962341a00cc27f040a000400c865517e206cc29a84532b8a03845a28b4d02ee19640e084f681c3006413f8bf10382043404382828033000400c811b0cb203b4070800109ea0eec04e40ed803213d4000827f040a232c11e81390a2a073cae2800880330004009801909ea03b40b5820f0bfe02b2076c019035a13d4341827f02ce038428b80ed010e55f42ca40ed835a000432c820f132a0b2c2cd401984fe08140008963050a04e459d81d101da00641c3428581c206b4144800100260d4c1dd84f50ee2163c42088690d0617fc142873918f90a2613f81670002152432c80872afa02441d342858f3e0ce213fc16704fe066cb008875160a51740e08283840a0434110838728aa266a13fc20504fe31849a98221043e231c67392db07bd09feb0081c1840a059c118824d28ba0e1c10781c083ef110c23081f684f706440cc84d084ab1f0c341929883db07b4544424b80121bb4151424991e60ff47a4420b9bf2385c94586cd24f907de23189a683933094a4341c3978a123a0dfc64310cd052e5e2847101a20ea47314139843600fc10f412f82fe40ba059cc4b07fd027e04d8205016608ac12f809f00160d7c68380ad084a1064325812f23c1027e0598205013608ac32a825d04be108c064809f0ffa3674726801d1d6e092c508409f8166081404d822b0caa114c0da825d04be108c31c888b013e032409c830d0652533c1ff8425091213ac4d0413992322a4c02186e9122502ce0598655013602cc9ee8173084605ec1028093084a10640de85770a5a04be19981f3023b2f942c840b381364f6c0d0800b019206f42388203119a43c404d826500021074213924901660d6c403411581364f6c0de8471119902863ca82a9037e052a04fc09b040a028411693db27ba068404d80a1040a08b49ee93db037a11c444b848e8137027c04d81eb27aa07ac77583de81370a2c0588249025e026c102820b012a0452059c4bb24c1027e6fe828a813702cc04f828d050a002c32a8423023a02cc04f8285051a002c064802f013601a4a09878f095d047613d83de813f02cc141809f051502ce064813913d60a2c08e80b30c0a070c4f389fd13da0da405641c3819204e44f5828b0166145c0e189ed023651749c282551339070e064813913d60474302872882730a6408ec11d049226bc0978ab9019200bc28b8c712a0104760978ab9135e0324017811b022a03d6231809c8167081404a80b305320a2c05980c9023a09fc4f5831d039227b43418765149206443f387e90fca1f4c434884510c212cc4f281390386276c35686d303ee07aca7e80f50871070e06489eb063a27b434181910eca29243f388690fd221143f288610966279409c81c30e7e10e209cc0c913d627b43b28329038610e409c948913ce148c56a41c9816603244f5831d051608141bc876f149206443f387e910d221140e4828915aa1a1c0e195df08710a2606489eb2bbe232c4f189e70a1e5174a918537098507264f5831d0ede29243f387d306f227744ed86ad054a0bc40e481ea84ff0a0c05941c38a1e53aa09ccb09150504760598283133902ce0598665022b28dc1448998816704541458353023a04bc3fc84af019200bc05986790d0609246ed945c8167032401785170166070c09c40b38e7e02ca0e1c0c9005e145c3558125188904bea09828a823b0a2c0978ad501aa0474249940315aa032412481c3033e010c45b411d95aa032401784af0a262a7208ac28b025e0324017830d0652045412486830eca09fc56a80d50a96070c02181010a8a22dc22a8493027212bc3fc811c84ff0454124828b05de082e064802f061a203c257411581920a2c194802f06a608141bc820b022a500c25793a115aa577c09c850d28ba130c12ac5372be9092655f82891385082e5598289136504e647089b88193053c145866504aa053c10280c906a60dec2be825d1c0e2e9cade824904ea260410540c984fe0d0412a820502721b742be82e308e6097c1c18093077e128450c80c9037a0f7a064c4a1040a024c1a08255029e3b3c19294b319ca233460886bd084a032400581930c9616921dfd3db04aa1b741a0814f02ae1a543468d311a5a052c0138173166a294446642e3829e0d04158803b0f3904e60a7827f0682))) (q (ReplayFast.packedGroup 6 0x1954211865508d61954031842501620f7c276961f2d76178c10e40259fca1954027823902a6087cb5d823108460094006806704c20f5416780ac8463108c9f14153809e08e401f823108461b2a027c245047e02c40a9804f07f206bc11c81e9048e195410d809308de108c21282212ce6016490f9289079227c42508240848b08fc12280b1070d091611c80ad02a6419211fc2390499054e32381e90472013c12280ad0bb208fc000878910be1edc31682d505760b4c058815308223dcc7d1866b0bc2108c227869a82a70aec0d7815306625594894415382a602c411c8387043602341ff8059044108fe000860b0bb21e2460b823f10bd091630585d904b21e2460b885f059a08fe3db862d02c5013e23b804e847b0acc00c404f8caa013c2129250809f06bc11e8fb90a6e08e432a821b008611bc23582212ce6546c02c96bb0c4e493c12694b3009e0f245fc423d84720b4c8bf42399bfa00640f48647048e195420c823d1b0208e490f91fb2096182c3c48c1710be3c143db81032b763e8a11cc23d0caa109412381e90472421494489f1096e4a0a11cc23d1b02195420c8425048e191c11c8ccd0f12188c92890ed0e2a097c0564239847a091c0f4885f0f6e18b411c8fe9042a4f8a11cc23d0caa10940f4824710be1edc316885d0fee0874081907f0472126441d423dace619540318425012a02c4033825d04c202b411dd603069645ec276819c847312dc9d542339fd20f7a0f7c057125607bc2194083810635ba105c0010a5106c663d809a82c702d40988163065e40848b6916f05423b3c10d8bc72d76458c215817d8c1608040008431163d058e01f8130816b04c401f8131084606c40b1841d0caa0dcc21386c7001201045e28911014609340be81790796082c05a863b090208ca05acbc525c65b3c0bd83170a5e0ebc9cd80b484671d3c6d883c9048105f6224844b0eaa0e5ca598d1080e301c44888bc482c704c40be842302c6002420e83ef22fd058e004816307de40a20b1c163044707a41894163800200241f7822323421b9c0b184272332163438784b917c6264c5f541638caa058c3268c0d08c628ba111c5d910de176442f87b72b76556c10c41b1883a03448c2800907ba45cc0bc8afc835b0b7c10c417da33e108c8c383ef001105e602d80412ab633a42f0943d1e2a1afc24e8de6826304c476d817908463b520b6c5cd0c9e4aa2098c1311dca114c7718649038904c609881792b1a3b52098c17d1dc23b94019871502da3b9c2ea822300ce06b410c8eb10262094460d885d107206c4004422382da3b9c01982db1d1906b60bc82971da905b601984530446086416c8e8d02da3ac412e8655050d05b6772817d1dc200cc0d68ed91dc6173438a832d04a218940b68ebf06563b740658d9c8447114c7728ee30c92019c0e2c221026a09120d8c4b9098d06b60bc841d1da905f60bc84271da905e677183e9001105863258c6e81db010c149400f8c72003a073c0e101b3005c373402181920c9c4998017802e008447680c8802f03643488045038a005c3bb832726ce1cb206cc691008a4b240e280210d161a4c08d877701561c7c06c8889064e04e49de8bb318c21f7a06cc691008a071401087d8819f041406c402181c20084064407d81ce2ec2010c07d002e1a2c348869319e6517c6209367019e0ecc9c4868b0d221a4c67986b90b864d9c3bb8161035a233200bc68b0d22005c0be80210e3a1c943bb842102f20d340d886b701d905f6392802107f61c7421380210e4a2494067c7770df22c6462d822280431a2c348802105c2089418387550d26033c0bcc56b08e1033e0be832719e50086348871d0eee06c435b87610dea1c94010811b06ca0d541b3823314d6298c18780ce828700fc08640cf801214142b58a6c815305bc0bc817b0216050c9a940218d221a4c08d8777047208f401087250476008439282390eee08f40d886930d6e1d8437a811b015a02a4213894e8153109c06788890151033e560810d00da02a64c189248043008434882390eee08f40d886930d6e1ad43b086f50d16046c3968353015608fc56080cf021a00fc0368983076602a2067c0cf20ea2224129830f13de2e2c5c48a65053e062429c801e84a714c4256803d26a508fe08d8693047e222411c8777047a1d840d886b713065594150423f8d2608e43bb823d0ec206c4348810d0d6e1ad411f801100823164150423f821a4b2c469423b847608cc1b2423d8d261a2c348822505c201d2119c6f5036219cc119836284770d541b38a6884731a4411a8693019259cc193807503a604e2097c92f025d043e14d84fe802b0054087423787e20ada111c691046d083e0558b06836f018c0db412d830204b20e0c08706ad06ce00d86e8830f00740c34175819234e2007c00f0135059e1b7860682c70eb41de415f810e273205bc0b70881051e50096ac825b017c0b1411f81921d4a083c6c3020d01860e880608233190c32084711e31038619380c88123346427182dd16b9022e47a82e90589015e04a8019840a0064190832700ae06cc045809101c2046408f935f0809047e102865502ce5174000820f00661bbc05683e1023e0e948dd92db1fd2087208fc0ad00660fb45468937001a108c5f9411981c20244045820500ae059ca2e864703d20004043820f015a) (q (ReplayFast.packedGroup 6 0x1a5c347809b044a1d8c96c8081814a1fb40404097806e098a035c0930ae24e1403583c5013501ae08d8037008b00341bd82b0806f00341308037004201ac12e8045011a59e42b885e30d1e4e14a2f8097014209d40638de3009a264c26a80a3178a0ebc28182e4818f025c20e803f0d31028602295410d1e178c10980a1083a23342fd820708125aea050c00d0d1e01344c980a30bf6070a04bc00d006e09840358571270a0114b3c95410d1e178c04680210236097420c804d012e07640eb821103a61c84107855107363bec0c6835d1649025eb3c85e30d1e15c49c2804d28be55040108275001a4a642298679023617f41e19691012e11a4b42827b02720c3419b4097919602460068470809b08d430d8206806f09740228261006e023404a804d012e00340dd8187072a580c01581d30121025e026809500ef0034a94404d812e0284026803704ba098412380ad0272084c01987490c9617341f6818321a6106466691a710ae01dc97080052b123dfc1f0826508560e448d24097809a00dc12e82610422085c0638033015a025c1f690d30702426a063c00d008a00dc0dd809504220e52050c00d012a013401b81bb008a09840638211072a0282063c03f00ce0432050c453042e2d7204bc3ed114102462168090809b013404b800d006e06ec12e826100ce4a5408694090fb2048c72e815c812f013401b825d04c2019c04b84270142003494a935f27b24e24680815c814300dc300800d084e01ac03384e7012e02842818487090a00342138097006e06ec0228261083a108c1db8bc504861f0a050c00d084e01ac03384e7006e06ec02282610142114c5e2841d0c7e304a050c26100ce108c8e48fbd05ba497a04bc26104ba00dc0dd806b008a019c04b8d5d042211b204bc00d006e09740c38261009a06ec0228423011a025401581bd018e0f6c1ca960303a60246156944f040d00de9a8809b0afa01ac12e804504c2019c01b8e070b5e025c2758067007e109404840978196222c3c38c110f1622f40504037812e09742be806b0942098403382471b66104416280dd058600dc8f4816121b9025e00681750d061f02035c095001a01ac2f1825d008a0984033808d027600840a881a10d3e19a4335819d19aa04cc04b419d801a025c0c38227033906862be806a827701ac0229541001a01ac09d826100ce023412e80452d1e1a744428669012e061c1138327033b00fc9c884ee82a300842f1815080d701ac04a806702bf00340ba81570d0e104406a811f823e003414d8299134d047e00683d880d700340ce809504ba01141308067037601ac108807504ea1eb41ca80ad023e06c400686890d0e28ca08fd1e921ba0e048524075801a0e6c0dc807480d7003401f8261012a09740339391119201ac03a80972a1a047a035c09500d60974130806725b21d3c3d6834f09a6580c0d08423084a057a0d0d1d105ae45520cec19d019101ae00681b704c2019c035811b004206841cd81b992f64a620d0c00d04ba4f6c0dc8bc480d701ac0db825d008a09840338095023e06ec22992cb03e9047e006952909b60e6a035c095001a019c130825d036e026c0d081b9023e09940228247011a01acb0191e921ba19349a881ed236a107c3df91c680d719c49a8800d01360d249ed80c900d609d406f8795120a2e6c4bf406b8136114c320806a8373098431a41a1801a05d412e809b27b6032413084cf034212fc14c829b012a144c4d3899f0a8e1f049908fff0d0a0d644ff41b7801a09740dc807482bf057c0db41b9a7b60dd20dbc00d033a0984397801f00ea06c40dc8b8f0e260a7c50b41b1801a097403a801f0376011410888db05560a7c4a0419d80ce00fc3ec415f84c2019c0f682610e5e09740338095033905469ae869e829f0b046d9405580aa24aa0a3c3fd0c6e4222058c0e50d960b1c6108c7f2251018e1f680ac801f33b4019400d801e003401d8eeb1d6e06c2027cbdd25ed003e00783470ad2018c027800f1bfa13b2031c00f0caa02c4006846b084634d41ef8d0b2d7607aa027c00f009e019c0218087020203ec031853b0caa0a4c1a14063809e003403183290382010c06d8c8d001a026a007c04f0162003400780430382018c194869d01b6051a031c0430efa018c0db8f9325e61462007c14f001a50240af800f01621ff4058800d0caa108c1ef8c47013606f4a08825f1b09051e646809a801f053c007408182e6060402e8081119103c6a4380271c75013e32a846b0846187c012d6bb07bd0036012824d009e03c4130800c81e3009411086550846018c058823c809f009432a842300c602c4027823d0441013e01281390caa013c21180630162003412e8067007e1a7423584252d7606740a8402580ae1954211842508de013c03180b12ce6009401f800d04c20974033821125aa1a7411d83a51d5e051c4ae40258462040c01d8655046212c4046841908461094235846f009e018c0589673004a01b41c483c90d3a07bc1208d150ba203c41f48a87180108c61198654809f19540278067046208ce10e8423046508c632a804f0846018c058854f02060aca027c04f0caa018c05882310032108c1594231809e08c411c801903df0854058865501fa041402b84230bbe07bc219846b1982015211cc2b90ca908c6a8d80270032054e0468388809f) (ReplayFast.packedGroup 6 0x19d40798153016e014402180e30252024c34c40cd80220004a78406f811e02a4008805f08c20a7c4f6806f133902a600b84c8811f017c073821280ff023c109405f80220a7c4f3805f01ce081c3bf80110ee61d040b593d9032e26742a980d50d12064423f89e480bf039c2b78b80802b0a7c008c01100fe039c00a805701b90056089801100fe264c07680f501dd0046384805f02ba03b40b580dd06de0054066809b02ba03b408980ef0022075c18d813b02e60d8202fc09b002a0334190870901de06dc493821b0d7203b406e82130cea118c037805f0e0e02a40a980b7a52a026a054c09b01e6010c0ac855901c5005638480ef032a00540ae811301da0c54356821702d6065c06e95db0fca218434187910966143c02f817102750056384809b064e086c112877f033e598400a81cb05ce0e0c05b82ea802b067c3bf809b064e0b9c0db9367061e0024054843b002a062409340a9a712026c1938197015204dc283813a844b1c2410d80dd01de03b4231830f02ed086e047816b042603b210bc7090d8e0e140ae80dd02d603b2109c21300fe0a7c4f642138396084c10b80ef01ba118c9f54217853e072c4ce846127d5084e04a887502b908460b881968413138418440f782260a7c07b415d81ee01c414f807e81ef27ac077876b063603dc4ce8a490fd221140abc5170c5503de038811b13d901c603880f70002271207bc07113d60c6c04a880f133901c6038829f022501c6038870908c60824720407181ee210443485ff00e103de28b95b680e3145c10887670e12075c36886d70d5a1aac186815d02ae03dc038421184220a7c06e42119d120512107c249001101ce06d8073078d07b60f684f081770cf405d420986d201fa103c36913d902ee05d94b684070a6414f800a83ef082401941f582160e620b3c99313861f9c434819103360ddc22d89b902ce26dc0b889ba83df155c67141ed80622bf20f1c2c71d9507761a981c501ad076e1638ec682170ff4085419b8d8e066a0e7cc850c1e322207dc091119902961f683f51841014e02980a508c603ea0d6c2d30ddd051e0a3902b035a468a041c445010503461d4842305e603420c4d6770d6501be1b38177297a0b5c0c440118642067c97b942f0c52261c008831700de10b44634137acc2067c3bf81370d6e1cd20e2c22b012d0676004806902c60ea402d8bbc83371814006418d82c205140e782ec82173d3416b9086818f135c32585ce81330de40eb407987823e8a01cc0790002042c0c184272abe33a4837945120d241ac836841d0942419c01c831120ba143c3c4851b080501ee022821a807300e403c9069083a33a41ee90510d7e05e422680cf028901e603d945100f101ee08580d080f341c401d8f4520da042c0c1847d001641a426086c9003e0f7427990510a6e016cb5384e70c0202940c68487090600ac063807b00f214f43ab809882170ea40c540a7abd6071200dc04721fa066c1cf40118022006c03683188127101c04840718336021c08540078ad6001a029c46508c228aa006c2030015001e213800d000e014c83683e32095014e2138007001a0fa44b64007801a109c20f800707de109c01cc3e90305001e3848001000e060c92492670072076a003cd8108560f8c8fd921f25d2215c42f80050f6e001c95481e90ca50036213841f0e4a1c240ee807101260f949278053001a4a0a049c1dd235a47dc90a800d84b20034049819c80e3411c1f29078801b182c21585d925d2215c42f80050f6e001c95481e9014e003403841dd8306491c8e4906924ba00e412c81db8c16265c0f484aa80e33a9c4cb907907e63a5a006c00d00e104660068118822b003408a41d9801a0ac20a5c00d0295033e00680ce83af003412a41d5801a0dc2028c00d00a1063e006818e839700342a841c3801a075200fc00d003d002e006800a8373003425341b7801a122a009c00d002506c600685f880e7003403941a3801a0dea0d0c00d0569067600683ba832700341cd4155801a05520c6c00d0951061e00681f6830300343e14175801a256a0b9c00d11dd0586006817482bb00340c64157801a5a420a8c00d2d0905160069298827700345b84123801a2872089c00d170503ee0068a2e81df00344f440ed801a2df206ec00d14b903360068b52818f003460340a5801a303204cc00d152d01fe0068b8480cf0034511405f801a2dda022c06700fe010c04380fb0202040c06d85df0056029471d805f043a026c1398ed1008901feab2808700fe06040b9810301310296ab283de81330f7c0768698810304d40d1404d84be013400b80ab06520204181809a810300340468093009a005c1138329004e282c055871f0e461c941be803705fe05140408157013605d408f81db01aa00ac05280991e9e3f7c10085ff0015029606a8017061a15fc066876f0226351a04cc00d013609c404c8467033e046204cc00d1e8e064c10081ca81034a4c44480bd020211740f1404d86fa097c013800d0192026c0af832927b64a4c0818545018204041818a9511662cd40a54027806e01ac12f8081012615c4064809b065202646d8939b1a1a4b6413a80db004e05ec17b8b3503ba03bc24690111b62013420e8f4281331a5c04c82ff0555028617b82ae810301ac12f80a1013615c46d892d9010209d2050c06b04be)))) (q (q (ReplayFast.packedGroup 6 0x2341ff40558136010619081af0006088200bc003002e02ac33580070082015422f898103d603ac084841b033e027a02ac0c90083005c0d780070cd602ac001821d19fe0bdc5e58023003a030c19d804108be1a742239409076a046496c404180061f6200bc0170002000c0d7804113e2082c0ff8d24808310f40b483e7084a0e7200bc01700f233f41fa82df1f3d00f6064800c805b066c0b04017800639cc16f8f088027000c0ff81fd0261001e086800380d2000c003803d0026011400b80b702c60b340164017807a004c022803b000e000c000805f035e153c1408097012a27c425080ff024207942b18eb7017a005c0d2826b00f500f60018007035e2ccc01e806f005a108c98483ef181100f600181af000e2ccc1f48a7e8027001c00181af0cfe040c94f40078026001c15e803d0a76137c7269519008a02fc001854f0502021c07f809729aa147a003c003000e00b416c801300e20104000943d02ca1284211841d1d5a047402a8fcb1fa63f7c7ec8fc11f721c54426858d0a36153202ac003005a0b64756805500ce0fbc1ee8fb51f5205f421586be80cf3ef47e38fd11f6e05f428d845900cd01567ea83ef1f85001e0098003035e023c00382d9015202b2003c6ef01ca3b3c08280fd00320c842ef809700ae1b94664878717ae08ac096808300aa01dc0038428815306bc0098d810076000c000805f05b256ec1b68925183a1ecc400810500320c8404b8cc90f0e2f5c115812d010606148e7408f8006024c0d7821905b20c7c5bc9155084a0782009c013000601a404783a9005a0b3408180b4811f004c01e853b0942000c000805f05020ffc08189f100da2a6c17e40138006155c0d7805f000200b405484131bd61bbc16f80ad07ca10948e840038006004c00283a900d25594081833102c5001607c8103000901c62bf8017121d004e0018071083a108c0d7808f016233a400995e109ba0f5c29980bb808217046d48d8b0d7e0f449714013835e017c001808f00e202c42118ce90082000405d8ead018e002c009821504be04cc00882f507de3d841c08f568177174c0d7805f0006023c03880b10846107400082c72b7602ec3d981b90c96200412f8789199a4312063cc0f1f860fbc7ef40bb981e452c1f7913c8163033c2a1408f80e2017c0d7808f266e171c0dc864b00160854057841105923d4c12f838111f102be16f8456811f01c4001805f0846109c03e800b06421e1c00fc4e7086e007a03ec4bd05be3ab2038c00300e2017c0d780af011e192c00581b900d20ea40b183fd19d201f40a94071800601a41d4816307fa0b4c055890f0a864d9c335950501d214c482a8f1501d61664126841d08464b8c1798ead02aa3efa001c00100be06bc001810300e203844b780b10c5a03543d9880113e2039c250961721e612dc3ff40b1800600640388103035e02c476782151602097c0de801104ce3d7c16390c280e3000c082800100be06bc00c80e1017602ac335869d2a0a12841d0825f0fda0c8410a8d21084a1594038815113e2060c1d8851700a502ee0d781110006038400c80fd020a040c000805f0bbe097c05d862d13e214943d985cf018e168a05dc05f00f202ec0068389141a032c1e7801e817701e43258fa505be11d2001c3530002017c00180bb010e03fc00c828101a6037415e8a711da2038c4f884a10d3a264c1bc807102a2072c0a2940f0325038e02f806902c60aec89591252252448c893864b001a128c134801e81bb0cc40ce838f01b9034e0d780bb01fe00641408087007a000c06493bd00da09a41c7936701ba005c1c18a1909ca08ac06940dd8002017c0d783310af6073a05dc00300be006406e808f001a04e407183d304be02e405d40e78002017c31189f10e124282071c06912d2058a06ec1af000609f400b80c90032023c09c825f01c602e41e980bb92ea086416391048007000c07c8005850202fc01e853b01fe0a7428f80590175000e000805f035e0374055866b01d6006412f80e70d3a1ff4250859900e2026c0698139060227c4038809b027201a40b182d31ebe3e947d1864b003200ec000805f049e023442b885f01e200143db88cd1cc21064048800308023e62073c0dd0156006412f80e3019204e4000805f035e27c4046809509420e241c18a19054e034c6b693db03862332071c6c7003201a40b182d31f4a3e8c7af860d0c96000402f87b1049e0254730885709a6000c11440dd8002017c03481af02220ff40a3821902c6006420982df2b7646743d9880104be10948688afd0c9a093a06ac1af181e0fa4ad1406f835e01ba066ce4d104e4ad205bc06902c60b3415d9110815306bc52b4093859a06b2047c1af12e62fba03fc167137901c69ed81bd01f501be03782d917e501be26286ee80bf07a477581ea802b05bc0bd935f08f225aa008c05f002a00443b9806f132601c418d829f03ae06040c98a490fce1f944348861096627942ff815b08b608440b94071802a0512037c01500de03dc5bf406f80be0c6c0088773032629243f4884502ae054202fc01502d6017c08d815d1701017e0b5801500e2054200ac05f002a046c03f401580be023c06680a900de00544f68549133901be02f858b011e0334054801108c2066404d96c310921fac037801513da26744f28177061a242c4ed86b9277a) (q (ReplayFast.packedGroup 6 0x2a2003c007004e00fc09c86010fb20f7c02481c8800f01b445f82210112001c02882810c020364030829d03ca01da003c06d0c02036482a8f1500520794003406d80da009c01f81390c020f7c3ec8049082d01b6110813900da020c11088bf015602bc02880a70dcd02be09c8ddf00c102ae11088bf01560144053860081574ef4110813900c2105c0658152804f01440a1400f801e00941f680268153009400483e902c5029e2f08423083a00040bc80c505e5018e1f1806280230714008409983ba004201cc265013100060008038814b00040fd407584ca01d204dc2650135027e13281d6812b07540084093800205fa047c001031502260e38010810b00041c6408384ca185203ec265032501e6000836a80ef06f4008406f84da0042035c5f10021019e000825680c700044b6406180021b2a02fc001025d00a6014801080bb35ec0084055a9520042026c26502a1012e13281448083000482d403d8002571a01ac00128a100ce0009594806309e4008402780024082012c0012051008e1358010804308bc008401d845a004200dc00120ad005e0009084802b000483c40138002411a007c0011d19001e96c80108007000409782bf03de0fd446e4001802a00040098007010e002c06482050006003c34c8453011a04ac0cf811f021e005404e802e801f001c00a800101360814001808d08461074206844d01a1001e0038001802a08140008017000606bc007804503fe080470e400f800207fc10080228003000400a800b002e000c0d7801d008a006c0078cdd01920fac01788a908464a8c6ee401d804a0084325802680030054026825f012a00c4000803d008a010400e83eb006a00ca01ec015002e000c1c1935f28120d443a792d9013500d600a803c8063005404a804d0846109c01a8423084e5a9c1d48175006100d600a96a70016005c75682c7015e0e0c950913900e254640f9401f9e1a08dc2478f0d07ae0fbc7884015800606bc1108015003e009e00b81af153202b4022801a803f00040f4801f004e011401a8041802e000c6b989f1094224040a44035803e06bc0138045000207a400b803507d627c41f388e30942109463a80c1074500d60138045003e0054019c01722520b249104027803e005400b81af004636441f595e0803f005400b8003035e0ea400f80451c3a009c21183f10061009e00b8e12803f00540008017035e008c00f85d90d521ecc211841d100213744378b2a803f005cad14015802a005c00181af003e011400d81f719b9007e00a801e804b0b040d34021802e446c16c8f74803f007c0d7801707ea29fa00ac1af0006005c00a8021008a00946b983e915e1009602283f50039008600a802500820fa40104025835e005c0524015835e000c00b83a9002a0114211803107e60fbc57840158032012c2f08071035e000c10e8017008e109c20e825f012a0234211802503a60744015849b07061c7c391801511e1009603885d30002000c01282c71d5a00d40138021006639b473f8e77199a128c40c8e56806b01c40d7800300b9009600081e9002e000c02a80271cde3b14012803502d901560d7800300a9017610e83e107ea352c7d54055843a005c1f083f51a9644ba025c5d3002e000c0d780af0b8e235465b84111de21aa2020c017000604fa019c017000639ec1638ec8804f005c0018e82804b005c00181db1cf1008e00b80030279008600b800303c639f200fc017000600cc16c82c11cdd007600b8003035e2bc4b3683ed1c2234d200dc01705b6053a00bc01b003a081400b85e1003e008401380c919f1007e0648542803b005c023801b000606bc00e80250342021c29d82092c06076200ec01b002e03240928003035e007421180a6803b081412f80c90136011c194830b012a109c02f84e702bd006e00f8017035e000c110821d0082009467f8023003633fc00e801705ee33240018097038a0d1448d886703ce1d843fe89930846045c179848e8083070404b80b302020182012c003035e155c0fb88dc803f005c0d780030442087444f80250082108c213807d003d010619f82f70cd61784055854319fe1a8436f8761003a0a545d94025802e06bc0018221043a0bdc75e804b017e009402e4017800606bc00b804100c6011402a820d05b2147202ac067040a019c02a8017000607140d8835503b1019e00b805500c606bc0018d3f1992071400c4063802e000c0d78063041a0b6c45d406380c6081400b806300ce021c05f80550006025c949822b00d60d7c8604067800606bc2ab820d015a3ddc325800a80c7015400b8003035e34fc10e81d100c652dc45e83fe8083015400b8003035e088402081cd0166019c0d992b480cf000c0d786e7024a04c403381f905b6077a033c2fd01124d4c06b8c810369015602a809a804353440108bce80ab015400181af043a246c1ef4063800606bc2ab82e91b45010600180930262086416c806322a100962668276802f005c02094b70676019c9ed80bf0006010c0128c1080cf005c020805500ba019c04d405d8d4616ec75e81e700ba09da033c003035e087202ac003035e088404d4041802e021c02a804105ee005c02281af00be0dfc54282a90bce1d8a02fc2f705f202fc17d804500862d5c29d8c11099a04043a380850cf60502020c041002e000c0e680550366) (ReplayFast.packedGroup 5 0x49a8809b00ee009a001c0090002003c03380a5077230c40f5800b013600d40968002801f002400280010136003c0529409266601dc45c8002801f001c0008fb3001a4cda004c005000e000401f81031d9e009c53e8305044600bc005803d0a1e13e2002c001000a00fc04d93510012009c12d8076800b001c000800500860214017828f010100160038001000a003c09a800d03e9003e1d48001000e01a409280b4800b001c0008005026a003c006810a800b001c0008ecf024a0a82000c001000a55940138013012e000400280450272010ca4396bb00ca17ec066814d037e350c6ef80bd0182008c00d8491110d004e0008005008a55940108026800b00140008103006e00a2002c005003e1cbc0008013007e06ec2c380088027004c110401f800a264c00080430056009c0188103014a007c0a58c4d084236c40394031800200144c9802b004e00c401f81bb003e052c2c384151b62318422840318056009c1d480051326001c0428053009602540f6402b806e00e2010c00506f204e4a438033130e096c6b64005806e001200dc043082e008400d4009a18234d41688008800b00140008007012e00a4009956500f61a740138065035500a6000821d014a019c1dc841d084636a2009cc4b0002040c2808388800b00dc01480130002010c052802700d2040c07c8059015203fc1dc80050502102c27e9565000e0214125818d112100a601580290002010c0dd825b00d600fc0098007013e127a014c001008a04e2009c001005200c401c81bb2a8e096c00980770772105a01cc031006700040198067077206a2019c0650086040c07f828112260e3c1d580b9082e008a018c0370057142400040298002010c00380450d3a04e426c841700ee036c0374001806e000200dc417290e0074217401384b600fc003821f07be34d4a438d6d00ee00e44c3400380aa299c0184001805200ec0098001043a01e40018071083a36a2001c0791b9e15040014001802600ec0148001003600ac02b85e100e210741de80bb030e02c41b380928037010401983d7003500ae0148001007608540098047000e016c07e810500ae177c20e802b084e5a9c17980a300aa335c03a848709cd00ee014822100d2000401d8013075202d402485e1077a029a024c10b07de083a009c0130053108c033802908a6001c10a802701fa041402b85df07121094024896f00a2024402a804d009501464c9846926321eea026c07d013a0132024c0cb025a1572014c423044204e401d802703e2023421281071d260782009c08f00c600541f28012800f03241938006804f018401f83de8013002464d8069007e))) (q (ReplayFast.packedGroup 3 0x5d404c8e408023000c0008592801f000400581610ede080c00381250012005c32680570346047cad7807f14910036000820302c2001c0928009007e3b3c0128329004e0054a5a82230a1e26e2004c00100590016003800100064f4c01f865a800700040018097001200fc9a8800500860f7c04d801d001a07ac61880c11c7500360008009000a4d4401f80032182026c0438098800b0004002800926a200fc001808b0eba037c04d8055002201740278a808013000c00280010012040c0438067014a017c04d8dcd08461074008833506bd00260018005000e000433f809b002202840f5800d03de02b2001c00304b6) (q (ReplayFast.packedGroup 1 0x4005829b000e07ac006820302c204940048003004a0ca402b82ff0346063c1bb812326c601c4033400b8002058404d800b001e00440028057021e) (ReplayFast.packedGroup 0 0x190002003400193510022001402b8115023e096c1b381d88007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38546 : (runProg 6 (evenMask 217) (s38546,get4 s38546 0) p38546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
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
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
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
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h36 h70 h72 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s38546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R Z7197 u108 108),(R u1 Z3 1)⟩,⟨(R u24 Z983 24),(R Z4847 u72 72),(R Z7751 u116 116),(R u24 Z983 24)⟩,⟨(R Z1894 u38 38),Z5863,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2665,Z6631,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R Z7288 u118 118),(R u65 Z232 65)⟩,⟨(R u24 Z1186 24),Z5178,(R Z7845 u108 108),(R u24 Z1186 24)⟩,⟨Z2109,(R Z6164 u118 118),Z2109,Z2109⟩,⟨Z2977,(R Z6745 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z603 76),Z4303,Z7567,(R u76 Z603 76)⟩,⟨Z1382,Z5321,Z1382,Z1382⟩,⟨(R Z2240 u108 108),(R Z6330 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3163 127),(R Z6843 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4696,(R Z7665 u118 118),(R u79 Z751 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5505,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6516 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7113 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,Z7228,(R u65 Z27 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z4894 u72 72),(R Z7767 u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u102 Z1961 102),Z5968,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2776 u38 38),(R Z6654 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4000 u72 72),Z7349,(R u79 Z340 79)⟩,⟨(R u24 Z1205 24),Z5196,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2136,Z6204,Z2136,Z2136⟩,⟨(R Z3016 u90 90),Z6764,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z648 79),Z4356,Z7590,(R u79 Z648 79)⟩,⟨(R u76 Z1428 76),Z5393,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2315,Z6414,Z2315,Z2315⟩,⟨Z3215,(R Z6869 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4761 u72 72),(R Z7686 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5693,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2505 u108 108),Z6543,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3455,Z7133,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,Z7248,(R u65 Z65 65)⟩,⟨Z1072,Z5070,(R Z7791 u116 116),Z1072⟩,⟨Z2013,(R Z6020 u116 116),Z2013,Z2013⟩,⟨(R u127 Z2850 127),(R (R Z6682 u108 108) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4042 u72 72),(R Z7396 u116 116),(R u65 Z441 65)⟩,⟨(R u26 Z1293 26),Z5240,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2152,Z6232,Z2152,Z2152⟩,⟨(R u127 Z3062 127),Z6808,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z703,Z4500,(R (R Z7624 u108 108) u116 116),Z703⟩,⟨Z1481,Z5411,Z1481,Z1481⟩,⟨Z2355,(R Z6444 u118 118),Z2355,Z2355⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7043,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R Z911 u90 90),(R Z4782 u72 72),Z7704,(R Z911 u90 90)⟩,⟨Z1810,Z5830,Z1810,Z1810⟩,⟨(R u113 Z2534 113),Z6567,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3519,(R Z7155 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,Z7268,(R u65 Z128 65)⟩,⟨(R u70 Z1119 70),Z5101,(R Z7827 u116 116),(R u70 Z1119 70)⟩,⟨(R u36 Z2047 36),Z6136,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2921 49),(R Z6708 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z500 76),Z4184,Z7446,(R u76 Z500 76)⟩,⟨(R u26 Z1310 26),Z5300,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2182,(R Z6276 u108 108),Z2182,Z2182⟩,⟨(R (R Z3118 u108 108) u116 116),Z6825,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z728 15),Z4656,Z7643,(R u15 Z728 15)⟩,⟨Z1509,Z5484,Z1509,Z1509⟩,⟨(R u102 Z2383 102),(R Z6482 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3263 127),Z7075,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z965,(R Z4806 u72 72),(R Z7728 u118 118),Z965⟩,⟨(R u36 Z1828 36),Z5847,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2575 113),(R Z6592 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3613,(R Z7171 u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3670,Z7201,(R u1 Z8 1)⟩,⟨(R u24 Z987 24),(R Z4879 u72 72),Z7755,(R u24 Z987 24)⟩,⟨(R u102 Z1900 102),Z5867,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2700,(R Z6636 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u70 Z281 70),Z3885,(R Z7292 u118 118),(R u70 Z281 70)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z5183,(R (R Z7849 u116 116) u118 118),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2115,Z6172,Z2115,Z2115⟩,⟨(R u26 Z2984 26),Z6749,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4310,(R Z7573 u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1392,Z5325,Z1392,Z1392⟩,⟨Z2245,(R Z6342 u118 118),Z2245,Z2245⟩,⟨Z3177,Z6847,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z755 79),Z4708,Z7672,(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5633,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6523 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,Z7118,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,(R Z7235 u116 116),(R u65 Z32 65)⟩,⟨Z1048,(R Z4898 u72 72),(R Z7777 u108 108),Z1048⟩,⟨(R (R u102 Z1971 102) u118 118),Z5991,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z2806,(R Z6663 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),(R Z4020 u72 72),Z7355,(R u79 Z346 79)⟩,⟨Z1274,Z5203,Z1274,Z1274⟩,⟨Z2140,Z6210,Z2140,Z2140⟩,⟨(R u63 Z3023 63),Z6775,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4364,(R Z7594 u116 116),(R u79 Z659 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5397,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2327,Z6422,Z2327,Z2327⟩,⟨(R Z3225 u118 118),(R (R Z6875 u108 108) u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4766 u72 72),Z7690,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1712,Z5817,Z1712,Z1712⟩,⟨(R u49 Z2515 49),Z6548,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3462,Z7138,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,Z7253,(R u65 Z69 65)⟩,⟨(R u24 Z1077 24),Z5075,(R Z7800 u116 116),(R u24 Z1077 24)⟩,⟨Z2024,Z6102,Z2024,Z2024⟩,⟨Z2871,(R Z6688 u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z450 65),(R Z4048 u72 72),Z7423,(R u65 Z450 65)⟩,⟨(R u26 Z1297 26),Z5256,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2156,Z6246,Z2156,Z2156⟩,⟨Z3085,Z6812,Z3085,Z3085⟩⟩,⟨⟨(R u70 Z708 70),Z4512,(R Z7628 u118 118),(R u70 Z708 70)⟩,⟨Z1494,Z5415,Z1494,Z1494⟩,⟨Z2364,Z6452,Z2364,Z2364⟩,⟨(R u127 Z3251 127),(R Z7048 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z917,(R Z4787 u72 72),(R Z7713 u108 108),Z917⟩,⟨(R Z1814 u100 100),Z5834,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2540 113),Z6572,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3547,Z7159,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R Z7273 u108 108),Z141⟩,⟨(R Z1155 u31 31),Z5131,(R Z7831 u116 116),(R Z1155 u31 31)⟩,⟨(R u102 Z2058 102),Z6148,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2946 113),Z6731,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4232,(R Z7458 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1343,Z5305,Z1343,Z1343⟩,⟨(R Z2186 u108 108),(R Z6286 u118 118),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6829,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z734 15),Z4664,(R Z7647 u108 108),(R u15 Z734 15)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5491,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2387,(R Z6488 u118 118),Z2387,Z2387⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7096,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z970,(R Z4810 u72 72),(R Z7732 u118 118),Z970⟩,⟨(R u36 Z1832 36),Z5851,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2594,Z6602,Z2594,Z2594⟩,⟨Z3618,Z7178,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,Z7218,(R u65 Z19 65)⟩,⟨Z998,(R Z4885 u72 72),(R Z7759 u108 108),Z998⟩,⟨Z1912,Z5871,Z1912,Z1912⟩,⟨(R u49 Z2719 49),(R Z6643 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R Z3978 u72 72),Z7334,(R u102 (R u70 Z291 70) 102)⟩,⟨(R u24 Z1194 24),Z5187,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2122,Z6186,Z2122,Z2122⟩,⟨Z3002,Z6754,Z3002,Z3002⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4324,Z7578,(R (R u76 Z617 76) u108 108)⟩,⟨(R u26 Z1398 26),Z5349,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u36 Z2253 36),Z6402,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3195,(R Z6853 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4720,(R Z7678 u108 108),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u32 (R u24 Z1623 24) 32),Z5638,(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨Z2476,(R Z6528 u118 118),Z2476,Z2476⟩,⟨Z3393,(R Z7125 u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,Z7239,(R u1 Z38 1)⟩,⟨Z1057,(R Z4902 u72 72),(R Z7782 u108 108),Z1057⟩,⟨Z1989,Z5996,Z1989,Z1989⟩,⟨(R u63 Z2826 63),Z6670,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,(R Z4028 u72 72),(R Z7367 u116 116),Z406⟩,⟨(R Z1283 u90 90),Z5207,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2144,(R Z6216 u108 108),Z2144,Z2144⟩,⟨(R u63 Z3037 63),Z6781,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z690,Z4448,(R Z7602 u116 116),Z690⟩,⟨Z1465,Z5401,Z1465,Z1465⟩,⟨Z2344,(R Z6432 u108 108),Z2344,Z2344⟩,⟨(R Z3229 u118 118),Z6880,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u26 Z875 26),(R Z4771 u72 72),(R Z7694 u116 116),(R u26 Z875 26)⟩,⟨Z1758,Z5821,Z1758,Z1758⟩,⟨(R u113 Z2526 113),Z6556,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,(R Z7143 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,Z7258,(R u1 Z91 1)⟩,⟨Z1085,Z5084,(R Z7812 u116 116),Z1085⟩,⟨Z2029,Z6118,Z2029,Z2029⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6696 u118 118),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u26 Z465 26),Z4140,Z7433,(R u26 Z465 26)⟩,⟨(R u26 Z1301 26),Z5290,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2168,Z6254,Z2168,Z2168⟩,⟨Z3092,Z6817,Z3092,Z3092⟩⟩,⟨⟨(R u70 Z712 70),Z4634,Z7633,(R u70 Z712 70)⟩,⟨Z1499,Z5439,Z1499,Z1499⟩,⟨Z2375,Z6460,Z2375,Z2375⟩,⟨(R u127 Z3255 127),Z7052,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z949,(R Z4794 u72 72),Z7717,Z949⟩,⟨(R u36 Z1820 36),Z5839,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2544 49),Z6580,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3574,(R Z7163 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3866,Z7277,(R (R Z190 u72 72) u100 100)⟩,⟨Z1174,Z5137,(R (R Z7835 u108 108) u118 118),Z1174⟩,⟨(R (R Z2081 u72 72) u100 100),Z6154,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u113 Z2955 113),Z6737,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4254,(R Z7471 u116 116),(R u79 Z551 79)⟩,⟨(R Z1363 u31 31),Z5309,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2212,Z6298,Z2212,Z2212⟩,⟨(R u63 Z3127 63),(R Z6834 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4676,Z7651,(R u79 Z743 79)⟩,⟨(R u26 Z1518 26),Z5496,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u102 Z2391 102),Z6495,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3272 63),(R Z7102 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z974,(R Z4832 u72 72),(R Z7738 u116 116),Z974⟩,⟨(R u36 Z1836 36),Z5855,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2610 49),Z6615,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3633,Z7184,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3704,(R Z7224 u116 116),(R u65 Z23 65)⟩,⟨(R Z1017 u88 88),(R Z4889 u72 72),(R Z7763 u116 116),(R Z1017 u88 88)⟩,⟨(R u102 (R u70 Z1954 70) 102),Z5960,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u113 Z2745 113),(R Z6648 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,(R Z3988 u72 72),(R Z7341 u118 118),Z300⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5191,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2131,Z6195,Z2131,Z2131⟩,⟨Z3012,Z6760,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z634 15),Z4346,(R Z7585 u116 116),(R u15 Z634 15)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5361,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2295,Z6408,Z2295,Z2295⟩,⟨Z3201,Z6865,Z3201,Z3201⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4751 u72 72),(R Z7682 u116 116),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5648,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2501 u108 108),Z6535,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3420,Z7129,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3747,Z7244,(R u1 Z45 1)⟩,⟨Z1064,Z5061,(R Z7787 u108 108),Z1064⟩,⟨Z2002,(R Z6012 u108 108),Z2002,Z2002⟩,⟨(R u127 Z2841 127),(R Z6676 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4036 u72 72),Z7382,(R u1 Z426 1)⟩,⟨(R u26 Z1289 26),Z5218,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2148,(R Z6223 u116 116),Z2148,Z2148⟩,⟨(R u127 Z3051 127),Z6786,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z695 u6 6),Z4460,Z7614,(R Z695 u6 6)⟩,⟨(R Z1471 u31 31),Z5405,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2349,(R Z6439 u116 116),Z2349,Z2349⟩,⟨(R u63 Z3237 63),Z7038,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z902,(R Z4778 u72 72),(R Z7700 u108 108),Z902⟩,⟨Z1784,Z5825,Z1784,Z1784⟩,⟨(R u113 Z2530 113),(R Z6562 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,(R Z7149 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R Z7263 u118 118),(R u65 Z117 65)⟩,⟨Z1094,Z5094,(R Z7823 u108 108),Z1094⟩,⟨(R u36 Z2037 36),Z6128,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z6703 u116 116) u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u76 Z486 76),Z4168,(R Z7441 u116 116),(R u76 Z486 76)⟩,⟨(R u26 Z1305 26),Z5295,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2172,Z6266,Z2172,Z2172⟩,⟨Z3096,Z6821,Z3096,Z3096⟩⟩,⟨⟨(R u70 Z717 70),Z4644,Z7639,(R u70 Z717 70)⟩,⟨(R u32 Z1503 32),Z5450,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u102 Z2379 102),(R Z6474 u108 108),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3259 127),(R Z7063 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z953,(R Z4798 u72 72),(R (R Z7724 u108 108) u116 116),Z953⟩,⟨(R u36 Z1824 36),Z5843,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2548 49),Z6587,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3589,(R Z7167 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3876,(R (R Z7284 u108 108) u116 116),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1180 u88 88),Z5174,(R Z7841 u116 116),(R Z1180 u88 88)⟩,⟨Z2104,(R Z6159 u116 116),Z2104,Z2104⟩,⟨Z2965,Z6741,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z593 76),Z4298,(R (R Z7481 u108 108) u118 118),(R u76 Z593 76)⟩,⟨Z1370,Z5314,Z1370,Z1370⟩,⟨Z2230,Z6312,Z2230,Z2230⟩,⟨(R u127 Z3152 127),Z6838,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4684,(R Z7657 u116 116),(R u79 Z747 79)⟩,⟨Z1535,Z5501,Z1535,Z1535⟩,⟨Z2401,Z6508,Z2401,Z2401⟩,⟨(R u127 Z3292 127),Z7107,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z979,(R Z4842 u72 72),Z7744,Z979⟩,⟨Z1871,Z5859,Z1871,Z1871⟩,⟨(R u113 Z2635 113),(R Z6624 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3641,Z7191,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,Z7198,(R u1 Z4 1)⟩,⟨Z984,(R Z4876 u72 72),(R Z7752 u118 118),Z984⟩,⟨(R Z1896 u38 38),Z5864,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u36 Z2666 36),Z6632,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,Z7289,(R u65 Z233 65)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5179,(R (R (R Z7846 u108 108) u116 116) u118 118),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2110,Z6166,Z2110,Z2110⟩,⟨(R u26 Z2978 26),(R Z6746 u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u76 Z605 76),Z4304,Z7568,(R u76 Z605 76)⟩,⟨Z1388,Z5322,Z1388,Z1388⟩,⟨Z2241,Z6336,Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z6844,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4698,(R Z7668 u108 108),(R u79 Z752 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5506,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6518,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R Z7115 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,Z7231,(R u65 Z28 65)⟩,⟨Z1023,(R Z4895 u72 72),(R Z7768 u118 118),Z1023⟩,⟨(R u102 (R u70 Z1963 70) 102),Z5984,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R Z2777 u38 38),(R Z6655 u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4002 u72 72),(R Z7350 u116 116),(R u79 Z341 79)⟩,⟨Z1235,Z5200,Z1235,Z1235⟩,⟨Z2137,Z6206,Z2137,Z2137⟩,⟨(R Z3017 u90 90),Z6768,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z656 79),Z4358,Z7591,(R u79 Z656 79)⟩,⟨Z1429,Z5394,Z1429,Z1429⟩,⟨Z2318,Z6416,Z2318,Z2318⟩,⟨Z3216,Z6870,Z3216,Z3216⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4763 u72 72),(R Z7687 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5694,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2509 49),Z6544,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,(R Z7134 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3761,Z7250,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1074,Z5071,Z7793,Z1074⟩,⟨Z2015,(R Z6022 u118 118),Z2015,Z2015⟩,⟨(R u127 Z2852 127),(R (R Z6683 u108 108) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4043 u72 72),Z7413,(R u65 Z446 65)⟩,⟨(R u26 Z1294 26),Z5244,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2153,Z6234,Z2153,Z2153⟩,⟨(R u127 Z3063 127),Z6809,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z704,Z4502,(R (R Z7625 u108 108) u118 118),Z704⟩,⟨Z1490,Z5412,Z1490,Z1490⟩,⟨Z2358,Z6446,Z2358,Z2358⟩,⟨(R u127 Z3248 127),Z7044,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z913,(R Z4783 u72 72),Z7705,Z913⟩,⟨Z1811,Z5831,Z1811,Z1811⟩,⟨(R u113 Z2535 113),Z6568,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3524,(R Z7156 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R Z7269 u116 116),(R u65 Z129 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5115,(R Z7828 u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u36 Z2048 36),Z6140,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u49 Z2932 49),(R Z6710 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z510 u90 90),Z4188,(R Z7448 u108 108),(R Z510 u90 90)⟩,⟨(R u26 Z1311 26),Z5301,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2183 u108 108),Z6278,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3119 u116 116),(R Z6826 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z730 15),Z4658,Z7644,(R u15 Z730 15)⟩,⟨Z1510,Z5486,Z1510,Z1510⟩,⟨Z2384,(R Z6483 u116 116),Z2384,Z2384⟩,⟨Z3264,(R Z7077 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z966,(R Z4807 u72 72),Z7729,Z966⟩,⟨(R u36 Z1829 36),Z5848,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2576 113),(R Z6594 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3614,(R Z7172 u118 118),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3680,Z7215,(R u1 Z9 1)⟩,⟨(R u24 Z988 24),(R Z4880 u72 72),(R Z7756 u116 116),(R u24 Z988 24)⟩,⟨(R u102 Z1905 102),Z5868,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2706 49),Z6638,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3886,(R Z7304 u116 116),(R u102 (R u70 Z282 70) 102)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5184,(R Z7850 u116 116),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2116,Z6174,Z2116,Z2116⟩,⟨Z2992,Z6751,Z2992,Z2992⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4312,(R Z7575 u116 116),(R (R u76 Z614 76) u108 108)⟩,⟨Z1393,Z5326,Z1393,Z1393⟩,⟨(R u36 Z2247 36),(R Z6344 u118 118),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3185,Z6849,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z757 79),Z4710,(R Z7673 u108 108),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5634,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2454,(R Z6524 u116 116),Z2454,Z2454⟩,⟨Z3325,Z7121,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R Z7236 u118 118),(R u65 Z34 65)⟩,⟨Z1051,(R Z4899 u72 72),Z7778,Z1051⟩,⟨Z1977,Z5992,Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R Z6664 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4022 u72 72),(R Z7357 u108 108),(R Z349 u72 72)⟩,⟨Z1277,Z5204,Z1277,Z1277⟩,⟨Z2141,Z6212,Z2141,Z2141⟩,⟨(R u63 Z3024 63),(R Z6776 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4366,(R Z7595 u118 118),(R u79 Z660 79)⟩,⟨Z1447,Z5398,Z1447,Z1447⟩,⟨Z2328,Z6423,Z2328,Z2328⟩,⟨Z3226,(R (R Z6876 u108 108) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4767 u72 72),Z7691,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1737 u38 38),Z5818,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2518 49),(R Z6551 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3463,(R Z7140 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R Z7254 u116 116),(R u65 Z70 65)⟩,⟨(R u24 Z1078 24),Z5076,Z7802,(R u24 Z1078 24)⟩,⟨Z2025,Z6104,Z2025,Z2025⟩,⟨(R u24 Z2872 24),(R Z6691 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z452 65),Z4124,Z7426,(R u65 Z452 65)⟩,⟨(R u26 Z1298 26),Z5257,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2159,Z6248,Z2159,Z2159⟩,⟨Z3086,(R Z6813 u108 108),Z3086,Z3086⟩⟩,⟨⟨Z709,Z4624,(R (R Z7630 u116 116) u118 118),Z709⟩,⟨Z1495,Z5416,Z1495,Z1495⟩,⟨Z2367,Z6454,Z2367,Z2367⟩,⟨(R u127 Z3252 127),Z7049,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z940,(R Z4791 u72 72),Z7714,Z940⟩,⟨(R Z1815 u100 100),Z5835,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2541,Z6574,Z2541,Z2541⟩,⟨Z3564,(R Z7160 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3861,Z7274,(R u36 Z160 36)⟩,⟨Z1167,Z5132,(R Z7832 u118 118),Z1167⟩,⟨(R u102 Z2059 102),(R Z6150 u108 108),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2947 113),Z6732,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4241,(R Z7459 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1355,Z5306,Z1355,Z1355⟩,⟨Z2187,(R Z6288 u118 118),Z2187,Z2187⟩,⟨(R (R Z3123 u108 108) u116 116),Z6830,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z735 15),Z4668,Z7648,(R u15 Z735 15)⟩,⟨(R u32 Z1514 32),Z5492,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u102 Z2388 102),Z6490,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3269 63),Z7097,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u24 Z971 24),(R Z4811 u72 72),Z7734,(R u24 Z971 24)⟩,⟨(R u36 Z1833 36),Z5852,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2595 49),Z6603,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3619,Z7179,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,Z7220,(R u65 Z20 65)⟩,⟨Z999,(R Z4886 u72 72),(R (R Z7760 u108 108) u116 116),Z999⟩,⟨Z1923,Z5872,Z1923,Z1923⟩,⟨(R u113 Z2738 113),(R Z6644 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),(R Z3980 u72 72),(R Z7338 u108 108),(R u102 (R u70 Z292 70) 102)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5188,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2125,Z6190,Z2125,Z2125⟩,⟨Z3003,Z6755,Z3003,Z3003⟩⟩,⟨⟨Z618,Z4338,Z7581,Z618⟩,⟨(R u32 Z1399 32),Z5350,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2254,Z6404,Z2254,Z2254⟩,⟨Z3196,(R Z6854 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z762 15),Z4724,(R (R Z7679 u108 108) u116 116),(R u15 Z762 15)⟩,⟨(R u32 (R u24 Z1624 24) 32),Z5639,(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨Z2477,Z6530,Z2477,Z2477⟩,⟨Z3395,(R Z7126 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,Z7240,(R u1 Z39 1)⟩,⟨Z1058,(R Z4903 u72 72),Z7783,Z1058⟩,⟨Z1993,Z6004,Z1993,Z1993⟩,⟨(R u127 Z2834 127),Z6672,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4030 u72 72),(R Z7378 u108 108),(R u1 Z414 1)⟩,⟨(R Z1285 u90 90),Z5210,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2145,Z6218,Z2145,Z2145⟩,⟨(R u127 Z3045 127),Z6782,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4452,Z7604,(R Z692 u6 6)⟩,⟨(R Z1468 u31 31),Z5402,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2345,Z6434,Z2345,Z2345⟩,⟨(R u63 Z3233 63),(R (R Z6881 u116 116) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u26 Z881 26),(R Z4772 u72 72),(R Z7695 u118 118),(R u26 Z881 26)⟩,⟨(R Z1762 u100 100),Z5822,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2527 113),(R Z6558 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3491,Z7144,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R Z7260 u108 108),(R u1 Z104 1)⟩,⟨(R u24 Z1087 24),Z5085,(R Z7818 u108 108),(R u24 Z1087 24)⟩,⟨Z2030,Z6122,Z2030,Z2030⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6698,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u26 Z476 26),Z4144,Z7434,(R u26 Z476 26)⟩,⟨(R u26 Z1302 26),Z5292,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2169,Z6256,Z2169,Z2169⟩,⟨Z3093,Z6818,Z3093,Z3093⟩⟩,⟨⟨(R u70 Z714 70),Z4636,Z7634,(R u70 Z714 70)⟩,⟨Z1500,Z5440,Z1500,Z1500⟩,⟨(R u102 Z2376 102),Z6464,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3256 127),Z7055,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z950,(R Z4795 u72 72),(R Z7718 u108 108),Z950⟩,⟨(R u36 Z1821 36),Z5840,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2545 49),(R Z6582 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3575,(R (R Z7164 u108 108) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z3868,(R Z7278 u108 108),Z194⟩,⟨(R Z1176 u88 88),Z5168,(R Z7836 u108 108),(R Z1176 u88 88)⟩,⟨Z2083,Z6155,Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6738,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4256,(R Z7472 u118 118),(R u79 Z555 79)⟩,⟨(R Z1364 u31 31),Z5310,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2214,Z6308,Z2214,Z2214⟩,⟨(R u63 Z3128 63),Z6835,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4678,Z7653,(R u79 Z744 79)⟩,⟨(R u26 Z1519 26),Z5497,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2393,Z6496,Z2393,Z2393⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7104 u116 116),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u24 Z975 24),(R Z4834 u72 72),(R Z7739 u118 118),(R u24 Z975 24)⟩,⟨(R u36 Z1837 36),Z5856,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2632 113),(R Z6618 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3635,(R Z7185 u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R Z7225 u118 118),(R u65 Z24 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4890 u72 72),(R Z7764 u118 118),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u102 Z1955 102),Z5962,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2750 u118 118),Z6650,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3990 u72 72),Z7343,(R u15 Z308 15)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5192,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2133,Z6196,Z2133,Z2133⟩,⟨(R Z3013 u90 90),(R Z6761 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z645 79),Z4348,(R Z7586 u118 118),(R u79 Z645 79)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5362,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2300,Z6410,Z2300,Z2300⟩,⟨Z3203,(R Z6866 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4752 u72 72),(R Z7683 u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5650,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2502 u108 108),Z6536,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3451,Z7130,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3756,(R Z7245 u116 116),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1065,Z5066,(R (R Z7788 u108 108) u116 116),Z1065⟩,⟨Z2004,Z6016,Z2004,Z2004⟩,⟨(R u127 Z2846 127),(R (R Z6678 u108 108) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4038 u72 72),(R (R Z7389 u108 108) u116 116),(R u65 Z434 65)⟩,⟨(R u26 Z1290 26),Z5219,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2149,(R Z6224 u116 116),Z2149,Z2149⟩,⟨(R u127 Z3056 127),(R Z6790 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z696 u6 6),Z4468,(R Z7615 u116 116),(R Z696 u6 6)⟩,⟨Z1478,Z5406,Z1478,Z1478⟩,⟨Z2351,(R Z6440 u116 116),Z2351,Z2351⟩,⟨(R u63 Z3238 63),Z7040,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z903,(R Z4779 u72 72),Z7701,Z903⟩,⟨Z1791,Z5826,Z1791,Z1791⟩,⟨(R u113 Z2531 113),(R Z6563 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3500,Z7152,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,Z7264,(R u65 Z118 65)⟩,⟨Z1107,Z5098,(R (R Z7824 u108 108) u116 116),Z1107⟩,⟨Z2038,Z6130,Z2038,Z2038⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R Z6704 u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z489 76),Z4172,(R Z7442 u118 118),(R u76 Z489 76)⟩,⟨(R u26 Z1306 26),Z5296,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2179,Z6272,Z2179,Z2179⟩,⟨Z3097,Z6822,Z3097,Z3097⟩⟩,⟨⟨Z720,Z4648,(R Z7640 u116 116),Z720⟩,⟨(R u32 Z1504 32),Z5451,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2380,(R Z6475 u108 108),Z2380,Z2380⟩,⟨(R u127 Z3260 127),(R Z7065 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z960,(R Z4800 u72 72),(R (R Z7725 u108 108) u118 118),Z960⟩,⟨(R u36 Z1825 36),Z5844,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2549 49),Z6588,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3591,(R Z7168 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3878,(R (R Z7285 u108 108) u118 118),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1181,Z5175,(R Z7842 u118 118),Z1181⟩,⟨Z2105,(R Z6160 u116 116),Z2105,Z2105⟩,⟨Z2966,Z6742,Z2966,Z2966⟩⟩,⟨⟨(R u76 Z594 76),Z4300,(R Z7482 u108 108),(R u76 Z594 76)⟩,⟨Z1371,Z5315,Z1371,Z1371⟩,⟨(R Z2236 u108 108),Z6314,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3153 127),Z6839,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4688,Z7659,(R u79 Z748 79)⟩,⟨Z1536,Z5502,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6512,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),Z7108,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z980,(R Z4843 u72 72),(R Z7745 u116 116),Z980⟩,⟨Z1885,Z5860,Z1885,Z1885⟩,⟨(R u113 Z2636 113),Z6627,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3645,Z7192,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,(R Z7199 u116 116),(R u1 Z6 1)⟩,⟨Z985,(R Z4877 u72 72),Z7753,Z985⟩,⟨Z1897,Z5865,Z1897,Z1897⟩,⟨(R u36 Z2667 36),(R Z6634 u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3883,(R (R Z7290 u116 116) u118 118),(R u65 Z237 65)⟩,⟨(R u24 Z1188 24),Z5181,(R (R Z7847 u108 108) u116 116),(R u24 Z1188 24)⟩,⟨Z2112,Z6168,Z2112,Z2112⟩,⟨Z2979,Z6747,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z608 76),Z4306,Z7569,(R u76 Z608 76)⟩,⟨Z1389,Z5323,Z1389,Z1389⟩,⟨Z2243,(R Z6338 u116 116),Z2243,Z2243⟩,⟨(R u127 Z3165 127),(R Z6845 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4700,(R Z7670 u116 116),(R u79 Z753 79)⟩,⟨(R Z1550 u96 96),Z5507,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6520,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R Z7116 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,(R Z7233 u108 108),(R u65 Z30 65)⟩,⟨Z1045,(R Z4896 u72 72),Z7772,Z1045⟩,⟨(R u102 (R u70 Z1965 70) 102),Z5986,(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨(R Z2778 u38 38),(R Z6656 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4004 u72 72),Z7352,(R u79 Z343 79)⟩,⟨(R u26 Z1236 26),Z5201,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2138,Z6207,Z2138,Z2138⟩,⟨Z3018,Z6769,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z657 79),Z4360,(R Z7592 u108 108),(R u79 Z657 79)⟩,⟨(R u76 Z1430 76),Z5395,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2319,Z6418,Z2319,Z2319⟩,⟨Z3222,Z6873,Z3222,Z3222⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4764 u72 72),Z7688,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5700,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2510 49),Z6546,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3458,(R Z7135 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3762,Z7251,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1075,Z5072,(R Z7795 u116 116),Z1075⟩,⟨Z2016,Z6026,Z2016,Z2016⟩,⟨Z2855,(R Z6686 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z447 65),(R Z4044 u72 72),Z7415,(R u65 Z447 65)⟩,⟨(R u26 Z1295 26),Z5245,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2154,Z6242,Z2154,Z2154⟩,⟨Z3068,Z6810,Z3068,Z3068⟩⟩,⟨⟨(R u70 Z705 70),Z4504,(R Z7626 u108 108),(R u70 Z705 70)⟩,⟨Z1491,Z5413,Z1491,Z1491⟩,⟨Z2360,Z6448,Z2360,Z2360⟩,⟨(R u127 Z3249 127),Z7046,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4784 u72 72),(R Z7709 u116 116),(R Z914 u90 90)⟩,⟨(R Z1812 u100 100),Z5832,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2537 113),Z6570,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3525,Z7157,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R Z7270 u118 118),(R u65 Z130 65)⟩,⟨Z1129,Z5120,Z7829,Z1129⟩,⟨(R u36 Z2049 36),Z6143,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2940 113),(R Z6711 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4194,(R Z7450 u116 116),(R u15 Z531 15)⟩,⟨(R u26 Z1314 26),Z5303,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2184 u108 108),Z6280,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3120 u108 108),(R Z6827 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4660,Z7645,(R u15 Z731 15)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5488,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u102 Z2385 102),(R Z6484 u116 116),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 Z3265 63),Z7081,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z967,(R Z4808 u72 72),(R (R Z7730 u116 116) u118 118),Z967⟩,⟨(R u36 Z1830 36),Z5849,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2577 113),(R Z6596 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3615,Z7176,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,Z7216,(R u1 Z12 1)⟩,⟨(R u24 Z989 24),(R Z4881 u72 72),(R Z7757 u118 118),(R u24 Z989 24)⟩,⟨(R u102 Z1906 102),Z5869,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2707 49),Z6639,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3946,Z7322,(R u102 (R u70 Z283 70) 102)⟩,⟨(R u24 Z1192 24),Z5185,(R Z7851 u118 118),(R u24 Z1192 24)⟩,⟨Z2119,Z6182,Z2119,Z2119⟩,⟨Z2994,Z6752,Z2994,Z2994⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4318,(R Z7576 u118 118),(R (R u76 Z615 76) u108 108)⟩,⟨Z1394,Z5345,Z1394,Z1394⟩,⟨Z2248,Z6346,Z2248,Z2248⟩,⟨Z3191,(R Z6851 u108 108),Z3191,Z3191⟩⟩,⟨⟨Z758,Z4712,Z7674,Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5635,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2465,(R Z6526 u118 118),Z2465,Z2465⟩,⟨Z3326,(R Z7123 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z7237,Z35⟩,⟨Z1052,(R Z4900 u72 72),(R Z7779 u116 116),Z1052⟩,⟨Z1978,Z5994,Z1978,Z1978⟩,⟨(R u63 Z2815 63),(R Z6667 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4024 u72 72),(R Z7359 u116 116),(R u24 Z372 24)⟩,⟨Z1280,Z5205,Z1280,Z1280⟩,⟨Z2142,(R Z6214 u108 108),Z2142,Z2142⟩,⟨(R u63 Z3025 63),(R Z6777 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z669,Z4368,Z7596,Z669⟩,⟨Z1452,Z5399,Z1452,Z1452⟩,⟨Z2342,Z6428,Z2342,Z2342⟩,⟨(R Z3227 u118 118),(R Z6877 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4768 u72 72),(R Z7692 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1755 102),Z5819,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2524 49),(R Z6552 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z7141,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R Z7255 u118 118),(R u65 Z71 65)⟩,⟨(R u24 Z1080 24),Z5081,Z7807,(R u24 Z1080 24)⟩,⟨Z2027,Z6106,Z2027,Z2027⟩,⟨(R u24 Z2875 24),(R Z6692 u116 116),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z455,Z4128,(R Z7429 u108 108),Z455⟩,⟨(R u26 Z1299 26),Z5288,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2162,Z6250,Z2162,Z2162⟩,⟨Z3087,(R Z6815 u116 116),Z3087,Z3087⟩⟩,⟨⟨Z710,Z4628,(R Z7631 u116 116),Z710⟩,⟨Z1496,Z5417,Z1496,Z1496⟩,⟨(R Z2369 u38 38),Z6455,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3253 127),(R Z7050 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z941,(R Z4792 u72 72),(R Z7715 u116 116),Z941⟩,⟨Z1817,Z5836,Z1817,Z1817⟩,⟨(R u49 Z2542 49),Z6575,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3566,(R Z7161 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3863,(R Z7275 u116 116),(R u76 Z175 76)⟩,⟨Z1168,Z5134,(R Z7833 u108 108),Z1168⟩,⟨Z2064,(R Z6151 u108 108),Z2064,Z2064⟩,⟨(R u113 Z2952 113),Z6733,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4242,(R Z7465 u116 116),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1356,Z5307,Z1356,Z1356⟩,⟨(R Z2188 u108 108),Z6290,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3124,Z6831,Z3124,Z3124⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4669,(R Z7649 u116 116),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 Z1515 32),Z5493,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u102 Z2389 102),Z6492,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3270 63),Z7098,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z972,(R Z4812 u72 72),(R Z7736 u108 108),Z972⟩,⟨(R u36 Z1834 36),Z5853,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2597 49),Z6608,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3620,Z7181,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R Z7222 u108 108),(R u65 Z21 65)⟩,⟨Z1004,(R Z4887 u72 72),(R (R Z7761 u108 108) u118 118),Z1004⟩,⟨(R u102 Z1951 102),Z5883,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2739 113),(R Z6646 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R Z3982 u72 72),Z7339,(R u102 (R u70 Z293 70) 102)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5189,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2128,Z6191,Z2128,Z2128⟩,⟨Z3005,Z6757,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z621 15),Z4342,(R Z7583 u108 108),(R u15 Z621 15)⟩,⟨(R u32 Z1401 32),Z5356,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u36 Z2256 36),Z6406,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3197,Z6855,Z3197,Z3197⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4728,(R (R Z7680 u108 108) u118 118),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5640,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2478,Z6532,Z2478,Z2478⟩,⟨Z3397,Z7127,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3745,Z7241,(R u1 Z43 1)⟩,⟨Z1059,Z5057,(R Z7784 u116 116),Z1059⟩,⟨Z1999,(R Z6010 u108 108),Z1999,Z1999⟩,⟨(R u127 Z2837 127),(R Z6674 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4032 u72 72),(R Z7380 u116 116),(R u1 Z415 1)⟩,⟨(R Z1286 u90 90),Z5215,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2146,Z6219,Z2146,Z2146⟩,⟨(R u127 Z3049 127),Z6783,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z693 u6 6),Z4456,(R Z7609 u116 116),(R Z693 u6 6)⟩,⟨(R Z1469 u31 31),Z5403,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2347,Z6436,Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R Z6882 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u26 Z882 26),(R Z4776 u72 72),Z7696,(R u26 Z882 26)⟩,⟨Z1765,Z5823,Z1765,Z1765⟩,⟨(R u113 Z2528 113),(R Z6559 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,Z7145,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7261,(R u65 Z115 65)⟩,⟨(R u24 Z1089 24),Z5086,Z7819,(R u24 Z1089 24)⟩,⟨(R u36 Z2035 36),Z6126,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6700,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u26 Z478 26),Z4160,Z7437,(R u26 Z478 26)⟩,⟨(R u26 Z1303 26),Z5293,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2170,Z6260,Z2170,Z2170⟩,⟨Z3094,Z6819,Z3094,Z3094⟩⟩,⟨⟨(R u70 Z715 70),Z4638,Z7636,(R u70 Z715 70)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5441,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z2377,Z6468,Z2377,Z2377⟩,⟨(R u127 Z3257 127),Z7058,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z951,(R Z4796 u72 72),Z7722,Z951⟩,⟨(R u36 Z1822 36),Z5841,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2546 49),(R Z6583 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3578,(R (R Z7165 u108 108) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3874,Z7279,(R u1 Z211 1)⟩,⟨(R Z1177 u88 88),Z5171,(R Z7837 u116 116),(R Z1177 u88 88)⟩,⟨Z2084,Z6156,Z2084,Z2084⟩,⟨(R u113 Z2958 113),Z6739,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4288,(R Z7479 u108 108),(R u79 Z556 79)⟩,⟨(R Z1366 u31 31),Z5311,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2215,Z6310,Z2215,Z2215⟩,⟨(R u63 Z3140 63),(R Z6836 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4680,(R Z7655 u108 108),(R u79 Z745 79)⟩,⟨Z1520,Z5499,Z1520,Z1520⟩,⟨(R u102 Z2394 102),Z6500,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7105 u118 118),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u24 Z976 24),(R Z4835 u72 72),Z7740,(R u24 Z976 24)⟩,⟨(R u36 Z1838 36),Z5857,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2633 113),(R Z6619 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3637,(R Z7186 u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,Z7226,(R u65 Z25 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4891 u72 72),Z7765,(R (R Z1019 u88 88) u116 116)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5964,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R Z2774 u38 38),Z6651,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3992 u72 72),Z7346,(R u15 Z309 15)⟩,⟨(R u24 Z1201 24),Z5193,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2134,Z6198,Z2134,Z2134⟩,⟨(R Z3014 u90 90),(R Z6762 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z646 79),Z4350,Z7587,(R u79 Z646 79)⟩,⟨(R u26 Z1409 26),Z5391,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2303,Z6411,Z2303,Z2303⟩,⟨Z3209,(R Z6867 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z788 79),(R Z4753 u72 72),Z7684,(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5683,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2503 u108 108),Z6538,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3452,Z7131,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R Z7246 u118 118),(R u65 Z63 65)⟩,⟨Z1070,Z5068,(R (R Z7789 u108 108) u118 118),Z1070⟩,⟨Z2009,(R Z6018 u116 116),Z2009,Z2009⟩,⟨(R u127 Z2847 127),(R (R Z6679 u108 108) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4040 u72 72),(R Z7392 u116 116),(R u65 Z437 65)⟩,⟨(R u26 Z1291 26),Z5220,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2150,(R Z6226 u118 118),Z2150,Z2150⟩,⟨(R u127 Z3057 127),(R Z6791 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z697 u6 6),Z4488,(R Z7616 u118 118),(R Z697 u6 6)⟩,⟨Z1479,Z5408,Z1479,Z1479⟩,⟨Z2352,(R Z6442 u118 118),Z2352,Z2352⟩,⟨(R u63 Z3239 63),Z7041,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z906,(R Z4780 u72 72),(R Z7702 u116 116),Z906⟩,⟨Z1808,Z5827,Z1808,Z1808⟩,⟨(R u113 Z2532 113),(R Z6564 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3501,(R Z7153 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,Z7265,(R u65 Z126 65)⟩,⟨(R u70 Z1108 70),Z5099,(R (R Z7825 u108 108) u118 118),(R u70 Z1108 70)⟩,⟨Z2039,Z6131,Z2039,Z2039⟩,⟨Z2912,(R Z6706 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z496 76),Z4176,Z7443,(R u76 Z496 76)⟩,⟨(R u26 Z1307 26),Z5297,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2180,(R Z6274 u108 108),Z2180,Z2180⟩,⟨Z3101,Z6823,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z726 15),Z4652,(R Z7641 u118 118),(R u15 Z726 15)⟩,⟨(R u26 Z1506 26),Z5452,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2381,(R Z6476 u108 108),Z2381,Z2381⟩,⟨(R u127 Z3261 127),Z7069,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z961,(R Z4801 u72 72),(R Z7726 u108 108),Z961⟩,⟨(R u36 Z1826 36),Z5845,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2550 49),(R Z6590 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3593,Z7169,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3879,(R Z7286 u108 108),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5176,(R (R Z7843 u108 108) u116 116),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2107,(R Z6162 u118 118),Z2107,Z2107⟩,⟨(R u26 Z2969 26),(R Z6743 u108 108),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u76 Z599 76),Z4301,(R (R Z7486 u116 116) u118 118),(R u76 Z599 76)⟩,⟨Z1375,Z5319,Z1375,Z1375⟩,⟨(R Z2237 u108 108),Z6320,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3154 127),Z6841,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4692,(R Z7662 u108 108),(R u79 Z749 79)⟩,⟨Z1546,Z5503,Z1546,Z1546⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6514 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3295 127),Z7111,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u24 Z981 24),(R Z4845 u72 72),Z7747,(R u24 Z981 24)⟩,⟨(R Z1892 u38 38),Z5861,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2645 u116 116),Z6628,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3652,Z7193,Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,(R Z7200 u118 118),(R u1 Z7 1)⟩,⟨Z986,(R Z4878 u72 72),(R Z7754 u108 108),Z986⟩,⟨(R u102 Z1899 102),Z5866,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2669,(R Z6635 u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z239 65),Z3884,(R Z7291 u116 116),(R u65 Z239 65)⟩,⟨(R u24 Z1189 24),Z5182,(R (R Z7848 u108 108) u118 118),(R u24 Z1189 24)⟩,⟨Z2113,Z6170,Z2113,Z2113⟩,⟨(R u26 Z2981 26),Z6748,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u76 Z612 76),Z4308,Z7571,(R u76 Z612 76)⟩,⟨Z1390,Z5324,Z1390,Z1390⟩,⟨(R u36 Z2244 36),(R Z6339 u116 116),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3166 127),(R Z6846 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4704,(R Z7671 u118 118),(R u79 Z754 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5508,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6522 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3322,Z7117,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,Z7234,(R u65 Z31 65)⟩,⟨Z1046,(R Z4897 u72 72),Z7776,Z1046⟩,⟨(R u102 (R u70 Z1968 70) 102),Z5990,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R Z2779 u38 38),Z6659,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4018 u72 72),Z7353,(R u79 Z344 79)⟩,⟨Z1273,Z5202,Z1273,Z1273⟩,⟨Z2139,Z6208,Z2139,Z2139⟩,⟨(R u63 Z3019 63),(R Z6774 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4362,Z7593,(R u79 Z658 79)⟩,⟨(R u76 Z1440 76),Z5396,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2326,Z6420,Z2326,Z2326⟩,⟨(R Z3224 u118 118),(R Z6874 u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4765 u72 72),Z7689,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5706,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2514 49),Z6547,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3460,Z7136,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3763,(R Z7252 u108 108),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1076,Z5073,(R Z7798 u108 108),Z1076⟩,⟨Z2022,Z6028,Z2022,Z2022⟩,⟨Z2859,(R Z6687 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z449 65),(R Z4046 u72 72),Z7422,(R u65 Z449 65)⟩,⟨(R u26 Z1296 26),Z5255,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2155,Z6244,Z2155,Z2155⟩,⟨Z3071,Z6811,Z3071,Z3071⟩⟩,⟨⟨(R u70 Z706 70),Z4508,(R Z7627 u116 116),(R u70 Z706 70)⟩,⟨Z1492,Z5414,Z1492,Z1492⟩,⟨Z2361,Z6450,Z2361,Z2361⟩,⟨(R u127 Z3250 127),Z7047,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4786 u72 72),Z7711,(R Z915 u90 90)⟩,⟨(R Z1813 u100 100),Z5833,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2538 113),Z6571,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3536,(R Z7158 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z139,Z3858,Z7272,Z139⟩,⟨(R u24 Z1130 24),Z5121,(R (R Z7830 u116 116) u118 118),(R u24 Z1130 24)⟩,⟨Z2050,Z6146,Z2050,Z2050⟩,⟨(R u113 Z2943 113),(R Z6712 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4228,(R Z7451 u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1341,Z5304,Z1341,Z1341⟩,⟨(R Z2185 u108 108),(R Z6282 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6828,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z732 15),Z4661,Z7646,(R u15 Z732 15)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5490,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨Z2386,(R Z6486 u118 118),Z2386,Z2386⟩,⟨(R u63 Z3267 63),Z7095,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z969,(R Z4809 u72 72),(R Z7731 u116 116),Z969⟩,⟨(R u36 Z1831 36),Z5850,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2593 u116 116) u118 118),Z6600,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3616,Z7177,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,Z7217,(R u1 Z18 1)⟩,⟨Z990,(R Z4884 u72 72),Z7758,Z990⟩,⟨Z1911,Z5870,Z1911,Z1911⟩,⟨(R u49 Z2712 49),(R Z6642 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u70 Z290 70),Z3970,Z7332,(R u70 Z290 70)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5186,(R (R Z7852 u116 116) u118 118),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2121,Z6184,Z2121,Z2121⟩,⟨Z2997,Z6753,Z2997,Z2997⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4322,Z7577,(R (R u76 Z616 76) u108 108)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5347,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u36 Z2250 36),Z6348,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3194,Z6852,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z760 15),Z4716,Z7677,(R u15 Z760 15)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5636,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2475,(R Z6527 u118 118),Z2475,Z2475⟩,⟨Z3392,Z7124,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,Z7238,(R u1 Z37 1)⟩,⟨Z1053,(R Z4901 u72 72),Z7781,Z1053⟩,⟨Z1980,Z5995,Z1980,Z1980⟩,⟨(R u63 Z2823 63),(R Z6668 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z375 u6 6),(R Z4026 u72 72),(R Z7365 u108 108),(R Z375 u6 6)⟩,⟨(R Z1282 u90 90),Z5206,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2143,(R Z6215 u108 108),Z2143,Z2143⟩,⟨(R u63 Z3035 63),Z6778,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z671,Z4444,(R Z7600 u108 108),Z671⟩,⟨Z1464,Z5400,Z1464,Z1464⟩,⟨Z2343,(R Z6430 u108 108),Z2343,Z2343⟩,⟨(R Z3228 u118 118),(R Z6878 u116 116),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z864,(R Z4769 u72 72),Z7693,Z864⟩,⟨(R u102 Z1756 102),Z5820,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2525 113),Z6555,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,(R Z7142 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3771,Z7256,Z88⟩,⟨Z1083,Z5083,(R (R Z7809 u108 108) u116 116),Z1083⟩,⟨Z2028,Z6110,Z2028,Z2028⟩,⟨(R u24 Z2878 24),(R Z6695 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z459,Z4130,(R Z7432 u118 118),Z459⟩,⟨(R u26 Z1300 26),Z5289,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2167,Z6252,Z2167,Z2167⟩,⟨Z3091,(R Z6816 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u70 Z711 70),Z4632,(R Z7632 u118 118),(R u70 Z711 70)⟩,⟨Z1497,Z5436,Z1497,Z1497⟩,⟨(R Z2374 u38 38),Z6456,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3254 127),(R Z7051 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z948,(R Z4793 u72 72),(R Z7716 u118 118),Z948⟩,⟨(R u36 Z1819 36),Z5838,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2543 49),Z6576,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3572,Z7162,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3864,(R Z7276 u118 118),(R u76 Z181 76)⟩,⟨Z1171,Z5135,(R (R Z7834 u108 108) u116 116),Z1171⟩,⟨(R u102 Z2070 102),(R Z6152 u108 108),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2953 113),Z6735,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4248,(R Z7469 u108 108),(R u79 Z550 79)⟩,⟨(R Z1362 u31 31),Z5308,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2191,Z6292,Z2191,Z2191⟩,⟨(R u63 Z3125 63),Z6832,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4672,(R Z7650 u118 118),(R u79 Z742 79)⟩,⟨(R u32 Z1516 32),Z5495,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2390,Z6494,Z2390,Z2390⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7100,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z973,(R Z4831 u72 72),Z7737,Z973⟩,⟨(R u36 Z1835 36),Z5854,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2598 49),(R Z6611 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3632,(R Z7183 u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,Z7223,(R u65 Z22 65)⟩,⟨Z1010,(R Z4888 u72 72),(R Z7762 u108 108),Z1010⟩,⟨(R u102 Z1952 102),Z5958,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2743 113),(R Z6647 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),(R Z3986 u72 72),(R Z7340 u116 116),(R (R u70 Z294 70) u72 72)⟩,⟨(R u24 Z1198 24),Z5190,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2130,Z6194,Z2130,Z2130⟩,⟨Z3008,(R Z6759 u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z622 15),Z4344,Z7584,(R u15 Z622 15)⟩,⟨Z1403,Z5360,Z1403,Z1403⟩,⟨(R u36 Z2259 36),Z6407,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3200,(R Z6864 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z767 15),Z4732,(R Z7681 u108 108),(R u15 Z767 15)⟩,⟨Z1659,Z5641,Z1659,Z1659⟩,⟨Z2479,Z6534,Z2479,Z2479⟩,⟨Z3417,Z7128,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3746,(R Z7243 u108 108),(R u1 Z44 1)⟩,⟨Z1063,Z5058,Z7786,Z1063⟩,⟨Z2001,(R Z6011 u108 108),Z2001,Z2001⟩,⟨(R u127 Z2840 127),(R Z6675 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4034 u72 72),(R Z7381 u118 118),(R u1 Z421 1)⟩,⟨Z1287,Z5216,Z1287,Z1287⟩,⟨Z2147,(R Z6222 u116 116),Z2147,Z2147⟩,⟨(R u127 Z3050 127),Z6784,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z694,Z4458,(R Z7613 u108 108),Z694⟩,⟨(R Z1470 u31 31),Z5404,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2348,(R Z6438 u116 116),Z2348,Z2348⟩,⟨(R u63 Z3235 63),(R Z6883 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z887,(R Z4777 u72 72),Z7698,Z887⟩,⟨(R u36 Z1770 36),Z5824,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2529 113),(R Z6560 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,(R Z7147 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R Z7262 u116 116),(R u65 Z116 65)⟩,⟨(R u24 Z1091 24),Z5087,Z7822,(R u24 Z1091 24)⟩,⟨(R u36 Z2036 36),Z6127,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6702 u116 116) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R Z481 u12 12),Z4164,Z7440,(R Z481 u12 12)⟩,⟨(R u26 Z1304 26),Z5294,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2171,Z6262,Z2171,Z2171⟩,⟨Z3095,Z6820,Z3095,Z3095⟩⟩,⟨⟨Z716,Z4640,(R Z7638 u108 108),Z716⟩,⟨(R u32 Z1502 32),Z5449,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2378,Z6472,Z2378,Z2378⟩,⟨(R u127 Z3258 127),Z7061,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z952,(R Z4797 u72 72),(R Z7723 u108 108),Z952⟩,⟨(R u36 Z1823 36),Z5842,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2547 49),(R Z6584 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3579,(R Z7166 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3875,(R Z7283 u108 108),(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),Z5173,Z7839,(R Z1179 u88 88)⟩,⟨Z2089,(R Z6158 u116 116),Z2089,Z2089⟩,⟨Z2961,Z6740,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z557 79),Z4296,(R (R Z7480 u108 108) u116 116),(R u79 Z557 79)⟩,⟨Z1369,Z5312,Z1369,Z1369⟩,⟨Z2229,Z6311,Z2229,Z2229⟩,⟨(R u127 Z3151 127),(R Z6837 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4682,Z7656,(R u79 Z746 79)⟩,⟨Z1534,Z5500,Z1534,Z1534⟩,⟨Z2397,Z6504,Z2397,Z2397⟩,⟨(R u127 Z3291 127),Z7106,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u24 Z977 24),(R Z4836 u72 72),(R Z7743 u108 108),(R u24 Z977 24)⟩,⟨(R u36 Z1843 36),Z5858,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u113 Z2634 113),(R Z6620 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3639,Z7189,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,Z7227,(R u65 Z26 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4892 u72 72),(R (R Z7766 u116 116) u118 118),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z5966,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨Z2775,Z6652,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z320 15),(R Z3998 u72 72),(R Z7348 u108 108),(R u15 Z320 15)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5195,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2135,Z6200,Z2135,Z2135⟩,⟨(R Z3015 u90 90),Z6763,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z647 79),Z4354,Z7588,(R u79 Z647 79)⟩,⟨(R u32 Z1412 32),Z5392,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2304,Z6412,Z2304,Z2304⟩,⟨Z3210,Z6868,Z3210,Z3210⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4760 u72 72),(R (R Z7685 u116 116) u118 118),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5690,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2504,Z6539,Z2504,Z2504⟩,⟨Z3454,(R Z7132 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,Z7247,(R u65 Z64 65)⟩,⟨Z1071,Z5069,(R Z7790 u108 108),Z1071⟩,⟨Z2010,(R Z6019 u116 116),Z2010,Z2010⟩,⟨(R u127 Z2849 127),(R (R Z6680 u108 108) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4041 u72 72),(R (R Z7395 u116 116) u118 118),(R u65 Z440 65)⟩,⟨(R u26 Z1292 26),Z5221,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2151,Z6230,Z2151,Z2151⟩,⟨(R u127 Z3061 127),Z6806,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u70 Z702 70),Z4492,Z7617,(R u70 Z702 70)⟩,⟨Z1480,Z5409,Z1480,Z1480⟩,⟨Z2354,(R Z6443 u118 118),Z2354,Z2354⟩,⟨(R u63 Z3242 63),Z7042,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z909,(R Z4781 u72 72),(R Z7703 u118 118),Z909⟩,⟨Z1809,Z5828,Z1809,Z1809⟩,⟨(R u113 Z2533 113),Z6566,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3517,Z7154,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R Z7267 u108 108),(R u65 Z127 65)⟩,⟨(R u70 Z1110 70),Z5100,(R Z7826 u108 108),(R u70 Z1110 70)⟩,⟨Z2040,Z6132,Z2040,Z2040⟩,⟨(R u49 Z2920 49),(R Z6707 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z498 76),Z4180,Z7444,(R u76 Z498 76)⟩,⟨(R u26 Z1308 26),Z5299,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2181,(R Z6275 u108 108),Z2181,Z2181⟩,⟨Z3110,(R Z6824 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z727 15),Z4654,Z7642,(R u15 Z727 15)⟩,⟨(R u26 Z1507 26),Z5481,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u102 Z2382 102),Z6480,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3262 127),Z7072,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z964,(R Z4805 u72 72),(R Z7727 u116 116),Z964⟩,⟨(R u36 Z1827 36),Z5846,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2551 49),(R Z6591 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3595,(R (R Z7170 u116 116) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3880,(R Z7287 u116 116),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u24 Z1185 24),Z5177,(R (R Z7844 u108 108) u118 118),(R u24 Z1185 24)⟩,⟨Z2108,(R Z6163 u118 118),Z2108,Z2108⟩,⟨Z2976,Z6744,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z602 76),Z4302,(R Z7488 u118 118),(R u76 Z602 76)⟩,⟨Z1376,Z5320,Z1376,Z1376⟩,⟨(R Z2238 u108 108),Z6324,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3162 127),Z6842,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4694,(R Z7664 u116 116),(R u79 Z750 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5504,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6515 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),Z7112,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u24 Z982 24),(R Z4846 u72 72),(R Z7749 u108 108),(R u24 Z982 24)⟩,⟨(R Z1893 u38 38),Z5862,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u36 Z2664 36),Z6630,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3656,Z7195,Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38546 ok38546)
