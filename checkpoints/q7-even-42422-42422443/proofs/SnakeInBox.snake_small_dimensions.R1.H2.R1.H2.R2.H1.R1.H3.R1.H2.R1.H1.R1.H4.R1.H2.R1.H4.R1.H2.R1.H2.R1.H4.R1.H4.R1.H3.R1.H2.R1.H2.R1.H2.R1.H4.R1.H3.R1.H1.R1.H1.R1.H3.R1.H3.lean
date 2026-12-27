import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s27415 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 8265069172313467502620) (lf 1417261) (lf 1417261)) (node (lf 1089990970954113218) (lf 1004418179181199434) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662547) (lf 891803990382542886) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 1135014318951071772) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443138197) (lf 8855401020266358947884) (lf 16443138197) (lf 16443138197)) (node (lf 50033349713947) (lf 76973061996556) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410315186392) (lf 909834881834975288) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1777815) (lf 1135014321366990912) (lf 1777815) (lf 1777815)) (node (lf 106115557187741) (lf 8855419057754612645974) (lf 106115557187741) (lf 106115557187741)) (node (lf 942183) (lf 882786895388934164) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 1098981670956924988) (lf 8657969217) (lf 8657969217))) (node (node (lf 1318945) (lf 1135001672419213328) (lf 1318945) (lf 1318945)) (node (lf 7047094341) (lf 122610311200804) (lf 7047094341) (lf 7047094341)) (node (lf 136905372803241) (lf 882798990016725028) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375425) (lf 1044946171472969802) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 7315234829) (lf 8264916056523206393896) (lf 7315234829) (lf 7315234829)) (node (lf 7852499033) (lf 127550328922192) (lf 7852499033) (lf 7852499033)) (node (lf 139104933028083) (lf 1098969576328790054) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301739535) (lf 864785690951942188) (lf 5301739535) (lf 5301739535)) (node (lf 100617327796375) (lf 8265105215404137693238) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 7453331359479384997900) (lf 6510321755) (lf 6510321755)) (node (lf 2072701) (lf 945866977925742648) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 1080981571400237142) (lf 12550627467) (lf 12550627467)) (node (lf 9298023808194401632412) (lf 882782499154460684) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1990851) (lf 7305793440084505690132) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 107759387934788) (lf 3252619) (lf 3252619))) (node (node (lf 417827) (lf 1135012667535654928) (lf 417827) (lf 417827)) (node (lf 15772377291) (lf 1004423674591936554) (lf 15772377291) (lf 15772377291)) (node (lf 16040943787) (lf 882808885621522468) (lf 16040943787) (lf 16040943787)) (node (lf 3342667) (lf 134148204101712) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1220741) (lf 107214866432016) (lf 1220741) (lf 1220741)) (node (lf 11409866894) (lf 8855301938875533361192) (lf 11409866894) (lf 11409866894)) (node (lf 135804250415315) (lf 990910671653404760) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130803) (lf 7969885246033140170794) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 927848737836482614) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 9298239979323086733370) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980386013) (lf 1098955282677628940) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606975676) (lf 118754504278072) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914386186381) (lf 1135030264486920288) (lf 103914386186381) (lf 103914386186381)) (node (lf 614467) (lf 1004410478975811604) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 7969903248337021779988) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 7748542346939895201862) (lf 3490079) (lf 3490079))) (node (node (lf 15503532199) (lf 1117024657037197328) (lf 15503532199) (lf 15503532199)) (node (lf 61028331806791) (lf 891820484734795844) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449927759) (lf 108857020432420) (lf 7449927759) (lf 7449927759)) (node (lf 3490135) (lf 9003056064037875679324) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384583) (lf 138551552344080) (lf 1384583) (lf 1384583)) (node (lf 1369155863667114024) (lf 7600878308063751618604) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 66526963769431) (lf 666609713080860684) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 846774591849726002) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 1080966176089964602) (lf 1237015) (lf 1237015)) (node (lf 1126003273486385306) (lf 9298276011418640646208) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 106389051217826615441096736) (lf 945837291111481364) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2056439) (lf 891816087560699964) (lf 2056439) (lf 2056439))) (node (node (lf 778273) (lf 837761893560287248) (lf 778273) (lf 778273)) (node (lf 56630687948871) (lf 1098959680724262932) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 8560280123490093989908) (lf 16577781927) (lf 16577781927)) (node (lf 3244337) (lf 8560280150977884684358) (lf 3244337) (lf 3244337))) (node (node (lf 7046897705) (lf 8043555121041219354652) (lf 7046897705) (lf 7046897705)) (node (lf 62127843434513) (lf 1099000917779185732) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194641) (lf 972892974139195428) (lf 7584194641) (lf 7584194641)) (lf 3309923)))) (node (node (node (node (lf 90119) (lf 3506553) (lf 90119) (lf 90119)) (node (lf 7315234859) (lf 9298140883638609985564) (lf 7315234859) (lf 7315234859)) (node (lf 8929206034056095482002) (lf 111057922941002) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 1098969576328593446) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652990688889487364) (lf 864783491928686632) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134153036513428) (lf 8855446056262632734764) (lf 134153036513428) (lf 134153036513428)) (node (lf 121510733439179) (lf 6936741460621285212172) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 990899676335603768) (lf 8389615675) (lf 8389615675))) (node (node (lf 1777825) (lf 981897981551394894) (lf 1777825) (lf 1777825)) (node (lf 16980091067) (lf 9150593984532266614870) (lf 16980091067) (lf 16980091067)) (node (lf 106994141370981130044981282) (lf 945837291111645204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050849) (lf 8117459212916736180292) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346513) (lf 1116992771199516688) (lf 4362346513) (lf 4362346513)) (node (lf 1477237858288402500) (lf 14966161444) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 1117020816129425576) (lf 93465736462372) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522881) (lf 1044950569250865232) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 117658683621443) (lf 1597579) (lf 1597579)) (node (lf 59927477723149) (lf 6863008542915004121128) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852466197) (lf 134148203995216) (lf 7852466197) (lf 7852466197)) (node (lf 16980582645) (lf 9003056034351061729318) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706439) (lf 1008900885470511148) (lf 13892706439) (lf 13892706439)) (node (lf 135252212596886) (lf 9150593966940080570422) (lf 135252212596886) (lf 135252212596886)) (node (lf 6241869853) (lf 882782498147827724) (lf 6241869853) (lf 6241869853)) (node (lf 68727329235005) (lf 118753162035256) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 1008926174237950042) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 945832893937762316) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 7969876226739257507860) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 8560235113882099269700) (lf 3293453) (lf 3293453))) (node (node (lf 10773096719422698307588) (lf 1117005965339246608) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14832722117) (lf 97862910869554) (lf 14832722117) (lf 14832722117)) (node (lf 1126030764498567338) (lf 990895278289027108) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3457359) (lf 9002984000946279481426) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221666949) (lf 113260637044752) (lf 13221666949) (lf 13221666949)) (node (lf 130853293572238) (lf 8855364989270316662824) (lf 130853293572238) (lf 130853293572238)) (node (lf 135804116164807) (lf 118754504335448) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 972870983906623530) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 1080971125167358006) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 8855365002464456196160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 972854492574449676) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609204125884) (lf 127550597431352) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 103914654638221) (lf 1135039060579942512) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 1004413777510744084) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 990873288056635412) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 972886377069412422) (lf 3227941) (lf 3227941))) (node (node (lf 15503646887) (lf 6715371533333206204444) (lf 15503646887) (lf 15503646887)) (node (lf 100949364644900102929432590) (lf 107758515519556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 1044943972181000228) (lf 16175194319) (lf 16175194319)) (lf 3490139))) (node (node (node (lf 2885787659) (lf 878301993364799516) (lf 2885787659) (lf 2885787659)) (node (lf 11289668611578869858322) (lf 8855274919476792344620) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 991321) (lf 7969660049559096819724) (lf 991321) (lf 991321)) (node (lf 113643749955258445145505848) (lf 8560172053591711318066) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838921751) (lf 1135014320964337722) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 9150548944137946316878) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345474265) (lf 81371108507668) (lf 141302345474265) (lf 141302345474265)) (node (lf 2023647) (lf 1044938474622943292) (lf 2023647) (lf 2023647))) (node (node (lf 778263) (lf 1008898681950502928) (lf 778263) (lf 778263)) (node (lf 1035945575865442498) (lf 107758515421220) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274537) (lf 9003056024455457079316) (lf 7047274537) (lf 7047274537)) (node (lf 3326259) (lf 945866977925791818) (lf 3326259) (lf 3326259))) (node (node (lf 1400875) (lf 9297933718055750565916) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 122608834707526) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541480) (lf 1044953867785797668) (lf 140753663541480) (lf 140753663541480)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124898317) (lf 9298239962830412316700) (lf 33538124898317) (lf 33538124898317)) (node (lf 5973368853) (lf 115455096930384) (lf 5973368853) (lf 5973368853)) (node (lf 2007157) (lf 882796791798988838) (lf 2007157) (lf 2007157))) (node (node (lf 10537246859) (lf 1080956280485314600) (lf 10537246859) (lf 10537246859)) (node (lf 1499191) (lf 7084387493895012302902) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 882782497342423052) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 108857020432440) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 1080977173353726030) (lf 6107144219) (lf 6107144219)) (node (lf 12953559197) (lf 9150593986731289870426) (lf 12953559197) (lf 12953559197)) (node (lf 1876163) (lf 81371108671508) (lf 1876163) (lf 1876163)) (node (lf 17249018049) (lf 909834882237677636) (lf 17249018049) (lf 17249018049))) (node (node (lf 12953329821) (lf 1116994970222805008) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 1004413778718703654) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449976939) (lf 107756703383588) (lf 7449976939) (lf 7449976939)) (node (lf 3375433) (lf 1044953867785797712) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1089541) (lf 107212852920336) (lf 1089541) (lf 1089541)) (node (lf 11611226252) (lf 7084387486198430908456) (lf 11611226252) (lf 11611226252)) (node (lf 7852302357) (lf 990907373118521426) (lf 7852302357) (lf 7852302357)) (node (lf 2023543) (lf 93463857528874) (lf 2023543) (lf 2023543))) (node (node (lf 10035389081661512728588) (lf 1080958476085649452) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524279136297) (lf 8855301948771138011194) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 8117459182130410602508) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 134148203872312) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569869) (lf 1117012567442522202) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 1044912086343999500) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258149) (lf 9002893894868871446548) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 8560262135479863541828) (lf 3457297) (lf 3457297))) (node (node (lf 10773348923200854310916) (lf 1080981565829988368) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14765605060) (lf 122608700391480) (lf 14765605060) (lf 14765605060)) (node (lf 13429788193594314408036) (lf 891820483057057828) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342673) (lf 1098993765584830546) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 119857706909712) (lf 1237127) (lf 1237127)) (node (lf 4362444817) (lf 8855419032465845207080) (lf 4362444817) (lf 4362444817)) (node (lf 9076798002144061571222) (lf 120953527591004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 1098971775352045610) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 878307492936286266) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 9150548936441364922432) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 1098955282677858316) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 882808886426894396) (lf 1007727) (lf 1007727))) (node (node (lf 6936696433977169445004) (lf 819740897712504848) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 565253) (lf 1004418175557320724) (lf 565253) (lf 565253)) (node (lf 6912794663) (lf 7969939277134040809492) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 1098987168514834502) (lf 3162407) (lf 3162407))) (node (node (lf 31338833174565) (lf 8855193845887406506012) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998050958) (lf 972885278027612228) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 945866977925742628) (lf 16040911055) (lf 16040911055)) (lf 3408225))) (node (node (node (lf 10403029131) (lf 963859940924637212) (lf 10403029131) (lf 10403029131)) (node (lf 12282388627) (lf 8265006130714777223212) (lf 12282388627) (lf 12282388627)) (node (lf 16711885015) (lf 76969572335628) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283625) (lf 990889780731052082) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1761431) (lf 963877535526600768) (lf 1761431) (lf 1761431)) (node (lf 68723570860061) (lf 9298140911126400680014) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714764448) (lf 747678907372978196) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658067577) (lf 8560235109484052758588) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 819749693805658128) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 122609103093796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032745) (lf 882796790993436708) (lf 8121032745) (lf 8121032745)) (node (lf 3211577) (lf 1098989367538090058) (lf 3211577) (lf 3211577))) (node (node (lf 12550774955) (lf 9150404801462079504412) (lf 12550774955) (lf 12550774955)) (node (lf 5839151123) (lf 1004421477447696454) (lf 5839151123) (lf 5839151123)) (node (lf 17181843688) (lf 120953527566372) (lf 17181843688) (lf 17181843688)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 3020201997) (lf 7084324435803647606824) (lf 3020201997) (lf 3020201997)) (node (lf 7852417093) (lf 122610042732624) (lf 7852417093) (lf 7852417093)) (node (lf 68727597867109) (lf 972868784883367974) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11611119757) (lf 819749701120606252) (lf 11611119757) (lf 11611119757)) (node (lf 30239992635415) (lf 7896134305132256542774) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 972854491232010252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 1044943972181000248) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 1135020368882270286) (lf 12550643867) (lf 12550643867)) (node (lf 12684992669) (lf 9150666047623862812768) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 846758099175309332) (lf 1892547) (lf 1892547)) (node (lf 9482761497348356702400) (lf 9002920942854914785348) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15101075617) (lf 981890277923356688) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 1099000915765919782) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960523) (lf 118753161838628) (lf 7449960523) (lf 7449960523)) (node (lf 3162443) (lf 120953527566416) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 107213926793232) (lf 2483200005) (lf 2483200005)) (node (lf 11476983951) (lf 7600923341861002149928) (lf 11476983951) (lf 11476983951)) (node (lf 103367511432038939215151174) (lf 115455969452114) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 882798990822244394) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 1135001675037114412) (lf 5570256915) (lf 5570256915)) (node (lf 1405189058262908968) (lf 8265105217603160948794) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 123709890977949) (lf 972854491232206860) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719037) (lf 115455969345592) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663780156267462668) (lf 1080987068958376032) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17181450400) (lf 81370236092436) (lf 17181450400) (lf 17181450400)) (node (lf 7852564549) (lf 8560181044298291658772) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 1044942872938086468) (lf 3391773) (lf 3391773))) (node (node (lf 10847144904496058220550) (lf 1135026961187029008) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 120959836651660) (lf 103360469008444) (lf 120959836651660) (lf 120959836651660)) (node (lf 13429788193594314358828) (lf 972885277557686308) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3359063) (lf 1044953868054364248) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 131952334995472) (lf 13355835527) (lf 13355835527)) (node (lf 7583834153) (lf 9150666016837537234984) (lf 7583834153) (lf 7583834153)) (node (lf 6510288983) (lf 1099005860212703327) (lf 6510288983) (lf 6510288983)) (node (lf 70926621122665) (lf 990885383758381098) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537312403) (lf 963877535123947578) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109995) (lf 9150593972437638709312) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 882786895388770324) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 882808888305942588) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615890572) (lf 1080949679992307728) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5839118407) (lf 1004423673115541524) (lf 5839118407) (lf 5839118407)) (node (lf 15638257831) (lf 8117540251321749930004) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 8117540278809540624454) (lf 3162411) (lf 3162411))) (node (node (lf 57728185999399) (lf 6862963500321660567580) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965263) (lf 1044957722250641476) (lf 7583965263) (lf 7583965263)) (node (lf 7584211053) (lf 120952453726244) (lf 7584211053) (lf 7584211053)) (lf 3514795))) (node (node (node (lf 13624270987) (lf 1008913529384468508) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 8265069181109560524844) (lf 16308920467) (lf 16308920467)) (node (lf 51133398278219) (lf 76971182948364) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360920) (lf 990895278289027128) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14429642887) (lf 1080969474624847936) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 9150666037728258162766) (lf 68723570745373) (lf 68723570745373)) (node (lf 843877) (lf 9002758786880050085908) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 8560280145480326545468) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 963864884028997648) (lf 1826971) (lf 1826971)) (node (lf 5973352519) (lf 122609640030244) (lf 5973352519) (lf 5973352519)) (node (lf 136904835915945) (lf 91266713174052) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506491) (lf 9002983996548232970314) (lf 3506491) (lf 3506491))) (node (node (lf 12550758539) (lf 8265006121918684200988) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020456222074355730) (lf 108858899685446) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332403) (lf 134148204101668) (lf 8255332403) (lf 8255332403)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 3020251173) (lf 8043744272225569259548) (lf 3020251173) (lf 3020251173)) (node (lf 981902380672499858) (lf 972888576562495562) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662515) (lf 91264834273318) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 774711505823563816) (lf 1155085) (lf 1155085)) (node (lf 16443220117) (lf 9150548925446248644652) (lf 16443220117) (lf 16443220117)) (node (lf 67626072629275) (lf 1098955282677268492) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153058410180968664) (lf 107757508788280) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1319061) (lf 963883580894396494) (lf 1319061) (lf 1319061)) (node (lf 139101174472891) (lf 9150566962934502342742) (lf 139101174472891) (lf 139101174472891)) (node (lf 942187) (lf 891794094777892884) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 891820483728162884) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214830097) (lf 837769590141796368) (lf 2214830097) (lf 2214830097)) (node (lf 7047159877) (lf 127550328660004) (lf 7047159877) (lf 7047159877)) (node (lf 1117024664621465828) (lf 891806189405683748) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408193) (lf 1098989367538319434) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 8855211866882985787432) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241853461) (lf 7248535632) (lf 6241853461) (lf 6241853461)) (node (lf 16712114419) (lf 7969939287029645459494) (lf 16712114419) (lf 16712114419))) (node (node (lf 1171595) (lf 878307491996762156) (lf 1171595) (lf 1171595)) (node (lf 135801968418983) (lf 8855401025763917086774) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 846753701128798220) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084845) (lf 972888576092618808) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111115) (lf 1117010368419266646) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 1004410478438940684) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 7453367392674450538516) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 1098986069003206724) (lf 3285391) (lf 3285391))) (node (node (lf 1368227) (lf 963883575726948368) (lf 1368227) (lf 1368227)) (node (lf 14698504331) (lf 1044928579018416170) (lf 14698504331) (lf 14698504331)) (node (lf 16846250187) (lf 909830483788398628) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 8117540285406610391122) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1613957) (lf 105564055535632) (lf 1613957) (lf 1613957)) (node (lf 15973302438) (lf 9150449844055423057960) (lf 15973302438) (lf 15973302438)) (node (lf 119311441748119) (lf 1004423677678944344) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 891806191956049962) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 963877534855512118) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949035) (lf 9298276008120105762874) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101304989) (lf 7969939272735994298380) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345000124) (lf 1098997064119550008) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730843) (lf 1117024659922944112) (lf 121508719730843) (lf 121508719730843)) (node (lf 680003) (lf 891794096455729172) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 9002920916466635718676) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 8117477228414757322822) (lf 3522847) (lf 3522847))) (node (node (lf 100616656707719) (lf 1135039055815114768) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028197556295) (lf 1004411581708681284) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503521126143666995278) (lf 945864778902454308) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3539287) (lf 1098999263142969436) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1384581) (lf 774708756574732316) (lf 1384581) (lf 1384581)) (node (lf 1369155862324903952) (lf 8264961094718503436332) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 8120901719) (lf 666609714423037964) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950943320) (lf 7969840214434912895026) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3691175955) (lf 1080971125435793466) (lf 3691175955) (lf 3691175955)) (node (lf 1126002723126591642) (lf 8043744299713359953998) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 106390194929471084095537184) (lf 972858889278357524) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056431) (lf 7969903270327254335548) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 864783491727163408) (lf 221207) (lf 221207)) (node (lf 98531217821735768159698950) (lf 1099000914557960212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 990873289130475540) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 9003002008747719229510) (lf 3162419) (lf 3162419))) (node (node (lf 10920940896786378440740) (lf 8264916049926136627228) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7584096337) (lf 909835982755938374) (lf 7584096337) (lf 7584096337)) (node (lf 7584161873) (lf 990907372917112868) (lf 7584161873) (lf 7584161873)) (lf 3342691)))) (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (node (lf 33538124898341) (lf 8855446047466539712540) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241853523) (lf 122609103372362) (lf 6241853523) (lf 6241853523)) (node (lf 16846315699) (lf 846767994779959334) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652997286160605194) (lf 878307491728326696) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16376021140) (lf 9150593961442522431532) (lf 16376021140) (lf 16376021140)) (node (lf 121510733439131) (lf 765688907835981836) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332443) (lf 1044942872669356088) (lf 8255332443) (lf 8255332443))) (node (node (lf 118757994446996) (lf 1008919577168183374) (lf 118757994446996) (lf 118757994446996)) (node (lf 103916399599773) (lf 9298167937122211463254) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892581) (lf 972858889278521364) (lf 1892581) (lf 1892581)) (node (lf 17249050817) (lf 8560181070686570725444) (lf 17249050817) (lf 17249050817))) (node (node (lf 6509830161) (lf 1135007169977434128) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 134148203995172) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465768) (lf 1098971775351734308) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3547567) (lf 115455969345616) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 119857706909763) (lf 1335443) (lf 1335443)) (node (lf 103915460059277) (lf 8264961092519480180776) (lf 103915460059277) (lf 103915460059277)) (node (lf 7852499013) (lf 134155384815696) (lf 7852499013) (lf 7852499013)) (node (lf 16712114405) (lf 1098969576329019430) (lf 16712114405) (lf 16712114405))) (node (node (lf 1695887) (lf 1008913530458210348) (lf 1695887) (lf 1695887)) (node (lf 135252212498582) (lf 9150666024534118629430) (lf 135252212498582) (lf 135252212498582)) (node (lf 68725718605853) (lf 7748515293456293724172) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 120952453726264) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537050976269) (lf 1008926176385433690) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575929) (lf 1004418175020449804) (lf 4362575929) (lf 4362575929)) (node (lf 7315726437) (lf 8117450179329202356244) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 945863681135755332) (lf 3326221) (lf 3326221))) (node (node (lf 10773348923201055662114) (lf 1135020364117164048) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 13624713357) (lf 1004418177570586674) (lf 13624713357) (lf 13624713357)) (node (lf 68727060930667) (lf 1044938474622779428) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490127) (lf 8560280157574954451026) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1105927) (lf 113262784528400) (lf 1105927) (lf 1105927)) (node (lf 4362444841) (lf 9150512894450206359592) (lf 4362444841) (lf 4362444841)) (node (lf 118211661586583) (lf 1098997064119607384) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 990885382684540970) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 1116999922186387510) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 8043744292016778559552) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 9002983962463372509196) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 1099005860212703288) (lf 1056879) (lf 1056879))) (node (node (lf 103914386137229) (lf 1135043458626453624) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 81370236452884) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1044916484390387732) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 990900775847329862) (lf 3260709) (lf 3260709))) (node (node (lf 8486322021408760414342) (lf 6862945485923151052828) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532717255) (lf 122608700489796) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974511) (lf 108858899480612) (lf 1974511) (lf 1974511)) (lf 3539291))) (node (node (node (lf 5033271307) (lf 837759151358033948) (lf 5033271307) (lf 5033271307)) (node (lf 11289920813158002606098) (lf 9150422824656682041388) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8120967257) (lf 666609717912698892) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554793) (lf 891810588123512882) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237139) (lf 927847087293972544) (lf 1237139) (lf 1237139)) (node (lf 68723839311931) (lf 9298122896727891165262) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890961569) (lf 1098959680723779604) (lf 123709890961569) (lf 123709890961569)) (node (lf 1958111) (lf 103361341423676) (lf 1958111) (lf 1958111))) (node (node (lf 86441664369572614215221262) (lf 1080956277062172688) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 963883583311200390) (lf 122608700391460) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121098345) (lf 1098959680724369428) (lf 8121098345) (lf 8121098345)) (node (lf 3359031) (lf 972888576092667978) (lf 3359031) (lf 3359031))) (node (node (lf 10994520700901422022666) (lf 7084369465202851627036) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12396716473473078771728) (lf 945864779774967878) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175186152) (lf 118754504278052) (lf 16175186152) (lf 16175186152)) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 59927477723179) (lf 9298275991627431346204) (lf 59927477723179) (lf 59927477723179)) (node (lf 6241804357) (lf 122609640030288) (lf 6241804357) (lf 6241804357)) (node (lf 68727597867123) (lf 7748515307749944885286) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11610988683) (lf 1116985077504344104) (lf 11610988683) (lf 11610988683)) (node (lf 31339772796967) (lf 8855274924974350483510) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 891789696731381772) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 945864778902454328) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 1117005968225271886) (lf 6107389979) (lf 6107389979)) (node (lf 16980123837) (lf 9298167939321234718810) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 1098959680723943444) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 7748542345840383574084) (lf 17248952545) (lf 17248952545))) (node (node (lf 15100813469) (lf 1135009369000722448) (lf 15100813469) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 91265841102886) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255283307) (lf 108856349229092) (lf 8255283307) (lf 8255283307)) (node (lf 3424585) (lf 118754504278096) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1409392645) (lf 107213658325008) (lf 1409392645) (lf 1409392645)) (node (lf 103365704237196) (lf 8855274917277769089064) (lf 103365704237196) (lf 103365704237196)) (node (lf 1761367) (lf 1004423677276291154) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 972870983906426922) (lf 8121147507) (lf 8121147507))) (node (node (lf 1204243) (lf 1080971124496269356) (lf 1204243) (lf 1204243)) (node (lf 66524816023593) (lf 9150449853951027707962) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369885) (lf 891789699281633292) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245789) (lf 972892974139195448) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127537679366701088780) (lf 1135026963804553306) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953551008) (lf 76973062479884) (lf 12953551008) (lf 12953551008)) (node (lf 7852630117) (lf 891794095449096212) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 972885278900027460) (lf 3490065) (lf 3490065))) (node (node (lf 1368103) (lf 1008926169741606928) (lf 1368103) (lf 1368103)) (node (lf 120959836651660) (lf 122610042732600) (lf 120959836651660) (lf 120959836651660)) (node (lf 13429734148749317144620) (lf 909834881834975268) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162451) (lf 8560280160873489334360) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1368199) (lf 119859854393360) (lf 1368199) (lf 1368199)) (node (lf 7583834157) (lf 8855446054063609479208) (lf 7583834157) (lf 7583834157)) (node (lf 9076798002144061472918) (lf 1098999263142862940) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9150697582724241866934) (lf 945849387484594218) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1243008891726479364) (lf 927843788759089210) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 103916399583387) (lf 8265123235300205346880) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 747678904554389524) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 7748515319844572790844) (lf 1007711) (lf 1007711))) (node (node (lf 8117288054694580748428) (lf 837755296490422288) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369543813) (lf 972858889748545556) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 8117513229723985657876) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 7969939304621831503942) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241189) (lf 9150341751067296202780) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998018190) (lf 1004421477313478724) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1958119) (lf 1098989367538040868) (lf 1958119) (lf 1958119)) (lf 3440993))) (node (node (node (lf 11476770955) (lf 963877533110681628) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 8855301941074556616748) (lf 16308953267) (lf 16308953267)) (node (lf 16711950553) (lf 846753699786424332) (lf 16711950553) (lf 16711950553)) (node (lf 141303956283609) (lf 1044932977064804402) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282159251) (lf 981891934036115520) (lf 12282159251) (lf 12282159251)) (node (lf 35738221912093) (lf 8855446074954330406990) (lf 35738221912093) (lf 35738221912093)) (node (lf 9445746397716005191840) (lf 7748380189865518874644) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067569) (lf 8560262131081817030716) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826977) (lf 837764092583575568) (lf 1826977) (lf 1826977)) (node (lf 5436399685) (lf 6375997476) (lf 5436399685) (lf 5436399685)) (node (lf 108807751488355205487820840) (lf 91264834125860) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277113) (lf 7969939306820854759498) (lf 3277113) (lf 3277113))) (node (node (lf 11611234443) (lf 8264979100320919928860) (lf 11611234443) (lf 11611234443)) (node (lf 7718264915) (lf 990900775847247935) (lf 7718264915) (lf 7718264915)) (node (lf 1990771) (lf 1098999263142838308) (lf 1990771) (lf 1990771)) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 7315234853) (lf 7600833269868454576168) (lf 7315234853) (lf 7315234853)) (node (lf 5570600981) (lf 120952655151184) (lf 5570600981) (lf 5570600981)) (node (lf 8389599349) (lf 990883183661285414) (lf 8389599349) (lf 8389599349))) (node (node (lf 774704907278172292) (lf 878304193461829676) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424633258023) (lf 8265069186607118663734) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 1044912086343680012) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 108858899480632) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 981902379597906006) (lf 14698127515) (lf 14698127515)) (node (lf 16980091053) (lf 9298240000213807661152) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 7748479269057321205780) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 945863679390908484) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 1008911876090232848) (lf 303139) (lf 303139)) (node (lf 14698537163) (lf 882798991828877354) (lf 14698537163) (lf 14698537163)) (node (lf 8255266891) (lf 127550328602660) (lf 8255266891) (lf 8255266891)) (node (lf 3244363) (lf 1098999263142838352) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 100066497314832) (lf 4630683653) (lf 4630683653)) (node (lf 16040419495) (lf 7896071247040891846696) (lf 16040419495) (lf 16040419495)) (node (lf 103367511432038939215151126) (lf 122609640243282) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 7969876238833885413418) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570453523) (lf 837769597188259894) (lf 5570453523) (lf 5570453523)) (node (lf 1405189058732695592) (lf 8265123232001670463546) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 16980353243) (lf 990868890010124300) (lf 16980353243) (lf 16980353243)) (node (lf 141304224522429) (lf 1098993765584617528) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663781805736230924) (lf 1117015863829921888) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1597507) (lf 122605478903828) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 891794097328144404) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 9003056050843736145988) (lf 3490077) (lf 3490077))) (node (node (lf 88859811120682653817520134) (lf 1080987063388209168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14765555852) (lf 945859282216828988) (lf 14765555852) (lf 14765555852)) (node (lf 1957999) (lf 1044942872669356068) (lf 1957999) (lf 1957999)) (node (lf 3408215) (lf 9003056061838852423768) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208417415) (lf 131954482479120) (lf 11208417415) (lf 11208417415)) (node (lf 7583637521) (lf 9298239969427482083368) (lf 7583637521) (lf 7583637521)) (node (lf 729175) (lf 1099005867393450088) (lf 729175) (lf 729175)) (node (lf 66528306077785) (lf 1044928579286925354) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537312389) (lf 981886984287633466) (lf 10537312389) (lf 10537312389)) (node (lf 846779546229620890) (lf 9298167925027583557696) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1827023) (lf 891794094777729044) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 891816085681651772) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 1134992876326060048) (lf 270363) (lf 270363)) (node (lf 6912860231) (lf 1044916484390510612) (lf 6912860231) (lf 6912860231)) (node (lf 16040911047) (lf 8560262109091584475156) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 8560262136579375169606) (lf 3309867) (lf 3309867))) (node (node (lf 3825541157) (lf 7084324429206577840156) (lf 3825541157) (lf 3825541157)) (node (lf 5436465169) (lf 107759388057668) (lf 5436465169) (lf 5436465169)) (node (lf 62129722695761) (lf 127550328799268) (lf 62129722695761) (lf 62129722695761)) (lf 3539297))) (node (node (node (lf 11476885643) (lf 1080971123422527516) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 8855364991469339918380) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978123) (lf 972854491231846412) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410315284712) (lf 1044938474622779448) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429905047) (lf 1080971125838446656) (lf 14429905047) (lf 14429905047)) (node (lf 11658900736126696767532) (lf 9298239990318203011150) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 876645) (lf 765693305882492948) (lf 876645) (lf 876645)) (node (lf 8658034785) (lf 990895279363031100) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237135) (lf 1008900880973791248) (lf 1237135) (lf 1237135)) (node (lf 7047094343) (lf 118753631862820) (lf 7047094343) (lf 7047094343)) (node (lf 136905372803301) (lf 1098969576328445988) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522875) (lf 8560280153176907939914) (lf 3522875) (lf 3522875))) (node (node (lf 15772115115) (lf 8855301932278463594524) (lf 15772115115) (lf 15772115115)) (node (lf 133605361377491) (lf 1098987168514957382) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 765703201487142950) (lf 7718199347) (lf 7718199347)) (lf 3506545))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 4094009387) (lf 8265105201110486532124) (lf 4094009387) (lf 4094009387)) (node (lf 1089988771729391762) (lf 1004421477716131914) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 972868784883171366) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559947) (lf 878301994170105896) (lf 15944059559947) (lf 15944059559947)) (node (lf 12617924756) (lf 8855419034664868462636) (lf 12617924756) (lf 12617924756)) (node (lf 104576584825608357357961242) (lf 747674509326467084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 945863679390810168) (lf 2056315) (lf 2056315))) (node (node (lf 14563942549) (lf 963883583041880142) (lf 14563942549) (lf 14563942549)) (node (lf 12685107373) (lf 9298140915524447191126) (lf 12685107373) (lf 12685107373)) (node (lf 876611) (lf 909808493555810324) (lf 876611) (lf 876611)) (node (lf 17249050873) (lf 7748524331441874059332) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346525) (lf 864791188308672528) (lf 4362346525) (lf 4362346525)) (node (lf 7047159889) (lf 127550328922148) (lf 7047159889) (lf 7047159889)) (node (lf 9150666052579048063144) (lf 93463857414180) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440961) (lf 972892974139195472) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 59927477723173) (lf 9150359772062875484200) (lf 59927477723173) (lf 59927477723173)) (node (lf 7852466245) (lf 14966161488) (lf 7852466245) (lf 7852466245)) (node (lf 16980549875) (lf 9002956955159259398182) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706443) (lf 963864889196724268) (lf 13892706443) (lf 13892706443)) (node (lf 100617260679318) (lf 8265123229802647207990) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332555816989) (lf 8560136003903971360780) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 1044946171204288568) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 1135024764781297750) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 891789698409218060) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 882786896194338836) (lf 1597603) (lf 1597603)) (node (lf 3318163) (lf 7969939303522319876164) (lf 3318163) (lf 3318163))) (node (node (lf 1400995) (lf 1008919572671741968) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 122606955888682) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250155) (lf 103359462211620) (lf 16846250155) (lf 16846250155)) (node (lf 3408207) (lf 8560262143176444936274) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10000375941) (lf 105557613084688) (lf 10000375941) (lf 10000375941)) (node (lf 15973302414) (lf 9298023796645367906344) (lf 15973302414) (lf 15973302414)) (node (lf 135804250415303) (lf 1044953867785855064) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 909820588586516522) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 1008913531129298998) (lf 12013723795) (lf 12013723795)) (node (lf 94902964506261946789871642) (lf 7896134310629814681664) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103322218653) (lf 9002956940865608237068) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606779068) (lf 1044956066809086008) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 88521223348365) (lf 1117024662070427760) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 1004411578487455764) (lf 1614019) (lf 1614019)) (node (lf 134155989721284) (lf 945837291111841812) (lf 134155989721284) (lf 134155989721284)) (node (lf 3178789) (lf 9002920943954426413126) (lf 3178789) (lf 3178789))) (node (node (lf 127005875314855) (lf 1135043453861691408) (lf 127005875314855) (lf 127005875314855)) (node (lf 100948774286038799349235726) (lf 909834883244310596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194347) (lf 972886377069330468) (lf 16175194347) (lf 16175194347)) (node (lf 3359067) (lf 1099005860212736104) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11275387012) (lf 878296495806578716) (lf 11275387012) (lf 11275387012)) (node (lf 11216124835160998084624) (lf 8855256905078282829868) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 794713) (lf 7231790286609372577804) (lf 794713) (lf 794713)) (node (lf 113643749955258445950943288) (lf 882803388868755506) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838659603) (lf 1116999922454822970) (lf 5838659603) (lf 5838659603)) (node (lf 1548349) (lf 8265105228598277226574) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 990873288056274964) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056415) (lf 972880879511273532) (lf 2056415) (lf 2056415))) (node (node (lf 221199) (lf 927833887449874448) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 93464864047140) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 9003001981259928535060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195187) (lf 9003056051943247773766) (lf 3195187) (lf 3195187))) (node (node (lf 15637749927) (lf 8855211860285916020764) (lf 15637749927) (lf 15637749927)) (node (lf 6510223377) (lf 1004413780866187334) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279995991999184976) (lf 1098993765584617508) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3178857)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 9150593952646429409308) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973368901) (lf 1098989367538212938) (lf 5973368901) (lf 5973368901)) (node (lf 16309182643) (lf 7969840207837843128358) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652997285959254020) (lf 981891932425502760) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134153036513428) (lf 9150666019036560490540) (lf 134153036513428) (lf 134153036513428)) (node (lf 138003542139083) (lf 765688909715030028) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 107759387836472) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 1008919579315667022) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 9150666042126304673878) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925349) (lf 990873288056438804) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 891820485607211076) (lf 17249018097) (lf 17249018097))) (node (node (lf 6510092321) (lf 864793387331960848) (lf 6510092321) (lf 6510092321)) (node (lf 58829979639883) (lf 134155384815652) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621449384) (lf 97861903990820) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3162439) (lf 1098993765584617552) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 138551552344099) (lf 1597587) (lf 1597587)) (node (lf 103365704237196) (lf 8855256902879259574312) (lf 103365704237196) (lf 103365704237196)) (node (lf 6241689621) (lf 972892974609006674) (lf 6241689621) (lf 6241689621)) (node (lf 16980549861) (lf 882798990016839722) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973581) (lf 1080958476085461027) (lf 1140973581) (lf 1140973581)) (node (lf 35737953558569) (lf 9298239977124063477814) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389402717) (lf 882782500026875916) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658419772) (lf 127550328799288) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129237020685) (lf 1080983768276009050) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543137) (lf 972854491702034444) (lf 4362543137) (lf 4362543137)) (node (lf 7852597349) (lf 8560172037099036901396) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 9002956971651933814852) (lf 3375377) (lf 3375377))) (node (node (lf 88255274378863047984037892) (lf 981902372551442448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832722061) (lf 1044932977064927282) (lf 14832722061) (lf 14832722061)) (node (lf 68727060930661) (lf 103361341259812) (lf 68727060930661) (lf 68727060930661)) (node (lf 3539279) (lf 9003002015344788996178) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4765048839) (lf 117658683621392) (lf 4765048839) (lf 4765048839)) (node (lf 3020234769) (lf 8855401018067335692328) (lf 3020234769) (lf 3020234769)) (node (lf 9076798002144061571270) (lf 1099000919121363032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 1044928579018293290) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 1135007172595253302) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124557991190806554) (lf 8265105220901695832128) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 794719) (lf 990868891083964428) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 134148204101688) (lf 1056863) (lf 1056863))) (node (node (lf 121506572181645) (lf 756690501989793808) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 122605479264276) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 81371108868116) (lf 7449927751) (lf 7449927751)) (node (lf 3309861) (lf 1044943972181082182) (lf 3309861) (lf 3309861))) (node (node (lf 1384489) (lf 7084306414808068325404) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 945863680263340100) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 1098987168514752548) (lf 16040943823) (lf 16040943823)) (lf 3318163))) (node (node (node (lf 5033517067) (lf 878307490923020316) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357025861650) (lf 7600923344060025405484) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136904298930391) (lf 9002677717688710758412) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775554777) (lf 945853783786258482) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1237127) (lf 927848738507571264) (lf 1237127) (lf 1237127)) (node (lf 33539064438813) (lf 8265123242996786741326) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345474209) (lf 6936723450620822208532) (lf 141302345474209) (lf 141302345474209)) (node (lf 1153058960071049438) (lf 1098981670956695612) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1319067) (lf 1116985074618007568) (lf 1319067) (lf 1319067)) (node (lf 1035941177349128326) (lf 108858027065380) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642281) (lf 91263223513124) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424567) (lf 1044946171204337738) (lf 3424567) (lf 3424567))) (node (node (lf 10994736881380184383522) (lf 7600878299267658596380) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1728595) (lf 1004418178912763974) (lf 1728595) (lf 1728595)) (node (lf 17181843694) (lf 1098997064119549988) (lf 17181843694) (lf 17181843694)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 6715389554328785485864) (lf 59926403964941) (lf 59926403964941)) (node (lf 7852499027) (lf 118753162035263) (lf 7852499027) (lf 7852499027)) (node (lf 8121131123) (lf 7969876236634862157862) (lf 8121131123) (lf 8121131123))) (node (node (lf 10537246853) (lf 1116999921246863400) (lf 10537246853) (lf 10537246853)) (node (lf 31339772796951) (lf 8265006136212335362102) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675210) (lf 76971183112204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 972886377069330488) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 1117005970372755534) (lf 10537361555) (lf 10537361555)) (node (lf 106115557073053) (lf 9150666044325327929434) (lf 106115557073053) (lf 106115557073053)) (node (lf 1925351) (lf 7231970434992514236436) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 7969903274725300846660) (lf 17248952513) (lf 17248952513))) (node (node (lf 1581217) (lf 927847081589604368) (lf 1581217) (lf 1581217)) (node (lf 12175328513094792527882) (lf 1004421475300212774) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742795) (lf 5369167908) (lf 7315742795) (lf 7315742795)) (node (lf 3457353) (lf 1098997064119550032) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483134469) (lf 94568939094032) (lf 2483134469) (lf 2483134469)) (node (lf 103365704237196) (lf 9150422822457658785832) (lf 103365704237196) (lf 103365704237196)) (node (lf 48934106587207) (lf 1044950569250971730) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 846770193803214890) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 1116987276527599660) (lf 3422724115) (lf 3422724115)) (node (lf 1405158271937331240) (lf 8265069188806141919290) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 15101305051) (lf 909804095912099852) (lf 15101305051) (lf 15101305051)) (node (lf 139105067245757) (lf 990907372917112888) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280084) (lf 1135026965952036954) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 140750441906336) (lf 1098955282677751820) (lf 140750441906336) (lf 140750441906336)) (node (lf 7315693637) (lf 7748524305053594992660) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 9002983993249698086980) (lf 3293461) (lf 3293461))) (node (node (lf 10846928731713944436742) (lf 1080983764853276688) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13557596300) (lf 127550328922168) (lf 13557596300) (lf 13557596300)) (node (lf 13429788193594314407980) (lf 107757508788260) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3277139) (lf 990910672525819992) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1630343) (lf 123156241842192) (lf 1630343) (lf 1630343)) (node (lf 7583670289) (lf 9150593959243499175976) (lf 7583670289) (lf 7583670289)) (node (lf 9076798001593970114710) (lf 1099000919389798492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 8117540263416377835562) (lf 2039929) (lf 2039929))) (node (node (lf 10537312403) (lf 927848738104918074) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393259) (lf 8855419045659984740416) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 81367618846740) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 7969876248729490063420) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615939732) (lf 864776894657298448) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125357547602052) (lf 1004421474092253204) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577798375) (lf 945837292856688660) (lf 16577798375) (lf 16577798375)) (node (lf 3260711) (lf 8560235114981610897478) (lf 3260711) (lf 3260711))) (node (node (lf 3825541159) (lf 9297915703657241051164) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092016033906830) (lf 990899676537126980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958095) (lf 115454224498724) (lf 1958095) (lf 1958095)) (lf 3473761))) (node (node (node (lf 13624254603) (lf 981874339434151964) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 9150449846254446313516) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007638) (lf 882782497342259212) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641238745) (lf 7969939293626715226162) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429642899) (lf 1008911880586788928) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311917) (lf 9150593980134220103758) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564941984) (lf 7969741118750436147220) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067553) (lf 972880880853516348) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269911) (lf 864785690750451728) (lf 1269911) (lf 1269911)) (node (lf 5973270597) (lf 14965932068) (lf 5973270597) (lf 5973270597)) (node (lf 136905372803303) (lf 972868784883023908) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359035) (lf 8117513259410799607882) (lf 3359035) (lf 3359035))) (node (node (lf 15772000427) (lf 8855274910680699322396) (lf 15772000427) (lf 15772000427)) (node (lf 6107586579) (lf 990900776048754758) (lf 6107586579) (lf 6107586579)) (node (lf 7852679251) (lf 127550597431332) (lf 7852679251) (lf 7852679251)) (lf 3441009)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 4094009357) (lf 7895981175048344272936) (lf 4094009357) (lf 4094009357)) (node (lf 7852417045) (lf 122610311200848) (lf 7852417045) (lf 7852417045)) (node (lf 8121131109) (lf 1044926379995037734) (lf 8121131109) (lf 8121131109))) (node (node (lf 1171471) (lf 864785690750451747) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 8855364996966898057270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 76973062160396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 1098987168514752568) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 1008923977362178134) (lf 12550627475) (lf 12550627475)) (node (lf 16980091037) (lf 9298276029010826690656) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 7969840197942238478356) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 972885277557784644) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 1080969471201902608) (lf 319523) (lf 319523)) (node (lf 15772278987) (lf 1004410480452206634) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 7248216100) (lf 7181262891) (lf 7181262891)) (node (lf 3260747) (lf 127550597431376) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630814725) (lf 107214597963792) (lf 4630814725) (lf 4630814725)) (node (lf 16040419471) (lf 8043645199630836695080) (lf 16040419471) (lf 16040419471)) (node (lf 103367511432038939215052822) (lf 1098993765584724050) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798647) (lf 882798992701292586) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 864791194952532022) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 9298167921729048674362) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 1044912086343876620) (lf 14832853149) (lf 14832853149)) (node (lf 139104664395965) (lf 990910671452045368) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86322065875085) (lf 1117015865977405536) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 1004396185324437524) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 9002902902068126203924) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 1098986069003436100) (lf 3522845) (lf 3522845))) (node (node (lf 12282306727) (lf 1117015860944044048) (lf 12282306727) (lf 12282306727)) (node (lf 1695823) (lf 990895278490615868) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 107759387836452) (lf 7584211047) (lf 7584211047)) (node (lf 3424599) (lf 1098997064119713880) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355901063) (lf 136352529055760) (lf 13355901063) (lf 13355901063)) (node (lf 7583834129) (lf 9298275998224501112872) (lf 7583834129) (lf 7583834129)) (node (lf 8120901719) (lf 134148204101727) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077753) (lf 1098971775352274986) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286293) (lf 981891933633462330) (lf 1286293) (lf 1286293)) (node (lf 1126003273486450858) (lf 9150666030031676768320) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1843297) (lf 909808493555646484) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 7969885255928744820796) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 774711497837576208) (lf 270359) (lf 270359)) (node (lf 5302181895) (lf 1044957719029415956) (lf 5302181895) (lf 5302181895)) (node (lf 16040911015) (lf 972858890620960788) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 972886378411655238) (lf 3326251) (lf 3326251))) (node (node (lf 7046766629) (lf 7600833263271384809500) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192783) (lf 122608700719172) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194665) (lf 7248412708) (lf 7584194665) (lf 7584194665)) (lf 3162467))) (node (node (node (lf 13624369291) (lf 1116999920441557020) (lf 13624369291) (lf 13624369291)) (node (lf 12685041813) (lf 9150512896649229615148) (lf 12685041813) (lf 12685041813)) (node (lf 51133398212635) (lf 990868890009763852) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315284696) (lf 1098981670956531768) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1237141) (lf 1116999922857476160) (lf 1237141) (lf 1237141)) (node (lf 12953559227) (lf 9298276019115222040654) (lf 12953559227) (lf 12953559227)) (node (lf 942181) (lf 9002776801278559600660) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 1044938474891575356) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826967) (lf 1080958476085461008) (lf 1826967) (lf 1826967)) (node (lf 7047159879) (lf 122610042732580) (lf 7047159879) (lf 7047159879)) (node (lf 132506789388457) (lf 93462246801444) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277117) (lf 990902975944425546) (lf 3277117) (lf 3277117))) (node (node (lf 15771984011) (lf 9150449837458353291292) (lf 15771984011) (lf 15771984011)) (node (lf 120410953375891) (lf 1099000917913403462) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 846767993437749286) (lf 16577896691) (lf 16577896691)) (lf 3277173))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 3020251149) (lf 8265123215508996046876) (lf 3020251149) (lf 3020251149)) (node (lf 1089990970752647314) (lf 1044946171204460618) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 1044926379994841126) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 864783498371137576) (lf 24740957921293) (lf 24740957921293)) (node (lf 16376103090) (lf 9150566939844758159404) (lf 16376103090) (lf 16376103090)) (node (lf 104576584825608357357895706) (lf 765688906225369100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 972885277557686328) (lf 8389615707) (lf 8389615707))) (node (node (lf 1777813) (lf 981897979403911246) (lf 1777813) (lf 1777813)) (node (lf 12685107357) (lf 8855446079352376918102) (lf 12685107357) (lf 12685107357)) (node (lf 876579) (lf 81369229623316) (lf 876579) (lf 876579)) (node (lf 17249050865) (lf 7969885260326791331908) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830173) (lf 1080963973643681808) (lf 6509830173) (lf 6509830173)) (node (lf 1477237858288402502) (lf 7248535588) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 1080992019110461608) (lf 1044928579017981988) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506497) (lf 990907372917112912) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 9297933724652820332584) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973254165) (lf 134148203872319) (lf 5973254165) (lf 5973254165)) (node (lf 139104933028069) (lf 9002983976757023670310) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171591) (lf 981879287706239020) (lf 1171591) (lf 1171591)) (node (lf 135252212596902) (lf 8855446061760190873654) (lf 135252212596902) (lf 135252212596902)) (node (lf 8389369947) (lf 846753703007846412) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366077) (lf 115454224498744) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618171440365453450) (lf 1135024766928781398) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 76972189941772) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 7748515297854340235284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 8117513256112264724548) (lf 3244301) (lf 3244301))) (node (node (lf 1466531) (lf 1080977167783411728) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 1004410480989077554) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 972880879511109668) (lf 15772246187) (lf 15772246187)) (node (lf 3440975) (lf 972892975481421906) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13221601413) (lf 107215269134352) (lf 13221601413) (lf 13221601413)) (node (lf 15973269646) (lf 8265069178910537269288) (lf 15973269646) (lf 15973269646)) (node (lf 119311441649815) (lf 1044957723592818776) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 9002920928561263624234) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 1080963977066709046) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 8265069192104676802624) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353181) (lf 8117540246923703418892) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054572732) (lf 1098999263142838328) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 121506840682645) (lf 1135039058432458864) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 909808494965243924) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 972858889278717972) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 945864778902536262) (lf 3195173) (lf 3195173))) (node (node (lf 12282290311) (lf 6346436651858344083484) (lf 12282290311) (lf 12282290311)) (node (lf 100949364644900102929465358) (lf 1004413780731969604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 990900775847247908) (lf 16175194343) (lf 16175194343)) (lf 3391835))) (node (node (node (lf 1138699) (lf 819744752848519196) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 7084387488397454164012) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 666609716033650700) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445950812216) (lf 7969876243231931924530) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3691175943) (lf 1135009371618508858) (lf 3691175943) (lf 3691175943)) (node (lf 35738222026797) (lf 8855401038958056620110) (lf 35738222026797) (lf 35738222026797)) (node (lf 106390194929471083827036192) (lf 1044916484390027284) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2023663) (lf 990895278289190972) (lf 2023663) (lf 2023663))) (node (node (lf 778267) (lf 963862685005709328) (lf 778267) (lf 778267)) (node (lf 118211393151111) (lf 103360468844580) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 1044916484659019796) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 1098987168515063878) (lf 3277107) (lf 3277107))) (node (node (lf 15570641062) (lf 9150359765465805717532) (lf 15570641062) (lf 15570641062)) (node (lf 7583965201) (lf 108858027147334) (lf 7583965201) (lf 7583965201)) (node (lf 140753663541480) (lf 990910671452045348) (lf 140753663541480) (lf 140753663541480)) (lf 3211625)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 59926403964965) (lf 9298167905236374257692) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852466259) (lf 1099000918181838922) (lf 7852466259) (lf 7852466259)) (node (lf 9224480056519836713138) (lf 8560136018197622521894) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652997286160605188) (lf 1008913530189774888) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16376103060) (lf 9298239971626505338924) (lf 16376103060) (lf 16376103060)) (node (lf 121510733373595) (lf 801717704855011340) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 1098986069003108408) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 1080977171206242382) (lf 3959660571) (lf 3959660571)) (node (lf 12953559213) (lf 8855446081551400173658) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 1044916484390191124) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 9002902928456405270596) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319069) (lf 1080966172666970128) (lf 1319069) (lf 1319069)) (node (lf 58829979607051) (lf 1004410480183771174) (lf 58829979607051) (lf 58829979607051)) (node (lf 1925227) (lf 103358120001572) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 990910671452045392) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 89620666875920) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12617883818) (lf 9297978760649094119464) (lf 12617883818) (lf 12617883818)) (node (lf 7852498965) (lf 1004421478253002834) (lf 7852498965) (lf 7852498965)) (node (lf 1135043461982863588) (lf 909820588183715882) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5435957261) (lf 1080958479508570156) (lf 5435957261) (lf 5435957261)) (node (lf 66524816023607) (lf 8265006138411358617658) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321693) (lf 891789697402585100) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658288700) (lf 7248412728) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569877) (lf 1080983770423492698) (lf 51131384569877) (lf 51131384569877)) (node (lf 8657575993) (lf 990868890211549196) (lf 8657575993) (lf 8657575993)) (node (lf 7047258181) (lf 882786898073387028) (lf 7047258181) (lf 7047258181)) (node (lf 3440913) (lf 8117540277710028996676) (lf 3440913) (lf 3440913))) (node (node (lf 10773348921001831055364) (lf 1008923970718318608) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832672909) (lf 107758515421240) (lf 14832672909) (lf 14832672909)) (node (lf 68727060930605) (lf 1098981670956531748) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293521) (lf 9003056058540317540434) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1171591) (lf 117660831105040) (lf 1171591) (lf 1171591)) (node (lf 7583670313) (lf 8265123222106065813544) (lf 7583670313) (lf 7583670313)) (node (lf 8191327264458147414166) (lf 1044956066809110620) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 93465736773674) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 1135014320695902262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 8855401031261475225664) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 1044912086612508684) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 7305793462074738245692) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730829) (lf 774704900767711248) (lf 121508719730829) (lf 121508719730829)) (node (lf 827461) (lf 945837291984273428) (lf 827461) (lf 827461)) (node (lf 7986798663) (lf 1098959680724140052) (lf 7986798663) (lf 7986798663)) (node (lf 3326245) (lf 108858899562566) (lf 3326245) (lf 3326245))) (node (node (lf 2751782949) (lf 8264898035527627112476) (lf 2751782949) (lf 2751782949)) (node (lf 1071978770998051014) (lf 1004418178778546244) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1958123) (lf 111056043720740) (lf 1958123) (lf 1958123)) (lf 3375457))) (node (node (node (lf 9597722763) (lf 927848736091652124) (lf 9597722763) (lf 9597722763)) (node (lf 12550856883) (lf 7896071249239915102252) (lf 12550856883) (lf 12550856883)) (node (lf 15101272279) (lf 765688905285795852) (lf 15101272279) (lf 15101272279)) (node (lf 136905775456473) (lf 972875381953134642) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1499287) (lf 963875884313002048) (lf 1499287) (lf 1499287)) (node (lf 68723570860077) (lf 9150566958536455831630) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564942040) (lf 7231871355800711905300) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105473) (lf 7969939299124273365052) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 1134999473395925008) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 122608834625572) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161833) (lf 846767993437601828) (lf 7584161833) (lf 7584161833)) (node (lf 3178809) (lf 111057922818122) (lf 3178809) (lf 3178809))) (node (node (lf 10994736873683535806474) (lf 8855256896282189807644) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6107619411) (lf 972886377539240006) (lf 6107619411) (lf 6107619411)) (node (lf 140753663541480) (lf 1044956066809085988) (lf 140753663541480) (lf 140753663541480)) (lf 3342701)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 4094009381) (lf 6862963506918730334248) (lf 4094009381) (lf 4094009381)) (node (lf 6241804309) (lf 118753631862864) (lf 6241804309) (lf 6241804309)) (node (lf 8389566579) (lf 9002893904764476096550) (lf 8389566579) (lf 8389566579))) (node (node (lf 11610988677) (lf 1135014319756378152) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508503) (lf 8855301946572114755638) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191345281055680184474) (lf 945832893065134092) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 990900775847247928) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 1135020366734786638) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472877) (lf 9298239996915272777818) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990887) (lf 7305757411287486660628) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 8117477227315245695044) (lf 17248821441) (lf 17248821441))) (node (node (lf 1843361) (lf 963875879145439248) (lf 1843361) (lf 1843361)) (node (lf 12175328519691862294538) (lf 1044926379995160614) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742763) (lf 115454224302116) (lf 7315742763) (lf 7315742763)) (node (lf 3490121) (lf 1044956066809086032) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630618117) (lf 94562496643088) (lf 4630618117) (lf 4630618117)) (node (lf 12617883788) (lf 9297996775047603634216) (lf 12617883788) (lf 12617883788)) (node (lf 65426780905495) (lf 1044957723190165586) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147479) (lf 846770195682263082) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 1116999921515298860) (lf 5570207763) (lf 5570207763)) (node (lf 11511308769138242404392) (lf 8043744288718243676218) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 139103322218715) (lf 945832893065330700) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 1044950569250865208) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280076) (lf 1080987066810892384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140750441906336) (lf 1099000914021089292) (lf 140750441906336) (lf 140750441906336)) (node (lf 7315693605) (lf 7969885233938512265236) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 9003002007648207601732) (lf 3375389) (lf 3375389))) (node (node (lf 10847144912192706764834) (lf 1117012562409111568) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 14765605004) (lf 882808887433527356) (lf 14765605004) (lf 14765605004)) (node (lf 13429788191944845590572) (lf 945863679390810148) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293523) (lf 9003002018643323879512) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208351879) (lf 123158389325840) (lf 11208351879) (lf 11208351879)) (node (lf 4362412049) (lf 9298167911833444024360) (lf 4362412049) (lf 4362412049)) (node (lf 1777753) (lf 127550597431391) (lf 1777753) (lf 1777753)) (node (lf 66528440393833) (lf 8560262121186212380714) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220755) (lf 963872585778118714) (lf 1220755) (lf 1220755)) (node (lf 102816351084699) (lf 8855446067257749012544) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 846758097832935444) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 8560172059089269456956) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414155484147122316) (lf 1008892084880637968) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 990873288258060308) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 9002956945263654748180) (lf 15638257863) (lf 15638257863)) (node (lf 3506473) (lf 9002956972751445442630) (lf 3506473) (lf 3506473))) (node (node (lf 7046766631) (lf 6715389547731715719196) (lf 7046766631) (lf 7046766631)) (node (lf 6510223439) (lf 1044942872669577284) (lf 6510223439) (lf 6510223439)) (node (lf 1974385) (lf 118753162035236) (lf 1974385) (lf 1974385)) (lf 3490145))) (node (node (node (lf 11476787339) (lf 981891931620196380) (lf 11476787339) (lf 11476787339)) (node (lf 16308986035) (lf 9298023798844391161900) (lf 16308986035) (lf 16308986035)) (node (lf 1794139) (lf 891789696731217932) (lf 1794139) (lf 1794139)) (node (lf 141303956185305) (lf 972880879511109688) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12282159239) (lf 1008913531800387648) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 9298167932724164952142) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564909216) (lf 8560036929110215540756) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067521) (lf 9002983988851651575868) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269903) (lf 927836086473162768) (lf 1269903) (lf 1269903)) (node (lf 7047012421) (lf 115455096930340) (lf 7047012421) (lf 7047012421)) (node (lf 132506789404841) (lf 1044926379994693668) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391803) (lf 8117540281008563880010) (lf 3391803) (lf 3391803))) (node (node (lf 129205167038635) (lf 9150422815860589019164) (lf 129205167038635) (lf 129205167038635)) (node (lf 7718199315) (lf 1044943972181205062) (lf 7718199315) (lf 7718199315)) (node (lf 7852679219) (lf 1099005860212703268) (lf 7852679219) (lf 7852679219)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 7315365933) (lf 8043555127638289121320) (lf 7315365933) (lf 7315365933)) (node (lf 6241853509) (lf 127550328799295) (lf 6241853509) (lf 6241853509)) (node (lf 13724936103172250681444) (lf 91266713518118) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1140973575) (lf 864785697394393132) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407757334) (lf 8043744286519220420662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 7305757406889440149516) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 111056043720760) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 1080981569252753494) (lf 14698111123) (lf 14698111123)) (node (lf 139100905906333) (lf 9298276037806919712880) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925315) (lf 8560136008302017871892) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 1044942872669454404) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 1116998268757737488) (lf 352291) (lf 352291)) (node (lf 13893197963) (lf 93464864358442) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 134148203675684) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 1099005860212703312) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1155205) (lf 102265520603152) (lf 1155205) (lf 1155205)) (node (lf 16040386703) (lf 8265006128515753967656) (lf 16040386703) (lf 16040386703)) (node (lf 119311441748167) (lf 1099000918718709842) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 891806190077001770) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 927841589735833654) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 9150666026733141884986) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 76973062357004) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975708) (lf 1044953867785797688) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506572230805) (lf 1135030262339436640) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 882786897200971796) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 7748542319452104507412) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 909835981749305414) (lf 3359007) (lf 3359007))) (node (node (lf 11342766215) (lf 1135030259721961488) (lf 11342766215) (lf 11342766215)) (node (lf 44535523139655) (lf 1044938474623066172) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 1098986069003108388) (lf 7584211023) (lf 7584211023)) (node (lf 3473751) (lf 1044956067077619804) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13356032135) (lf 138549404860432) (lf 13356032135) (lf 13356032135)) (node (lf 1369129474045837328) (lf 7084369473998944649260) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 6510288983) (lf 134155384815724) (lf 6510288983) (lf 6510288983)) (node (lf 66528305946681) (lf 972875381952938034) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1220741) (lf 1008913531397734458) (lf 1220741) (lf 1220741)) (node (lf 1126003273486450842) (lf 9298239982621621616704) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 106390194929471084095537232) (lf 81369229459476) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105567) (lf 8560181066288524214332) (lf 2105567) (lf 2105567))) (node (node (lf 270351) (lf 819747494782369808) (lf 270351) (lf 270351)) (node (lf 6912925767) (lf 122605479493652) (lf 6912925767) (lf 6912925767)) (node (lf 16577781959) (lf 9002983966861419020308) (lf 16577781959) (lf 16577781959)) (node (lf 3211569) (lf 9002983994349209714758) (lf 3211569) (lf 3211569))) (node (node (lf 57728185999397) (lf 7895981168451274506268) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750412305) (lf 1098986069003329604) (lf 53331750412305) (lf 53331750412305)) (node (lf 8657969261) (lf 134148203872292) (lf 8657969261) (lf 8657969261)) (lf 3228003))) (node (node (node (lf 13624500363) (lf 1134996726765027356) (lf 13624500363) (lf 13624500363)) (node (lf 16443220147) (lf 8265105209906579554348) (lf 16443220147) (lf 16443220147)) (node (lf 67626072694859) (lf 1044912086343516172) (lf 67626072694859) (lf 67626072694859)) (node (lf 1121531563521933528) (lf 891820483057057848) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14563860629) (lf 1135012670153392192) (lf 14563860629) (lf 14563860629)) (node (lf 106115557187757) (lf 8265123247394833252438) (lf 106115557187757) (lf 106115557187757)) (node (lf 876647) (lf 846758097833099284) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 9003056046445689634876) (lf 8657969249) (lf 8657969249))) (node (node (lf 999887088542466190) (lf 1116987273641295888) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 5973352517) (lf 120952655151140) (lf 5973352517) (lf 5973352517)) (node (lf 136904835899561) (lf 846770192460890148) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 9003002010946742485066) (lf 3350935) (lf 3350935))) (node (node (lf 8633913990596238000266) (lf 7896134290838605381660) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605092909203) (lf 111057050402890) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 882796790993584166) (lf 16846332147) (lf 16846332147)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p27415 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1012712c7070d81385e67c8e250836385a202c0cd0809157638381590aba149a830c3490b4e149a82fc5190046072a82ec59700d214240f787e30ebb1dfc3ae505b831e05d40aa50598186101a82bc55d20a1415682a8413081636e282acde1083e36da829cb8116f2102c5be505180a6072a827c4d709b210022aec5610aba1bb2135c1a104d541361a580c30809412e34a82de82b31c1c0ac504986961012823c0ef055541161a3855706d940f67878f19077e3c8a19ac19506260cd281dc5a700fe07fa81ac191066532361028c8c83d7067c03481eaa067090c815c5d30b9e149a814c7170671409e37986aea04b03c422847358f9a1cd23f6c5630fd9408e23384e2a0331c5c0cc8336a02f1bdc1985013899a1bfc1f484e48fcf14cc3f350119fea1d127f1c5e11b693b0e34787050dd913de38b84f69d8301b40f74763901a1d8a27bc4d5033213da751cea30a7614dc79e4ea39b7a14cc6df4409819a102214ec327053938ce26c80f91c0b00bc08a817e82671334272813319331f4439cc8150e711a3e348868f0a4d1fb60d18fe287a3136c05583d08faf1e1c3ccc7d90fad1d6602280bd005d1c863468113059105662e286ec82af055c0b681588e3b142470285b6874b14c40d7433d8b9617b215fc529057e3afc2a08d991d0e066c01e833d036240a46cc433d857e3afc29f8ec30e4239dc8088e5f0bee1d1438e87990ec615047438ec12046326419e8d990336144c288850f0a1a40ec1d284190eb23acc75184070b2a11dc1cb800d00da09b471982bd045607fa390c7490e421fb415f8ebf0a823a1c6cc853f1d863b0429486a7044a16dc3ac85951d45404615f8ebf0a823a1c29f8ec3086209f468546838d2a1bb233fc6830db619fa807c7070d7d2ece81787488eb310c421584191a163af475980c30a22143c20c9018857f3b046cc82bf204e159c2a28bb30eb138163f5880d0fb92ece2ca900e8eb30afc7518075193201fc71985972022066c2949013202e1d2215fcd9903ba366415f8d0b0072409c761819b0a5206bc3a487210fda40f47438ec1085e411215fd02b0a26144481e8e87008600bc15f8e3317661d647024bb3a04e3b0c8158d990a26144481e8e87008600bc0608e5f033617dc2948ec1208e41243a2871d01863acc20a8ebd0fba0d0c2a585090b2a0ea47514759976608e481242bf857e409c761902b0a26144481e8e87008600bc0618eb3082a3af40f483af04610afe6cc90271d8640ac81e8e871d82144c2888043005e030472f80b3033617dc294904720921d1438e876304da0af481a87590a1a07fc7198597057e39dc8198c9900d207ba81ac5130a1a08041079034a093066c8108c990356080411290331ced411e0ee8d98a043066c01a9020a08b3af41d783a919323aa47519043844e41062ed903f8b2a16ca81ed0271d8640f402084311a1540f681590271d86144c288802f207710c4685841901863aca81cc195021540de0c7810aa06b07fc71950338296026a09ec09b027a05140bf503186ee3a1a817c7ff0fd940b60a4809aa057015474a837b1d5140a610d8ec0a04f150c74383811d51409608180bca047366411380351d86066c29481b1067a144428787450e3a1e64218842b0832342c75e8eb30186101c23b84891d4601ac2ca8396a043089c0d8501d8ca203ec15443a5a03a0e94751501da03a2ecc01b803b1932342c805c0712015407e1c08ebea03b0cf4294850b00ce00a400e901d1d8614fc7608ebf1b3216541bb90111d2a0db41de83950f321c743a287eb035a15bc2d9501d88323acc80e901ba0363a5280ec0290a1e00942038477067a14a42858067003a0db41de83930f321c743a28d991d82066c80881b0a0370dcc75443a58a1e00a401283a51d2a0ddc75f853f1d8610ac20c8ebd20333acc2448406874b143c2858029004a00741b683a51d52101c1c08eb31d7e106429f8ec2a02f1c843f6900ca02b073403250139b3200d40d8500f9d82366480885411d7e14a4285806706823aa42ed900f0b663fc41ca5011841e089c71980731931403e014801d077a0efc1b68e94a01b17742d9500b80de402608180fd02fd401e29d81b0a00b194407d8450a00719ac33886eca00317242f64fff82e205bc12386e705553ff62e582469fe701cc04d45f189aa13da2dcc66f0cee1bb22dac5b909f616d22f5c5eb0dba17c2364c5950b6d02f605f80bd02fd0f462ea83d087ab136c2ea83d48d8f1b1c36c86c8800f001c0008ff29ff7136c1e84ff981da05fa7f7cfef0eb13fde40687988f1b1c743c64ff5901a1d62002c0050002165c0f747e78d4e16da3dac0f102fd1c8e39187b48e3f1c7c3f347678e461d9a7f9c59507291d4e3a9880f0ec91d6e392875a9fe31e647f7c80d0fd51e7e40787528e4b1c943cf4fed98ea150463f4751901a1d427f5c34506a93fa63ea87318ff21cc207cc0f501f200ba7f3c0f701e600ba076c0ed01d600ba7f2c693023612627f1c05f03953f8626b839b07a13f7e3ba881f10213f7610d8219040632327edcdeb044231ea641cdf90442320a7ecc2071c6d3f5e7eb840b083e3a127ebce8708263aca7eac5e30bc23b227e9c3851dad06b60cd81ac9fa31b647e7c11905bd3f362f085e31df93f2e36f805700b605fa7e4c40d083e354a7e3c18d0661) (q (ReplayFast.packedGroup 6 0x5dc24d510f837a090c12086e7221544360de8247221705ec15550e38ac6017c1b742ff85fe438a82bc0ab20ad44260208ec1005d441e80384e2a15f1a4c857510581de042a881c7bd0fa544063e387d0a1ff1cec3c344c58e12131287ec7130679439e383833ca1c7439c0f8833702da05c487150fb8f721f3c27350f981e2115286fc10f21bd43de08a8117005d437e17890dea1eb1b6c37086c48e571cac3f746078c0e1bb2879c71f0e8d43c63c3879909cd43be01b808ca1db043c1748136a1d71f4c3c98386a18b0bc486250e989621bd427250e783e21b6436e82e102ee430a872c4c10d89438e86190e18dc60b8286fc689059543762a18fea8f6b13643da50db8e263f1a86cc7fd0f05435e3ca87d4a1ab036c06a802ea1a71eac3f150a58f7a10f20b2c09d02ca4292868c11b215d433e12082470b9e07fa866c1f50b51432e7f382aaa1931a7c24e50c788be0d6431f80e908794316344810f09621bd40c387cf0fa21dd439c87fd059604dc358881d00d2165c2d987eb1fea07ba84ec5bf2139430e0f88244a183049424d50bf874e0ed285ec6b110371cf440d44878226121a85dc1e9046142e62dd85ec898b064c26284f4a16f130427a4fc783263f1a85ac11b093542ce2df83c6a1631a1c24350af8736126a856c537044e40845d985b6a147061c8514081873e0202855c39b07a142a61cd90a7824a1a7c24d50a5859607a412250a3a026428664c8136a13f1f5c272509d81420f1a84dc53f0b1142662df8359079142061ac8386a0eb3b04032506982221a1c1f78484a0bb172c12250578baa0912816c55920a1408e2a085570b11405e3438484a00f1ff43e84fc7898613d23aec75d0e8506460c883389d83013c028817e904f065419c482582d61f8a411c5c90bcd208637a84b109c5207e2e582428ef71dec3ed47578f321d5a40ec6af0a661ac22aec1a30ab904f6022813c902b067c82e415d8c6e0572409c1a320ad04ce0c38132901f068c844480d88ce41a2403c6fb20451ffe12590808ff3133c83a41598d2205623ecc323202d1f362ce8ec08f9300e480343a583360e921ccc03f205909a60d082688353066c0d441ed833e07b20f7c19f03dd0d061a0839889cb1334272429f864e0a7a0ddc19d037506de0ce81b6837306740dc41b5833a06d21cac34107290b1e19282c6835f066c0d741ab833606aa0d8c19b036109b60d0826c8f170c8c7e3433186460cc21b1c33f06c50fe61a183f8890f133c24343c789a60f1a39fc78b0e7d1e263c587888ef71e2c3bd416b8fb205aa39dc7d90e751eae3ec87aa8f2f1f643e447338fb21cca3bfc7d90f2d1d3e3bf874e8e571dfc39547698efe1da23d7c7cd0f5d1ca63e687288f6f1f343db47f78ff21fda3d4c7f90f511e563fc87948f7b201c3de4793900e1e4a3fec81510251f1e40a87c68eef20543bb47df903e1f7a38dc81f0e351f1640f87c48f73207c3dc47a3903e1e8a3bac81f0ee91dae40f876a8fe31fc43fe477d8fe21df23b9c7f10ee51e6e3ff879a8ec31ffc3b047278ffe1c9a3b8c80f0ee11d7e407875e8fbb20343ee4011901a00423d9c80d0f651b5e41386d68fe7208436b47e3904a1b5a3f0c8230dad1f7e40e86d68b871fcc2e145098fbe14223eec7dd0a111d0e3f185088e831f84284416b8e8205aa39fc74302d51c6e39f816a80231c6c00842cd864a0b32162c32505890b2619282c885970c941654485899e121221cc4d1087110ee268843a887b134421e43c589a60f121e4c4d307910e4e1a08392872f0d041cb439186820e42271c4cd09c5137e26684de89c313342704fc9884e3f22841c18d21050d561a28354a0530664814505183464142812c4d9204941860d29060a0b30d2c82c50978a8236f2809c18b202510263068408a04314dc8104721864a1c8284ac5411fd53f9625f8fe4892b135c24a43a786920e9a1e7c4db079d0f4e26d83d288030d2c20041cb8346072a0ffc1a503fd100e1a5840286df0d1c1b7445589b21152229c4d908a5114626c845084f7069c13d4371868e0dc21b6c34706d90da61a3836886d70d1c1b544078696101a226c4d90899113e26c844e89e71354279508b8b923f8224ec4d70939126626b8498892f135c24b449b89ae126a278c4d509e113be26a84ee89eb135427a505f868e422a827c34b209d40ee0d2903a8a4b149482f500589b240123e0c7d90f811db6403876ca127172c2f44e1782320542677ccef1c2d42460c88336a11f065419b45618ac2156433d508d8dda08fc0bf508b80be158c1b85089814e028c01750878c8e421607782a8a107133438184e2a1030934127899c9c27384c2078429084a349a709ce13083a10646944e139aa210c47924cf38d2612fc361440586961012677ccef19e610c47094cef883a1064677507f830a0ba483ec10f026941ee20e8f269e5310c420e8f2882bb1bec268907507de1f143e3881f102a1f3c3dd902302ba10ea83cc1870fb604d439ec78b0e7941de83b895d04a625aa83bc25104ba288a83ac1130d1a0fbc24250738d2a0b72273c4cd09cd0d560218354a0e3136426a8474a0df15642c445c58b8e1714293506d81de0a92835c115005d41a60c384af099a1bec811866320cf1f4c402c807100941962668187095e138a831cd651e6e106c7d644058c1a) (ReplayFast.packedGroup 6 0x301460785730cb62f92626c59500d6313262dc74f185f00d4298821923b12dc65e585e316e12e268d18c5a96e302bc26c84d7185d2dbe5c4822116de2dc25ccc52b18562e6482083bf20bf1fac5bacff723fd2dbe5ae852b16ea41043f58ff723fe0efc9158b6e989b135426b874d0e921ca4817808d0b6e310e09486a10991301690f8c010082301486e8bc6980b10340838c04985f26d41f789b0972314c40d64b5986ee0e049158be8969330bc5ae467996ba2d2433c8b5918862e441bb8b4098872d8c91a841516a130be5a6837b172348ac5a246799692310c5c8905f18b6487c5ae86df0dd219e4617921f189a11e41be922b17d9313626a84d909ae2c4422f8b02985f30bc626505f98862d2490f905f23bd48ee1bd8c18a3bf477c626840b187d477e5ae865b185f1054617505f8caa41c25c8cb5d17222f9662d8c0497230df49158be48f5b136426d854b0a922e4482f8be488fb1eb41e3447b88fa11ec4124b9589b2136c5ca905f17e12e6626c84db1732417c5fe4c439692315490f8c3318b6103c6214c5b8dbe1ba49194b4996ba2d248d18c46969348845ac8b4916a2316c5af852b0b2a477c7fb87eb201948e601a81b0a447077c1d24c5b84322cea623c083077130de33188050fc12f66833866896bb316c5ec922316ba487c61b840d020e311a62dd235186e467c62d86df0dd2103c9198c46a46f165423c8390a46b136426b8403209e005c2878feaa46719ec838523189ae136c917c07f0b4e0e9a916c6bd099148ae26c84db243948a615482ab04e6489e0e28526a44b037426452238862106c62d9221186d487e26c84d7243d4886300904ea43f030c201521d80aa0daa90dc69f024a0b8290cc5f90d1209b290bc1a303cd485626684ad0c36201c8338666a4270c2482552118e1a1a02341c7070d05483e15e81fea41b01340dc409f813e05aa905d021238301ac2ca91c0a4131a94903c5b50fde48163a79020a40701ac0445201823612728ffc06b0b2a0e528fed1f5035947ee37086db23f318b4360515f8ca2457a8fbc1cf035947d63cf8746a3cf1bf427ec3310ed2199a27cc7630e8906de8f38745035e13f427c826b0ea606da8f3c7510ec6479a8f9c53d007a06c28f8c293057147be2cb85b68ed31e24405474384da1da43a151ed8d4216da8f5c50d0a3a18ba8f4c5572379479e0db850104d547963a881b8a3c7165c2d951e1844e06b28efc06b08f20e5a8eec1ab23b72ecc2d951d983ba06b28ebc2af130d47563009048a3a714fc7f551d18cea160a8e7c71f0ae54736060827aa397122420051c98c024132879d0f30ae5471e0348088a38b1d140d551c38b3a0e528e0c7450e9a1d247fb8729205e0e5404483e10b6546fe2ed85b2a37b10fc8ddc05506dd1fc6036859d072d187e3a587f10c3d46e6300862ea36f0334306827aa36b020c85d51b3809242528d8c1070cf946be295900ca35b01a404647278e4e1d228d4c7470e3e1d248178531043617748d451ab8bba06ac3a48747205e1c7c8d4c5b309fe15ca8d3c43f2099469621f855706dd468e02090dca34301247f5519f8a860d528cec54106a9466e3009058a3330c9434487dea27705c40bb913a87ff145c1b683fea32f06940d1824287ff0ffc22a51958e2a209a305c70d0b0217a2303c60b0c0d464e34486b0a32309e406786010515445e0179089222d463e01c81a8a31b060c09b518b848a091c0fa81c10a4d462631b84630cc5461e38985f0a30b05d424e513f8db61b9c2f447a98316028489f84e68d9702843df87b90f521f3c1e486cb22ed0cce0ca8332a307049434f8498a00f1bd480351818e1e19f28bfc197216f1c2485b517d821e1a2416451238332448a8bdc6f5094613928bcc70322ed3f2e36e8fcb048d45de0c583e509cd0a7e31f80e9053d45d617c82f114d145ce2588136a2e304740ff516f8e9e1d0a099c0d1026545b63888338a17b0bc485e4fe79fce00bc13882a88eb301cc0d28758a2d7061c08884a52143428427151698ad62a4a8b3c221043631fa8b2c221043631c264ecc9d043236728b1cdf50432333a766cecd1d92197c7e24ecd8cb619847665161843e085c6fa4fdb9dba3b541bb8ef299933f6c10d8219199140c60ed81e11bd13afe75f90311d29457e07d8454a2bb18dc33340c78196031c0bf515b8ade0e1a8acc2211be1455e84280ef04fa042a8aac6dd0671454e1889034a2a304641838150a29f04640bf4af982320b824d4c9a907b60f9c57c49a993820f644d4514d8db217b28a5c6ff0b5e1a1c25186b0a293175405583d281030294040512981d244a23bbc7770f05451e34684868b1b16344de83db15e916361f283d71351162e2c5850b0b19451605381c7048d450e01f809aa25b175489651418b4a07fa89fc3c7227b1ea43ea513b8132054289cc7750e4144de07d8452a26b03c4229513384b60954512500789c6401c3575131a112091a897c34b0692125a896c0ab048d44ae08c8154a25318fc14e512787a240ec82b51218746048c24d50a5873644823d3d0a50f4d1eb639f87aca24b047c0bf51238e2e13d2890c6d90dba126c88fc1771ff5447619c910d8db61b74886511b903604da85ec10f0d1242f409b5119808a026a88bc1f30489445619287750e360b2407082670551444e0888484a223))) (q (q (ReplayFast.packedGroup 6 0x1e2a848c70321e21e2a846ca7504b228926d7ca751b4309744bf4af99d5e19747d04813804a026a09fca7704ba2602028c51115f204fc409821f041248fc6d58d7f0a7e0142409c6dd15f204fc84786e3102629cc6d0832b1b3614fc360923d1b3d368636e86e31b5614fc3608daf151e3684511857f0c362a326d0cd8f0dba423c53986e705662a348d8828e90271b7484786e30bc2204c047853f0d82368453b832b1b292f662358bd909cd368629f85e11b4141de0de9046a0cf096c4a74df18c7219a2047c5e11bb5022e0478001011536863538dde9af301548224a6784a2093452048138bc23692354c3df14f50be617c897504b2257217cc25b04ba28620a3d06709cd04fe57c85110dc61b746d68da10d82423c6fa8d9d065604fc2bf8147040a48fc6c4805180e608f401f86eb051e0a1c060802f00a204f20a3cdf914ee186c53a413f95f236b46d08d9d06561b7484786e30d8204fc1028d89047635e40ea82f9148104fe6ce8df906561b7484786e30d821bac3738a7714321aa4147828703aa37c46bc881304de0a8453382f113b6051c09f908c9b4314fc6fa42f98dba093c83b82f88fef1f543fb85e495f3159c9218af9043e08246bf823b03ce36846d24af98bba1b74847856714e649149238d8f2476079c37186dd0c5a2a3c84882f704762be44f2523b8dba423c53992471b1e1b8c3758a2303ae35b440986dd0c5a4244137923aa48f159c0f08a2303ce18ac54682af037a2992922c5dd0dba423c53985670dc61b9c360867b151e2a34922832b0d4e367a922cdaf0cba363a921c6dd211e159c9218dad1b3a08140f0832b1b1208ec0f390c11481490e36e908f1b5a36741958a732183178c6ee4fef86ee36f26d1c05506d936862868da31b4248fc1d783ab2181368e2f18a2303ae35bc7f7823b1afe165c8d787eb1fea1f346d183ab1b430e046d0524194b60bd4520523fa47e087c10e8c80a47f31cc1108dac85f309544b782f91299430637186dd0d8a36a46d685dd041235fc5d5823b1ade075c83b8a5b13a212ac8608a509fdf36b4639823b1afe165c9078fef235d45d612b8a72a1232a3c534917505d64244539523d8d4e2a3a91dc6e304760b728fcc94f12e60bc44c051dd9bba087c6d24d7383ae35ca8dfc6e30dba47e28bac9e522ea2a3a83bd077212229044b18255143146a629b91dca22f465c88b518ba056462a8a6c6e32299205610a881489c3128427050438a6e410a8aec6f122b945ce29591bea2cf07748d446cb87b61b2a3d4c3df0f51458e8b3916288c3061c8b9415d88c20572609c1871825478601a91e0a46700e40d7521f8a6a1b22820c52b20813f2e0538fcaa1330f6484c5069895241a2403c4cd100d483e10a920ea3e307948f841c38e2a0ce207bc0f7038545f6178917ca1d3061c87450af897642ba868c4bd21a11f360cf87cc8f93066c3e4478b8e061e2a19ac70b06693f9626b8fe4a42b0dec1c08db09ae335ec66984311ae1483e034859703dd44de3289136a3e314fc33a906ea3bf154c2aa86eca3b307448f8515d88ce4852892c639053943b60f8921aa0bf01cc0378244a0a7046c24c504f832613c2573c5190a22160a4d1cae713620f644d14ae787b60f9c573500d80ba0daa579c17502de054a1ffc01f01ea0ffa4d2cc5f134a0f6c1f38af2934b317c4d283d913753d962cf83a698bf0f941f183d7134d31562ad836c989b01640bf41c383860aaa61dc37707023702619cc3306ee0dcc7cf4c339eca0e047a84c258a9606e2609c4a509c52df62308b7c981f13342688b08981717342934c05896a0e6c600d0a509ea05b40b8849b0dc63fea5f2c0a107c216fc1e44bdd8c0618ba5d5c07303fd2e9626b912497431c444134b99882210a42138be124422f3a270c4590ff244042704b95830e04d25c6c187026d2e260c290ec9703094c12e897a96fb1bec8ae46798bee09aa204c67906fa102491d867896e302dc05a8baa96df0dec5e544098812159c0838b48966f46845a44b2b83361f2480887cc881319e41bb840924422cdc01c85311656135426c8bcf08222f4c5d881df035e2dbc8d48bdc88132cac06884d909ae2dc45f0841d179e0d2c204828a96e30ddc33c4b6f8caa11d259bcb2b166e2dac2188b8c966f2cdc9108b78966f2cac20d8b6a96570d542878543209e2cac5c6841d16f12cae33c83550a1e413c2a18b6f075e0ea4595841d181e2cdc62f822717312cae2988b2b1802304c61d83bf20be410a5b7cb6f18aa10746194b6f885e105c61f4679a45619e45f44b5f8ace17a233cd22b0ace2d641c2867917852cf63a6873501a52cee0a591188cf319e45ca47ad8ec606843ee826d0b1e483a33cc6df0dd2467c91944a38cf2128c59d4679894619e45ae87ad243e414c5ae87ad17022cf45c48b6a967b487c2098b788f5b0ea45b5810707062df2251cb5d185e1d2481782190a6219e491884a3167a2dbc5af44a3a462020c11886eb0dbe17a45ae8c2f0e9240bc3a68729043200d429887ad09462e945f291c68947135426b85dd201a16d45448a850b2e128c5d04b6f8b2e40323d6c6eb0dbe17a45ae921f07522d645b88bce8cf32d7433c8b4916de00d410c8c2f0e9a1ca43d68c0b00d602245f2c0af18491eb65ae8531006a086461787470e3e07742ee8c4d0f5a) (ReplayFast.packedGroup 6 0x142c6d18f4d241e393411d8f6f1c39038e07185d504a609544ca82190436471a073c03d035d038e2ea89a3039a14a42858da301c607ac29f85410afe07946d7835d23c21d147fa8751241e141407385d524f217541da83bb1c4204fc6fd45058baa49e42ea83b5077638fc7a8813f80fe3d9425d813e86bb175493c89a30a0a0d741ad926f190914162ea9279195d07ae071852903ce17742ea9279039a08ec7268e331979038e28585d51b4649e40e685290b76038c2b3853f0afe07946d786f90bca1fd43c98505238a17544d180e703d5141674d8f670cbe0e1a0f5c5d524f2387a071c0e3069a150c0f5447da3ca1d120f5c5d524f21b742dd86e70cf636bc37c856b1d9a17941c481b98efe1fea071c52901c6079a073c35d06b606e2071c5d524f2268c0e685bb00a606f411d8c5524ee333c01a81ad01ce038c3a240e79cb638f41bb8e4281c73fd401a81ad0e9a1ca419384d303361f3403481eb235a1c9c0f7810f03060284282847d01c6039c0084ccf999e49146564e33a3c2404490749a394da09744bb423f9b9608fa3dcc3e50e5b1bec90643998b2e16cc002c7eb0fde3fd43a78005035904fe30d813e847f14440289067047e1cb410b821b040601843dc803f0baa143c36e839924a226940cb84f50be212d42378fc7080226d44d18ff307de394a396c23f0baa0144101821b042e419c288825304aa26541ec80610f720e6601f86eb1dd6393c039823d07323fe211fc0830b761b9c11f8a7312fa06242ea8a7b01420f6c058872d0e621e8c3ea83c906ae0d6454080f108a6115c2379179151108fe83380510dce17540308c5520ee08fa3dcc03f00e241ac8a1423f8baa49e401f8083039a14a436e9277047e079c2b385410afe36bc37c8e330f720abc7418e03007a47f23dcc63912ea29b4050920d14e217c422b846f14de03a43dc520d831611ac2738fe99fd202c2701ce031d223dbe2a8920c9c6705c40c79242847f49dc0f28fd5047e08ec03085d524f200fc0e685110a5237340d58daf0e8a15ac1578ff51e9a393453683591ede29bc8a1818f1c6549ee06e9118a4f30f9c1ec89769edf1f34033807503de165c7b7527794be09744b8475f8ebe1d1c0d65275830a0bdc3ec526f837247163a891c4a38f0f6465f4727806a056c8e3408b806a022c0adc727035904ee5d0858a827304e40ad813aa49300e40d6524586ee32ca8bac21b0432329a84bc4b121d2326409d506785f2372e36e88269b0f162c2a24d839b06093c8334d83929a09544e342f98ffe0be4511917512f9299e1b680a70481023e17e81fe80a3023c028926f1902175411d81e71af2299c6c1837324c5360e2b38dcb212d3606064828a80a30144047926f007e144437585d51b0e15040f28d7919b64914924817f047a36046c1837324a9496e1298255133d361e0f3823b1b0e014c2ea850b24b60db41bd8d82a4e70b3c145527194820abc516526f811e1b7441387fe9aef07840ea8d76a4db25b412a8a58a4d7127c1dd526992d6259492ec3dd12d13f567ea8eaf0bba3ab27f6c05b0395320692e8c809b9708847f64d819b0236f26c1cd830412372a860c071218149969328dbca4cf299c8b183771fde49961108c7494cf31dc1108dca8fff299c3ff825304aa258a931cddd044231e26c0c2091b01498609282e29b0f361c6fa525f95920f5c56b4c819b12081c6404d878412361a923c0a3248d4976110820918dd496e11d9254a4b3094456483df15ad49566ee82091b09494e19887690cd1494612883db159146c60a7809aa1e318e48ae4d9d84a22b5c5648add031602841ef86fb079244f42734cdb82ee49441204a6794ce1ffc4b548ad8bba3c82345c8ad0d1522c67c885dd1f2522b62f185e11acd1a2e6a685dd1a95023e028808f0dba1a2c878473384fe1512345ccdb05ca142c3738dcd151a1bf434585670a820794030904712fa29940c482af0c720cc46c885d50f0a0db44028d9306ea19a2345c2e519b6373454686fd064622b445885290b76079c4be81890baa06f453d8a6509a60f6c15786391b3a366c19887870f021ccc3d5868b0fbd336e51186dd0baa336c54691b1151a288c2c585711b35336e28786dd0dce494c29f85410cfa29ec6bc847119b62a02929c6dd0dce18ac33d4cdb86b2336a63dc0af18f53fbe6fa8fef1b9543060a0809aa11b42348608df4a1230dd46e04fe3831a4242047c6dd104e023a6e1c27f0551023e6e18dcd011e14fc2a092531b5e3f8c92a525788de44d27f1c5e11fc6377c32f8dd7020e10c466f52558a8236f42ea8ddd06e635e46e552539b3a17846ca47b986b2420421e87b90f21023e6e68daf0ad6023a846c5e10bba376a6e6c6dd0dce18ac2bf867a9b871754929825914da370c846856d0b163732929c5d51436370c846858b0ad637361ec8dda9b871754287850b0dba1b9c315867d0cf61504238836924a6336e6e68db10862106466d904d1b85494e926825914da0d64537524da49a286a86bd0d709cd023e0478df4a4a30b4c03d90cea49f0b4c0ff524d86b22872925c789066149260bd80ed248f01cc120524582e20524921cff3048148f61ac843ca26744cc4bf523b831a11ac848468b8b26028405883c7079201ac2a485b30fd63fdc3ee868b072d46c615990f1904e29ca3ebd0830fae)) (q (ReplayFast.packedGroup 6 0x1b7441392771fe640ac37390770baa1b8c099825104a627044c389a724ce0abc3fd828985e60b9c4ac8277131d04ce36e8827033204cc12a899b0b9617544ca83dd24b6014493b8ff32056174c605846b0ad63e441448483932e0da41ac8f4c8513174c2ea86e701e2368c1aa810708aa3c7c6a58601086230ca099c6dd104e172c4ce81990baa2b24050925915ba1b9c83b8a970c720c9c56b84cd0df6014493b8ff32056173c2e986e30b7611ac8bb87a71b3a1ea43e78acf06ae1f7c07884551ffe18041fd8ad50d0e1284346848315be2ac413b830913f60a24043813282bf1e9c44e815f24961f0a568c46915a104560c780dd02aa018c0308115022e00bc0d38284a42709bc909929182ea0aa2947c17705c54a3632e8fb6a5173f7c8c952898696460c49a4d7d896235f4230526795ae09444dd4ccfa4ce08646674c6b843608646355165841235fa64ed16519393f3e37186dd0d8109de18382771f9d49de93b885904a223e293bc25304aa210a7f9cff311f6094442d4ff384a609544234c879fe6321a92ac3e523f938762c485ea9c0738747014769830a0bdc3ec8769150549161889018a47b315422a516d82de11428aec16d066d206e259881a9c3f0464183826f05bd38160d181a7054d372e40886ae9b5f134483486870f8e1fca605c5530b051aa639c81348d47174460541998b9606644be86a30d521b7460fc1970be12e064f282f7151d2a0e378861b0ccd1aa60cc906708ae17542e58a7b014216ec373907708de299454083db0f4d1a8e2e581990baa29ec4be80a100a222bc459902b20ce1b742dd86e715121aa43518a8320ee299433e860108ca1e9c8128a809507419c0cc86a30b96175454486a914f625f405085bb0dce115c83b847115062992351c5d50b962a24354897d151a119c0c586fb09ce1f6c3c487d3100a1b8c36e86e7104e41dc5398a65055e1e2c31c915d0cce0b9454786110d8108fe6aa840d1a5d066611f86a30332173c2e980510dce495423989a38c4646020ccc19922d922de0768e048d471a8c45b84691b5d22de11f90670b96174c2ea80510b761b9c93c85830d46268c6d7856b20ee49dc4508369116e25d44bc82af06b23a6245bc25d01421e9c53748a19b46495a44ec0e924791a8e814823f9b9608fc5c08a7084e713241dc423f88ca01442e985cf1b9649542ea8e1f20ce1b74373823f04ba063464287d30f7a1a8c13988b708e24094300867c84e706f413946a39b96387c11f818d190a1f4c40286ff20ce1b9c6d7856b250241dc93b423f9b9617544d186ff0dce25d48bb87cf0f462f949228dcb0baa268c4ba86ff22ee1f3c3d18be506b61f4c40285bb0f52062c450889d00a2174c2e792550be6172c2668e1f20ce1b9c2c18daf0ad608fc60f859520ee49dc31c87df0cc61a8c30e871c8ea71d4c136427384e60a9a93ec6dd0dce49f292ad25504ba227c4518526a23b0d2c1a3844c9fff069c1a5860d0a4d22de4bb8971218e25e245ad11d037a3ffa455c8b5116e149a454c8a91156149a833c5cb20cd4a1e36e928588de17c2941c27305514a061578df0a4ff12d424a527d8c4619ea937c27321092a0e3d38a8094ff29fc545845f150529fe235846314fd49b61ed80a10f4d495641c88350a4d44ce8998a8c80a3172c0284e4f9c9e4952928c4630f4d49161ab835914de03c42388452a4870bac344920f8c361aba906c18712a947f61eb89769c87114c721844ca3eb3e4478e83771e91479624e817508a91e9e07487a690371abc40d8134a20f1a241634fdda20e464a727c2030436393a3d3c3590c7e1e9a748cead1d220ddc7414e1d98663cec1bd8f0e9ae735cc70e43898ae20e2270ecddb039e38726b9c1dd1ae532067ee8c80897f12fc85a51c78df6139a8e2c26f2039433e7cf81dd1bbd427e074843aa0f3491c86750118dba1b9c33d4ff9a0f21392354c6a912f93fce899824f24d935f664c84e2990f296412689c098e309ec1454207840e31c41018c86840f08641038d7c9f8f0bf45344f6580aa0f52766c3731b7508fe1f1823e8f4f1e9c1e44e539876376a2f2c4b105ee1f5a0dcc3d90df215ac23185e503724202721c0f5080d38f60de81e69c6738fc1bb8e389c3f0f8c2ea83d914f1380e6198f22987730ec6da4dfb84de484a659c49b092a047c8244a97930e094454b4c958e06427c3c54c858dfe139a57cc6ff09bd08fe2b5823e8ff711ac1eb8fe2847f11ac11f47f787b22b1a3fac2d702fd1dfe9398baa847f1bfc3fb84e680a3144c02840e38aa20d8a028c5d500a2419c11f80e304363f7410c823b0a16079c2a08cad197e368c1b98cb2827f03ec15540e380a2419c11f80e3027e15fc546897d14f60f6c28581cd0a521b9c0f28da30efe1fd48f087450e921d443b08e0304c20abc83b8a648feb0734657872719091dfe70f8f4f0e4f47147b745058b2a46a209fc05120ce08fc28280e312fa29ec1ed81e70a16368c0e68529047606f4532877f23c21d143a487471fea1d443b0871f241e04fc1308e310e4e38fa3bfc6dd0dce32bc65e8c9506ee32a42a1867b19821974546450581c625f453d83db039a1412393c2af0a9215ca282c5290a163e7465f8c2f1b461d1c7a7871f0a920ddc2b98f210a862be21aed1f51edd038e36e882701c507ae1f1897a827f) (ReplayFast.packedGroup 6 0x4bf444f899d108e4a4c2b58115132e0c7430d89a09fe74c0486d8099209e491481484c308e604cc2378091012a064c26a90d31fe6094c93b8115138226c4055831d243a269c97f89c2a1a7436c04c904f08e61c04191924508de024404a84c3032613544be8835107225e44bf80ed022a134431b8f3b20d60c741838977013a26044b985bf21321a248695301a1b602648279245098611bc2398091012a4c0412e8251116622bc5408a8d022a03b418e8f3b151e487453d92ff8c360d6497f5301a1b6026482792452052130c239813308de024404a819309aa4bf444f930114e6228c37c856b022a265c18e861b14ed4c067f9927704aa04540558acf15920c7490e835915be186c97fcf631a7a10b478747018e021bf483cc9c104a22a32835d14f02fe41ac83c489f813a4914814904f08e60264048809521b6064c26a813324ee227c451897501da028479d8a6ca4ef49dc7f980ed048e05fc835c1bf20d53cee0c984d51e75265e814904f08de02640488095032613544cb889f14de03b48c488090f56426479d8a6c932f40a4827846f0132024404a90db0326135493b825501da265c8c488090f5642644ca8f3b8156453c8934dbf9b7e3cea827c4c3209d4bf653a925b15b94bee317828a837326744d08997133e16bc2df81b8a5f3145c0af52f780ca013c02a83d2a48b436c04c924505f14bd656a90e306d240341b5851500b2453c0ff8248a5e70dbc02c8ffa9f9703b40ff8119229e3f2c84490d5019e0b3c0aa52f180aa019218fc31f0d8d4bbe18d86c6a5db15dc2be868e881310245ae52eb832e11cc974c70f0be14b9e38685eea5cb155c2c352e3813204f2970c1c302e23ff296fc595043646ba96ec55323a1272e17589caa5b70c3c80c52b79a4a0ddc6994fd9868e3f62557c9cd148a0bc45184a1185d628424f9c9f3155d3a6674183831d593a4674892b71d160dcc74c415d89420572967c53d259d419e37c9066a507192c94143ff8c920ffa8f0c53723c149be325926e84ef1a6413b44bf8d2612fa09fc651027d11ee267847a8e8706843a152c98dc61b742a986c10c5a4b227ecc55b0a4d382637d84e2991338240e98d9e98e72b647ec4c6f92420fbc4974ad995b208a4109822518dd2b6656c8c73041e322256cc22715b13d367a68f0306fa3c7a7a6c38306ea3d3296ccef307023b5296bc05518a94b561ba838306fe3d32962c37307023b7a8e1c07d0926049a7d7c20d1c6936fe7d7841b1ad12ad655a8dbf19d52ad620c843119c12aa618d8e24952b2a5415682b315511d762ce875d0f99280650082e915693eb69628a409c5f16542cb8e2e9aff286451282af14292b6610a82291afd2a5656c82b1152937ce51f8a2b055e2952036c06d2385378e20884231f59354e2148421081e354a6e9d2b514e533966f18ce5083a37ca6c5cdd30f9a362a969cd011a26106468452d18a623f12967c5350a5e37d2966c5310a6e14f479c52cba59610c420d8ebaa5973a3c20e8e849b7f106c6f24db79b6e336420e8dbea59318a42c452c785663ee2962ca3305d2274287cd0f908e94b0e31692c2a37f1b8c36e86c1237e4b0e31285c4a4e349c452c529b8c1a4a6a960c537035d4afe29a8ea2a4c7498c10d8cbf0432498a95ec62d0a894aee6408198a5733b241138d9aa56f3a441c0837b1cfd329665282271b553f667ec8ca6a56b4ad44f282e713e9497e6a984191a552e5608884a517291fde92f83e30fed4ad617982e914d148a67029228a44f381407d813f2506489a55ec637087127ce55e82eb05ee27ca55ecabd05d2283a170c1f102320c2c17052b383e20c3411752b18d0e04442558484a52b07c4182822e95870c6c37186dd0d824a54312902a8ef743a43bd90de93ef2b0c17582f713ed2b0e50982e9158531c6638828ea50f065c94352af92a626825c6c779015e1cec5c652ad8c36119c2569006a557115447852a9863608da953c04d0375254e4a9895505e2263285ad28b21bd12e625c90b492a70bac17b8952a54b178c2f08fc4a54711bc08552a19d5a196c758529f9d523e5432e8f90a53b06342734fe99fd2139254bc6e3152e4a542e2529b819a101a94cc30f211d31c61828c70a52309bc94882dea52f18e41578fb8a1cb1b8c36e831b21c94a5618d91be81c701340714bd983161bec1f28bd8a5271bf437c899ca3cb1b8c37391e4a4b30d241a283b49d2b3aa474383731d293f762588fdca4a70c6411b50d7a1ae0e1a928c03d007234a256dc6fd06612abe4fc8aaf05e22b6a925c55b06e1425e77585dd1dd1419e37d86fd15ad3ee637e9252916322c42f185e11f71367631b8639154503de07b8fe6986714fc6054ad58ab60da2568cadf13f60bc45584a97863618947124987834a08c244ec45b15a11f0e0c390968f5300fc03245d380e201bc0bf41338266419a241c04701350a264b483d712c9057e02c836c8267172c0cc848304a609444e086e70dba209c83b89870c720abc37e85d5134e04cc02892771fe640ac2e986e30b76302c14488a113620da4231835902be3a641c083551cfd120e36e882703321ea492d86e70b9609542ea89950266174c0288c0b11420f642b584828f5304cc37385cb03321b74413907715ba2a5c4ce85d5159202842e985bb0dce22841ed9251159d04ce02881990b96)))) (q (q (q (ReplayFast.packedGroup 6 0x2d4e60191bd17c516c62ca8b751fe216c23f3cbf50fce46ea594cbeb07a2368a1a9c38506f60eac1a9850b165e143c1d48b28965f2db45bd91bd16ed2ca62ed8b2f1b460e6c5944b2f964a2fd41139208965346ec3f38b29185a41642178b5296531a942ed843f1652089c90347e7986210fc620435387560dec28985110a52142c26784d10bea0d4c20a83a9165e2dfc5fa8227006a01546d19015073e1c8c01780b307f1057e1e6815e844b08943f34bc5875a2f125cdc415085e2f348d38b3e80cf019c3d84b3589a6133c59a40678a16019c5cd838106fe0dcc6228bf7237610fc20c8c349737019c2858bd706f60e145e08bd107d746ec21f8bcd020e45ca033cc3d17b62da40338bc106f22f445cd87450e9a1d247fb87af205e2dd45e293051642086c1f583e70b6a1a9462e43eb89a613342f083ea97372f6c5b4821b0f92041c59f4067987a019c5e68b9b22e7107459f4b9b987a019c5cd8bcc98bb0eb45ea4c5980ea00ba5cdc40f020e2f42033cc3d17b62da428985110a52132c6bc805518b22cfc02080c3005e019c0528c5d1642089c01a902123821d343a48bc50e5240bc03f808917360f9c8f14c5d80e2402262ccc3d189610a45e84c5380e600ba625c50f0a16312a61ec5130a22143c265837f06e630f45f78d7900aa1064616843108562d4c82c8c410082030c245802f014a4022625c43f06de007c8244c3d987a10c40838b42987b142c8dd843f181b10642188bfb820e2d3a5efc10716712e2e03780751ff52dd626984cf0b2a0e425b0c1df24652cd603583928f631ec45b08b3517be0e041bf837318b2312c5fd8557237610fc20d8c3c966b1ec45b0804316ea2cd45c58c4b1fd6142c2a08c5906f62fec8dd843f18a630f25c5cb75166a1ec45b0804318ba134c267837917f60eac606859507221e843a792f1039a2e2c29b923298a7105c1d78c5296eb1ec45b0804318ba134c26784d1006646747f58c590a1614a45c5837b070a089c5fd8c4b00aa46ec21f8c3d016e405439183f9082e140c629917307521fac5ba8c0ca02b1d2c80a81aca60b134c266930a8f634c145ef87b1236631623d8c7b1181a134c2678b8b18ba16541c88ff70fd64b7a987c0c3005d4c362378ae28f634c145ef8c5d09a613341d58b350f624c2e2f09309815e0faa3d8c7b10e9e40845c553078bf60fe2982c37f020e312a981c5fb04d50c7e263831ea3ef16541cb4ad58a7a47da3aec47115a9067e0cf875c992b063464a53018c8e1bb297fc5cb0c15450602f9140a5eb065c27852b78af615d429351418ac60db2326c64d08a50b5616a9140a48b172c7fe9245048549de28a850d0b11181630486050dd91d7e10c875ea48b028c0ff5045a08a155c0af805f1ff91d7e3af8260a3af1bc434490df1fbf3f7c35751918bfe17f437651818d0e129c35550db8e1a0cf2869c2df019e1a7c34c8400a0d7190c320852699e71c143148cf2a09f03bc0cb8647210e042c14091809fe705ec1e94fcb8c8e41da79dc6ff03160fa42734ad58c8a114a53bc0472129269e2af86ec913f477c2c14117a1c6091c2ea8ad481b71c3c23984f281ab036c06a908902fe045c86a414181ba05020c9d197005e4224029824682830504261819302a629dc2798473113e269a703ca4312da2cf612e8a589593073c0ed8e06934f045c08c8177134e04cc1224a778282064c261815302ee045c08d81190dba091c12284f10dba11bc4d390e303ea0f4c1d383b69363068c12449a7a07607fc2868355077126562858fea913f0c6406e81568e5f0d241a283b8898b4adc6a544b980722cf40d7414181ba05047f984c5209e02547f58541205211cc04c90db0e5e12e412e825507ce4bf453b856b0c363e7a25cc099209e40a486d84d50326130c04a809109ea0d147f5850d0a2611bc28783ab0db212e42008fcb0a1605048358369098a11cc44f92771591227e1ed8e4f151a2a04542889f151d1cbe82790db02823fcc1d584c3032613d436c84b9012a3fac285846f068a144c8358369098a11cc39789c11362269c4da89c3113f0d64253861b1ec51cbe04c904f205213540c984c3012a02440a08ff309ea0d147f5850d0a2611bc28783ab0db212e42008fcb20d61cbc1298e4f07b22652397c0992052434c4ba41b98a4246420a0d029209e11bc239809921b6131406e8101233e3cec0a0889f132a06e44ba41418282094c12e90d28283413c0c990db012a02449228473098a037426192f3022a04040a08061232218bc28584f50db609fc842853f08de46ec8cf872f1d22475c4e051918a46464401752f386920d141d8506b8986064c27a86dd01220254076904f08de026426a906b1fe604f405490d4a0d73fac1d58acf8a162af697983ce8e5f0624922904f08de11cc22b80990122025404184c321b6064c26a927704a20f6c0508a8d116622bc54080ed06b241ac0bb908902aa09fc06783ed01622af43de872e913f40a4827846f0132024404a84c321b6064c26a889f159e23e447d80ed1e764bd456483db06b23d2c699842d1e05265e3008400913f40a482784730132265c2b5889e932f436c97e489f9fe6184481480990df2227c12a88a3132d4a4e28b8582a4ef0264048809521b6094445988af14f603b479d4ff3a48a40a482784730132130c86d93011fe6) (ReplayFast.packedGroup 6 0x12341cf800f09a213341fd849106961a5c49d8b0b127e1b2249dc1c5073e24ec25d8af692770e7c0e2848d07f6124434b85d123791a5e26884cd1ff60f3c0bb843f215e2c2a248c3fb038a12341cf800f099a24ec248834715fa3fec34b8177127e1a4c24e4afd873e071424683fb1226133457e83e7097626fa57ec39f038a172424683fb1226133425d8b1a9277244c26884cd09762c2a1fdc1c5091a0e7c1fd893b08ea2bf437185d1093a05dc8dd83d495fb3fec1e78177015212741b786e10db2155c33d493b873e0fec3d8800f091a071430d84cd09220d1c57e893b0d2d2bf624681c50f62186c59283e715f924ee238893a964b1724266847116312bf6266847113790fee0078067073e12340e284cd06962bf421f83fb079e17243518b0190aa0f9c49b4afd89a2133458083cf0b922bf2580c4cd09a211d420290871542438c5808557175a2ed41498b9696031344266836f00b2422c57ecb0707ce26ba57bc3cf07aa1b8c8884913892a125c371911e838b134c266848d09a22b943d881c515ee186c2388af48abb049486441c5891a0e7c033800f0f6212ec26684d3097e1a4c48684d115ca115c36a84cb02c2429c24a844107f611c45788af5066a2b1c50092971f722a6c159813f148e07142ae85828e4712ec24a46c987f61a8a246d2eb08de1ec424684b5099e134458184c10c362c12246c46f091a0e7c600846f0f62134c26886c915d1089626984cf04491a5e1e78ffb087e0d940bb846d093912468f283ce88db1a5c34d8526873f134c268846d16020e6c1cf849115d2133457287b10d932c9430d8aea8923134426684d325d62b92236cb0107360e7c00787b109a61b24391846d164a2bf4248842b0d4a0d545ed44918d92134c580839b0e4611b44898b2d07420e7c00787b109962cbc61884910e2626a2391cb2d0d922c041cd83a1073e003c3d884d3099613344858af50cee1c8c2488b3198622cbe20c841d17aa46cc5ab449186921242391c4d3099a2c041cd86c915ea2cb433b890b07420d2400787b1099610ac20a8355179a124624883fb0e452cb61cf8067001e2bc43d846c9873e019c00787b115e2003c1a48b0107421334269839b08de242c3648655073e019c3d8861b15ee1a4c19a8ac7165a43e41fd8527165e403c2c54b2f8aee2692596c45709a60584266843f2282460c7f2904714024a5c54d4b298e0e1bb2592c7090d261afa580c39f091a11bc1cf8067001e1ec45808af096432fdc1b98bd69603133426787b116022c4430d8b13073e0d2422b8067066a2b4c3ce84cd099e24a436a81610e0e1afc36392ed05ca4b1c5274b01873e11c42464af1989e10ac217854797ae46845ad448d899e13442668aff091a2c0438984eb832e13d2246c4cf09a2151a1cfc4cf09a213341cf848d15fe13a427589ad9602151e1f389ac89d7133c26884d320022b8a246c4d309a2133425a839b15c90e7e1cf83a9075a123423784cf099a2c8405789b2873f11bc246854709d60e7c03e83a70f6210c420c8af1087e2fea578c17707a62bbe2e487e9899e13343ce44eb8f6213ac60647e78dce0f2c22a44eb891a134c26784cd09d62bb40b8843f07a61ebe2e4879d961e1a9e1f389b2873f12341cf8443087e0d243d884cf099613340bf807908de24a421884cb06e62d0c0619108873f1a9c24685470692019c00787b109a6133c26584cd083230d4237892915da1b241cf878d08aa010407c478d888e0f340bf46a78f6210643d8860f88622d3a246c54700ce003c3d8878d091a12241a484d30996133425a84bb0736242c57b84310832186c61a8c39169e2bd436486a70cee2eec8ef827d0c1e149a3c6c48d0912151c1a48067001e1ec426984cb099a0ea425a84bb07362f5c5e68bdb12162bdc20e86a70d92186c59f8bb715ea09f433b860f0e47477c29346c98aaa192429345478742151a2dbc7070bd915a61b98d7917f1151e3d884d3099e13341ce8aed08da1304112caef0c362bc2033c2250d9215a43d885470702019c5908bc50702176c29684cb16ea16c47fb86a70fd62edc820803f029e080404d81090202174a033c2250b6e15a43d885470702176c29684d3099a019c5d7865d03c215cc3f487af26111b2611285b70ad21ec41c08bd5082a2f348de8517173516de1c0800f06f60d545e04569870a0e041128bd08a8f08941c08bda87d70dec5e04353808e3faa112c00f06a9019e2a383ea801f1ec428580670a82003c62b837b070a2fe462491bd18722e1c2a08c57082a31441d783a91666302459a8c5b0f41003e2a0850f0a1a14a40078b8506a6311411283a90842313a1b1c70909dd0d4e2a0800f170a143c286852909a6134411283ab07522cc46278227006a10543528c3520421d143a687490f1a1ca481785b70b6a10bc27f83e716b602248d3800906c62fda112cc070b2a2dd43d0879d1fee1d3c39187eb044a2efc1a98c350ad2313c1db86a50d9210bc100820f16b62e8c82c90a7175515a61d7902116610d4e26784d10bea0fe420e80bb16b609f45d6400f8a520dec1c283530fce003c601841d020e2d1a007c5f50686133c268859516ea1e843ce87250e9e1c8c1fc841d001e000c3a0856925822f7c5bd47e78bb614a42858b2f16522d4c5ba85b11fee1a943f587e720860ebc59291bd1659)) (q (ReplayFast.packedGroup 6 0xbdc1758a0715763f4470f8267224a2a922e8c4cf099a1a9a2e6c367099e134438989ad06ce1c2427e8655073e003c317846f0c9913f61cf836709fa0d9c26784cd16221c343ce44fd89fa1b6c23780f1032e042c82c902489fb133c26884cd15fe1c3c581439f86ce003c30886030b9a0e7c38787090e2e174422b846f0db61b5426781610d9a13445828acb16061a5c27e84d1099e1b2456545d186ce0e7c38b87090e1e173400786030db6184436984cf02c21b3426885d1160a2b2c58192f5093e1a5c2ff86c9855e421454f4697899e134417282f705d6280c7e88ab68bff1abc86c8ada8ba30d9c1cf87130e1e003c300850f0a2e1b7436d84510b0605bc0bd84f11ff60ea42a3439f8b9a003c30083670db6133c26884cd15fe409426685cd099e0d9c00786d502c219cc2e8919f073d174633987070e2a1744569439f899e1334588800f0c02143c28b8b0f0b0615ac1cf8bd68ba32c4c588845724de2a9424682af140e2a0c13b880b15761e241758ada8b9b003c30083670dba1b641cd8225879e08947fd43a1831e1e321b3c3a109d60d9c26083a086cf0e846028366891b0abc3b44367801e123432a85cd0c5e0d9c26784cb09a246442e489ac8b9b0d9c007853f0a86142c8dd83ea8743123432a8367001e133c26884cd15fe17442e683a1140a17fc317854307360ec22ffc5ff0c02414a1d0c4d1099a2c2c26584b30742134426684cf15fe1b4c0b38161160e2c2c308839b2152244c55c860105e218bc3648543188d17361b384d1099a174458584cf15fe003c30886d302ce058434b85430a7e208c583849f073612f41da8a0501061b2417282f1157204942ae84050b991b2688d90268d2f127c2468655001e17441b384d1099a2c2c2678aff0c221b4c0b381610c5e17fc300839b097a12742ae8a0502ee2ae484582f1160e1a5c81345d1899e1334268836715fe003c25d84cf099a134457f8693073632cc30089128b9b1a7c16f448d891a13441b384cd0b9a2814607800f0c522c2c25986c90ba20bdc8478acc8ba30d9c2468c0f099a13442e68a05001e18a458584b30c221b4c0b381610d9a1abc40c873b0ba204da364c4d1099a003c3148b0b0c221b4c0b381610d9a0b94357869790321cec09b84d1099a174605789ae8b9b12341b380dd0b9a0c6418391268b9b063c26784cd09a22bfc08d84bd02a912366028367099e134424643a18b924644317853f0bcd0d9e0558366873f30d420d810716b50d9e1b385d51fc10d9e1b3839f1ff611bc577439f86920e7c2e88367001e0e842e68407087e00ac1e986a30a7e0faa347c53f0c5d17462e8836507a50fae590838107d517361b3846f001e0e7c26684cf125203c43f383d306ca0d9c222834909961bb42d185270a7e179c3ce439f87a2003c30084cb01e21f9c8c84367801e0e7c1b386e70b9a183e30090248b9b1b9c88e85cd001e390c30785431fd600647ec460f801e1a3c30786a286cf0e7c00784cb1ff60f4c8c8836507421a3c307834906cd1a3e26784cd183e24a21d0c3490a863fac00c8366873f3f84326800f073e1804373911d0b9a17441d085268c9b003c2a1860f8a7e151e2a38bd1070a2f5a2a3c38106fe3112226c38118ad0e7e373839f08990e862e484cd180a2c0208fc11f005d0716382867c80cf0e8425d83b0801f0714007806708930d54276406780ce003c2ab83550891019e0338da289db13b45e8837317dd13b61bc837f1781019e85580668797155c8dd439f8dc60f2c8c28450844b05dc1e6849c80cf071426784d1099a0e7c0338aff09da089422886db13660f9c2f68b0e89db019c0e2839f09d9089626784cd04491136227844d02f61b9c1e944ed899e13342688aff0dce4092112c4d101e22bfa033c4cf09a2019c112848da5d62c0a112c4d1099e13b40338b050c361ec2033c4ed073e0714033800f0f621234307822506ca151c2c18649832e461a307d2e90c8a45b2304d0ff066113b60e284918e121304277448d832e4ba42f886db0dba1c242298ff3044911260e28067188a0dfc5eb439f873e07143d884cf091a13bc3878448891b0e7c0e28c1f073e130424681c500ce003c3d884cb0dba1c3c2768713044a031c1e98ffb08060d942c18490891b07143d884cf02e24ba42f884498e261c2422483e7162a186c58b4449936e186c4dc439f89a6133c2668aed0156134c26784cd15da12347fd84d115fe0e7c224836512520d2c00787b109960e7429386090fd2183c588870d0dd9183e26784cd0996186c58987070c0912465788c45075210945eb448d899e133434b439f899a133c2698aed09a22bfc1a581c5073e0f4c3739134873f1334267892909a62bb42688aff038a003c0bd864d08a61b9c32483cf06cf0e7429341c589a6133c26884cd073e12340e28aff15da0d9c21f87af079d0d9e1cf848d09a6133c26681c515da24a42688aff1256019c00787b109960fec222836706ca1b247fd817702e202944d983e7161e183c248868f1651183e26984cf099a2bb449d860f1fd6011c0a984c71626186c588870d2001183e49f860f179924fe20c91729277133c2668929125643522a3cc35083210742a346c9899a071424684cf0d2f134c3d78aec8923133c2668a07162613242598b3115e10fee1e783d50dce05ec22a41c5838a) (ReplayFast.packedGroup 6 0x435a566c31b04652b265648d7715992cb62e492d696531eec0854b2584a228fa353c6890d4d0dc6896813f24960dc4123855f22152c866439132962f31ec6eb4adf9386095c56f422d83e208b258ac9bb15af095c56b4b11849a09445214b0b8632055a3fac99f12da092c4bf42a185421fd2249c48b09260eca568c48909912b0637a84b121692846315854493eb2b4450889f505ee2b02508c2e914212c1e52483df14a52c16300840696071b9c36e86808c4f4b349678dbd0a5636ea310c6210c4e149a18ac315206922b658185e311592c0e78f85e11e712c066f4865d1bd92bfe82f914295eb2bd47034afd831e03540854af595ea096c12c899e95eb270412b8adc95e34bf483c925b1b412bbe7e6909695db3a0c0578c908da734c42108d2a84131b4c661841919950026104800895d7069402a8347007e314a004c597184a00240f74ae38c8a11424ffc51d13fd2b6e187833295a72f741424ab9868e068c2b18ab90fd92b365648d6d03ae366a565c7070bdd2b260ee8ac8958f366c32d8d9e92bf258c157895e945728fc1578a2a958b08dc039822e957737b46d3828319c52ae69418526956f06548ab8332954b03c4322847108a12a7e050845f213244f479d4a9b87c643ac6424a9987c6456a527c18b238d282e19386390fc528160778fec94070b9410b923e9403122494d49ff83ea40ca4dcc57b20d526de28b850f0b0526ce0f2902d210e16224d8c601135f122420349ad837a091a49fc647208d24ee1379086826f043c1788136925324a44b7825d148924a612c825b13410e661078537039e17841cc49138912466a411c6bd0771206e87d90c69017145c287858890030264929463d896243a40878b8d22f918ee17e908e845b0c1411644618eea12c4344810f21be0bc48cc9193103a118431d863d10291fa608782c485a30b4413d47e7860a43b23e3c08317111eee020930e8d5718642d686aa8f6305d416f47af8e22423a364c5370d911e9e96592d28f3b02ec981478d8a6206aa3b5ced71da20dec767471787b216fc3d3470f8af215fc29346d58a7a14c474546d3881a109466246cd9d0e3acc20d8d0a8d9300d4113920a8d4f0bac94582c6889b113478346978a2a14342c14665834a26c2326c7130b961bb2307c5812421173613882a48ad317142f441b78a6e476c8f041b5836e1d1400587510369151e33a909a847f08fc6ae8f3308363e9a11fc23f084e104479541c58c52071227ec4d509b62692278c5ed134913be33a847489db13b426a84db134a3072109c4d909b6084a276c6eb0dbe17b2265c5d7134911f633a90f8889b3d7c20c8f52889711f40d64449815645021f5c4b1030e401a1cfc4a70ff10a76254911282d31f1c3dd41678506042a0a5c1872141003e26884cf09a6059c0a58169261a052c0b4846f001d089613f901c801f052c25a816902ce003c975912309a2134c56284570daa2ba40cb917f028213d457589ff0db60bdc24684b315322ef40778dc28427155c1b441698296003c109829d096a08942a184f109de05b438791b902d10a7600782130a86052c0b384d3099e1344571829d0982065c2f892e90db6183c317429da5ea052a112c709096e13ba0b4c4990db213ba08fc123023d058601f8c588297059c0a58225001e368c28b81610d2e26920b0c1670296058426684d31b46145c96b84d115ca084c2228225099e2bb400784cb02d218bc34986ec82d3059c0b084cd09a6084c268847115c90586112835482970894224800f233e134c2668167001e052c1cf822509a22b94238862f066a2b1c57a8457099e2bb430886d502c205a436683eb0ace198c400876b08963ee41728a01024a412c6fd8267053a2a6a225c16709a6133c2668aed044a24342688ae5055e0acc54d8a470ca2019c913439f8c0217f431190f88427059c2a38d7909d9052e0b384d3099e133457684bd02ce134c26784cd15da08940a5835302363fac02482128297052c1dd4213831e054a0a5c16709a6133404c8a79073e0ec410d84d1099a134c572890b099e2bb44868091012a03e404c84cb0296460c1fe821316fe112c5b44213812a024484492e28297134c2668a7920762dfc5b48b6504262d9c0a5844b885a2ce21cfc16717b615a42264367a2361aba112c00f0a7e150c28581671b460faa0b3c6650c9a0d9c35385cd09fa0e7c36e86d9001e1334852839b21a21adc1e78ffb044a18bc34b844b02ee05c4388816716360f9c4df4167899a17341b386ad0db2003c30886d302ce058436686c901a20a04141881b05be27ca364c66502151ab650583e712ad1a9e33284fd06ce1b7436c800f07363fec112817102f6472408546978e1a1c1c317466589fa0e7c1b386dd0db2003c33990a507361adc1e78225189618ba2e6cc0509fb173427e45d183ca162a27ec4cd099e0d9c27e85d10db6199455286a715a60acc83b8a4e8ccb133426784fd0ba20abc3538ad28ba317341b384cf099a17443328b130e0e1784587466589fa1994405878910021dac2e683670db2133c0b08169099a1a9c569869715b51a9e1b384cf099a1c543ce45d189fa19942e68367001e184436984cf02d21b3426686a70ba22c3a353c7070e2a2c4c3538ad28ccb003c30886d50d9a199c1c286648d4f1b6440088030ed61ff4356869785ca))) (q (q (ReplayFast.packedGroup 6 0x23b4423861721fa23dc1ef818b10da093419e90e70dde240450d84e48e5b119436588ed06961c34849856721022a94478424d90da1b2c47688470c2e43f447b83df0142228c043824d0c161cb447e424d908e09344454617908e185c4e04a2b8d9623b43f6886d11f6211c19d819f85e2043c34483250de616fc1f080a109a612cc09b90bd06ce1cdc2d6819e8c2f1ddc47d825511461b2c47685bf07c20284269833b068a0d241d883b5093e12d426184c1010623cc436890102221a1c3798a2b0b5a4a544688325026e0bc439b8367033f1dd43d187df0c2e437c8598be50a9e067a515c8fb0de6095445190bd0fd9270642389c111ed286e3e887390ff712c41a283490ff60ed24e0c8fb0dfe062c36588ed07c202841a2834907620ed424f89bf81063fa2070c0e125551fee04181370fdb4a5446840db832e036a3dcc2f123251dde0c1814110d91c8e1a4834b0d261c8a3abc4bd06211b2e2ea875688bf0d64863845f0d951d5e1a38349079d19361a2834b1f463cbc20c8fb688fb1c1c36286e30d8e43d42f48347069611f22f2c099077111262e483ce87431b8487c4311823644ba150c0ab07a9078e0c780dd02a9050e28585170aea15a207dc68720d21bc430d87c51b95036606c8154806301549158031165a023c0a183a101f61c343768311137e05c40328041153503ee0f183a101f600c45968abf0286023c915805500ca00fc1508171032a065c0c781091ffa1fb4188901d0dda1c1c22485e5064248fa2f2c2cf247d11260f48a2512ba286451089c7144e11ac1f282f70ef6369c1678a168743157c59c8da306cb1fb489642a180622cb49158143074244b404780ab0fda0d9455f805500ca00540788e1d0a1a07fc15082a8874348ac0188b2d028601541b691410a16145428b92450d060154032804100622cb455f862f06e349cc14741e381f600c45968143011e48ac02a81e3225a26fc1b6809d02ee05c403285150abe00fc02092450d0611240e183a106e235fc10c864d14561ee44af43a18bca28645138a2514360e8451045e5842e086432685e5164a25a2326cb1112d917963dc89650ff6258a224c71325090e8623587fb0bca0b940a889c683c71fb40a19141011e471489340fb811e1ddc0188b2d22820e840f1922b0fda2ce40a183110dda1c341ab864d0dde1c5422480fb0e0e1d5c89381db0fea1de464e898112ea25ec4a7846b0bc91de60c7914e83c700c4596922b0eee1fb459c814306221bb43868779204600c4596877722821de491587ed1672050c18886ed0e1a449c377864d011e2afc07d83a103660d5c8ca875724d6078a3abc24d04ae29d44e08a7083c7159c3fa8ac112ea25ec23582b321061d5c0f14ac1a47e0b3c15443118fda2ce45968abf0b4a2cb455f8311011d2afe40f844904890c463f680fb062207fc16c82a89573276c12b894e874300fc978414380622cb42f68055245600c459687770892023c3f68b3900ca010c01f80fb2186450486d8779101608dc7fd80170e0e1c4c84583bb080e13240a183a108a12ade232846914a91e4617592ac8ef317ac0184777806244b46bc85ea8c7b437c3bb9274811f438c896921c8063023c0188557237635e4896902d20ae4b94188850d238a07fa188c01525e1023e0188d7920ae44b481685572376162c80e827115d6099c8e281e9040208dc92992a905ca0c3c2388aa5209e0fb40478311125218f44b0894d12d21cce1f1877a8c7b097451889cd147e0f943bd431192d628cc52989d10622296a047d05703d2023c56f8b1520ae07a431e825712b2263c2588689021e437c3bc8797215612144da463d933a2ac44fd8311a18a18f2047c25904b624a44c6895513362b042f0877a80630154047912d20ae158c3f68a0516724214032803f008600c417c81f515721ccc11b403180aa023c89680ab21c61fb459c905700ca010c0208031002a421413891c505220ef43c88329032a2adc56d83330f6a10fc0ff903b062209fc2c78627024e11dc3d382b50ede1dcc7fb874b072206bc6d98dd108363372047d22b00aa48741b6914118aa14544df824302ee05c40518371157e2b6c0478332957f0be40f8907500822a6c00b85170a1609ec142828b063618ba54dc0f108e2042a0a1c017002a050c0934a9984ba28fa4dfd12d18aa091a3c8cac92282415c0f490e30fda03ec59c8449034648ac02a8357068e2d0c22b810708e211bc084843f210a05fc13382a1021a032403d802f008626fc57a8abf021a096412d856d131a266c54d8a99030e1e444aa877502360b343468998957f419c58a89c1133a0acc2b88d0f1d16106c75b49c183162be24dfc26708de11c422b882706660cd437782e5137e270455f8b191636186c13f85711b7d2afe55f82c50ef21e648bb4abf83162afc57cc3e5165d27064dd89c1131e270c16286890c3612b47ef49bf84ce096c57c89bd137e09fc2b7861b1b7d2be617283e315321e443ca87750faa0b1457c84ad13252d3e0c58b2e96872b2487187ed01f601540328b43008240e25a1cac921c61fb407d8b3908a2450482b856305f242140fa8fff16862d1c2348af4968f18ac33f4b43a0620afa185c30b1c2d2cfe8ba923e9673157c32891ba966b1bfc2b5846b21ad2cce78e8f950862351a598cd4f08363e32597c46b0ae2) (ReplayFast.packedGroup 6 0x2e5443946b187f218dc498459b8c62447448e81c50e4618dc1f7893087ef16642cd8595093e1484288851f0a321fcc3f187fd0f321ac484183f70d761304454831b1de91aee2f8894087ef0fdc4a088610e2609744a443f78d763bd21a8c32f01c10d0626884cf07f1000e1938323056900061a583451e4a00041f986cd1b72066c1a48f1506760d1c79980fd0a6e16542278e8711161f743a2873e80031b341a28db903360d2c79283491e2a0d1c783833b1e6614dc2ca800306a2000407e844f11160fdc3a087b70e4a0fe41ac834087ef17d42fd83f686a30d146dc8f330a6e1b3419d834706923c541a58f2503621d1407e844f11160d4442385f507ef399c1408f348007165429b800d00060fdc0d883510e8a0d6c7fb83408d9b0d143668f32914731bc1f3884e8d9b13941a28db924a20d2478a85210a2214dc2ca81b10e9240bc36691ed0c5d1b361a283491e2a0d2c7928db924a2139419d824d11160d442fd8e6704fe1b343e38ed491170d141a38f0706b60d7c365890490cb26cc70a473f83b606aa1a8c19b0a6e16548b781b0869f0d14432834f1b720d2c1a28f25068e3c1c00d802300ca073420a84171e6a34a47eb82811cce1cfc2988f3103ca38541a882930eaa1d9c3ce473f86960d1479280230036019420a8f35082e34a41408e6701763f5c0e6873f00020d2c1a28f2506923c5423c83471e0e17ec0d587451fee1ecc1fc835907251cfe011801b068a0d1c7838065039a06b43a2875106a238540f2873f0a920a04733884783360d2c1a28f2506923c5419d85fb0fba16547994351809a15440dd82930502399a1a7c01b004601940e68865068a0d1c1a59055082610ac216834f06a23d4c7d48d51108e06b41bb87451f4a1d440f28e23009a15440dd8293050239d2436cdc506e6375a432c345068e3cbc7ac83731f1d211e1a58eb28ff70d241a58f73083635023f6c25d01c11f5637a8d7c8f8f0cac0704505843614123d8c26f054e0a9437087b08c1f191c30747318a7a06b2396c7c701c118ee1a2834906963c5420c8f728bdf154495344e5868a0d2c7098f351abe106c7d440b183161c0c1f284e70faa1cc43e988050d96172c30584e50bde424c2b39281122a18ec0508083016118ee954894a8bdf1b2c1a3834b0db61c1c48c845f124e1154080911c89cb172c30586cb03161c0c27387d50e6218ec058808309ca159c2f486db0e0e41dc46744e58e06139c3e98793068e0d2c1c384e5122a232c840915f1245139638184e70fa6201426e8347069617bc8af88cf09ca43e488e463b8b961b2c04e80a1135a23022f7c5ef2552249a2f7c35925522462272c7030c621b84331861115510c5e0c5870307ca139c3e988050f260c5a255d10d06790c5e87381c3068e0d2c48c85cb0c16252c18b856725024204224c8cf22be249a18bc5cb0c16252c1a283470bde1b6c83b8e91055e233a10ac215218903ee25580fa85c303c4272424f8962061c37a845920d2440427141c3868e0d2422440e181c21cb418b824f0e2a172c014851f253218ec17081c2849f093c8a9887b15b6095443242e182e20b8218bc31701c11c460418136862f2b6c18b44e5868e0d2c237844e862f04a4014801b01364962181c8c522be2472127c24f10ae0c5c18184c310610c0e014801b0252026c41c901905fa00a428f8302862f093c96d8856849f093c8ca885a860707fc640424fa2a620c40c386cb1096127c37f83dd09ca1f3c3e887c50ffa093c42e87110bca20e418b884106060b94847430386960d242ae88532296218418187ae862f1bfc24f834b05da0c5c43084bb10a61fe4552884e862f16bc8c9424f8dfe127c8a98831030e1b2c42583dd09ca1e642df84d3068e0d2c3f68841064a093c41c83170fc618e431b8461907a457c427431786920d2c34286890d1a2184429870b062e457424e424f8fda210419286ff093e454c41881870d96212c1ee84e50fa21ff439c87990f9e16fc269833b049e20cc45a883d08c218e443087e309761a3442947ed8dfe127c8a98831030e1b2c42583dd09ca1e642df84d305fe20e43f6824f106622d4505883c8fdb0d2c1a4855d10a61a1c19a88608eef1bec23584de8e7f0d141a58fb31f4a104c798472d81c2454c396472f8e5e24f437f89448e5f1be437d89388e5b0384014801b0e5e2b6c04d45e58e224a62252c86922be21ca170c1ff0489087686290e881c30d141a480e10772087437180e105c221b442385cb11f6095445184a511ee43944808083030628aa252c34b06921254479818311f61b2c47683e101421bfc25289bf0e5d0b861a4821d01c2172c47d884704aa228c1a285e481c308742e588fb108e095445186e30dce1b2c47680a109a60d1c1a5849f0e5a23dc0c590130f9e1f6c3e2877710da12f417088f311a20c9408987f901c21cfa3bbc6cb11da08742e588fb108e0f84050849f0e5a23dc0c586ff04aa228c3bb8901137e4aa23bbc847093e08742e588fb0e5a23dc80987d10e72062c12a87fb11451cb647d825511461b2c476833b0eee130c260886d12024964041819f0fd9185e078844e849b191488e421da5e6127c36588ed108e185c87e88f707be062c050824d098e12f448088f30dea45ec34387d30f263fa4041872d11fa4ab4172821d046e228a126c49f0d96)) (q (ReplayFast.packedGroup 6 0x1f3c40287df250216ec5af426d894206d405884a50fa21ce41a2834905e5085605881b5068e0d2c3978215127224bc0ae84a11242457c464826d09be1f4c40280e10c7206d415787d70cce0b9c174861111660c7c43d426d868e0d241a583fb07ad085610a80e104ba214a10ac3250d1a085436584cf0e5e02c4136872f01620d1457384f90ad60adc20c8f1e84db133c15383030fc61e5c14e826d25e50e4e1f7909e842b1cbc3f6821485e71cb41da42158d1a133c19280b1068e0d241a5815d0942213c1c98639042a1f7c3e7877707ba0fec42542158b7e1b2c42540b18a0e149449e81b506920d2c2eb80b10aba1c8c472894b0dea0bcc25e887d030e4194178810f0f9e3f746be8775042a437a179c525127a02c4391894b095a1484288862f06960d240da8347092a0e8432640b1868a0d241d8893109ca131c43e80e10d421484288851f0a32217431d82f311562174292893d036a095c05888948c77149449e8703036a1484288851f0a3245ac1288083255222aa2a7c3bf0a9d139629285210a2218bc27284c88beb0d141a58f1b08623e32272c1b501ba13942928347069643e42cec6db0679166e6a784191a49149697984c1096a24c41708525124515ce20c83731a9d153e1a283471a7a106469045258a0e1484288862f038624541a2834706960fbc292854d06b23d5c2188f048a9b0d1c1a4834b1a7e35141df8d348a4b141c3898197020e17c2283c85d0fda251227dc57105622f621ebc3d707c6244227cc90d07b224e2252c6fb18250e3e1a3834b0c6e0e3a224c44909030f8c4a44461860a09bc142444987ae070c48c43f78c72230a15bc303056e06d4153856b186d0c0e1a3834b0c6e18e418143f5860e44aa1f8c2f120f90e561a3834b1182457c4824393868e0d2c23043918df606d41a3834b0cce2df41c7c63908910d7e1a3834b0c6e18e4252429781322c2a0dac1b508b60a5a1adc4111e4d0d462058d26869f21e45c488de868305d4085430b870a3c2a15bc32301c10a9e2df86cb12190a5e232891d08d24bac491426d898e21e2125c5210a22147c28c887911be22a40c780dd0615082634a87050c521b020dac45701cd06ce46c855d123504460c281110269039e1a3834b0c2d02e60bc86ec8007000c1a280b91d0d000e00181b30001022629e80e680070384001824b04ce000412981b50112082413681e5052d0826001834b1bc21e743b28771057106d61a3834b036a37841048dc4836b14f401e81b501cd02261a58d751c4614f43ce84f901cd000e00080e104a220cc149824b000600041a58253065602240f28e271c46383420d828319e902261a3808904db000410080290a3e0d2c29e820301ce1d143a387630e3e0a9c7d28e57017617ec13642a780020804014851f068e0d2c1bb85731ea6390428080bb04db07fc15e826c84970004100802906760d141a3834b1e0e3c946dc80bb0bf6092c15382910526385429281e501c23cc410182530a9214c471d85730f5a1f92153c345049636e41a58f25068e3c1c13380010f3a1d943cf871f0ee217bc15b8e15052e079479885490a62094c2b94297912a421c442424b868a076c6dc40038002000c0d9c24b01c1000e001861104ce0d2c44a867f03660a5c15384191c450a9e288851913650a5e28883450a3221920d9c26703660a4c4428647054d000e0018345068e0d2c0e682971e0e3c9479881e51c2a0a4c104c2090f390a5e0018539083207341a3834b1ea637847d2803d03ca06bc711874505261d442f74003868a0d1c1a580031ea60ddc79240038832000a11fc345068e3afa104c7650f3e17ba001c345068e3c1c1bd8f1c8003000400180b9868e406a04fd1f506e60e047ad40899b8a0ddc6f440038f8e022400180010696027c77785f50bf63bdc731841b0502347204fc001068e0d2c04f8f5306e63e1204fc345068e0d2c2fa841b013e0dcc14b844c813f3e541418d46811300041a48ee30c761fec1418f7880071f1c0018001017214f401e86a1000202241a38f5d06e63e4a044c001243e1fbc04f874f03b606b2001c00306a21f1c000834f06760d1c11f819b0a7a00f40ed81ad0e8a1d347fb87dd0e5202241048edd06e63b92104c345068e0d2c10483731ea6113420d8297850634da104c29706ee0d6c2a6835f0a9e0d2c1c88477099e08240a784c91f0a305497582e1083211fc61b892284130d2c661820908360a0c6344297868e3d22044c001069e127c1a3834b00d602340448397072a060c1ed80ad02220d6c2e083c91ea61e9420d86a8847f000405cc34710d9027e1a58de10836106455d40038b2a37ac2ca800306963e9a001c09f017202ec006800103b6106c01e84fb035a1d2c3b980030e8a3fdc2ce859506a21f1c1a7849f06920d2c1f883f50726134c070832d047e0fdc318911d1236157439188d90d4e249a11fc347069605bc0cb818f089e213c48e887307ca3fe204fc595068a0d2c04f8103047d027e000803d09f6076c0d687450f6610641a7874b0ee60d04070832d0836000c1a887c70a4214441fb8631223a166c04f82b90caa18dc31788c322ae3bda04fc7b306821654283833b0c7e0a5c1fc892709020e3c8c080111032027c427459b869e127c260859b09c61f4439c8631223a1d143d9834f098e1c8c0e286b107de) (ReplayFast.packedGroup 6 0x1bc426986af10221f7c170831685eb0d1c7a8429d8162186c37880e5027206d41a4834b11be0c0c2ae892b0d0e1abc40b88051506038415782b3118a223c13781bd20d9092e14e80e502721484288851f0a32038417b82f510f222a404c824a853b038417082f70162186c0e182f30a4214443178345068e0d2c7918f511f1a106c2b9835901ba21ca072c0e505390c5e09c80b10c6218dc46c831184de4212186c2fd0665039605886fb09ba070c26982f3027206d41a2834706920d2c30d861d0c2a23a41c7855d126a128418887d30f321ef4186838d01ca233c1938317083211fc78183c30fc50c5e1a58349027223a42ae81c305e61484288862f1f0e17d426480dd0a9903961a5834911d2157449a81b506760d1c8af826f124e0fbc7a3843b1cda0d84072874283871b2c0e182f3027202c40da83490696246446a890d0aba12b418889090fa61f3c3de88050f8a0c5c1ca8637063f0fbc0b1c43b02c6405a18bc1b50c722a0c15780e0853b0bcc29085110c5e06d41a2834b1e463e347ca841b020e166a0e1c2f30a42144431781b5068a0d1c18b81c315ce380c8fa8107053a131218bc2f30a421444317813901620d241a5891911aa186c2ae8f8d12120fbc170890485e71484288862f05e60d3c18f8373083606d41a2834706960c5c226431f85e60d1c1a785210a2218bc18f434f85e61484288862f036a0d141a3834b083210c41b9844d020e34d218fc34b06e63d5a18bc1071a790bce17992f3097a4bcc17983170a42144431780b1068a0d1c1a5831f0c3624d42618941069e3c141df8919038612021a7c61b068e0d241a5841d07de249c1fd80dd0a9e246218fc5210a2218bc1a2834b1e5a0bcc9798349068e40f41a783ef09860c7c0e1890d07ca212a18fc31f07ae243218fc34706920d2c1fd884f063e24721a7c34706920d2c48484c303860fec4958853063f0fa463742f3862e1484288862f01620d141a3834906960bcc18f834f06be186c440928909523c9c78483ef077e249c1fd891886bf0d141a58f371e5a11e443b84b325110d3e29085110c5e04e4058834511d2237430d84a71e6d0c7e29085110c5e04e40588345068e0d241a5855d15ee23a446a861b20790bce18b85210a2218bc0588345068e0d2c1798f2d1e0a186c1df8919038621841f3894885e71484288862f02720d141a3834906960bcc81e831f0992157446a88df038621041f488e2863f0d1429085110c5e0bcc1a48347207a12d4170834f07de24240e1831f10a50d3e1a28349068e40f448281c311450c7e1f38c6e85e704e405883490696186c474855d126a13241f782f2862f1484288862f027202c41a2834906960c7c7898f190c36105420e88e9062e348c2ae893507de249c06e82e109910c7e1a3834906960c7c20c83731e810c7e29085110c5e0d1c1a483731e890c5e1a2834906963c5c7ba84191efd0c4637d84de861b0d141a4834b1e2210647b442cb86923dc210ac695061a38920bac639055e199a0aec13906120c6c44d4139827205040ba413982ea04e42908511042a18bc0ae80b10c360b8443983470d9621bc41883db06b23d420bac175027202c40ae82cb10f105d60ae831706220c7c49584a702e90c7e05882cb02b90c5e24f84bd016205740ba82cb81c20ade344818d0f2105d60ae80b10c361a242908511042a18bc1a28347060624ac26781130596121485882b71272070c486817507863c3c20d80dd1a7905d63788689064a1f7c0ba42b78c361bc415b42cb8de21f140bac811248603820b4c39302d20e7a0aec139042a02c41a3834b110205d48af8927028225040ae8757126905d610a813911020d3c18b8215119e04e4440817501620e3c19284cd0df60d7c49a811309420b2c3e787c50fbe121c242831f07e6166425082cb0fa62014416833b068a0d1c2e083c301c20b9c15783910c3a106438e8f0c862f085409c88810eae0c5a1afc21502721d5c4404317842a04e44408317069f05044a04317842a24d446780b109420b2c3ed878901c20abc3c542cb8df606d422484de82eb0d241a586850d1a480449a413981c202c410a8139062e25040c381b50df60a9c27187cf0fb61e24165868506920d2c3468935093a05d40b687d10e720d1c174878b20fe0abc06888cf0216457c23a42cb8eea043c07082e90f160abc16582b3119e07a48878896862f02c410a8139069e0c5c37e80e0869f0d241a586850d1a49fc49a4317842a04e418b831f8d96246218bc21502720c5c87e8948862f134c0588325042a04e4153838f0b7e1f8c3cb92f3096a24d43fc82f385c2249a09cc139054f127c97941398a42144410a862f016204e4178861b0de21a2435788110eea45f4133828a841b026c1da41398a42144410a862f0d1202c437882f10c36475c35788190e76034409c81b5020e00041068dec842b1c8c10a429d883a17d210ac21504db0d141a484c10761085610a826d12561a8407081b510a60c5c12b888c84db0854058826d06061a342678707057a0c941a2834907620ed424f84c70106038437e834f0e6e42e43ef426d857a00a428f83450692128413684c7077202640ff829d063a11f214ec1b5000239546f3820f1f6909b625080b102ba1a342678707064a06d41a3834b04da0d7c439915f10d2038437d90830fa6))))) (q (q (q (ReplayFast.packedGroup 6 0xe7e29f92dc800b083c0024395807a1cc21c9c70325390b4606482d0872314c45b040f381e617320d9c0730365003e0078b4a871f003c5e4438d801e30821b0c00f18350d7e0078b92869f003c5d4434b801e2e7a1a4c00f16e50d1e0078b26868b003c611433b801e2ffa19bc00f18210bce0078c2885cf003c5f342c3801e305a160c0010042422214dc6f51fb90a6637b9242852b485461d40058a6e00120cfc4291bc5064632089a282d71bf49404169877612f41d340a1801e2ee2015c16f066d009e078875c80430084013816b05360f7c19d8858804f008401381a7034606948cb881f04821b9c2dd86dd0dc6216404e817702e2381417183390dfe210c0158253106900ae421818d107e20ec266802b01420c6c42f8169063220ba0b4c689031a0c9c266810f21d212c43e78c950eea1c6c14a82c881430c9c0d381a3034a398471a82991c1500ae17282f3033d009e05082e7034606948cb82410dba05c40158887066e009c0d2801903220c3c04d8c81110500ae05091970dce381436e802b104e22f2015c021014205a416081a5034609040bd91970dc61bac36e881f0056144c90b8d79113e117c3ae88ee8583465c0d281a3048205c48aa4169a32e06940d1824102e21b74015833911d5028601082e70582097415e8329034a0a6c19d889101420b941178168814302840c5802b034606948cb82410dce16ec371817702f6381446382c3055e485c4a18d790eba117c48f42c38e060c8c3c58c951fc61e1c24f84570f560f241e383570716114c24d891f125a18fc074847a858309740d381a3034a465c40f82410dc64a3c470429b8056068c0d2881f121d0086010833b126e068c0d291970482215436e817104ba0ce447a429985820b0c14c829b10490cee0d181a5103d0b9e0d181a5103e00ac173833b02d621641ef890e8677144c28d81cd0346161c6b942e7804224dc12d885482d7008401582e702d62152173c02100560fa41f0890a833f210c41f82e9105d05ae1ee884882d322bc47c82e711c1044e25487f8805702ac2ea8664804305048cb86dd034a068c120817109ea465c0d1912d034a207c12081710dce38140d381770dc60b8c0bd86dd0b76148c0158021004e006424f85f108ae42dc25a840706760d1c1a583450106026c100822f05ca044c49288d7105221c40b4891e8227465c0d181a5103e09043738e05034e05dc37182e30b76044c46d834910d5044e10084d3232e068c0d2881f048202743738e050b760c94089887f128e23344998183021e05ac31f80e90d1a177c4124113a32e1b9c70281a3034a207c089882b10ea24b40b4c183033d044e3fc816902261f2c433873d23190d2e42f883b107e21440b4884c868f245c45f890311a605a44834345868a0d1c433886b10ea05a443f4347868e236c1a4c8bb11c2239c193863f0de636ba0b5c25d02d64b6c47f416b821e0c940c184d30d121bcc3dc881910221eac0b587df086e2f921a3c1a51902261c45388b9113205a631f8168868b0694640898711490cee373923c862f3ebc6514303a2ca36b217ac6930d850bce0d2809904690b860d381a5061241ca165c6e10db60bf48ae82de854f1bec6f8429d86320a3a136c55903ca4142126c43f21c5092e33686730dd908fe8718b39208d0836216841b1d6906d6321856482bb010c032413980021a6434e92b681c312a425984af162500a66518ee7025a346200dc187030a060c4cd4003800205ec05280a916510006070801b036a057400080030052097423988568037038426e8139036a0574000801b00520d141a38fe305ca3a4433a81c3820e0a3a0aec00304a6038209cc00307c60f9c42b400380360d1c1a280031d2100b63869092800700a4001867500360d141a581070f4d000e09c815d003600a40da8521005a0d241a5824d000609ec2ae81c31d6616046374003805219540da80030036397a0e1c1b5003608fa0d9c22b05a90576070815d036604e20aec029127e0d1c1a5915f003606d428883450a3205740e18ebf03ca161a0e1c01b00520d141a3834b020e31bc3d38e931d0a19d41bb8eb682bb00a41a4834b0aba238c073893902ba0b9417582e9129233cc43d415d803606d41a383491fc61f5c1eb849f15ed039e239904e804718fc1c9401b81c2006c01180650052039c97f8029036a070c10084730001039e365832f065a00a41a581b3134a039c3f68911154a3f2c0ae40e78d96269401481b50696212c42b885b154a3f2c642884f01ce20f20e1c1c31072094c42d41c38fda094445941b3a5fe00a20aec1b5119224e440d892081cf440c863406d9fee01b2072c7710e8d02c632382aa805300a405883450692131c1d8402981ca06d4014801b01ce11d4000820101363322073c029068a006c1a4820d02ba04e4058872301cd04e6011801b00c9039e57380e7005a00a409c81e7045e042411c81f1024e1ed20aec347069603c42ce8454827308040ae80b081cb09b4058c0b106960d2409c88e90aba24d4072892707de070c179834706b23d1a072c0b101ca0b844a040b1854e092c29085110c5e0bcc058861b053a309c16581c305ea0f0c37884d305c206cc34386af060620443ef863707ed06ce0e1813906b20d241a581b286070a7429085110c5e0bcc058861b184e0b2c0e182f50786) (q (ReplayFast.packedGroup 6 0x1b6433d4203828a0814181405b80e6016c88c4145828a086c10b82031c6e08646538201043e1c748ce8ed88e3b44b46bc8ee106e63baa10fc073004208e411d803f027b014c09e4145828a44b410b821b1dfa3bac2f5837b070a26947708ef508de023a0a2c21704363bf41018e370432329c11c823b028a3b64775837b1dc245041d58ffa828b0e04775413da286063c1fd405b80e604f40a2805b0869036601f817101b20b02102c205043e36221dfcca1193e0efc651471b821204040be470f89f605f2379c0c1005d1bb60278f648dd30084374809a8dd709d4278802e8dd303b481b46e594062cfa354c97512e20abc4bf46a78d521a9a36fd15918f91b3689a8a7e8d97024c1db807f04611b0e0ed918e8d7708ac14746b1a36e0a2a354d25507b629e2353d1fd12f51a8e29d92328d3347048f0415b8432056a282d1e107ef2ecc1fb415b815e00d40ad8698889f178428240f981f2113a34cc0352405135603e807909a91a364b2835912cd1a1649f85890aaa411a09cc13902fd1a0e1d184968ccf048408e802e85130a241ed83e5148d19967a691f48c9b03bc0be4641a4364a6a31dc6fb169d18860c787b500c613ea30ec0d701be0b02015c26f05fa00aa30ad061076918260fc812121c20912279c709098213ca303c4b302f118160cb80f12545092616082488bf71914238867c8beb17d42fd8d570856349a2fdc413082a34c22fad25f1ac917c603d817c8ba71a2417883ea85c74a4c317401180220b8a02ec01100b9153e008854e8a9b00442a6455b8022156a125c01104950fee00883fa8b7300443bc4001802200022c3c0110b7113f6008889e81ab004406a44f18022174a276c0110c09136e008919089b3004483a44d780224c0226ac0112011128e00891de88ff0044341447b8022181a224c011229d10d6008847e818f00440634409802211ea1b3c0111d8104f6008813c82b300440ac434380221122109c01120050676008900a817b004405e417f80221bb20bec01102fd05e6378920e82e7043c344836681a70614174860920fd02de008805d06d9004600880d302e602dc00884db1af20dcc1bf810717e105ce0088173016e136c5a48d7906e62d120b9c011016e136426d837307020dfc90e8bf116ba17c42188bfc816f05e40b980b709b6136490e80110dbe1ba45a48b5d06ee41c433d922108362fb20bcc01102e62d3405b85f1086230aa0b9c107016f3064008837504262d741c180118dd61b7c2f684fd002205cc60c4011816e004436f84d509b21ba423a919d0cf505ce05b8173233a2d720b9d22b06fa2fa20b3c3e9148d01b60368744816f2f2c37586df09aa136c27840698a2e143c2c3401182fa135426c817309b648848cf8bcf00222c8c2fa8bc700d235e45e1816708ae10d40858bcb077e2b9405b846715d1059e034919f0be22f4a034d19f16ba48ac5b78bc2802348848cf8bcf02fa135426c86e909b600445e980691682128c6bc8bc3086a0a041548ba7176209b45c7829308ca2a8205bc16709da135426b8629244901a68cf801117322f4a008d19f00d217c42518033002101a6035806902f10046910919f179e02dc9158bc30be210240268bb116ba06741a180110e8a0e445b540d396b22d72006c08d001a034a2fac167075a13b22c2c50f0b09084e1098be889df083c8f7440b85261e72201c5590b0d05e65e392311739059e0bc84d509b2100c20b840b02ce17d4277854323422d522fac17902ce150c2018417166d059e2018413082e1b940b386df093e1b140bc82831681100e37281670dbe127c36281792442100c5e7842d05062d42201d19f02f31b7c372849f0d7e059e0b384d509ae03840bc84a1094e283a0bcc4d709aa038450484ad140d059e2fa817902fa05cc0b380dd02f217d413f9221025217c45ae8b490812100c2fd853103a612e22fdc41716f117d606e85f5085e105c2168c3f246a2f822facb63082a10ac5a892351681100e26c84d70166100c5b845f18cea41c20bcc49f02f2078a2efc01d00c910f631f9129059610f42fd87531edd17362e0867c8b8b11f429242cb8c7e427a015c2cb25220aa436c802a8b8318ac31184368b7735647e48d2a80bb017462642df824a1a7c8c1840505bd02a6054802e8b37062c9564599861207dc8fd843685c70b8c11c817e8ae701540ae456987c249722aec6df0dba05fc82f80ec8ab710dc0ac85828a9f15640d1853f0ce2400c8c885a5086d15362ad89a68003000457e4527800218820a1c0010285149600091308a430004561451f800226e228dc00113fd146600087ba8a230004387416180020582236c00108d9141e0008568823f000408f41938002064a27dc00121ed13e600092ec89eb000483540d580020352272c0012195137e00092b6899b000496144c3800246fa252c0012451126e0008a9681ef000407b41158002045224ac0010d45121e0009116890b00048c5448180023f9a23fc0010eb111f6000902a88f70004884445f8002203a229c0010b89113600090328893000476140ed800203b207cc00101f100be000802e886f000429343d787ae320a1fdc00120be22dc8a143f78d4a16d21f9c23b04624aea1eec219043632b21ebc219043633420b4c16907690a6e0c3829a8793061c3ea43c38c7213ea1d0c03d15a9) (ReplayFast.packedGroup 6 0x149a3a9ca3114520abc51a473d955e0bdc1748a368a4f27544e589cc85b709d416d4143a0c61cf483d85f4827b160490b8707227e050c09e81590a4d0a6e178829a8d8b1c1c362474182421ed2397c46508d22a2a371c6e30d8919963328d8f1ade07646d546658cca077c0e88e0e8e3b037c06b802e8dd33b9476d83751da11b3622b86cc86f30dfc1bc8e7e8dbf460c20287408ccb37f40e98e7a892f047c24b4313885e0c4a317c4af095a2752185c4db0c5d027e332830b013e3c1c1bd8f3086174b541bc830a8cdf00ec630458786fe407a247c1d11c510f764e989c9055e27321ebc4a114110b566398c8d0422088c6c442cf8a16145c3174253874e123c1dd42199e9e3c841bb8f9c83f71b9c82340bd81da00bc05e810a83671d4c1bc837f1b61053e8488db4827717dc6ef4139945e29141578a5c8267155432940d9883a3c12028c0510266036409d87fe81b34654099802100a2036410085cb029e15d4386857b036632040fd866f0b0e0f7409c82d5140a08e40c785f083f7080406c80510266053c0d98c810e1a15d42e581fb1ffa153c33e864720a107ee0b8817b014e042c02080648367172c0fd821903661d7482e41fb8b96417c36f414f840203640288133029e3204129823903f649dc38d807b249d094e09982011ffa0364028814f0c3a03641008051026649dc9228c81059e202c14583090d1d07ee10080d900a204cc0a78c9d04a633240fd865f07ae14fc83745d5806244dc136425384022c443fa41fb840203640998cdb1ffa05c40bd810b008213620a7c5cb20be2cec0a781b320ba3ff42ac92770a8e1dfa0d9c0a70f51053e01f86e88267053c09981b303f611c42398253022f02ac08b914883f701440fd823d83ca44b20fdc1b3190204cc5d08051029e008406c820104a6065c2798141064207ec0c88510836704cc028814f01b2080438e85d508e6269472781b30eba161c66d823d0e351c7610080d900a2079492386df807e1b7a1ffc4b5217d0f7612382430b0e028c16a42198eb2090a099c05103ca0ffc10080d900a204cc640814f0e5e1e7434b846f0042091c66d919d0202041c03180a307ba1c7429281ff085a10c4167821907ae033c3cfc4b5132d1e761ff814f04021cbc8148cc908d22bc23c8c3b5077612d4917472f829e01441ff81e5225a094a1ffc2010266053c02880d903ca2bfc12183070d2e2eaa0a7d0fd00a2467410085810aee15f40f2814f07ba3ff40b880d919b644b43c8872f08ea018c08382c10e3a054c1ff84c70c5e1e72397c051233a08042c085770afa0794970814f07ba44b47fe881f0042018c08382c10e3a1cbc81d879f07711cbe0fd872f086d1e7e06c820106421af43cec43107ad1e46028878b83ca1de67fe877782f605c430e810a829f0364100881f1ffa44b40bd8133042e01448ce802115fe053c01f800105820ec439790608ee301ec0ff41398aea04e41a183208cd31be4334476b8df61bc458d45398a7214f495f8df889fb14fc35a84fc8ecb0fec6b2475d836608ec2c345d5a0ae17543acc1b30b0d1d5e37386dd0cf903de32880f68ea736e41b98dc48dbf2cec374421b9d06197479142198dbe086c10c8ccc8e87341c75884311d051d0634f9260852b0a547298ecd1b9113b62769048891b18e4246473199661002110c53109710046137801080af015c0e5405184021d045d08133042e0144018806502ba00fc1104217803a085a110cccf0442086c39847418bd6080402882f88e631cc463a473f885a17d239ec5f50862418a10bc013042d01462f58050837303b40dc473198ee0ddc63f472f87fe11d2244c489245d1cb606390488e4b2b441da414f829e2bfa391c723085a10bc74747239d1210c476345a3885634322aeca13095a283227dc431085e3cba1fdc4270852108c79b43139a1a3b1c20e8eb485a7193c325843680a3008406c820100a2079c81481bf05a60fec5d0902904a6320401080d904020c4c17e903b07aa023c0ca80630f6a01ec01781ff01ae0324286851d25f50fee01f90c1104e06542ae4253934a498a028c25300a2458c64081e7037e0fcc11c83fb199219fc1c1919f07b90fee01080d90402018c0838101021205f403d82d5005e092c6c0414983fe147413d405184a6008406c8201007e43040f381bf00a2053c0a480db05a605f41fd810116050b4e0558239134a393a12ac5a302fd0146010820100a22bfa129c02101b20804578825322c632040f38c9d037e08e432e866100c60f5c664919f020204240be82d309f60c8481d882284a70804099802101b200fc57f905f0326052400f81e702820fec12980ab0472317c7274253a4ce094c12a43dd87ba499238fc5c105151c766358c61044233a2372c5190d61095612a899a84ef173c23e827703fd0bb64fd82ed156105160a286e51dfe197c77946e58cba198477b430386063b5c1be8ece86070dd41c18ede843f1dac9628ee906ee3b6a101ce331c99053607f810502f9051673e8e7b0cb639da09ed0110c150146028813324fa11f206cc6e5040601cc1008145007e04f48969143028226942e58ffd0bd617b486d819302ee05c40bd8d790db603640a6810b21f203341424217803e064a09ec6e5007e080c0398021040208e411d813c828b05148ee415582ee05c40aa42058dc2))) (q (q (ReplayFast.packedGroup 6 0xb042dc48a7898e055a452c017003e0192423c051108d033e0bb80ce908f2ae44e3444780be111c42348a3898e1b1a44fc3af0d8d21ae435886c9137377c7d0822719812266304802e912f2e04539454b8bba098a221c4430e5906ee2a581ba81b310c406c473d81d61cf2296c5370a591eb613a87ac912b3c7c20d8f8886d30dac1b4801313292246202828a911f28645108a1d142e287c0c684e08a7314e4751405f8346017c017488d9d120834686488b8cea162a443c13f127e11d2442c2af14d9052603d80c505ae0522441c27505090ee642683b88c9b3b14687812d1935108e32680c508452206330928c8a5b14b46fa85331bed14b6298852d0a5637e2211c07b0845213e7cf8f89083a352a3ffc1af25821ffa3a0c741236d033e0bd80cf014921260cc89ac902f06f48964811833205fa3eac4171d091dfe408877e8de71b9c122462f8c5e212452b46eb819e05b408545658db6159230ac77720b909de569828e83af069413b400983ae00222ccc4570c290d4622b83508a4700843ea40a989ba02a207ac0f5102d146e010851a834f069c379443d81d210f20dcc523037113f635c84fc85c3069c37541b385c216620a7c1b3029d1fee54a8df287af0f5c427402980521fea43fc25d129d0c5e0cc8242842325ec544825d14e1082e108820b062d0bd638484b705e9088e0de813e8417088c1058c8a842331e46c282111b4921f68a281c70dce139243cd29f10f24a8243dc61b15e921e632f86611f3d21de0c5920c8437086c78f44a585a6129243ac60904f5196e7638ebd0cb63b12439c2b305622612174d2af12a6264c174895a881f103c6f2841119d521ae435842f082a3512438c05302b904c60988033007231e2098ccdf006a319a014c131005121be4948adf14b521b64358f87083a3522435cd4f1f1a105c7cd48699ab23edc20e8fa290cf11e44da4857837e215a432c1bf090d21861e8914086070c0c7ed485f88621314407c381101d1d9605283d286b727cc4fa876506b521760f98858908f01ec423485b8c3e06aa3b5d0570ed645042858a66826304bc0988c6690b30b0412048578476121a42aca5d14aa12c44e9455d8aba12bc2598b1c90a72c7c570825d138917360d28239037e07cc2e6476ba0ae450422692f904811bd61f283e312d502a63b586f50dfe2c7a052c0a50151159636e85648c7f3674555863f16192146232846908b62c22427ca0f094e281a426c0cb2385212e01b8c788c8319048db42dd84de0c4437082dc8eb30bf43d7449d88da12721eec75907b9212625989ce8eb31d6415982ad13e11bee4d084b112a9051e37d81470df6198a2fac5f50a8d02de5388a8b055e298a02ec05d02fa02dc052802e908f01740be8077005d130e38384c30bd920e616990468be301dc2f84813802e204a3e5c3bb10720ed2048c095012203b207fc0ff09e24462321c6430f95210e82487a68e47165c42145a38e4634042d18d12908714dc8ed81b09083136c347483f850e4734147483d80be139241dc5cb0a490fde29b83f7035920e61cd84c886b727dc1ad4835833217b2072c2bb01ca06ba419d2b91935157e8a0855e8b4b06942d2483192be25b2417d0c50f6d20b625184368abf04fc1b4900d0abe0aaa3e5c64506dd16962e085a18b42169410945bb818a09ea211c2d7024d0f5e07084ad07ad0d6e3e58ab305e22b821a8cfc906b6108c1a8435b9f920d6c2dd46158c2a0fea415ce6b1cca0ddc7394829994a3bf2412d2d906fe3f4a0b4c1690fc9208e2188dde90432ad46db440f881e10a4670481f9bb632f41138f9c90373784671841d1bd904ee09d8d8c8fff14ec7e242d595b20b52206c427081a346a3e5c9f713f91cfe08f849c8beb1ad425145cd805e031606285cc85db4ad41768dd28287050c2fa842f0e7d167e3e587fe84ab167c12a481787fa2b8a408c1e103b6376a407c3731a711dfe3bf8d948fdb00f43f647cb8ae21f2c56e47ff8f9629023fdcee7197604ac6a441a9a3e61fb40d4436586ca45223fcc5a504950a8682b903b0541147628a850d0a391fd62e087568fe70c3c11b47e384b61f8a337c0370cdd1fb601a803918c91f9639283ba89130ed424483ba87ff0ffc1dd45858a2e1612045c53101151f8e12c899a8fb7271c5108a270536285a2b4c9d314aa29743bd8a3482cf49a458392690ad2059a3eac47d048d1f2e2b7856b14851f1e018809e8eb71f343ad87f0800705c400140d5831e035227dc42909f517560f285d48c770f9431d44ef8a6e13ba0bac6fd02e914968cb85248a430084290451b8a1a146a3ddc051235d12160108484889b0084226425f80a2097a132c05104c9098e028826284c30144130476b8df21daa3dbc18710411a0e09186828c13028c30443e187c242721d0c05107411eb608e90d28ebf00d43af476587c62cd2355c6f90d5506de11381b68da70bc48eb44819c0a1202261c0210985066602881988c2b107c30a43fb8eca0fec36947659e5e3cd42178d288c2b10943b2451d8a3a18523d2ceed1da210c468c425384a60ed2168c28b05a20a3a2efc0150bbd053e0a78dd68f3b28ec1ac8a388e7f105c39f8f2c8eff077475645ff8de217fa272ce0509c91736064817c8a3f15d4386851f0b991d76386867a8eb327f415889ea8e7b035c08545278e7a) (ReplayFast.packedGroup 6 0x24411582770a8614fc08487c683f7024411582770a7e025c287828500e6069407682e103f600bc07080c483f7007c10b805303f609ea0ebc099012103860bb823903ce1362048c07324f601cc0489142812b03841eb4091812247ac5d58073012a16e41838882812301cc0d2862b051a063c048811901ba075c08587f903fd0a36039914284e7099c30880d10519061e258818721d2326409b4159885a22f2073c6f512d20f9c52940b9974202e432383430e1a0a8493780e701de24fc010828f0c5218ac22984d702b24844307851f206e014c43887a904aa1a6c139415985420d0c05c828f0cea1c34010926f0c56141a05cc64706861c34843827124de039c49f80210502037c06e867b0cfa158422f857b09be46cc07f814d08a6056412a80b908da09ca150c2a106873f2c17c42a183320144843827f0c8e0c44073893f00421c343ae857b0ac20d0c190893f01ba063c54d90e3210e10141388647062249bc83b82a110e21a9c42181431042076c25e888e8813040c2044865802a0094432485d802a2172461c7d10e721f3c3ba88c3026d2326312862d086d1c3e0c7870e90bb009442e48c780c602f2432c8650a490e4e83b81bd0dce091c0798392918b18d440a400181de0002461d1b521bd0b8616b836705c12306212842707f1148e03485228a270a3c289919f1a29144e46188c100a600840f285df0062345c1ba8d1d23e2144a460c8c11187347c1c08d1880133fd43a88008918333b467f81d519ae0e843a2875119da44b47b78d791a2d22fe10791e2917b10ac1fc41eb83d625f21c3c3871602366245dc06100c6199a45cc1bf10b122de8d0850f234d22d60308063005d1a06251868088f310fc8ea43d5814a0f52119c1e90465067e23c819f085e105c7d444fb87f613ec2cc842d1f6d0c0e978830291671ddc12345178a2e49bc0e5487b98960d5243bc87b10dd19be29a903e887b0d3433742db823a0b6a1ffc18d10ed0a7e21e829e82d30ffc0b4485f869a217a2fac6b90be91b1e26086c68e2312c4874877b0fa207a439c87110461211e672884719d6105c6f24847882a10bc6704445888a023a3d6cb471fd514be3d68ddb0a5e36d23d6c5310a7a3c7a289c71d051d129e8968563229111e60cf886888a3211c6cd4433a43a11bc4d2437185160dc48db43f99a9e0fe43d68d3087f311446b48d4f07f20e146af43f99ad20fe46368d6b1a9e176c21988b5075e35946a1804311660d54285851306f634f48de91bb1aae125c23c89b50c0a129a45acd4f00aa0dec69e44a787ca2c3a219c3f9075631b21fccd4f07f2350c6b48ceb0a6222d40ad43f99ad60fe41d48d6487f335a467581dd1ad2353c2ed8ceb044e010c8f0837b036e1d143a48d3d0a06165c3d9902f00aa33f42da8385034a01fc6af802f01660d5428591bb237a10cc6ab84a707f122d66758d69039a074c4388cf8916711442f548af8fd61fbc7fb874f000e2e423d6c38108a235a230bc21700c9114630b919d1a62353c01884508c2f46746988d4f047a35e4228c3731a79015e0bd82a900ad0db630b80f108a20db43738b8a8afb173c2be44498e1a19f208cc18f023203740859151004202420a8c021081104660c7802101ba112418380dd02f611c408c818f02a202543d682c090ff3cac79e841d1a5d1126224809122a1218e08f8406908f0dec6c942d3a3f60b4a208c7e313750e5e0418236811b40843a687290e8a3fdc01a859500d60e5c856808d08ee310a1f7c17102f60fba206c40d08223b4a416c17102f6042a324c64910a1205e2a183528f7f155c3cac53f23a11d1e3a4902f25bd1cae0f286f180a61ea235fc05300c903fe08280fe89ff47840db874709fe473a330c07d0e35192e2cb85951c8d187e385870705f117a629f867509f21a3a2f3c06b243e1cac877457d8d2243322afc239045d13e635b86b309b620b2279c44302f913be10286be8957157c8af4005800a13ba0d7c53b0c3e06ba21cd1ad0e5647ba1f7c04102150e1e56386610cbe37da185c53f02fe13e41854163a25a411209ec13d13c6058c97589e682c704f44f184ab13ca1c4c0cc846902c62774459864909d611bc25a89df13c218dc1ac83ef08721efc2f387950ace0e1a0b1c13d13c612ac4f28197230e11bc4ef86370e2613ac24f84690332301485b89e113d20fbc378861b0bce159c33188090f821e5c0b144ab827a278c43f902913b505ae0cb846f09e504f626e88af08ca205c4f2813d232a276a09ec16b027a205c4f289d713d2253c0c584ab13ce0abc87844ab8652211c0cc860a82d705ac4ed894f102e279412b84ab138d0e4e03182c082d7205c8ca89e4827b22dc40b89e5232a276c1c987d3100a1c1c0cc813d13ce2d7c8ca89db0e0e0664431816b13ae06f483b864b0bd215f407980630b89205e4a7881704ba22d245bc94f138e095c45ac33513b5205e45a89d7102e277c32890771b05205e45a89d7129e2a7c4ee88171b0522d64f488b513ce253c0c58c850fa6201445b82e5129e062c30d92ad02ea1a244ed82fd13b122de4f487d3100a186c0ba833313b522d65d0894f04ba276a457c8af13c522ce1ed894e915f0f944a7466f8fda19ba42dc53b10b522ae29d853d1d1d0b8e29f82e28dc71b7437146f38de61142454c035035916e60d280ed03fe)) (q (ReplayFast.packedGroup 6 0x25f219cc0590056050e0288143027a454c02c42f9a32a01620a1c059232a01645d08051164229a40ca8a8908d6050a0cad02900b1050e02c819500a22a2419c861f105e2a3a02dc21702b9016617c836d106a1c4c30f914d00a21a9c1b2912707a20e6c02c8e1f0991016617c88350e260db402886a70156415c89691490bd60df41c685890a8214fc0cc83bb00b6050c1af8058871b014425386a686fb436c17c436d80620be42ce836d21b620d430f87130332085c8a4837d226a467402886cd029e3aa47a481db24990df68ce803124ee177c3d4816886db17ac17c436187c632121afd1a5087e007c276867708e90d6e7c28f95083a351a1a7c6b30d6e05fa1a5c10b0bd50d060b6834086933224765434783b235ea1a2c01d1079042e085878a82c7105420b83f8821746740f2912d021204040b1810b046217c42e585ed0e2616dc2ce85811af214740b4c16921f1042e8ce85cb0bda1c4c0b1830b0b0215dc2db806300c20084038802f0b3a453404c834508ea13241fe810a868b018c030802f07620404084810700c211d418e84551b4636041ad4163820e0c2c147919d21fa160423a81010b3a07941a2816308a90d16083830b00c60d141a383b514020a2a1a3c07123610d16083806100420eec1d88161063b0334145430ba3e219d429f830b020e151c40588a503f6171c2aa86850bea11fc13d8284861719d41858713063a172c420431d8b3a15dc01086750a7e18942ad430b868a0c741854345a3e219d429f91b9063a058c87c430b8aee008433a853f0e0e156c1858601165a43e218ec6750db61b9c18e8840867701cc3b543378f2208c218ec021099a16da155c675073e1a5c4db85e882ab0a5425c84c48187008423e40a181860284312831d01ba0a1426380dd031e0c7487a905b02aa0fd427885bb007e120402982aa81870c74061400f801e30da179c00f23310b9e00791148587003c3f04229801e1b5a0f5c00f0fbd04ae35c86b502fd03860c7815315e605dc18340cb83d60f941f38a888187037445340a1863a228a037ca2315b649c202cc59907f613ec0ac8d58806f14fc26d8436801f00dc22980a105e60b9c083800f08360cdc21f8479243a032c07083d0806f0b0c01b842708a500de007803706fa0e3a01bc12b001e00dc0818228806f00dc01080c3008a0284037802f00b20b9a114c03705e600848cd8045014208a408f848b00aa107c5fa422985e618043da904c8257003c1c1803708ae02841c682e70aae01541e5836d01c7008438e40a1814210941c78375058501c603780710e350286050878f0f3610941c78037020e003c1a2842d16ea117c1b040a1884a0e3c17980e306ee0d7c8f8838c806f0bcc01b800f01420a041a740a1868e0d1409582f3014202cc05d8337136210d2050c347068a04ac1798037001e0a0c050822908a614d41a492390e8a10d43d9833b12260cda19dc4cf09a24c1a095c36108a6104c19b8037001e0bcc061919b069a00841d983a30926102201bc453006e10b41b0403788a600dc1c6812b07060b0a095c037071a04ac17382f309860cdc2298601069a10fc8e583b482570ddc229403785e6130c19b834708a60d1429a8601006e14fc21382c30cea46e435086b30d6e1af42518021014210dc09582290872179c1a585a70675130e20d8453871e10968cf82f286fb468c179c2f306fa0e3c212843109a60b0a1bec37d068e0ebc229445f875a0cea229c361068a0bcc352853306fa0d1c215842f071e003c8d9838d07560cec2ee85b086fb0bcc1a2845306c20df4217800e86fb1084161842b071e117c19b837d116e0b9a1bec42b071e041c161837d23660e32229c2f3068a130c161834908a60e3c21884d3820e003a229c3a908a60cea261c4c3084a0e3a261c3a9086b10d419d445f88320e3c21a833b082a0ea41b0443589a610d41a4445389a610d68ff92050f41038e26984d101c5103624584f287af14ec0ed88a880f301e433043a5a4ee202c010868f0a7e4b2427c435b86de0f343da43438cba43cc91143078042018c030870e83670c6c93782dd03660c42181c4b111850b6618d84c285930c3c14742a1818a0a2a146c62d0c4a12120d2c1990489067e0d2819f1aa60fe213bc3a50ffd07de08782c883af04f40c2818312e906960cf886907f210546a840e1879a1c6a048c23b0a9d01ce048822b03ae038402281a500e6059c38e81f703e20ccc0838053234607ec5648527060507ee405868e83ef07dc070416781c2059c0fbc06103ed059e0d281670cea168429f851f0b82100c2a988b283ef01cc0d2871c82cf075c0708091045608040f8802d02ce2b2411c8053020610d20b3c0d10666020c29381f7075a0f449758aef02ce274452987c314b507de32a80db0c5e3be46d48efb0a6246aa070c09104560384142410b89920eb439f40e1834a01cc01f80ed03f602440fb810b0cea07c4070827683ef07ec0488171021209dc0fb82d904ea00fc03981a5005e2bac029862b0b8213d434086710ac909de301803f03f601cc0d28277005e09ec029893e84ef07ec04888a50c0607fe315848483f7075c048822b066601cc0d28277050a150c29f81fb0302065c04b810903fe01840178275019a0a3481280f9227e0d5c1ad8513081a3b5420d8eee851b023c04f41ff83f6) (ReplayFast.packedGroup 6 0xfbe0508a8e823b13741948719151a1b7426e80cb24760b9405092b507ea412c08e83ee87eb09d41f7c0210056182403183be87d31c1431485fa87bf05045444087896220bc043813687af1acc26440098b2e1eec00487ea87ab0b94293828f050a189413d430186020cca1dfc02f037e14921d2c01310f90e5e02883d686d714dc45f4349802622e2019c43d00650d1e02886c2868b004c1a2414982ee05220b7c17b02dd050e0e68142861f068c223430b804a21d2169c02105a50a9638284ee82db00842e2414982da05220b7c16f0885087613782a483b30d2410e81df068d07460ca81d103be076466941d199ce074467b42ff852a380c26281df08623c7a119cadb005506d60da847106d508762478df6842b18144cb91d50916005c26c40d58056035452a92db1c0e035487e8a5481ab0f541df89d3042a297426e885501aa28d417f821d14b225b408782f121460fa4041877b061e08ca10ec2ff077e274c06a8a35042a297410085d70e2a0f7c10e42ff842a297406a8a35077e274c1008e070bae0c2c41740d5842a297417f81f11c0e035482e41b38366484a10ac215066a2bd210ac4dd156e0f548ca8a43077e274c25790830fa21ce4449831b09362b2c10a8a35072e2e2210ac31b042a1a541d286c48367193c0d943df92da0f7c8008a4a87ab014451243bf900200aa185c457041700042f540d581aa25b40558a4b07b6029c01586a121fa1ea40ff81e903e215a206ac0a702f600ac44980d5063244ea0ffc2310055055e31181fe805300a40ab820b02790b5615f842703290a4e70885ef1e050a264b08a3104ba28ca00cc4b313dd005600c801500261c7211ac41d1d4d0846108803d006a32a2108c84b1b69075e01083d480fb0294017807d1ff505161e683d080671fb463a803319b101f603e817c826b294c5208fad0fad0486028812112e1048e02882108243297c12e8a64821b14dc27f40818102467c147408180863fac294850b233e467406e8289020e051433f80d7050e099c1998043010221c43328a4312da17ac59e4081866603f408180d100420734030871d09aa17c41db823505aa127c0eb813d12fe29d4040810d0242048c09a8a6b150e44e439b40818be208d416a802100ba020453e83db04ba0efc7748da509fe3baa144c0dd0086467c8ce83ab075e227c0108107020603f414981450cfe4bd427881770aba02f477c8e791dce36a403086ed03be0a22149c021020603f427883670e3906ee185888a80171d8c3a8829303b219e400581ba830314fc0c043c9a2c220a20b2c67502ca155c2aa82cf22fe43e21e2c3ff003627e21e1c2bf1d32161c1c28e8a871f229442c42bf857e3a1c754838f0b0d0afe02182bf1fd50e3e1c7919d1d0d0ece97589a4871f0afc1c783a383ca0e7e0008402871f0d3474a912d1af10e3629b8e8c841b223410687d4870715640c0437d818609121b6c5150a1a06021b2c35907890d7e202813f236d0ce619482ba864f128c0c04325846e00aa191c22b00550be62e492f6858b058c7d8842f1aa9083e1078722815302a427342ad906221cc15641818b12042c2c14059839a00aa006cf9f001a3c8c701838300623e540838f2307f2106c0f3824d1f1900368678cc1006a226c7cf8b911f421d2481792df1ee20ea46608f9b113600d47cf90cf17221d3439a872900b20fe4096800c80b3226c7d08cc1219e00d47cf8b9122ce041c43c402d807e08da000c2f900020cf436d802d208e17543244001821600048ce80311d29000619e871502161de402c87770b96085c19e86db02161c1c38a87130dde00b482e90c303d207cc0fa826d210a099c01080010ab2467428b84810e3a10dc01f91050a7e06041628031064645241448b328647076c58b42c5846e0b941918325064e49ac27187cf0eea441c162810f12b50c9e4cd82b313790c964c682b313210c8e4b4894d12de258418187b685fb0c9c1918325152100b6016857505fa191c22485a50c290bf601682f98216172c136861707de091a173c47120910ab64b6899f055a262214dc87115910656683829b1a02065414d919d1a010a9e085802a85370d34680837f07020dcc6858d0f1a06155c8f481650f4d06560218195039a07ae35f8ac8832b343c68385eb032a0ea4686838506f6342c681919f10f6058c68441959a22341c2f180511a0a41041bd87eb1a063fdc0f58c63075e34340ca838507b6342c91b887b1a1107ae6828d110a56341c0ad8cd4832b3414686802100860e141bd8d0b1a0621ec02a8d09092e219a0b2c7950216151a015c0591742014414d895d032a28840c582f90bae2c8437c805903320a9c79d87cf0eea0bf419a802b22a6289c50b87db027a0c9434482f102ca176408782e70c6207aa17ec2f900a20a6c2eb8b21142a18e417c8051053625740ca8a21054e3cec3e785d716421be402c83350666454c51382fd142e1f6c2ec82f2854f0654028829b14420be42eb846b16410a6e17c85d71642065402c805104b625ec235856d04b6014414d897105620a9c19a880922a626043cc87b702790a6e02888370df20cd40159153130225cc8fc813d021e1edc2e9829b07921f3c30986190bb2178417988c50ef50be602c805102864654511414380b2050c17e805900a20be480c8a8917422a3419c8a650786)))) (q (q (q (ReplayFast.packedGroup 6 0xa4407285eb1742498c09688ad00dd04b614a80851d22026c108809f016a086409992c10e9240bc0838019114a106c216812d0ad619741bb8e03195e3d2c7a382270c0226bc3378f3e825b0a5404d809f016a08640838019085a106c0428109114a32f440f8f891f2e04bc0964133852a027c05a810700320424748809b0432229404281df1e3e32f440f82ff085a106c7cb8f89025f180410a89af011a3db2096c09b026502d68ca81cd1d22026c1948085013e40a402888270e16454c083801915b6017c09e82950a5e0844072856b1e3e32f420d812d1f121c947cb409b8bd6026a059d27900bd026e814805115b6032a042c0b3010a1bc4564809a810b001404240b395b6021204dc09b010a027c038803f0132001445286f100ca21640f883a504560f5410f409b820e027a00cc0190989021604285eb013e01c401f809b00a2050406540858056073404f810700e200fc04d81290042018401780b3025d0066407815a800b027c0f381070212018c00282850b9a08ba002cadb00c6027c08481010402073414a81e700a6041c0ab87490ec21d2c3b987450ec63a4471e802108ae0c1417e801904c2097c15d856b07ce131478f84310836380c7c4827f0c0203cc4158239016a001200ccadb1c7a0c1417e831b06320b940318201039a0a5404f81e7020e055c3a487610e961dcc3a287631fea0d2c7489149065e0cb40aa82b902fa217c701827f02f20e048b4856b098a20ac556826313de006405a826b02861b4c281808503dd05e604f8053020e080414a815722920c1417e8e91065e05f442f8e0304fe1d2c3b982b90caa0c6c18c82e5021204043a28763004205fc262882b083602d41358f890be603cc160823900f2020c0bc417f934a0dcc2378d39083610b47aa879f1ec105f67488201052a055c3a5877305720c6c18c830505ca1d243b087450ec61d3c04f815b02fa05fc30886b11e5105fe7858f1f013e115c701827f1cd202d413585030a0218cc2fc800f115a0f042e1417d88ae19748b4856b155a2a7413189ef0d120f6c1f58f03154e0d642378aa282b71314690837b1a59055e3c691f3231e34b20aac30500c6027c0f38053020e070471e8295039a080401081550c220a2c8db885f02ae056c049802f0a8a22b413c84370b1e46a443f415b9956107463241559d220abc04f81e702aa055e041807882ab027c0f380791c063a44196832f06360c641728adb00c6027c0f381c100a60d2c8a481cd04020084049822b005e056c2e0866d0ce618ac23981570b9e09540bf815502ee0ec424e83d6800b098412f82b5057615ac37c83e70c723e743318e4d1ce61764402800524320b0a0bcc0b31d220cbc196815b055e05e44c5825d155905e614a862703561d143b1809f020e05e40a1817d02e627b41ed895082fb260c1f38a9282f30064456842d0d15056e14a862703561d147fa80b3013e041c4d488530432080c097859703da12cc0b94155a372009c125846d132d050e04f8107025e20ac0b9826880f30ed411880790a3a452412982390e3504ce701885f043504be2978154823b0b6415340f5a3aa2242006c00d1bbd00267cf8e2100123942074c5dd01a7014402f404b809637e205dc9a51f41012e0748043212a034c07480f507563e0c1d78fc301763f14025804300ca0734010810700e20fe401780b3246608843a28129025e12a47fb809b1e021fc41158e5c81eb3f147d080f506f63d9a07ac0d3020e03a405d8fa119a2012c0218065039a04747e183a901e9047606980e9022321ec16240f382fa031c43140e99e7a03cc0748fc481e7034c08383f91e7a106c7d891e91ece0dcc7d040e987023e82025c04b00aa014c7b38e2b01e60fe4088919d0a7203a2088c0551ece3f141bd8fa081eb056c7c140f3820e034e7d080d31f7a0dfc8ce8f3c81a7034c7de40e98072073c2a880510895034e7e283851f4102ee29b92d080bf017c01581991092028c0de806301e6064a02fca6500be2a240158199004240a4539819701760abc546847311661ddc0df81c1034a231c13681fd0b8219fa05dc05f151203d407480d30982017c54480f501d2034c1b184570175034e068813d00be2a248148a73033200845478897096649d43c387810f061cec3ba87fd01a6044454284b50d3e460c89082170a3103a602f8a890c0a2a0422d80ba81a704f454784b314e61bdc44b818514d20c8434483f122fa09cc35740bb80be2a248148a7301ea04f45328143057e11bc2398a81151a18fc380848d151e1c2405d802b05ca0bb434a88110d8217f409986530382079a05dc0e9030a0cc48f387850f7a1db421d80bb082a107406940f587be017e08e8ba1005604740cc8a73017225f4532846522f21f4c3e787bd0f8a05e4078802708e21914552876b0eee22cc0e283ed151e0c1c09e90c5256229a454281f901ea018c02f41799502431c08b8a7a823b2a340c6897d0316201c3e887fd023a29cc199882705ca1c2c54781790d123f1a08eca8d09ba00ac08e82af14ca212411184750eed047608e818d895e12b41f7813c823b11943eb802b05ca0bac08e8a65037a1ec208ec7d721061f4c40282eb05ca06341948209151a05d4308811d21e22a3c34a86c0817744a416580bb053d082617281190412225a175c32905da29a405082eb151d) (ReplayFast.packedGroup 6 0x9041be926f04d9013600280e900c201e40268f0280eb01dc02881f300ea044a026cdb5014e0734010807700a200fc0f28e1110ba154402680ed0896030401c81031a49044e71c87cd1e2103a603c803f01d2172c30b40e99b6a01e401f8e8303b63c0c00888ad01d2041c45286170de203ec2c5885900e61d5a074ce8303b634941a387450ea23dbc3788e1080f332a46da80771d06076c074811301aa00142c585670bae000422b80171e460e5c29d87450ebe1d44195832d252e01e414941139b6a3a0c1088f03000a076c028811281d336d474181db04223c0c028800501d2044e05381ad0e8a1d447b781e51c2103a68a480770bca36d474181db1e06436c01380110f3a0974346407780ee03a207fc56b0056073419c8af0814f14dc790407780ee07940154077805606640748243048e05c40bd80a700ee030689680211b6a38440e68e831af23c0c7b787550ea21d9c3a283471a4a005406085191cca102c78d40e99e423c7c2f580e881c3037407040c18182069c2f8885881f7010407d85df114a00ac18d8fcf032503ee020806500a62294312862d02d9019e1b68691042500a61068194802f0594083853f0cea46e400b8601063606ec0b78021045e0a140668032802f18040b786750a7e46e40dd810b004203ec00b8a7700522c1425d8067094a13f4320811501fe0a12014c0a11025005e07d853f0cea46e40dd810b004200a4582801723a60aac1dd40298376042c33a84bb076e0eec1cd91a322fe13f44d2802881f719d429f91b90376042c3df8021229203ec2d3807f074e40ec25d830905be0ff445a40fb8a7e19d48dc80fb160a12ec25f869322420ec424183b681f706ec08587bf229214fc33a91b9002e474c24483b1098e204a07ac0350d31039629e838c81a311cc0c88777090902de01080d7116a13c4056c5f1046102766e680c28137025c0498021013608ac1c7409b80a61c74136805309020a8c1454087833606846c6408391822cca01bc0370ce20602037c79b23ed00ce08485f11169008e1d583ce802300444e8809b00660b940118a51002227440a08a5312d61a1c2cd808301a900ce00889d10282294c0118a51094225ac0c580dd006629040378a5b0d0e020c06a880708ce0adc2cd861b0fa628cc9208805144605d42308a2c810700444e881191466008c528896b0282294c0c5818f01ba039c2708a9b149901be008809c806700cc19a8a5a806700444e8814114a6008c528896b0f5e035418a805f0d0e166c17783011465008e00889d10236008c25e81e2804700444e88319005500464b5818300de293401180d508ba0044519803314a612bc40387d10e72021c52d833514822e24015808306360c92019c01100de293401180d5025225ac8148a411f5a00cc93880ad14a203ec1288a5b14460c6c2c5823f0102087a056c0b7004640a406a8a410dfa04a40088fad146601bc526896b030611dc0688a5b09660a640b982510da620643d58c05015e02b43ad83651491034638484b709d502de01180d50c36296c3089029148225ac1288a2306361b1a019c02301aa40a452086fd025200447d68a3300de293431b845d12d6060c198876923ce1e1c52d86110f2e00cc0898a5080670bd418d802a802301bc526803314b60044529824f01c900460198a5b00de293401180d50c6e11740cb902914821da417b927101f603bc188821d14a21b84092801080674acc015402380de29349758a53095e116401987591276290451690830fa61ef401180e4806728cc087806f149a4bac5298459095e04a44b580b714b618a419a8a411f5a1c0c02880330296288c05780d1063602043d240b783061edc64c808680df02dc97580b7205211bc0cb80f10042035407a92710c0a01bc9378651200a0d1406f861d01e503d64b58183016e40a452080f514b612cc30d82f70bfe1b3c23491e681eb05ac05bc0b714b6294c07a846707d2035207ac0b714b60cd452984af0252014451183e901ea49c4959813481eb02dc52d8a53066a290425790830fa21ce43e787a30eea0144511812912d606cc80e8a331f5a099c5c481f70fd21c8405680af0da207a43ad9057078e292205bca5312d602dc0c187b70fa21ce40438a33238a28b407a83ed154a0354878830d24e103d63db87cf0f8a4ac4072ca5100a21f9c51140b788ca294a05ac30503e20b7204ec0a113a1026e0508a5a80df11bc89b4033a0fe32648414013802600740e384e4803311bc92b86db183d00168a485eb010a00cc00c806f0a3a08ec11c8021013e04040848063000a1c6c2f89171077d01be0f380188067014404f81071d220a540428033013600640e6806f08ae017c05981a9040614bc3a2874b1fea1dcc3e680b50caa009c07282b9034a097404e89770e2e25e205ac05f08ae443c35480b50b7e0f843d187cf1e7602dc237812104ba49b453740b594c2221453e409b800a00660159149010a027c04d84730bd6269408382950c4e00cc10081b1013e086404d80270caa041c00c8295114a459c07a88948137021404d802b22920cda04dc09b013e02140158079110d026e2f5809f1d2201bc0428457055a1fec1f2818b03fe00ac3bf83bb15ea07c4954925302721d4c24f8e0906060f72037c0b51d22026c10c8329010a0a54297821102664b043a58773056a)) (q (ReplayFast.packedGroup 6 0x35e42ab83cb000614fc0c080850746190c338813f00ba180421b84950b4209542d4869d236e0a1202ec3cb0aae2a940c040038796155c22b8021051e010407e92f10206042c0f2813f00062b8c4db80d7107e22ec02e400380824bc41e581e5027e01540818d79004214640018741050d02166bc8055008203f404281030006180407940858aae0f2c571818080af156402b408181020f242f582370161020601f80811dae3ba40108825000a02140388055020e00bc2898109069610cc20d8ef1028a031a058caef00bd024640080b1012200aa058d0fd1002063c06e80b122a2014405cc03b224e1a9a058c72b0bd5024608581e6811b018c0cb80610179021e2c580a4804722942ef803b011a041c02080fd034e040c97884d900a60a04043885903ea008c13d80690009008e0588d870045021e01d82d704921d5c043408d811a0244052c0310009024601d80170a7e0e7c4168522811b2294026803b010600f430682e7080a162c21f8004807b2cc420c84311a8900ee01e808d008a00ec053834d06961bc40488742808b02942f5403b807617ac04a834b00420474022801703f645341178575042616843fa4045808a00ec14740979046337a022c03b012a08dc0838125009a01141a580971f260dd49788f4e812f04940268097075a011404a82010bae02e433787ef0e9e0e541a592f1029d02e61a58f6b06ea4bc479f4097824a0134022809706963e3c1ba92f11e95025e04680970175029600b8000812f00f421685eb083e056400b8d46807b02942f5403b811a02ec04a803b0696025c01e8f9925e210ac064403d817602e404a822b00760d2c2eb803d1c960dac3f7874f0de20e8470d403d817617ac01e8017020e056201ec095012e0d2c97880bb017200f411585d7041e39241ba8e3e817302ec1a680950696025c97880b919be041c0a740bb809a29dc2f5403b807617ac05d80a519bd02ee04a834b011a17ac8ce804d045600fc978803b019e02ec0648611013502ee2f5919d009a00f405d40cf8bd633ec052c107000100ee2f58095069608042eb808d233a00fc978822b009a02e429e83ad08620324052803b0fde1d3c1a38e30819317ac7d08f4f002e0dd47c9403b8bd64674026803b0177175c10740b98bd6023401f834b25e2467402685eb0862044c0a74085807e4bc404240a5a07e0dac722408da1b6023204ac2a70bd502362f5810b0bbe46741b690e7067a00042ce8713006245240b440878b160012035c6890c0d00962de88148047008441c400d803e04148d1800c803f010c84a802300d60d3432a808d1fd6437428585290a1e404433f8471012a009400f836f014a0ecc05380871f2e3aac7cd8dd91e9600247388d491f321a8c19f85490bee00e43a283430fba16ac0d740a586de00841e98abd0736100438e80ce812b19fc238901100d60d3401082e7012a0ecc8dd8764812b0024436408d804601ac86e82a52022437403580db069a008414580d701ba002404a83b3014a3f82011c02300df46848d98107168d008e8cf812908e2101403580db06aa4674152850b040a46ec011806f0e36126404a886d01562692037d19d202201ac06d834d004205dc06483d30766029c436862f012a1a0c45a402382520d54287919f08e210140358119004605dc2dd82970171008e8ce806b08e20d5428591bb2022054c01183b310d501ae094919d233e11c4808806b06aa0ea4567406ba02211c41d7834d06d24b9c1d98009014e0d541d4852900d6319c65e8cbf18f232bc6608cb50d4610742a4819b067e16543a28cb70fba10142fb8c8e80d70d54287852907520d3480892e7076600242388369011a376c66f8ddd1b82377c6e78549083a0cfc03585951baa10142008087027611dc0378508811b11cc1a6901125ce0ecc0048471011a353405d841d11223e2a046c34d00120ebc09880a704ee0ea42398655011a459c7b64129a33a467c33f4125869a0022090c31b0abe0a3208dc1f1060a0b6c1a48898822b214423a82be8227005c6ef40e9881e206a046c2270119030636d844109d902460ea81db1ae101262068406801715ac2b780d4801301340538009020e468c02491b3001501268d18049018246cc7f5867f0a1e03541438053034e06f41854009809a029c04880088183195406040918122468c0838f9523663e4c7c888791bae09f473785f701d232e48b391e081d3375c7c983af1f1e1a94028885a8123024432a84572346030607488788123024406040e98a820e0a060c04900a603f48ce81030182068c06b871d090e13c41f940c180a2115c39785eb09ee2bc2048d1a308ae00368d9867e8013029c02691b30012115c8d1800b8cfe21e40f380d48013013400591b323463e8400681e706460022005c27d009a46cc08382bf0c22386443c8e6f1bae002c3b791d880173e4470c800b057d015e33586230122015c1be40a7809a46743bf407581be069a026c04d0062013403a8077847a35e203ac5eb115a01dc0268f1f00ea1dac05381e7047245049548077009a1dac02a81f3011e0084310804d00aa038c30287ca80eb3c7c74181e100ee01344568db500ea34941c887490ec209841958ed104561daa03acdb51e3e3a0c0f080510f1a1d147fa8075009a015407140a7802207746da407980f205dc0b884d880f3) (ReplayFast.packedGroup 6 0x16540ee8051115e1eea01ac0a30092029c01a8469057d00d615f80a3233a02ac01a80750086031417c919d227e484487e858c818b03141d480c7a5ea2692062c573229100d605180ab057e467401a8075870a3a9201ac0a30756178406283a9039a0afc8ce83851066326c762803507ee0d2c76580e125ea468c3268074818b0afc8ce80c481570afc8ce80ab018b0e146cd40ab815602f60e6919d053502ae02882bf233a0e1405e8c9b01563b2c1d784211d8902ae29b80ab0bc240fa05ec53701e902ae29b87ef0e9e49248d18194814f01240048195057e010c21490dd1d61012602480a701560ea40048195085e3aaa055c0a7233a02ac1d48ec5085e041c0ca40ab814e4674055857310e20eac2ed837b08a20ea470081d3017902ae2ed919f233a07341bd83ab075202ac05ec45119263a5c11385048157041c43d80aa814f467c8ce8ecb1d620dec1d48e9d1d8e041c43d81631d7501268cf919d00923b2c75880a706f63a72053d19f1d62010c978834b012f0f442194049820e06548ce80bd0092029c7568d951d3e1d1c351404986aa143c43d8107233e010c8ce8049012e17ac060c9a5063a075a04bc4eb00321b643984049875e21ec0608107032a01240e686a30e9240bc8cf831d06aa143c285887b233a467c29680430066075c04b90491c5e081c45084cb0b6501261aa850f114a0574084804f009103068ce8450817b041c0ca80bd075e08d4060841d1b2d030620e8ea10d92325a05fc28b04de0b4205ed19f020e02ae1898194814746747648eaf01460e1415f40a39d5e467c0258107032a028c74d887b083a3ae2051d19d06f63b2204dc0eb0dd502263f1808880d70bc40354033820200ca04bc6e70181007600e83a4811b003457a407f81c606e203dc03f05c1017e0068876804f494c015401580f6009c03f802b0696009c015807b1c7a0664028805f002a415c12280a30c3a1dac089806324f23f54002868b211a43741a3828b0e9609d48db877301fe213a00ac02b00f6079c0df8239002a02342228027005601ec71e81990e3603dc0a48771050a0a2c09591ea811b00ac03d8e3d03ce08e40df801500c61c6c0a4828b21ba0012013c07b033200ac3058027005606643058ba100f60234091805100be1194458408d83ce0704239867f0eee032412281fd011901ee04d8096802b005406e814d00f602fc06280f3024d026e015810b0156014402f92790c3a008a04bc02b03320794123407f805601442f581e700a6018c04d8097019602cc0cb80ab20ae0f4403f80bc813701442f5805f09ee1cbc458409780a2017c578856b08d23e4203ac6ad07c601d200dc01b07fe04741e2408f811e270c1ed8afa811f0f9c1ec89aa80f3196c4408fc10cbe3eca03ac3e512b1016e093848b0771015e006858a805b00b435f403b947609744b3403180760042006c05700620034581805b0009015e00690db004f0424238801f011e0012006c02b001a009c13e822f001a009c13e82810056436c0f981f100ea0e94034883e804f00ac013805704560a3c314816680af009c015803f00f208bc29f809a804f00ac85d90db25d600ac2f28027051e0c6c437829d045a015c008828900761ccc044ca9912d1015e86d92eb00561794013828f063621bc14e822d00ae046412d825912aa1ccc4c64057a1b600ac2f28027051e0c6c43782e5053a08b4006826700ae25644c7899d030a1a2416387750f021f64018919d03b608c48a484891041015e01585e521b6095c01892eb010645243fb4027a1b614fc00b86230186100c459400d801a009c145400d801a009e29f80170c46015c06188b2801b00ac006809b050d003686d800d005608c40f981f50062040c06b8027022e094c0a8403b929a09744e64023a33a022401580230106005c044882d0076162c29f803b210e09b42914089810600ec044809703ca15e429f80f90c46168422640978a7e06046058555059e04ac1424089810607940e6919d012e14fc13f8051002e013401d81811816155c2aa814f0dd2022416a874b059e0cac3be86a1069e0bec08d82bd06be0d4204bc60303ca031c2d0827f045e0c5a041d19d009a020c09481cd03ca025c044803d0e8a47a43a8812d1ede3d442188d32825b38842188cf0812f467404b804c81074674041804c82534674026803b114a01a42c582e7007904961af929b0756429a08fc239090904760c489568237351c2168f8e823310443f18ad68043008408d408d80420232019c0210065044e01088b4806f008401b41058042232203ec02100f903e6010871e81ef008445d40f38042199a076c02101ed036e01080f8817b008405e40cf80421b92064c0210b81031e0108510818b008408f40b1804203b2017c021005d0216010843680cf072c328848080bb0a3c042802100ba1b8c05881e70aae019c01b40b1810a02c405d805d0ac61b8c8a0843f105a00847fd839d119102c604280bb00ba43d48128017233e079c2b180b102be0ec2058c0850176017487a9025002e079c062828480bb02c402e808503ce450405d80b100c6437414280c70156031608480630042031445a830f158a0692063c0f1105a1bcc03983ba81770f2c87181e68163008402a919f050a0334058408580aa0212058c3b102c20eea042c7a90649000e02a84570042))) (q (q (ReplayFast.packedGroup 6 0xa402280a70726008442e861b019e0fe467780c706ba463a012c04903d2011c01681cd000200ac0ed825704b2009c11b830525520092024c02d04620162023c1cd046500b60e686f1006e2b22012c05700ea012431e805a8027095c12e8010800300340468001004a02ac0098025006218ec1f2846b06ae293c3e9879307120d340024013814600c4012805112ea267c0098319005a2b22009c05b0002266c1f1846b00a225d4012801b12aa0d843e987cf0fa220143e287390ffa011c4c280b5131a043c027831b0096051c30892ef0976127c0098998809711ac1b087cf0eea18c4367908504ce012c166404f931a255402d86ff108a268437d82e900d9004e937805112ea0c6c0d9898d228e0e2c2be82d3208e004c0e4808502ba4af2000c00d009e00041a68031004a11bc00290e31591013e000804f0c0a22940518031113a356c2188fbb23aa106c7d2404f8062009402081ea8003013c0cb92e9004a02f405180311b7600940ed8000809f0094083810908e611bc00080310146013c0ed8dba809f00c40a088a50bbe0d548cf815d10e2143c027836703a2076439680bf024e107421784b51f5500960128a450142023432a80a312c600441f38031004a29148bf8a3f139a014450c806b0c22019a035c4af1f2e20347cf86310a420d3a033c0fb06360a3a012c08d08d200940548a3b0022019c2d78a19011a195405186f90282273430d84b32312202440187c10f2e1ff403e806b147a28c425a807081530044012896307ce023432a80a3006211bc7c8406792c600441f3808d0caa028c0188f9c804b004404686550146258c1f380311f3a014450c802510022732012ca3f0022023432a846b12c6014450c818b0d420f9c05487d10ffa1ce43e78889004a4a545184025896216b4012873300ce061a063c0d91eae106c787409da4fa027200bc655002d022e8a4808a818b0e6c047407d8c6e117418f407183e21b7a036c689004a04dc3dc877b103a019e31a8633102900963ba86ff026e1a248be87b905e60bc43bd86ab204e17dc012404b83d208ba023c639056215b4334403980c2038a00bc571001500260028017029d001e00383ab075e011c1a690dd001200e41458353080a049494d850b214e46dc025807101d9012e0158093003a019a01cc00910d5001e003804721ba070a003ca770756001c1e8808e800f205c00a822b00a20eac8bf8107017a01b401c852d000e012c35283f90c9616cc3f587ef1fea1d3c9248d8a80970f440224039902e041c1d7804b00fa00e42178ce880fb205c02583ab020e0ebc00a822b00a201f41bd80c5018e2cac2178e58818f10bc7be40c59a7604446b1407d9f7e10bc6b3406d80a24a9484685e30bc21a2c1ec8f811cb601b43e4400787560ebc00380388033065c23780f1250e181400c873d00aa010403e400b80160042059c3d1002a1adc35983ad01660ea406281050a9a0012062c51d159902ce3168629064d00a601480b2803f00a400f40c180520eca043c029010d00460148010817300a414440a9805202a202fc02900bd02be014886e815700a408c40a780520b8a051c0290b3d025e01480e680d300a4034409580521742046c029011902460148c32811f00a44d2408b805226a203cc0290e3101d6014898e80b700a44ce405780522562024c02913850116014808e806300a42c5402f805e00a401889fb04ae2562018c25b04b22552017c0290061001e01485370bc201441d8802f233a3dec81f87eb0fde3fdc3a781ad2492001c6b083bd020e031a017c029005e467c0ee85e101a601441bd8bf31ec601141d5823719620b94617810d015e022c0db87490cb2197432b85930b221d84817822904ca16d43c481850fb10116017837b03ba113c7a1402f8bc20114017919f03ba159c1c28cc700f20432022c029005e4bd41c289a5077a0eac0248f76805f00bc1d58029012d00be01485e101a61b2c1db804300aa041c0178433079a000a01ccdd9233a37bc8cf837b1b8e21ec0838846806f015c014c59d0696229402290db0416041c0149047012a31c440585ea80530d2c1058107114a01140298517005231c401540298416014487e831101720d2c4388045020e0a2c08488a50122177c86d90fd005208c411c871b0846016c84584ab08e900d62ab836d006d00a61a5803f0de2229441d4003a33e04241504001806a00a403a8d9101ca3a3400a82010006175c08580910072436c118800103e2229408a880b020e005c0ca8e8f0f92107463887491d0a04fc8178239207e1c6c4268e808073000c0008d910006175c7468107002e1cac0ca8e8f110e00e420e820f1d0a0dc471640039b22005402b80630146000c0838017032a3a3c20e8e850b4647a41d680c10099000e0f28dff1d1a0afc026839906f238b411580028147028c15f8e8d009a2bb42f084651375028e00a8057046207940838017110e0654747841d06e23a1203ac029006a43f403a801709224bac171407580ea364445581e51bfe073400a820100ee1c9c73f4075a05243f4006917f0b0a017c3478e8e805300d47458d9103ba3a342ee804d0bd600440f380291d0201241bd83bd228239fa014ce8b1b22077474685dd0bd600440f380510daa00141e18107049a065492487490ec23a346c881dd00520eb4576854a8093) (ReplayFast.packedGroup 5 0x467c00785d9004900160018adb0009001e00480030062001c06f8107006e07ac06a4007851e000c004803106362b6c002805f002d000e00680070006002404a40038006041c0e6800b013d0036001885d0071001e00180550035000e0048007233a00340488035000500360068007233a002404a828b004e0334019400d800e00248ce8095004608c48968791011d001e003919f03ce000c05d914100320034059833a8033079c0019141046e494c1da83bb07360064916400d83ce450402e822b20ad001e003828f05160c1471e91b70079001e00680070462010c0f3828b02121732006c02d051e0c6c1648009001a01e427483ba801b08c40f383f30a8a0a2c23d811e8013003400f857f01a2002200fc1e7013a01840e0801f10ca284401480e3005607d407c401b820603f400d80e2801315e48ce807703ca44b428d808f019200bc08380828007000c004403d800603a201bc003070d00ce0018820805f000c0a7402580063fba010c003170500760018d9a802f000c6fb4005802e0232001c02500060014005c06f233a040c08380d701fa468c00a8adb0036044c07d80d500be002c2348fba800b0054001810301fa0104002801d01f60194018806900a624fc0108237045e01cc143807b107d008608382830eae22ca002c01d000601049788004803b000c08180fd016d006e0ce80ac8007005400d8003008622940ae8feb21ba143c00e8c708007000c0cb801b00420d542878543051e0a2c182802f18e216ec39e8007046208e40f3402f8006006c1aa85430516065c8828271000e00cc118401b8042000c05280050c0a02ea001c01500420094001803f0132024c56d802f075e0eac0038341105a00dc94a83d1011e006c0308e3d00fe12142a180cf10d500de18d919f113d00be010802f014a079c090802f0042000c0398028805f000c010802d8d7600a63b580048007008401282310fe608dc9549253060a00a4016919f03e6010c00d81e71c7a215c11c83710006067c1d4886107a2036c047885106b5006e00d8011012e022401780b90e2202ba016d2a9005208dc1189253004207cc01680a504fe00840f38063022608e405880370fca026a01bc109174a48b41dd402d846215141458087005707cc0f3811304f2047a014c2310042007c50880290c4607d406180c9042e00ac08f800c805744b40da88b28053008400f925325520a2c1dd83b5005203142644029809a0eec1da8a010079007e02187ad0212007a013c03f0d762162010c03700420794011912d0181008601b81e5225a00840478022804345fc012803703ca44b46bc805100c2018c8ce80230116)) (q (ReplayFast.packedGroup 1 0x240018031000a00840038611003a2b6c000808d065e0cac00982b301020ab4008827f06360c1411280ef055241b405780b921c600ec318868908c6) (ReplayFast.packedGroup 0 0x2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27415 : (runProg 6 (evenMask 217) (s27415,get4 s27415 0) p27415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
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
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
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
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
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
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 45] [30] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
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
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  intro h24 h36 h42 h68 h72 h76 h82 h87 h88 h90 h92 h100 h102 h104 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s27415 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,Z5168,Z1076,Z1076⟩,⟨(R Z2130 u106 106),Z6608,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2946 113),(R Z7334 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z244,Z4188,Z244,Z244⟩,⟨(R u90 Z1324 90),Z5405,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2313,(R (R Z6915 u82 82) u118 118),Z2313,Z2313⟩,⟨(R Z3122 u92 92),(R Z7644 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),Z4552,(R u76 (R u68 Z600 68) 76),(R u76 (R u68 Z600 68) 76)⟩,⟨Z1529,Z5854,Z1529,Z1529⟩,⟨(R u49 Z2515 49),(R Z7108 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),(R Z7732 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z758,(R Z4798 u72 72),Z758,Z758⟩,⟨(R u36 Z1830 36),(R Z6220 u82 82),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2691,(R Z7192 u82 82),Z2691,Z2691⟩,⟨Z3614,(R Z7815 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1092 24),Z5204,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u42 Z2148 42),(R Z6643 u104 104),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z2992,(R Z7382 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z309 15),Z4271,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1381,Z5639,Z1381,Z1381⟩,⟨(R u42 Z2349 42),Z6984,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3177,(R Z7661 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),Z4684,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1550,Z6063,Z1550,Z1550⟩,⟨(R u113 Z2537 113),Z7128,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3322,(R (R Z7752 u104 104) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4858 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1905 102),Z6336,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2739 113),(R Z7238 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3670,(R (R Z7832 u104 104) u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4004 u72 72),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5265,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2218,Z6675,Z2218,Z2218⟩,⟨(R u127 Z3045 127),Z7456,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4440,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1464,Z5706,Z1464,Z1464⟩,⟨(R u102 Z2388 102),(R Z7021 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3225 u118 118),(R (R Z7680 u92 92) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z705,Z4720,Z705,Z705⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6132,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),Z7147,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,Z7770,Z3465,Z3465⟩⟩,⟨⟨(R u87 Z950 87),(R Z4901 u72 72),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1983,Z6535,Z1983,Z1983⟩,⟨(R u63 Z2823 63),(R (R Z7258 u82 82) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3722,Z7850,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z4048 u72 72),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R u24 (R Z1204 u23 23) 24),Z5344,(R u24 (R Z1204 u23 23) 24),(R u24 (R Z1204 u23 23) 24)⟩,⟨Z2248,(R Z6884 u82 82),Z2248,Z2248⟩,⟨Z3091,(R Z7581 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z512,Z4502,Z512,Z512⟩,⟨(R Z1497 u95 95),Z5752,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2476,(R Z7047 u82 82),Z2476,Z2476⟩,⟨(R u127 Z3253 127),(R Z7703 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4772 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1782,Z6167,Z1782,Z1782⟩,⟨(R u113 Z2635 113),Z7167,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3547,Z7791,Z3547,Z3547⟩⟩,⟨⟨(R u24 Z988 24),Z5083,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2040,Z6568,Z2040,Z2040⟩,⟨(R u24 Z2875 24),(R Z7278 u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1080 24),Z5186,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2135,(R Z6623 u118 118),Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R Z7342 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4211,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5412,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2326,Z6935,Z2326,Z2326⟩,⟨(R u63 Z3128 63),(R Z7648 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 (R u68 Z609 68) 76),Z4632,(R u76 (R u68 Z609 68) 76),(R u76 (R u68 Z609 68) 76)⟩,⟨(R u90 Z1533 90),Z5858,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2524 49),(R Z7112 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3293 127),Z7737,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4836 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 (R Z1844 u4 4) 36),(R (R Z6228 u82 82) u118 118),(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨(R Z2697 u100 100),(R (R Z7200 u82 82) u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3619,(R Z7820 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3951,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1096,Z5235,Z1096,Z1096⟩,⟨(R u42 Z2152 42),(R Z6651 u104 104),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u90 Z3004 90),Z7396,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z344 79),Z4298,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5648,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u42 Z2355 42),(R Z6994 u104 104),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3196,(R (R Z7668 u92 92) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z671,Z4694,Z671,Z671⟩,⟨Z1606,Z6079,Z1606,Z1606⟩,⟨Z2541,Z7132,Z2541,Z2541⟩,⟨Z3378,Z7756,Z3378,Z3378⟩⟩,⟨⟨(R Z885 u26 26),(R Z4881 u72 72),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1955 102),(R Z6423 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2750 u118 118),(R Z7244 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3684,Z7836,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4018 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5289,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2229,(R Z6683 u118 118),Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R Z7469 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4460,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,Z5729,Z1470,Z1470⟩,⟨(R Z2397 u106 106),(R Z7029 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3229 u118 118),(R (R Z7685 u92 92) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z711,Z4728,Z711,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6140,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),(R Z7154 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,(R Z7777 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u87 Z961 87),Z5060,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2002,(R Z6543 u104 104),Z2002,Z2002⟩,⟨(R u127 Z2840 127),(R Z7262 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4140,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1256 u26 26),Z5360,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u42 (R u36 Z2256 36) 42),Z6896,(R u42 (R u36 Z2256 36) 42),(R u42 (R u36 Z2256 36) 42)⟩,⟨Z3096,Z7594,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z531 15),Z4512,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,Z5826,Z1503,Z1503⟩,⟨Z2492,(R (R Z7051 u82 82) u118 118),Z2492,Z2492⟩,⟨(R u127 Z3258 127),(R Z7715 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4780 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1812 u100 100),(R Z6195 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2657 36),Z7171,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3561,(R Z7797 u104 104),Z3561,Z3561⟩⟩,⟨⟨Z1023,Z5087,Z1023,Z1023⟩,⟨Z2050,(R Z6576 u104 104),Z2050,Z2050⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7284 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1084,Z5191,Z1084,Z1084⟩,⟨(R u42 Z2140 42),(R Z6631 u104 104),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2965,(R Z7355 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u102 Z282 102),Z4242,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1341,Z5587,Z1341,Z1341⟩,⟨Z2338,(R Z6972 u92 92),Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R (R Z7653 u92 92) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4640,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1538 90),Z5864,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2528 113),(R (R Z7116 u92 92) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3297 127),(R Z7741 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4847 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),Z6264,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2701 49),(R (R Z7228 u82 82) u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3652,(R Z7824 u104 104),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z35,(R Z3980 u72 72),Z35,Z35⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z5247,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R u42 Z2156 42),Z6659,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3018,(R (R Z7427 u92 92) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z375 u4 4),Z4303,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1403,Z5660,Z1403,Z1403⟩,⟨Z2364,Z7005,Z2364,Z2364⟩,⟨Z3201,(R (R Z7672 u92 92) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z691,Z4704,Z691,Z691⟩,⟨Z1629,Z6091,Z1629,Z1629⟩,⟨(R u49 Z2545 49),Z7136,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,Z7760,Z3395,Z3395⟩⟩,⟨⟨(R Z889 u26 26),(R Z4891 u72 72),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6456 u92 92),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R Z2774 u38 38),(R Z7248 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3696,(R Z7842 u118 118),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4030 u72 72),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1196 24),Z5304,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2238,(R Z6695 u118 118),Z2238,Z2238⟩,⟨(R u127 Z3063 127),(R Z7473 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,Z4472,Z459,Z459⟩,⟨Z1479,Z5741,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7036 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7690 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z718,(R Z4755 u72 72),Z718,Z718⟩,⟨(R u42 (R u36 Z1727 36) 42),Z6148,(R u42 (R u36 Z1727 36) 42),(R u42 (R u36 Z1727 36) 42)⟩,⟨(R u49 Z2610 49),Z7158,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R Z7781 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z972,Z5070,Z972,Z972⟩,⟨(R Z2027 u104 104),Z6551,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),(R Z7266 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4166,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1264 90),Z5369,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u76 Z2278 76),(R (R Z6905 u82 82) u92 92),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3108,(R Z7614 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4532,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1510,Z5831,Z1510,Z1510⟩,⟨(R Z2502 u104 104),(R Z7061 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3265 63),Z7720,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4786 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R Z6204 u82 82),Z1817,Z1817⟩,⟨(R u36 Z2667 36),(R Z7178 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3582,(R Z7802 u104 104),Z3582,Z3582⟩⟩,⟨⟨(R u87 Z1051 87),Z5125,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u42 Z2087 42),Z6584,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R Z7288 u82 82) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1088 24),Z5197,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u42 Z2144 42),(R Z6636 u104 104),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2976,(R Z7378 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u102 Z293 102),Z4262,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1355,Z5626,Z1355,Z1355⟩,⟨Z2344,(R Z6977 u92 92),Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R Z7657 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4648,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1543 90),Z5869,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2532 113),(R Z7121 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3316,Z7747,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z794 79),(R Z4854 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1897,Z6292,Z1897,Z1897⟩,⟨(R u49 Z2712 49),(R (R Z7233 u82 82) u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3661,(R (R Z7828 u104 104) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3988 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1167 87),Z5260,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2210,(R Z6667 u118 118),Z2210,Z2210⟩,⟨(R u63 Z3025 63),(R Z7446 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4310,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5694,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2378,(R Z7017 u104 104),Z2378,Z2378⟩,⟨Z3216,(R (R Z7676 u92 92) u118 118),Z3216,Z3216⟩⟩,⟨⟨Z696,Z4712,Z696,Z696⟩,⟨(R (R (R Z1657 u88 88) u92 92) u95 95),(R Z6103 u82 82),(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R (R Z1657 u88 88) u92 92) u95 95)⟩,⟨(R u49 Z2549 49),Z7142,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R Z7766 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R Z940 u23 23),(R Z4897 u72 72),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6507 u104 104),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R Z2779 u38 38),(R Z7252 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3716,(R Z7846 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4038 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1200 24),Z5310,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u42 Z2243 42),Z6707,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3082,(R Z7484 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u90 Z491 90),Z4492,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1491,Z5748,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7043 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7695 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z723,(R Z4765 u72 72),Z723,Z723⟩,⟨(R u36 Z1770 36),Z6156,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2624 113),Z7163,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,Z7787,Z3517,Z3517⟩⟩,⟨⟨Z979,Z5076,Z979,Z979⟩,⟨(R u36 Z2036 36),Z6560,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u24 Z2863 24),(R (R Z7274 u82 82) u104 104),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4176,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1271 90),Z5393,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2300,(R (R Z6910 u82 82) u104 104),Z2300,Z2300⟩,⟨Z3118,(R Z7639 u92 92),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z556 79),Z4542,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1520,Z5835,Z1520,Z1520⟩,⟨(R u49 Z2509 49),Z7067,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),Z7727,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4793 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1823 36),(R Z6212 u82 82),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2682,(R (R Z7186 u82 82) u118 118),Z2682,Z2682⟩,⟨Z3595,Z7811,Z3595,Z3595⟩⟩,⟨⟨(R u87 Z1063 87),Z5144,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2109,(R Z6595 u118 118),Z2109,Z2109⟩,⟨(R u49 Z2930 49),(R (R Z7292 u82 82) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1077 24),Z5178,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2131 u106 106),Z6611,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2947 113),(R (R Z7336 u92 92) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,Z4190,Z247,Z247⟩,⟨(R u90 Z1333 90),Z5406,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2315,(R Z6916 u82 82),Z2315,Z2315⟩,⟨(R Z3123 u92 92),(R (R Z7645 u92 92) u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4626,(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1530,Z5855,Z1530,Z1530⟩,⟨(R u49 Z2518 49),(R Z7109 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),(R Z7734 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4826 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1832 36),(R Z6221 u82 82),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2694 u100 100),(R Z7193 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3615,(R Z7817 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1093,Z5205,Z1093,Z1093⟩,⟨(R u42 Z2149 42),(R (R Z6647 u104 104) u118 118),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u90 Z2995 90),Z7383,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4272,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1382,Z5640,Z1382,Z1382⟩,⟨Z2351,(R Z6985 u104 104),Z2351,Z2351⟩,⟨Z3182,(R Z7662 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z659 79),Z4688,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6064,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z7129,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R Z7753 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4877 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1906 102),Z6339,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2743 113),(R Z7240 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3680,Z7833,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4006 u72 72),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5266,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2219,Z6676,Z2219,Z2219⟩,⟨(R u127 Z3049 127),(R Z7459 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4448,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1465,Z5707,Z1465,Z1465⟩,⟨(R u102 Z2389 102),Z7022,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3226,(R Z7681 u92 92),Z3226,Z3226⟩⟩,⟨⟨Z707,Z4722,Z707,Z707⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6135,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),Z7151,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3467,Z7772,Z3467,Z3467⟩⟩,⟨⟨Z951,(R Z4902 u72 72),Z951,Z951⟩,⟨Z1989,Z6536,Z1989,Z1989⟩,⟨(R Z2829 u23 23),(R Z7259 u82 82),(R Z2829 u23 23),(R Z2829 u23 23)⟩,⟨Z3724,(R Z7851 u118 118),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z4126,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R u24 (R Z1205 u23 23) 24),Z5348,(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨(R u36 Z2250 36),(R Z6889 u92 92),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3092,Z7583,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z524 15),Z4504,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1499 u95 95),Z5823,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2477,(R Z7048 u82 82),Z2477,Z2477⟩,⟨(R u127 Z3254 127),Z7707,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4773 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1791,Z6168,Z1791,Z1791⟩,⟨(R u113 Z2636 113),(R Z7168 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3553,Z7793,Z3553,Z3553⟩⟩,⟨⟨(R Z994 u4 4),Z5084,(R Z994 u4 4),(R Z994 u4 4)⟩,⟨(R u36 Z2047 36),Z6571,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u24 Z2878 24),(R Z7279 u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1081,Z5187,Z1081,Z1081⟩,⟨(R u42 Z2137 42),(R Z6624 u118 118),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u113 Z2956 113),(R Z7346 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4212,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5413,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2328,(R Z6939 u104 104),Z2328,Z2328⟩,⟨(R u63 Z3136 63),(R Z7649 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4634,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1534,Z5859,Z1534,Z1534⟩,⟨(R u113 Z2525 113),(R Z7113 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3294 127),Z7738,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4837 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R Z6231 u82 82),Z1871,Z1871⟩,⟨(R Z2698 u100 100),(R Z7201 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3620,(R (R Z7821 u104 104) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,Z5243,Z1110,Z1110⟩,⟨(R u42 Z2153 42),(R Z6652 u104 104),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u90 Z3006 90),(R Z7397 u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z4300,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5650,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2358,Z6995,Z2358,Z2358⟩,⟨Z3198,(R (R Z7669 u92 92) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z688,Z4696,Z688,Z688⟩,⟨(R u24 Z1617 24),Z6080,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2542 49),Z7133,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3380,(R Z7757 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R Z886 u26 26),(R Z4882 u72 72),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1957 102),Z6428,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2755,(R Z7245 u82 82),Z2755,Z2755⟩,⟨Z3686,Z7837,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z88,(R Z4020 u72 72),Z88,Z88⟩,⟨(R u24 Z1193 24),Z5290,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2230,Z6687,Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R Z7470 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4464,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,Z5738,Z1471,Z1471⟩,⟨Z2401,Z7030,Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R Z7686 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z714,Z4732,Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6143 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),(R Z7155 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R Z7778 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z967,Z5061,Z967,Z967⟩,⟨Z2015,(R Z6544 u104 104),Z2015,Z2015⟩,⟨(R u127 (R u87 Z2841 87) 127),(R (R Z7263 u82 82) u118 118),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4142,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1259 u26 26),Z5361,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u36 Z2259 36),(R Z6899 u118 118),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3099,(R Z7598 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4522,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1504,Z5827,Z1504,Z1504⟩,⟨Z2493,(R Z7052 u82 82),Z2493,Z2493⟩,⟨(R u127 Z3260 127),(R (R Z7716 u104 104) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4781 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1813 u100 100),(R Z6196 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2664 36),(R Z7172 u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3572,(R Z7798 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R Z1044 u23 23),Z5116,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2054 u38 38),Z6579,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R Z7285 u82 82) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1085,Z5192,Z1085,Z1085⟩,⟨(R u42 Z2141 42),(R Z6632 u104 104),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2966,Z7356,Z2966,Z2966⟩⟩,⟨⟨(R u102 Z283 102),Z4246,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1343,Z5595,Z1343,Z1343⟩,⟨Z2339,(R Z6973 u92 92),Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R Z7654 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4642,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1539 90),Z5865,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2529 113),(R Z7117 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),Z7742,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4848 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1893 u38 38),(R Z6267 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2705 49),(R (R Z7229 u82 82) u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3654,(R (R Z7825 u104 104) u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3984 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5255,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2189,Z6660,Z2189,Z2189⟩,⟨(R u63 Z3019 63),(R Z7429 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z406,Z4304,Z406,Z406⟩,⟨Z1412,Z5661,Z1412,Z1412⟩,⟨(R u42 Z2367 42),(R Z7007 u118 118),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3209,(R Z7673 u92 92),Z3209,Z3209⟩⟩,⟨⟨Z693,Z4706,Z693,Z693⟩,⟨(R (R (R Z1653 u88 88) u92 92) u95 95),(R Z6095 u118 118),(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R (R Z1653 u88 88) u92 92) u95 95)⟩,⟨(R u49 Z2546 49),(R Z7138 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,(R Z7761 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z917,(R Z4894 u72 72),Z917,Z917⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6476 u92 92),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2776 u38 38),(R Z7249 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3697,Z7843,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4032 u72 72),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 Z1197 24),Z5307,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2240,Z6699,Z2240,Z2240⟩,⟨Z3068,(R Z7477 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4482,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1481,Z5743,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7037 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),Z7691,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z719,(R Z4756 u72 72),Z719,Z719⟩,⟨(R u102 Z1757 102),Z6151,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2621 113),Z7159,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,Z7782,Z3500,Z3500⟩⟩,⟨⟨Z974,Z5071,Z974,Z974⟩,⟨(R Z2028 u104 104),Z6552,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z7271 u82 82),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4168,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1265 90),Z5370,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u76 Z2287 76),(R Z6906 u82 82),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3109,(R Z7615 u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z550 79),Z4536,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1514,Z5832,Z1514,Z1514⟩,⟨Z2503,Z7062,Z2503,Z2503⟩,⟨(R u63 Z3266 63),Z7724,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4787 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1819 36),(R (R Z6207 u82 82) u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2669,(R (R Z7181 u82 82) u104 104),Z2669,Z2669⟩,⟨Z3585,Z7803,Z3585,Z3585⟩⟩,⟨⟨(R u87 Z1052 87),Z5134,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R u42 Z2089 42),Z6585,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2912,(R Z7289 u82 82),Z2912,Z2912⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1089 24),Z5200,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u42 Z2145 42),(R Z6639 u104 104),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u42 Z2977 42),(R Z7379 u104 104),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R Z294 u72 72),Z4268,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1356,Z5628,Z1356,Z1356⟩,⟨Z2345,(R Z6979 u92 92),Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R (R Z7658 u92 92) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4676,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1544 90),Z5870,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2533 113),Z7122,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R Z7748 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4855 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1899 102),Z6311,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2717 49),(R (R Z7235 u82 82) u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3665,(R Z7829 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3998 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1168 87),Z5262,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2212,(R Z6668 u118 118),Z2212,Z2212⟩,⟨(R u63 Z3031 63),Z7448,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4422,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5698,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u102 Z2382 102),(R Z7018 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3219,(R Z7677 u92 92),Z3219,Z3219⟩⟩,⟨⟨Z697,Z4714,Z697,Z697⟩,⟨Z1659,(R Z6104 u82 82),Z1659,Z1659⟩,⟨(R u49 Z2550 49),(R Z7143 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,Z7767,Z3456,Z3456⟩⟩,⟨⟨Z941,(R Z4898 u72 72),Z941,Z941⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6511,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨Z2806,(R Z7254 u82 82),Z2806,Z2806⟩,⟨Z3718,Z7847,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4040 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1201 24),Z5311,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u42 (R u36 Z2244 36) 42),Z6708,(R u42 (R u36 Z2244 36) 42),(R u42 (R u36 Z2244 36) 42)⟩,⟨Z3085,(R Z7486 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z496 76),Z4494,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1494 u95 95),Z5749,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7044 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7698 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4767 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1771 36),Z6159,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2632 113),Z7164,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,Z7788,Z3524,Z3524⟩⟩,⟨⟨(R u24 Z981 24),Z5077,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u36 Z2037 36),(R Z6563 u118 118),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2871,(R (R Z7275 u82 82) u104 104),Z2871,Z2871⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4180,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1287,Z5394,Z1287,Z1287⟩,⟨Z2303,(R Z6912 u82 82),Z2303,Z2303⟩,⟨(R Z3119 u92 92),(R Z7640 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z557 79),Z4544,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1522 u26 26),Z5836,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2510 49),(R Z7075 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3270 63),(R Z7728 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4795 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1824 36),(R Z6215 u82 82),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2684,(R Z7187 u82 82),Z2684,Z2684⟩,⟨Z3596,Z7812,Z3596,Z3596⟩⟩,⟨⟨(R u87 Z1064 87),Z5145,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2121,Z6599,Z2121,Z2121⟩,⟨(R u49 Z2932 49),(R Z7300 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1078 24),Z5179,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2133 u106 106),Z6612,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),(R Z7338 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z249,Z4204,Z249,Z249⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5409,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2318,(R Z6925 u104 104),Z2318,Z2318⟩,⟨Z3124,(R Z7646 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z604 76),Z4628,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u90 Z1531 90),Z5856,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2519 49),(R Z7110 u92 92),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3291 127),Z7735,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4827 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1835 36),(R Z6223 u82 82),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2695,(R (R Z7195 u82 82) u104 104),Z2695,Z2695⟩,⟨Z3616,(R Z7818 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1094,Z5206,Z1094,Z1094⟩,⟨(R u42 Z2150 42),(R (R Z6648 u104 104) u118 118),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u90 Z2998 90),Z7387,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z341 79),Z4290,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5643,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2352,Z6989,Z2352,Z2352⟩,⟨Z3194,(R Z7664 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),Z4690,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6067,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),(R Z7130 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3326,Z7754,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4879 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,(R Z6344 u118 118),Z1912,Z1912⟩,⟨(R u113 Z2744 113),(R (R Z7241 u82 82) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3682,Z7834,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4007 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z5267,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2223,Z6679,Z2223,Z2223⟩,⟨(R u127 Z3050 127),(R Z7461 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4456,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1468,Z5726,Z1468,Z1468⟩,⟨Z2390,Z7026,Z2390,Z2390⟩,⟨(R Z3227 u118 118),(R Z7682 u92 92),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z708,Z4724,Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6136,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7152 u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3488,Z7775,Z3488,Z3488⟩⟩,⟨⟨Z952,(R Z4903 u72 72),Z952,Z952⟩,⟨Z1999,Z6539,Z1999,Z1999⟩,⟨(R u127 Z2834 127),(R Z7260 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3733,(R Z7852 u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),Z4128,(R (R (R u68 Z190 68) u72 72) u100 100),(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨(R u24 Z1208 24),Z5349,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u42 (R u36 Z2253 36) 42),Z6891,(R u42 (R u36 Z2253 36) 42),(R u42 (R u36 Z2253 36) 42)⟩,⟨Z3093,(R Z7590 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z525 15),Z4508,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1500,Z5824,Z1500,Z1500⟩,⟨Z2478,(R Z7049 u82 82),Z2478,Z2478⟩,⟨(R u127 Z3255 127),(R Z7713 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4776 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R Z6175 u82 82),Z1808,Z1808⟩,⟨Z2645,Z7169,Z2645,Z2645⟩,⟨Z3555,Z7795,Z3555,Z3555⟩⟩,⟨⟨(R u68 Z1006 68),Z5085,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u36 Z2048 36),Z6572,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2880,(R Z7282 u82 82),Z2880,Z2880⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1082,Z5188,Z1082,Z1082⟩,⟨(R u42 Z2138 42),Z6627,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u113 Z2958 113),Z7348,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4236,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5415,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2329,(R Z6944 u118 118),Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R (R Z7650 u92 92) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,Z4636,Z618,Z618⟩,⟨Z1535,Z5860,Z1535,Z1535⟩,⟨(R u113 Z2526 113),(R Z7114 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),(R Z7739 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4838 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1885,(R Z6232 u82 82),Z1885,Z1885⟩,⟨(R Z2699 u100 100),(R (R Z7220 u82 82) u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3642,(R Z7822 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3970,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5244,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u42 Z2154 42),Z6655,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u90 Z3009 90),(R Z7424 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u24 Z356 24),Z4301,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1399,Z5651,Z1399,Z1399⟩,⟨(R u42 Z2360 42),(R Z6999 u118 118),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3199,(R (R Z7670 u92 92) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z689,Z4698,Z689,Z689⟩,⟨(R u24 Z1623 24),Z6083,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2543 49),Z7134,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3392,Z7758,Z3392,Z3392⟩⟩,⟨⟨Z887,(R Z4889 u72 72),Z887,Z887⟩,⟨(R u102 Z1959 102),Z6439,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2764,(R (R Z7246 u82 82) u118 118),Z2764,Z2764⟩,⟨Z3688,Z7839,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4026 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1194 24),Z5300,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2236,Z6688,Z2236,Z2236⟩,⟨(R u127 Z3061 127),(R Z7471 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4466,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1473,Z5739,Z1473,Z1473⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7032 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z7687 u92 92) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z715,(R Z4751 u72 72),Z715,Z715⟩,⟨Z1712,(R Z6144 u104 104),Z1712,Z1712⟩,⟨(R u49 Z2606 49),(R (R Z7156 u104 104) u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3495,(R Z7779 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z970,Z5062,Z970,Z970⟩,⟨Z2016,Z6547,Z2016,Z2016⟩,⟨(R u127 Z2846 127),(R Z7264 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4148,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1260 u26 26),Z5365,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2274,Z6900,Z2274,Z2274⟩,⟨Z3100,(R Z7612 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4524,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1508,Z5828,Z1508,Z1508⟩,⟨Z2496,Z7057,Z2496,Z2496⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7717 u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4782 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1814 u100 100),(R Z6199 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2665,(R (R Z7176 u82 82) u92 92),Z2665,Z2665⟩,⟨Z3575,(R Z7800 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R Z1045 u23 23),Z5119,(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2083,Z6580,Z2083,Z2083⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z7286 u82 82),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1086,Z5195,Z1086,Z1086⟩,⟨(R u42 Z2142 42),(R Z6633 u104 104),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u42 Z2968 42),Z7357,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u102 Z291 102),Z4248,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1344,Z5604,Z1344,Z1344⟩,⟨Z2342,(R (R Z6975 u92 92) u104 104),Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R Z7655 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4644,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1540,Z5866,Z1540,Z1540⟩,⟨(R u113 Z2530 113),Z7118,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),Z7743,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4851 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1894 u38 38),Z6276,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2706 49),(R (R (R Z7231 u82 82) u92 92) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3656,(R Z7826 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3986 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1127 u82 82) u118 118),Z5256,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2191,Z6663,Z2191,Z2191⟩,⟨(R u63 Z3023 63),(R Z7437 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4306,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5683,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u102 Z2376 102),(R Z7009 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3210,(R Z7674 u92 92),Z3210,Z3210⟩⟩,⟨⟨Z694,Z4708,Z694,Z694⟩,⟨(R (R Z1655 u92 92) u95 95),Z6099,(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨(R u49 Z2547 49),Z7139,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,Z7762,Z3418,Z3418⟩⟩,⟨⟨(R Z938 u23 23),(R Z4895 u72 72),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6483 u92 92),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R Z2777 u38 38),(R (R Z7250 u82 82) u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3703,(R Z7844 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4034 u72 72),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1198 24),Z5308,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2241,Z6700,Z2241,Z2241⟩,⟨Z3071,Z7479,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z486 76),Z4484,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1482,Z5744,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7041 u82 82) u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),Z7692,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z720,(R Z4757 u72 72),Z720,Z720⟩,⟨(R (R Z1762 u100 100) u106 106),Z6152,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2622 113),(R Z7161 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3503,Z7784,Z3503,Z3503⟩⟩,⟨⟨(R u24 Z975 24),Z5072,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2029,Z6555,Z2029,Z2029⟩,⟨(R u127 (R u87 Z2852 87) 127),(R (R Z7272 u82 82) u104 104),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4170,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1267 90),Z5371,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6907 u82 82),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3111,Z7618,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z551 79),Z4538,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1515,Z5833,Z1515,Z1515⟩,⟨(R Z2504 u104 104),Z7063,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3267 63),(R Z7725 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4788 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1820 36),(R (R Z6208 u82 82) u104 104),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2678,(R Z7183 u82 82),Z2678,Z2678⟩,⟨Z3589,Z7804,Z3589,Z3589⟩⟩,⟨⟨(R u87 Z1053 87),Z5135,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u42 Z2090 42),Z6587,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u49 Z2920 49),(R (R Z7290 u82 82) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1090 24),Z5202,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u42 Z2146 42),(R Z6640 u104 104),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u42 Z2979 42),(R Z7380 u104 104),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z300,Z4269,Z300,Z300⟩,⟨Z1364,Z5629,Z1364,Z1364⟩,⟨Z2347,(R (R Z6980 u92 92) u118 118),Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z7659 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4680,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1545 90),Z5871,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2534 113),Z7123,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R Z7749 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4856 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1900 102),Z6312,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2719 49),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3666,(R (R Z7830 u104 104) u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4000 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1171 87),Z5263,(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2214,Z6671,Z2214,Z2214⟩,⟨(R u63 Z3036 63),(R Z7451 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4426,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,Z5704,Z1447,Z1447⟩,⟨(R u102 Z2383 102),(R Z7019 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3222,(R Z7678 u92 92),Z3222,Z3222⟩⟩,⟨⟨Z702,Z4716,Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6112,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),Z7144,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,(R Z7768 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u87 Z948 87),(R Z4899 u72 72),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1977,Z6519,Z1977,Z1977⟩,⟨(R u63 Z2811 63),(R (R Z7255 u82 82) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3719,(R Z7848 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4044 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1202 24),Z5312,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u42 Z2245 42),(R Z6711 u118 118),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3086,(R Z7488 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4496,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R Z1495 u95 95),Z5750,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2454,(R Z7045 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3250 127),Z7700,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4768 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1772 36),Z6160,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2633 113),(R Z7165 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,(R Z7789 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u24 Z983 24),Z5080,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2038,(R Z6564 u118 118),Z2038,Z2038⟩,⟨(R u24 Z2872 24),(R (R (R Z7276 u82 82) u104 104) u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4184,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1320 90),Z5395,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2304,(R Z6913 u82 82),Z2304,Z2304⟩,⟨(R Z3120 u92 92),(R Z7642 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4548,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u90 Z1527 90),Z5837,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2511 49),Z7081,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),(R Z7730 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4796 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1826 36),(R Z6216 u82 82),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2686,(R (R Z7190 u82 82) u92 92),Z2686,Z2686⟩,⟨Z3602,(R Z7813 u118 118),Z3602,Z3602⟩⟩,⟨⟨(R u87 Z1065 87),Z5146,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2122,Z6600,Z2122,Z2122⟩,⟨(R u113 Z2940 113),(R Z7332 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1079 24),Z5183,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2134 u106 106),Z6619,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),(R Z7340 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z261,Z4210,Z261,Z261⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5410,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2319,(R Z6934 u92 92),Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R Z7647 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),Z4630,(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨(R u90 Z1532 90),Z5857,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2520 49),(R (R Z7111 u92 92) u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3292 127),Z7736,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4835 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 (R Z1843 u4 4) 36),(R (R Z6227 u82 82) u118 118),(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R Z2696 u100 100),(R Z7199 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3618,(R Z7819 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,Z5207,Z1095,Z1095⟩,⟨(R u42 Z2151 42),(R Z6649 u104 104),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3002,Z7391,Z3002,Z3002⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4294,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5647,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u42 Z2354 42),(R Z6990 u118 118),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3195,(R (R Z7667 u92 92) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z669,Z4692,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6075 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z7131,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3375,Z7755,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4880 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z6412,Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R Z7243 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3683,(R Z7835 u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4008 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5288,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2224,Z6680,Z2224,Z2224⟩,⟨(R u127 Z3051 127),Z7467,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4458,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1469,Z5728,Z1469,Z1469⟩,⟨(R u102 Z2394 102),Z7027,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3228 u118 118),(R Z7684 u92 92),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z710,Z4726,Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6139,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R Z7153 u104 104),Z2594,Z2594⟩,⟨Z3489,(R Z7776 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u87 Z960 87),Z5057,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2001,Z6540,Z2001,Z2001⟩,⟨(R u127 Z2837 127),(R Z7261 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3735⟩⟩,⟨⟨⟨Z194,Z4138,Z194,Z194⟩,⟨Z1235,Z5352,Z1235,Z1235⟩,⟨(R u42 Z2254 42),(R Z6894 u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3094,Z7592,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z529 15),Z4510,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1502,Z5825,Z1502,Z1502⟩,⟨Z2479,(R Z7050 u82 82),Z2479,Z2479⟩,⟨(R u127 Z3257 127),(R Z7714 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4778 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1809,(R Z6191 u82 82),Z1809,Z1809⟩,⟨Z2647,(R Z7170 u118 118),Z2647,Z2647⟩,⟨Z3559,(R Z7796 u118 118),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5086,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u36 Z2049 36),(R Z6575 u104 104),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7283 u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1083,Z5189,Z1083,Z1083⟩,⟨(R u42 Z2139 42),Z6628,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z2961,Z7350,Z2961,Z2961⟩⟩,⟨⟨(R Z273 u38 38),Z4240,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5416,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2330,(R Z6964 u104 104),Z2330,Z2330⟩,⟨(R u127 Z3151 127),(R Z7651 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4638,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1537 90),Z5863,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2527 113),(R Z7115 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),Z7740,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4846 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1891,Z6256,Z1891,Z1891⟩,⟨Z2700,(R (R Z7227 u82 82) u92 92),Z2700,Z2700⟩,⟨Z3645,(R Z7823 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3978 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5246,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u42 Z2155 42),Z6656,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3012 u106 106),(R Z7426 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u24 Z369 24),Z4302,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1401,Z5659,Z1401,Z1401⟩,⟨(R u42 Z2361 42),(R Z7002 u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3200,(R (R (R Z7671 u92 92) u104 104) u118 118),Z3200,Z3200⟩⟩,⟨⟨Z690,Z4700,Z690,Z690⟩,⟨(R u24 Z1624 24),Z6087,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2544 49),(R Z7135 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3394,Z7759,Z3394,Z3394⟩⟩,⟨⟨(R Z888 u26 26),(R Z4890 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1968 102),(R Z6455 u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2768,(R Z7247 u82 82),Z2768,Z2768⟩,⟨Z3694,Z7841,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4028 u72 72),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1195 24),Z5303,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2237,Z6691,Z2237,Z2237⟩,⟨(R u127 Z3062 127),(R (R Z7472 u104 104) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,Z4468,Z455,Z455⟩,⟨Z1478,Z5740,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7034 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),Z7688,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z717,(R Z4752 u72 72),Z717,Z717⟩,⟨(R u42 (R u36 Z1726 36) 42),Z6147,(R u42 (R u36 Z1726 36) 42),(R u42 (R u36 Z1726 36) 42)⟩,⟨(R u49 Z2608 49),(R Z7157 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3496,(R (R Z7780 u104 104) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u24 Z971 24),Z5069,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z2024 u104 104),Z6548,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R (R Z7265 u82 82) u104 104),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4160,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1262 90),Z5367,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u76 Z2275 76),(R Z6902 u82 82),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3105,(R Z7613 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4530,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1509,Z5830,Z1509,Z1509⟩,⟨(R Z2501 u104 104),Z7058,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3264,Z7718,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),(R Z4783 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1815 u100 100),(R Z6200 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2666 36),(R Z7177 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3581,(R (R Z7801 u104 104) u118 118),Z3581,Z3581⟩⟩,⟨⟨(R Z1046 u23 23),Z5124,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u42 Z2084 42),Z6583,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7287 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1087 24),Z5196,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u42 Z2143 42),(R Z6635 u104 104),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u42 Z2971 42),Z7361,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u102 Z292 102),Z4252,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1351,Z5605,Z1351,Z1351⟩,⟨Z2343,(R Z6976 u92 92),Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R Z7656 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4646,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1541,Z5867,Z1541,Z1541⟩,⟨(R u113 Z2531 113),Z7119,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3300 127),Z7744,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4853 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1896 u38 38),Z6283,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2707 49),(R (R Z7232 u82 82) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3658,(R Z7827 u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3987 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z5257,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2209,Z6664,Z2209,Z2209⟩,⟨(R u63 Z3024 63),(R Z7442 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4308,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1416 u26 26),Z5693,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2377,(R Z7016 u104 104),Z2377,Z2377⟩,⟨Z3215,(R Z7675 u92 92),Z3215,Z3215⟩⟩,⟨⟨Z695,Z4710,Z695,Z695⟩,⟨(R (R Z1656 u88 88) u95 95),Z6100,(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u49 Z2548 49),Z7140,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,Z7765,Z3451,Z3451⟩⟩,⟨⟨(R Z939 u23 23),(R Z4896 u72 72),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6495,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R Z2778 u38 38),(R Z7251 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3704,Z7845,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4036 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1199 24),Z5309,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2242,(R Z6703 u118 118),Z2242,Z2242⟩,⟨Z3073,Z7480,Z3073,Z3073⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4490,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1490,Z5747,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7042 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z7694,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z722,(R Z4764 u72 72),Z722,Z722⟩,⟨Z1765,Z6155,Z1765,Z1765⟩,⟨(R u113 Z2623 113),Z7162,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3514,Z7786,Z3514,Z3514⟩⟩,⟨⟨(R u24 Z977 24),Z5075,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u36 Z2035 36),Z6559,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2859,(R (R Z7273 u82 82) u104 104),Z2859,Z2859⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4172,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1268 90),Z5372,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2295,(R Z6908 u82 82),Z2295,Z2295⟩,⟨Z3114,(R Z7638 u92 92),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z555 79),Z4540,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,Z5834,Z1516,Z1516⟩,⟨(R Z2505 u104 104),Z7065,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3268 63),Z7726,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4791 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1821 36),(R Z6211 u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2680,(R Z7185 u82 82),Z2680,Z2680⟩,⟨Z3591,Z7808,Z3591,Z3591⟩⟩,⟨⟨Z1058,Z5136,Z1058,Z1058⟩,⟨(R u42 Z2093 42),Z6591,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u49 Z2921 49),(R Z7291 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1091 24),Z5203,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u42 Z2147 42),(R Z6641 u104 104),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R Z2987 u26 26),(R (R Z7381 u104 104) u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z305 15),Z4270,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1366,Z5638,Z1366,Z1366⟩,⟨Z2348,Z6983,Z2348,Z2348⟩,⟨(R u127 Z3166 127),(R (R Z7660 u92 92) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4682,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1546,Z5872,Z1546,Z1546⟩,⟨(R u113 Z2535 113),Z7125,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z7751 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4857 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1901 102),(R Z6323 u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2738 113),(R (R Z7237 u82 82) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3668,(R Z7831 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4002 u72 72),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1174 87),Z5264,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2217,Z6672,Z2217,Z2217⟩,⟨(R u63 Z3037 63),(R Z7454 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4438,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1452,Z5705,Z1452,Z1452⟩,⟨Z2384,(R (R Z7020 u104 104) u118 118),Z2384,Z2384⟩,⟨(R Z3224 u118 118),(R Z7679 u92 92),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z704,Z4718,Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6131,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),Z7146,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3460,(R Z7769 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u87 Z949 87),(R Z4900 u72 72),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1978,Z6523,Z1978,Z1978⟩,⟨(R u63 Z2814 63),(R Z7256 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3721,(R Z7849 u118 118),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4046 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R Z1203 u23 23) 24),Z5341,(R u24 (R Z1203 u23 23) 24),(R u24 (R Z1203 u23 23) 24)⟩,⟨(R u36 Z2247 36),(R Z6712 u118 118),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3087,(R Z7573 u92 92),Z3087,Z3087⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4500,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R Z1496 u95 95),Z5751,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2475,(R (R Z7046 u82 82) u104 104),Z2475,Z2475⟩,⟨(R u127 Z3251 127),Z7702,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4771 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1773 36),(R Z6164 u118 118),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2634 113),Z7166,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3546,Z7790,Z3546,Z3546⟩⟩,⟨⟨Z985,Z5082,Z985,Z985⟩,⟨Z2039,Z6567,Z2039,Z2039⟩,⟨(R u24 Z2874 24),(R (R Z7277 u82 82) u104 104),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4186,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1321 90),Z5404,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2312,(R Z6914 u82 82),Z2312,Z2312⟩,⟨(R Z3121 u92 92),(R Z7643 u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u76 Z595 76),Z4550,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1528,Z5853,Z1528,Z1528⟩,⟨(R u49 Z2514 49),(R Z7107 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),Z7731,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4797 u72 72),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u36 Z1829 36),(R Z6219 u82 82),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2688,(R Z7191 u82 82),Z2688,Z2688⟩,⟨Z3613,Z7814,Z3613,Z3613⟩⟩,⟨⟨Z1074,Z5166,Z1074,Z1074⟩,⟨Z2125,(R Z6603 u104 104),Z2125,Z2125⟩,⟨(R u113 Z2943 113),(R Z7333 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27415 ok27415)
