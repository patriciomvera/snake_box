import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s12942 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 127553281785876) (lf 57349) (lf 57349)) (lf 138001394393267) (lf 16577781943) (lf 6862999529118679597084)) (node (node (lf 1286285) (lf 8560181064089500958776) (lf 1286285) (lf 1286285)) (lf 48933166948361) (lf 140754267586798) (lf 1135026961187029032)) (node (lf 270351) (lf 191321265094684) (lf 3244363) (lf 136347495825480)) (node (lf 6863008549520194945170) (lf 16846250155) (lf 4832387112) (lf 6376095832))) (node (node (node (lf 7158066364012550996100) (lf 103365502009386) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12685107381) (lf 136905641238713) (lf 1134992876326354972)) (node (lf 14161191059) (lf 1613965) (lf 3178765) (lf 981883680853655604)) (node (lf 270353) (lf 1990887) (lf 3490139) (lf 74772965220360)) (node (lf 103916265447603) (lf 1958119) (lf 85764591550480) (lf 9127559176))) (node (node (node (lf 11208302727) (lf 12348784696) (lf 11208302727) (lf 11208302727)) (lf 680003) (lf 16846315707) (lf 1135006070465789992)) (node (lf 12282159239) (lf 16443400341) (lf 3490079) (lf 1135009369000771642)) (node (lf 1035927981061849222) (lf 1099008067021611204) (lf 3285391) (lf 1044916484390510612)) (node (lf 101717107859607) (lf 16309182643) (lf 98960341893136) (lf 9002893888271801679880))) (node (node (node (lf 9195012228) (lf 129755526299716) (lf 9195012228) (lf 9195012228)) (lf 56630687948871) (lf 9445872513900345131196) (lf 136347495432232)) (node (lf 14698127515) (lf 135254360342678) (lf 3473729) (lf 7516831808)) (node (lf 1941675) (lf 66528037642313) (lf 3416479) (lf 909818390569893926)) (node (lf 4362543157) (lf 16980549861) (lf 136347495497744) (lf 107761535320076)))) (node (node (node (node (lf 90119) (lf 828743701471100948) (lf 90119) (lf 90119)) (lf 1126003273486385306) (lf 66528440295513) (lf 9297969746852769595420)) (node (node (lf 1171595) (lf 8560172059089269456956) (lf 1171595) (lf 1171595)) (lf 1663051) (lf 8658034801) (lf 819754092523339828)) (node (lf 778255) (lf 2097312) (lf 3490127) (lf 117655261069390)) (node (lf 8929061901273685835922) (lf 68727060930667) (lf 10939662376) (lf 76974940848136))) (node (node (node (lf 1409392645) (lf 101167015591986) (lf 1409392645) (lf 1409392645)) (lf 16980091061) (lf 1153058410315284664) (lf 963856087936253980)) (node (lf 3557007381) (lf 12322920488879339913230) (lf 3440913) (lf 98963563331636)) (node (lf 319523) (lf 1990851) (lf 3318163) (lf 909804096918732812)) (node (lf 103916265447573) (lf 1657395039200723052) (lf 85766739034128) (lf 7231952413996934955016))) (node (node (node (lf 13355901063) (lf 107764756545596) (lf 13355901063) (lf 13355901063)) (lf 1728707) (lf 9298289549712696230074) (lf 100063074762792)) (node (lf 3825377289) (lf 16376283284) (lf 3162411) (lf 963872580610670650)) (node (lf 57728185999369) (lf 6912794663) (lf 3178869) (lf 12348809272)) (node (lf 1107986675685277846) (lf 13724936103172250681396) (lf 98963563118608) (lf 74772965425160))) (node (node (node (lf 5033271307) (lf 15570108504) (lf 5033271307) (lf 5033271307)) (lf 98531217821735768159698950) (lf 1153060609204256956) (lf 119852807815208)) (node (lf 14698111115) (lf 8120901719) (lf 3178821) (lf 1135024762163740736)) (node (lf 1941645) (lf 108807751456828358694338600) (lf 3473791) (lf 1062952873400983612)) (node (lf 66524816023593) (lf 2023543) (lf 136347495825424) (lf 6936804511016068513804)))) (node (node (node (node (lf 1138821) (lf 101166210285606) (lf 1138821) (lf 1138821)) (lf 68723839311931) (lf 66527500640313) (lf 837755297832845340)) (node (node (lf 1224996691971784716) (lf 8707755023276515573828) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 12175328519691862294538) (lf 2105597) (lf 837768491569725492)) (node (lf 1319055) (lf 942187) (lf 3277139) (lf 1117012562409111630)) (node (lf 33538661834773) (lf 1941739) (lf 13086867520) (lf 93467615510536))) (node (node (node (lf 10000343173) (lf 127555295051826) (lf 10000343173) (lf 10000343173)) (lf 516151) (lf 8389615731) (lf 9298275991627431346204)) (node (lf 12147925125) (lf 12470512451469747699730) (lf 3293461) (lf 100060390490166)) (node (lf 1400995) (lf 7047258181) (lf 3228003) (lf 747678908379611156)) (node (lf 846777897163571348) (lf 7852679219) (lf 102258474024976) (lf 7231970428395444469768))) (node (node (node (lf 1140924421) (lf 12617187388) (lf 1140924421) (lf 1140924421)) (lf 11953940559313576148996) (lf 68727329235005) (lf 102259816349736)) (node (lf 10330428900450144256008) (lf 1761367) (lf 3424565) (lf 5235081280)) (node (lf 1342130965958639626) (lf 15638257831) (lf 3252619) (lf 13556768842)) (node (lf 3825655861) (lf 16712114419) (lf 1135009369000722448) (lf 1044909887320719368))) (node (node (node (lf 7453250302387237781643) (lf 134155988795496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1035945575395639430) (lf 909407) (lf 117653516173352)) (node (lf 51131384569877) (lf 104576584825608357357961242) (lf 3293509) (lf 1135043453861691456)) (node (lf 1958055) (lf 16644907238) (lf 13086818320) (lf 1062957271447494724)) (node (lf 12416630964) (lf 7986667575) (lf 85766202261532) (lf 97866467393556)))) (node (node (node (node (lf 1335431) (lf 129753513033766) (lf 1335431) (lf 1335431)) (lf 35738221977629) (lf 136905775554745) (lf 85766739329052)) (node (node (lf 3422724115) (lf 1044943972181147718) (lf 3422724115) (lf 3422724115)) (lf 1663173) (lf 3219847) (lf 98963563216948)) (node (lf 1318945) (lf 1990885) (lf 3211609) (lf 9127583752)) (node (lf 64325524332597) (lf 1957999) (lf 136352529055816) (lf 107761266884616))) (node (node (node (lf 2617319431) (lf 108863999754296) (lf 2617319431) (lf 2617319431)) (lf 11806492703664705568800) (lf 16980599019) (lf 98960878764072)) (node (lf 712727) (lf 133605361377491) (lf 3490073) (lf 1116992771199664182)) (node (lf 88859811120682653817520134) (lf 15906709733) (lf 3211625) (lf 891794096455729172)) (node (lf 93696104730989123407855638) (lf 16443662547) (lf 119852807553040) (lf 882780299661443080))) (node (node (node (lf 40134926016521) (lf 134153036005436) (lf 40134926016521) (lf 40134926016521)) (lf 1613957) (lf 139105067245757) (lf 5235015720)) (node (lf 1269787) (lf 103367511432038939215151126) (lf 3350935) (lf 136347495497792)) (node (lf 1925291) (lf 16577781927) (lf 3539321) (lf 15570108511)) (node (lf 3825655849) (lf 139104933028021) (lf 7516717072) (lf 7231790286609372577804))) (node (node (node (lf 1206973497100812292) (lf 7305793459875714990136) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 57730333745223) (lf 2105583) (lf 138546787237928)) (node (lf 720662262378037388) (lf 137453652033690) (lf 3227975) (lf 138546787237960)) (node (lf 92487031301390908245950482) (lf 7181262891) (lf 10939269160) (lf 111057050501194)) (node (lf 1531963) (lf 16712130743) (lf 981870486713860124) (lf 108861583835156))))) (node (node (node (node (node (lf 90117) (lf 129752305074196) (lf 90117) (lf 90117)) (lf 846779546229620890) (lf 16577650871) (lf 810733699129049116)) (node (node (lf 1171471) (lf 1044936275599753272) (lf 1171471) (lf 1171471)) (lf 57729259970569) (lf 8658067577) (lf 136347495825448)) (node (lf 778273) (lf 778331) (lf 3260747) (lf 138546787516488)) (node (lf 8929061901273753084066) (lf 15772246187) (lf 13086818344) (lf 129749620613208))) (node (node (node (lf 872488965) (lf 11409227818) (lf 872488965) (lf 872488965)) (lf 12685107357) (lf 141303956185273) (lf 85769423749148)) (node (lf 12013723795) (lf 1941645) (lf 3293453) (lf 98963563282484)) (node (lf 532513) (lf 1892547) (lf 3178845) (lf 1062924286098661384)) (node (lf 101716973740181) (lf 62129856946281) (lf 810733698323546128) (lf 127552476479496))) (node (node (node (lf 13355786375) (lf 127555697705016) (lf 13355786375) (lf 13355786375)) (lf 1614019) (lf 16846250203) (lf 100059853537320)) (node (lf 14429642887) (lf 16443285653) (lf 3162407) (lf 102259816464442)) (node (lf 31338833174537) (lf 1892455) (lf 3457393) (lf 1062930883168428052)) (node (lf 135802102669479) (lf 2007157) (lf 98960878764048) (lf 891787498916200456))) (node (node (node (lf 1122438) (lf 13288276038) (lf 1122438) (lf 1122438)) (lf 98531217821735768226848834) (lf 1153060609606975676) (lf 138546787123240)) (node (lf 12550627475) (lf 135254360244374) (lf 3506497) (lf 136347495546944)) (node (lf 12684976269) (lf 66528037642281) (lf 3539325) (lf 91265841168422)) (node (lf 3825639465) (lf 16980549813) (lf 138546787188752) (lf 9395961868)))) (node (node (node (node (lf 155659) (lf 882786896999645204) (lf 155659) (lf 155659)) (lf 1548349) (lf 66528306077785) (lf 819740898383806492)) (node (node (lf 1171591) (lf 891816086218522684) (lf 1171591) (lf 1171591)) (lf 12175328519692063694914) (lf 8658034753) (lf 819754093060210740)) (node (lf 86441664369572614215221262) (lf 843877) (lf 3539279) (lf 1117010363385823310)) (node (lf 1482805) (lf 68727060930661) (lf 136350381572136) (lf 81372987424776))) (node (node (node (lf 4630618117) (lf 103366038880306) (lf 4630618117) (lf 4630618117)) (lf 1135011022429913244) (lf 1121531563521933496) (lf 1134992876326469660)) (node (lf 10182836931262867980292) (lf 1728595) (lf 3457297) (lf 1135006070466002996)) (node (lf 352291) (lf 8929278100447367282850) (lf 3514795) (lf 76972190040076)) (node (lf 134702859493557) (lf 1657395039200723048) (lf 1134992876326060048) (lf 7305739390291907379208))) (node (node (node (lf 13356032135) (lf 108864268189756) (lf 13356032135) (lf 13356032135)) (lf 1613893) (lf 2072701) (lf 1135007169977434152)) (node (lf 5972860937) (lf 134154513055892) (lf 3260715) (lf 1135009369000886330)) (node (lf 1333122668064743462) (lf 16040927463) (lf 3195253) (lf 12617244732)) (node (lf 1107986675685179542) (lf 13724918087124272316468) (lf 1135006070465789968) (lf 1044909887320686600))) (node (node (node (lf 2885804043) (lf 15838576728) (lf 2885804043) (lf 2885804043)) (lf 126458200121538) (lf 1056879) (lf 7516782632)) (node (lf 14698373275) (lf 8120901705) (lf 3195205) (lf 119854284357696)) (node (lf 129754989936780) (lf 136355080093924) (lf 10939072528) (lf 909834883244310596)) (node (lf 8120705081) (lf 8121147507) (lf 810733698323644444) (lf 828739303424589836)))) (node (node (node (node (lf 1335429) (lf 103365233573926) (lf 1335429) (lf 1335429)) (lf 33539064504349) (lf 113643749955258445950812216) (lf 837755300114546716)) (node (node (lf 1224996691971784712) (lf 1044942872669519940) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 99740291233317385788735498) (lf 2105593) (lf 9297996781644673400884)) (node (lf 1269911) (lf 106994141370981130044981282) (lf 3359063) (lf 136347495825486)) (node (lf 64325524299827) (lf 16980484325) (lf 119859854393408) (lf 97865662087176))) (node (node (node (lf 10000375941) (lf 134152364916786) (lf 10000375941) (lf 10000375941)) (lf 11806208975238779568160) (lf 8389615707) (lf 819754091852234792)) (node (lf 810733704834072708) (lf 12470512453668770955282) (lf 3326229) (lf 1116992771199598646)) (node (lf 1466531) (lf 7852630117) (lf 3260771) (lf 801722103908155412)) (node (lf 1098981675319574676) (lf 7718199347) (lf 4295294992) (lf 7305757404690416893960))) (node (node (node (lf 4899020805) (lf 12617220156) (lf 4899020805) (lf 4899020805)) (lf 11953940559313576148996) (lf 68726792364093) (lf 1116994970222805032)) (node (lf 10330573015638220111880) (lf 48934106587207) (lf 3424567) (lf 117653516124224)) (node (lf 10994736881380117200906) (lf 16040911047) (lf 3375481) (lf 14093639762)) (node (lf 35737953558569) (lf 136905641320629) (lf 4832362512) (lf 1062924286098636808))) (node (node (node (lf 1155085) (lf 134156257230956) (lf 1155085) (lf 1155085)) (lf 48933166964805) (lf 115457138689183988937637950) (lf 119852807864360)) (node (lf 51131384569869) (lf 138003407855819) (lf 3342661) (lf 117653516173384)) (node (lf 130853293572238) (lf 16644907236) (lf 107212853215260) (lf 1062958370959122502)) (node (lf 136351858475188) (lf 16712130803) (lf 85766739132444) (lf 101165002326036)))) (node (node (node (node (lf 1597575) (lf 134151559610406) (lf 1597575) (lf 1597575)) (lf 68723839311925) (lf 136905775456441) (lf 85767141982236)) (node (node (lf 5570207763) (lf 1062958370959065158) (lf 5570207763) (lf 5570207763)) (lf 1941707) (lf 3285391) (lf 1116991671687970868)) (node (lf 270365) (lf 1876163) (lf 3277145) (lf 882780300131205128)) (node (lf 64325255864341) (lf 7584211047) (lf 138546787188771) (lf 108860778528776))) (node (node (node (lf 4764803079) (lf 111063023042616) (lf 4764803079) (lf 4764803079)) (lf 565315) (lf 16980599003) (lf 98961281417256)) (node (lf 5838921751) (lf 8929206034056095482002) (lf 3490077) (lf 102259413745722)) (node (lf 12282290311) (lf 16443580645) (lf 3178861) (lf 909808494965243924)) (node (lf 93696104730989123407757334) (lf 16443662515) (lf 7516520464) (lf 882780299929878536))) (node (node (node (lf 4899282953) (lf 108864805060676) (lf 4899282953) (lf 4899282953)) (lf 1630279) (lf 141304224719085) (lf 117653516058664)) (node (lf 3959660571) (lf 103367511432038939215052822) (lf 3375425) (lf 138546787188800)) (node (lf 12550758539) (lf 15503777959) (lf 3187075) (lf 15838576735)) (node (lf 66524279136297) (lf 16712114405) (lf 136347495432208) (lf 91268860657676))) (node (node (node (lf 1206980094170578948) (lf 882806687940509752) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 48933166964745) (lf 2056439) (lf 117655261069352)) (node (lf 846764701413228684) (lf 137453651968154) (lf 3375433) (lf 117655261069384)) (node (lf 92487031319405306755432466) (lf 16040960235) (lf 13086752808) (lf 1062960569982378058)) (node (lf 33539064487979) (lf 16577880279) (lf 85769423487004) (lf 111060607123476))))) (node (node (node (node (node (lf 155653) (lf 134150351650836) (lf 155653) (lf 155653)) (lf 1126003273486450858) (lf 2039929) (lf 810733699665920028)) (node (node (lf 1140973575) (lf 7305793462074738245692) (lf 1140973575) (lf 1140973575)) (lf 57730333745161) (lf 8658067569) (lf 138546787516456)) (node (lf 188431) (lf 778327) (lf 3293515) (lf 1135043453861691464)) (node (lf 8929043885775664726162) (lf 9224444023324234301610) (lf 5234819107) (lf 129749620613212))) (node (node (node (lf 1409359877) (lf 127554758180906) (lf 1409359877) (lf 1409359877)) (lf 16980091067) (lf 1153058410315284712) (lf 1116978477548503068)) (node (lf 14161436819) (lf 129755929673868) (lf 3326221) (lf 1116991671688036404)) (node (lf 4362346513) (lf 1892515) (lf 3244381) (lf 9396019212)) (node (lf 134702591025331) (lf 70926084186217) (lf 837755296490422288) (lf 129751499767816))) (node (node (node (lf 13355835527) (lf 129754720993336) (lf 13355835527) (lf 13355835527)) (lf 1630403) (lf 16846250171) (lf 100060390408232)) (node (lf 14429905047) (lf 16376283332) (lf 3211559) (lf 981886979388538938)) (node (lf 57728185999399) (lf 7047274567) (lf 3482023) (lf 11409285162)) (node (lf 828762948696850582) (lf 68727597867123) (lf 963869282075574288) (lf 8707754990291166740488))) (node (node (node (lf 1122436) (lf 127556637229126) (lf 1122436) (lf 1122436)) (lf 98530627489893313900199942) (lf 1153060609606910140) (lf 5235081256)) (node (lf 14698111123) (lf 66526426882121) (lf 3522881) (lf 138546787237952)) (node (lf 1548429) (lf 62129453998121) (lf 3359103) (lf 93464864456746)) (node (lf 8120639541) (lf 16443547829) (lf 117653516173328) (lf 9395994636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 93469628776486) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 35738222026805) (lf 66528306077753) (lf 837755296893321244)) (node (node (lf 9346855575561) (lf 1044938474623008828) (lf 9346855575561) (lf 9346855575561)) (lf 12175256455500754599946) (lf 8657969217) (lf 9150404814656219037748)) (node (lf 1319067) (lf 876645) (lf 3162451) (lf 1135024762163740750)) (node (lf 33538930286643) (lf 1639378441399517284) (lf 4832362531) (lf 7231790284410349322248))) (node (node (node (lf 4630683653) (lf 108863597101106) (lf 4630683653) (lf 4630683653)) (lf 532543) (lf 1153058410315186360) (lf 1116978477548830748)) (node (lf 12147925139) (lf 12470512453668972421186) (lf 3490065) (lf 1135006070466281524)) (node (lf 417827) (lf 7315726437) (lf 3162467) (lf 1062926485121916940)) (node (lf 134702591025301) (lf 1657395039200706664) (lf 98959536488464) (lf 828737104132898824))) (node (node (node (lf 7305658333200028598407) (lf 111063291478076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1459221259681833026) (lf 68727329366109) (lf 102258876825640)) (node (lf 5973155861) (lf 134154513055892) (lf 3309867) (lf 1135009369001164858)) (node (lf 10920940896786378440712) (lf 16577798375) (lf 3277173) (lf 13154115652)) (node (lf 1107986125593821334) (lf 13724936101522781798452) (lf 100060390408208) (lf 1062924286098604040))) (node (node (node (lf 5033517067) (lf 16375513176) (lf 5033517067) (lf 5033517067)) (lf 117661100425350) (lf 1007727) (lf 136347495497768)) (node (lf 33537050976269) (lf 1549304248486510664) (lf 3227973) (lf 136347495825472)) (node (lf 1400999) (lf 15638249700) (lf 4496621584) (lf 107758515585092)) (node (lf 8120639529) (lf 8121147479) (lf 819740897712603164) (lf 882782498953134092)))) (node (node (node (node (lf 1597573) (lf 107763280150566) (lf 1597573) (lf 1597573)) (lf 68723570860085) (lf 113643749955258445145505848) (lf 9150422815860589019164)) (node (node (lf 1224996691971768328) (lf 1062957271447437380) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 15772377291) (lf 3187075) (lf 98960878862388)) (node (lf 1269903) (lf 1892581) (lf 3424599) (lf 1135043453861691504)) (node (lf 64324987412501) (lf 1941733) (lf 13087146048) (lf 101164197019656))) (node (node (node (lf 13221666949) (lf 103366441533496) (lf 13221666949) (lf 13221666949)) (lf 96718788228421268288241696) (lf 8389615675) (lf 837768490630152232)) (node (lf 188435) (lf 14698602707) (lf 3375385) (lf 1135007169977516086)) (node (lf 1368103) (lf 7315693637) (lf 3309923) (lf 828743701672427540)) (node (lf 1098981675520925844) (lf 16577896691) (lf 4832165904) (lf 846751502642413576))) (node (node (node (lf 2751602697) (lf 127555966140476) (lf 2751602697) (lf 2751602697)) (lf 1459221259480481796) (lf 114852675792889672658288700) (lf 1135009369000722472)) (node (lf 10330573028833030750228) (lf 65426915254343) (lf 3359035) (lf 119852807815232)) (node (lf 1532075) (lf 16040911015) (lf 3424633) (lf 778328)) (node (lf 4362543159) (lf 16980549875) (lf 117653516058640) (lf 81373255860236))) (node (node (node (lf 15944059559947) (lf 7453313361573549899818) (lf 15944059559947) (lf 15944059559947)) (lf 57729259987013) (lf 2105595) (lf 7516831784)) (node (lf 85837127663781805736280084) (lf 137453652033738) (lf 3162439) (lf 119852807864392)) (node (lf 1466419) (lf 7315742795) (lf 963877533110681628) (lf 945866978798223434)) (node (lf 16644513974) (lf 16712130791) (lf 85767141785628) (lf 103364025614356)))) (node (node (node (node (lf 1204363) (lf 97867943788586) (lf 1204363) (lf 1204363)) (lf 68723839311901) (lf 141303956283625) (lf 85769423683612)) (node (node (lf 5570453523) (lf 1098987168514900038) (lf 5570453523) (lf 5570453523)) (lf 1663117) (lf 3293443) (lf 1135006070465888308)) (node (lf 2214830097) (lf 1876131) (lf 3359067) (lf 909801897895477256)) (node (lf 64325524299797) (lf 7584211023) (lf 1117010368419266646) (lf 115457848393736))) (node (node (node (lf 4765048839) (lf 115461069619256) (lf 4765048839) (lf 4765048839)) (lf 581699) (lf 16980598971) (lf 98963563118632)) (node (lf 12282159251) (lf 16443400389) (lf 3522845) (lf 102262098100282)) (node (lf 15503646887) (lf 15638241477) (lf 3244397) (lf 945837291984273428)) (node (lf 101717107957927) (lf 16577880243) (lf 136347495235600) (lf 8560172030501967134728))) (node (node (node (lf 9195012228) (lf 13154058308) (lf 9195012228) (lf 9195012228)) (lf 47834058006599) (lf 141304224719037) (lf 119852807749672)) (node (lf 6107144219) (lf 135254360342726) (lf 3408193) (lf 117653516173376)) (node (lf 1548459) (lf 9076870068535266164902) (lf 3219847) (lf 16375513183)) (node (lf 8120639543) (lf 136905641205941) (lf 138546787123216) (lf 101164465455116))) (node (node (node (lf 1155211) (lf 8560172056890246201400) (lf 1155211) (lf 1155211)) (lf 57729259986953) (lf 2056431) (lf 1135024762163740712)) (node (lf 846763051944411276) (lf 68725718605853) (lf 3162443) (lf 119854284357704)) (node (lf 102816619602099) (lf 16846266603) (lf 4832165923) (lf 115455097012306)) (node (lf 94905178124558541550665754) (lf 16577880247) (lf 1116978477548240924) (lf 9932832788))))) (node (node (node (node (node (lf 286725) (lf 6936804515414115024916) (lf 286725) (lf 286725)) (lf 1126003273486450842) (lf 66528440393833) (lf 810733700068573212)) (node (node (lf 5301739535) (lf 882808886963765308) (lf 5301739535) (lf 5301739535)) (lf 12101532535098123534344) (lf 8658067521) (lf 1135043453861691432)) (node (lf 778263) (lf 778319) (lf 3359055) (lf 981902372551442510)) (node (lf 8929061900174174208146) (lf 1941613) (lf 5235040296) (lf 1062977062656868447))) (node (node (node (lf 4630585349) (lf 134151828045866) (lf 4630585349) (lf 4630585349)) (lf 12685058205) (lf 9445854497302812360888) (lf 1134992876326420508)) (node (lf 1220629) (lf 12322920488879339945998) (lf 3375377) (lf 1135006070465953844)) (node (lf 1319069) (lf 1990891) (lf 3277149) (lf 882782499154460684)) (node (lf 134702322573461) (lf 1657386792662171752) (lf 85766202163216) (lf 134149546344456))) (node (node (node (lf 11208417415) (lf 134152767569976) (lf 11208417415) (lf 11208417415)) (lf 1663171) (lf 16846119099) (lf 100060793061416)) (node (lf 1543675913) (lf 14094467220) (lf 3424553) (lf 1135009369000837178)) (node (lf 57727112241161) (lf 7047274535) (lf 3539313) (lf 11946156082)) (node (lf 1107986675685277862) (lf 13724936103172250681444) (lf 981883680853491728) (lf 8560235080896750436360))) (node (node (node (lf 2885787659) (lf 134153707094086) (lf 2885787659) (lf 2885787659)) (lf 98531217821732469624815622) (lf 1139548161054703804) (lf 117653516124200)) (node (lf 12550627467) (lf 5973401673) (lf 3547567) (lf 117655261069376)) (node (lf 1941693) (lf 66527500509225) (lf 3383707) (lf 1062942977796333610)) (node (lf 4362543145) (lf 9298276040563618513076) (lf 119852807864336) (lf 127552744914956)))) (node (node (node (node (lf 1106053) (lf 97867675353126) (lf 1106053) (lf 1106053)) (lf 35738222026781) (lf 66528305946681) (lf 837755297430192156)) (node (node (lf 1224988445433233416) (lf 891820484265033796) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 12175328513094792527882) (lf 17249050873) (lf 837768491032854580)) (node (lf 1319063) (lf 942181) (lf 3227987) (lf 119854284357710)) (node (lf 64325255864371) (lf 16980484331) (lf 13086818368) (lf 91268592222216))) (node (node (node (lf 9463472261) (lf 11946098738) (lf 9463472261) (lf 9463472261)) (lf 516155) (lf 1153058410180968632) (lf 1134992876326748188)) (node (lf 12147990677) (lf 12470404365078690807826) (lf 3522833) (lf 837769590544482358)) (node (lf 1368227) (lf 7852597349) (lf 3195235) (lf 9932890132)) (node (lf 134702859460757) (lf 7852679251) (lf 100059182333968) (lf 8560117987306438590472))) (node (node (node (lf 1140924423) (lf 115461338054716) (lf 1140924423) (lf 1140924423)) (lf 1459205866317692932) (lf 68727329366077) (lf 102259413696552)) (node (lf 5973155849) (lf 16376168596) (lf 3162419) (lf 9298276008120105762874)) (node (lf 1342130966965346338) (lf 15638257863) (lf 3309941) (lf 13288333382)) (node (lf 1515577) (lf 13724936103172250566708) (lf 102258876825616) (lf 1098953083654438920))) (node (node (node (lf 13624500363) (lf 129757942218856) (lf 13624500363) (lf 13624500363)) (lf 126457193447558) (lf 974959) (lf 138546787188776)) (node (lf 51129237020685) (lf 51133398278219) (lf 3260741) (lf 138546787516480)) (node (lf 1958059) (lf 136355080093924) (lf 13086752784) (lf 107758515617860)) (node (lf 136901614297269) (lf 7986896983) (lf 837755296490520604) (lf 93468420816916)))) (node (node (node (node (lf 1204359) (lf 127554489745446) (lf 1204359) (lf 1204359)) (lf 68723570860061) (lf 136905775554793) (lf 9297996768450533867548)) (node (node (lf 1204243) (lf 1098986069003272260) (lf 1204243) (lf 1204243)) (lf 1053962173196812426) (lf 3195139) (lf 98961281515572)) (node (lf 1237135) (lf 1925349) (lf 3178841) (lf 666607518017028104)) (node (lf 33538930286613) (lf 2072813) (lf 138551552344128) (lf 103363220307976))) (node (node (node (lf 1105927) (lf 107764488110136) (lf 1105927) (lf 1105927)) (lf 11806492703664705601568) (lf 16980599027) (lf 98960341893160)) (node (lf 450583) (lf 16309215443) (lf 3424537) (lf 963870381587365942)) (node (lf 10847144904496058220550) (lf 7852564549) (lf 3178857) (lf 882786897200971796)) (node (lf 1499191) (lf 16846332147) (lf 117653515862032) (lf 8560136001704948105224))) (node (node (node (lf 4899086345) (lf 129754989428796) (lf 4899086345) (lf 4899086345)) (lf 1876165) (lf 139105067245805) (lf 4832362536)) (node (lf 10330573028833030750216) (lf 103366625961301253300994070) (lf 3391803) (lf 7516782656)) (node (lf 1400971) (lf 16577781959) (lf 3449251) (lf 778332)) (node (lf 66524816023607) (lf 16980582645) (lf 119852807749648) (lf 6789068428839538032652))) (node (node (node (lf 15944059559941) (lf 846777891189915704) (lf 15944059559941) (lf 15944059559941)) (lf 40136939708425) (lf 2105591) (lf 136347495546920)) (node (lf 6936696433977169445004) (lf 120410617757850) (lf 3211591) (lf 7516831816)) (node (lf 32439284424723) (lf 7315742763) (lf 100066497314856) (lf 111057050468426)) (node (lf 16644513972) (lf 16712130775) (lf 963856087935942684) (lf 107762072190996)))) (node (node (node (node (lf 1597587) (lf 101166478721066) (lf 1597587) (lf 1597587)) (lf 68723570810909) (lf 141303956283577) (lf 1116978477548437532)) (node (lf 12013707411) (lf 1941701) (lf 3318163) (lf 98961281581108)) (node (lf 4362346525) (lf 1925351) (lf 3391835) (lf 74773166751752)) (node (lf 11363464596172608782356) (lf 1958123) (lf 1135024766928781398) (lf 9127526408))) (node (node (node (lf 10134560903) (lf 12348751928) (lf 10134560903) (lf 10134560903)) (lf 614467) (lf 16846315739) (lf 1116991671687872552)) (node (lf 14429642899) (lf 14161584277) (lf 3359007) (lf 1116994970222854202)) (node (lf 15503515783) (lf 16443613413) (lf 3342701) (lf 81370236518420)) (node (lf 135802102669491) (lf 16846315699) (lf 138546786926608) (lf 8707745983091911983112))) (node (node (node (lf 9195012228) (lf 127556503011396) (lf 9195012228) (lf 9195012228)) (lf 47833655336967) (lf 1153060609606975724) (lf 7516717096)) (node (lf 12550643867) (lf 118211594469526) (lf 3440961) (lf 119852807864384)) (node (lf 1400973) (lf 1908841) (lf 3391869) (lf 882796792805621798)) (node (lf 35737953542185) (lf 16712114357) (lf 7516782608) (lf 103363488743436))) (node (node (node (lf 1155205) (lf 891813887195267128) (lf 1155205) (lf 1155205)) (lf 57730333745221) (lf 2023663) (lf 119854284357672)) (node (lf 846764701413179532) (lf 191323345494106) (lf 3195211) (lf 1135026961187029064)) (node (lf 133603213615283) (lf 16846250187) (lf 10939334696) (lf 1062964968028889170)) (node (lf 94905178124558541550600218) (lf 16577781975) (lf 1134992876326158364) (lf 9932865556))))))
set_option maxRecDepth 524288 in
private def p12942 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x122c209855909ca08e2492c48b047109061828240915f0ebc457405f805e017a48bc2ef0521132626482528c67245c319452d8a5a0da2491c18b03e1247e1978195123d248627b8496923f0ec448f48f191e203d248fc40b0795062605283c103111a4e10786928c13019c03d46018c0618041088608923b10140f9491b84fa0d1401d826684e30d3c13849198d16075434a491783b2075431b42d985d20b6248ac22f086a14c2489c9130d2a08443484913842a086c35d44bf877e12fa488c3d507c21aca487c0eb088e0be2486c48f07ae10a2485c4930851242624988d4920f18fc11c41fd81b610d40fe422589220e5c1128464920b10040e648f989260c2216cc0b907da0b62476c4310981135e1ce83a886e7015c47640bb817623e20ffc1ff09ae13721b8c371062a0dca481c1550411240615a82e082730cfc1f34039807204e247fc05701ad23f6054811b01e9088e018805e81f7020411180fa91f7031417148f987e206e247bc0170165157e2af80928a5b1264296449f85520a9c1a2849f052123d625284f2801b003426648f3896e137c11c48f18976138a477c087012123b605b80d691d70d9402c855691d311dc23d84648a7f129429f48e787f6120225fc3bd0901127e24f84be91cb010c02f48e388761192470c491061122ee10e88ba91bf11fc0b948dd887a236e248846491b3015c04944a9896e12a246bc2350972035a466c0c1039522fe1f880bb05b515a61ce85688ac7021c154827d075512f625e85629177121c11b48b3873a0a9a235c05901250eb61ad827085f703ac22382fa874f0eb423583a68d4b047c34dc48d046d18fe25684e28ad3021c15345678a820eaa2b2c4e50a8d12e625c84e2850f097414345618a8a024a2aec1f70aba1a922afc507094d157631f869b03ce18fc02d855b80c61e522abc0930a8a0eaa2a8c49b09dd153621982f08a8b12bc2a34543866e2332295c087012514a605283c1030d148611d88b289cf08b445f425584760952128c23b04a10a4e1bc88ba847308b411c414f8256053a0a9c12b02a505460958150851f08fc1494263847a098a133c23d04cd06ee11881ba827304a409c4137825204da0bdc23f051d04b6096817a846b08b411a4233845a08ca158c02d049d090612082b084cb08f41324269847a09a2156c24105590abe12082ae854f0c1c15344e589ce1392257c4e7095d042e295810a897714ac25d45098a56142226cc52b0a4112b629584ac897314ac25c44a589b21292006c5290019128e29484a28a8315142a144d18aae134228ac5570a2914d62b0855e8a3f158428f44d78ac2135a298c5670a6112762b3849c8a3b159c28e45138ace144a283c5670a0d13562b384d48a6715042a645278a82149a28dc5410a3514962a885248a03154428045198aba1462260c55b098114362ad850c88e715a423945318aca11ca189c533062514be29883128a5b14bc18944c18a5a0c4a25fc5350625042e260810a893b12fc085400d893a003224bc497001907f611781fc83ff08bc0ff42f186060bc216cc30505b10b5e18282d685b70c1416d42a9860e0aa2146c23f05190a4611f8290851708fc14542b384820aca45bc35b116d22e61e088b891ab049c1844297848e0a5a450c133114105060978140830304cc0c041858266061215dc249057509c61228270831304cc0c441838266060a0c3c133030d09be122826e84d70914135426d848a09b207fc13301fd234e19d83e6896f155c25b48d186420f9a263c557098d134e2ab84d2919f055410148cd8796094c045c4f10a9d022604580890041094e11d8252913322640f381d50c89226635881d90cad224e19c836e897b139c25e45558aae15522f0c47708f6117a02ec0550bc1006e00a801b00b90d661ac83550901223e0aa820481f7037c07d46b387420e7c195468d8d1a224c13e888e8d1b0a0c13b8898894314e425041dd8d66077434481eb0d1907760ea81dd0d35232e23d8475085923260158254918f0edc1dd820484ab0cd412a44f18a5213c2258c529096112ce27984d90965231618f8321089110be1ad842e918711f423d813d1183073408b8172917f121c11a48bd8836108c24048bb80da0542267c55b099d22e605282ba837308c40dc4251804e094245bc1bd085d228e21c8437065510be09788a281ff0f04052818481fb03f408680fe885710bc23b842a849b08ec12648b584760952459c251071a13b429ec5510a7922be22783cc899322bc26448b1880603140e444fd89fa22be2ad84e8915b026c0554469880603141704179882e1074240406588760be2031c065001e018a003c44504090016003800502f1119e233847508d11f0e09981a70f8505e61d8817889eb156c27e4495892a13d229cc55b09911446003800306ee054224dc49b0a21126624c853889ef126427b48ab89fa156c29d4505890a0eaa262c55d0989127e24f85048987156c26148a9868e0da2255c5450955229e05f80c30041030606080bd0041229607082f89147012c0a04237845a08da450c1a3013e0612359c1e503c2074435947c3813e0eec0c2418f84ea0a0c13f87c2831b0634451818f10b106364508199031a20ca0c7c18f1055228e41a88a1908e064c414424f8476093a44fc89f1142008c3ea48a18f16227e01280290f11) (ReplayFast.packedGroup 6 0x268e1fc842c9343068c0fb48f3824623ca4cfc1e70dd925fe098897e86df0fe40e4415b867a0d3c1b7413782b604da2a8c37707190b4e169891a85670ebc159444387b60f4419540e9869e09aa072c0e901c910fe292830081cb039401042b985720fec0614379887e110c195428f866e1542001c3070606000a036c307060601b41bc828e9317265c4c58998933b124c4c1400389f2125428084e9051a000c1294995860e0c0c4ca455184a615444cdc3af06060c1415649998606113417f4997860e0c0c1ba828a932b01a4146450f81de026c2878300932703bc180409b86060c1404d82ae93230a344c5c4f50a45262601d826485230dd4148489b87f21202025c04b13150d264c483491135263e02b85ac931b01542e1498b86b609ba4c4c7a30f3209d43cd41c184f607024c3c0550be50ed61db83b5090111ae092846a930b0fd41f9832a91ff08e408284df096e23fa1b9c12503aa23cc1b94907824a241a062c3f9018a075c17081cd03de14a24c1c3f7084926060928055120f241c04948ff824223fa16bc51305ad2076247845e875711bc1d547f98ff22072171c3f705c525ee135835306ae120244ec94b06d5225e489897a8f9f225c44e87ce92ff04bc0b948df91be073249dc2cf12760b1a022c04504d925f6092823692f71b6c10686c692e304942468563046d25a6244897089cf0c9427343a9873a0ea24b3c39708cd24fe23a847b085122461f18466911b08a4233487587ae24fa35cc2110bdd18be2f88663042e193224bc2110c5d0ade014849683d304844b441db87f60ada0ebc4031121074e0eb81d303b607a435841d38d72074c36c434b86960cf41b6414d829a131c26f486f82260be2292c52509d920660aa896683af195c33681d70c89205e32b81eb0cd920461ba837710e91f9e2a187a48f6f1edc44643a987521a6a2b2c05b01ad0b9609182e4875315941d441438286206a3edc7e7028e1f6a09dc13b03e91e3e3c781f48a8720640a3886e8a67009c2a144cb8a66132a3c7c1bd0365051640887a30f1e05143ca4811902205240a18816902320440a3884292f30cd4198886e902b217c40a81470f3125de3cb8855028e204a4bac34b104b0ce41b6480d904a051c40640c98ffa032441f4567891a159c35246c581ba036c3624973824607ac4b7497186c20eaa4b7c48d0471014e02980d6875312341d446cf814a0b2a318c43301ba0bf417846158c62084410e86148c6318c410786ce915f0cfc457496d8b9e17724b5c0af01f9173e2d285a7042e173a310c10f0611085610982150c411696108821d0b4925a6091811b0b4d259e110820884d309a40f081e50bb509a62ae81eb0b8100f601e8268913b09dc44e40a181420b12290c3770a41259643f888304ea21ea4b1c2130d7508d624582348d97083c36549618422183a444c3bb03091ede3db827f050a1ec23dbc88905021eda446c88d110e0a0c3da435386a609aa35ec6ef0c3a085c35e46b7817202dc35b4617841a086410d861687830eec1e0495f89161234380495d8432086c31743c187820b2a223c1eb088d256e06e810a905b0d2c1b644e7803209ba223c0b907da0bac091848b043a139c41684df0a2a1554223495983c2157216cc2ab0a2a0b6215bc2b705c1255e1ef890a92ab00cc0594953825e04cc0e344b983c2048c05482190971254615b80c385c20b74061826e922f092412282dc878304cc12483c1065520be0ca882e9137219413b885e897b10cc06e8455097a03d244ac0c50399216e23c847f084920064008871032a20c2346c10d05f1063e346818e86930a0c13e885a84d30d241344891818a072a3e6c11f043a139a28fc51f09b91f1644887cd0f8a09cc3df48919136224413d8894913709dc140889a91af02a406848678cbe0754324482d8246235a3fcc1950fdd070643387f9032a20b2023c047038122b645687a6831f1f2c0c787b8838307040a04025804a1e622a9c25d05b5131602184c48a870ec42a144138aa6104a290c3350a410b961728916892f0ccc24b437382420dca4a7c335049925261a589488073051c01c41fd842e07f2112c43d044922ee08f88ba919308ec464429382560a4a128c33104a12536033837702a123ee20188fa92970d2c1a6848081d705540754049809209b24a4c37b06720caa0c3c4bf030d251e09180d4928b04bc122835b1145143e292850e8ac70e7404384e309c212b428485410ac6024a4a1c087073a0aa24a0c47908fa117a49fc48f084924f60d2818492770ee415d48af87760f9a188c2ef062222ba49cc20f015524de0f084b981aa12e411a4935803a02ca499c09f016523d647a88b484a30a0c1284931813e061a0d3c3bb013e069c0c3407b81e601ea47ac4f3094a01ea27ec60911ea09521c1c4fd04a901be0378383052d24be1dd8186925b0f8c23145198a3213aa495c48d073a0494494c2390acf159c27048b9849222e2493c49111a9245e1f680b9091607ac11c84df096e14542aa80d7088f0b6c13e841481d7111c0758208800b0cdc2a4854f099e13c40028252875b012c1d648af80d2245a456c793032a1e2a188c311056513161a7826e82f701a41ba817a892f067445780ed0a9e12c44564039868e00e20adc4c5092d039e0ad80e70405127645d849d09b504b6005812c8ab3)) (q (ReplayFast.packedGroup 6 0xdec22140f7821e03da096c19302590f06057856e848b047c12243bf805613f2193c327078105fe220817e83070efc0c144af877624f209bc11d095d04a60948136848b0c0c122468f8cb6097432c41c98d76085c36d41c5839204bc0e24655815218622c1c9530b0518be13d887882ff05fc10244b3896618bc10e820f0ca912ce2ff86b90be10856259868e83f708540fd45758aea0b82363c20f0d8d21862fb821d0cf921763028695043a1a9a1ffc3ff0901060e1008182906708040d08186896b02e406b83cb096920be41a885502921e5a414c3df0f8d0bde4c182bd0c01039607282f68d6b198c0ec86b4903b00b43ea480d87ae2072360c1cb0d8207323fec0c103e91fc60f681e70db1100e201804b11f507261fe81c88fb7168402b85f288f30ff40e640ad88fe11e42144021815a00823e3c58908490e4e1c9838f07f91ed61fe8480832b211c41481950fe51e3e0e581cd034207da366c1d50b5d1ace0ea864a8387070c24040bf81fe02fa1bec37d08820caa1ffc8e707fe0caa200c7fd105e21b21fec40107fa0caa297c01307420e7c221885a8a531e7c434828310b912fe25f88a0884f11ec23a842686ff1e3c0fb436b90aa0a0c3cb419b83362162121c92f030602f4121434d8aee117a17ac37905e90a4614881888487090c0e5834d06d50dd628d82ec81870fdc061429786fe0a5a0a6c14d04710c4e294829185f622e211fc33306ea08fc17783af0a5e0c4c280849b05211a963ee884101de1fca071c0e300411a4e3da827711150c7618e87f4811302240b94621865e22a230bc905017a0aea0f0c11f03c2235a2d2c087073a23aa066c3f70859032606480cd019e032c3f940cd8f2a03343c540c981921e7a2cfc589085100a601487f28b3b0cc4129459986420c641b640ab82da05aa04cc099015510862e985a50bc5003e00788f6862313d42868310806300c4059432388420dc2055c02d064602aa159c08112a90a46148800b0565165e20283708b2b0d841b285fc87bb0f74313459382ba05ca2c7c1230b1d133e1eb85e087bb258430c43d389020e3c1c9858885bb0f741e9832a825b0ec4199844f06ee0f342a48539099e04b205fc2dd017e0b7a2c8c3f7085115fe2618499007206dc2bf458f817224da192c0dd0649147e17e851e8aff24741b4454d820a035a1fdc3fb1219147e06e854d0a3e1f321fdc87507ae22f42bf894085bb0b7447d83fb0309162e184810f1201158609080570ac225a200ac0150d49110e00a844286f300541bc40e5802a03922c4c0151309160e00a88cc8aff00544a4457b802a24422bcc0150d6515de00a88a2818300540604575802a229a010c01500410cae00a832a80cb01941154571901a1e421e0c3190781115610e845485730c8415c456b8876117a235c08708d5154e1fd855286df07bc1b74089802a004c04443c186420f0225ec2fd0979154e1908950842b083410a43738922238a192c2fd11f90c762a9882a82670d943d14131810e241a030c3610acd0066092896e8027004c2b88309026604bc098810f0222237a009c575063a0c941b680130032018409781f5028a16242b585790afe162c2bb848d05d60dca2bac31d064a0db447c811112fe18fc42d83df03e115ce3ed87888ae304cc097813108ee11e4460456f921207da1d4c1250751155e0f389808aa7065442c445585fa1152289c12100aa03421e5c25d0a0e144c154846f0aa500161d880050795142e1fa835c8967085c34e449d824608ca194c48d12510b6e19b825284eb09f443c42498f5609d43d7424784ee0a0c4404245845a037424e424387f2072a0d7c12312dd007e13e82da8037078c0f6855c802b006c1228249002a245c16f84770c41005619484b3048e007c1218015049215d416282c70a1602cc2ce83e3035a06bc0f5859f043a20d2259c3290a160ba41738598865324244938328895f23c44be40f5823e037407a44558866121c22a43238966093a18dc3f9038d037e06f8202831f1a4c30b401b80360c6c1218323048a12bc1b6818e895f1e7c2c180550ae1118623d846089131224043839d06c6155a194c3290636090c12482c7095e0b12285c01f0486005412482c7058a0f7c05944af815e0f9a123c57b0b2216541ce856f010e091c2cb8485024223ac2c74247848e0924257859308760bd2257c01b0ade1b342ca8591010e12443e388b30a1612bc049811d11aa15ca3e3c59506360c8c124858f06da0d943e882ef0f8d1b362b780550af50dbe0be836e8d270874075461781d6185c3494191832220140c987f0832306440ce88328d8305f40fb464383c20744321437b86f60df424046bd83ca18da352c39507220caa309c6610ca60844343434187ba0d0224bc6bd092e184c10e86cc892f083c24b463f88fe11e4216460d92f22184196885e881b21a4206886c83f7087c36041539086102c423412d83f604b40a9460187ee0b822aac15502e5100e2018894882b0c8418c836a854f0d441b64091810e047c116830712de24ac271895b09c215042718509095a123409284d7073a021c19682a701220dd403a838d11560a42080c63f011d03ae3008617042a183203dc06900f5025611080ea811f023c08080948757122426f84e10aaa15041d584148abf021c2af894283ff083c35280db03fd) (q (ReplayFast.packedGroup 6 0x18ac1088610879b261c2d4408b86660f3404588c886f70cac2bb837b08c90d5e05f831284870cec12142df825e1aba0ccc4b50cc6190410c85fe81e303c40cc87eb01da2022137c2e105be0d5c137450b809223ea017c02f11c913f60c581f689d700ec490891a86a70bf430d4045808a0d4a272c4e90afe13aa267c02b11e907ee19f81fa80bf0bac3e540418082017a25ac4b5043e087431b44b58bd6086c2f8410182020062230c47708c1129619e82a687ab0e141ea44118a4a22d2207c6090a7e15420a9c1530822103c43844a18a6620aa23ec12305d20fb40f5855888f702e41738564884b07ac333441f8242015c175848b03d623fc48343cb810e14ac1e584a6880318bc35e43fd856a162c184847b0d19010e0218222846308c411686b0852f0a942b5829708bd05fe140827f0f4504e609c817f0432183a1f9c5950be618941b186228413004c10441c382e2070a0bfc9630c31001e003817e87bb0f5c23343c78f320a1442f40eb81d625da1e0c4cf10e90d4e1d6835302e50196487806484f309e41e3432f865e0f02196c32f065a21ca13cc2790f4609ec43243c784f221a21d5c361075505fe0bf832a84fb15bc3f6427984fa0a1413c879a8783102c1e34295852a0caa05fc8fb017d039e198824c81c7080c07380e286fb11d41be40cd89260332121c3bb04850e9e17384b4800b0cdc002437d88fa20ca078c19901e603c43eb435580ce18242508150833b02044b5419b802224d20ccc80710ee03bc3f44197833a065c0cd87f4832f06640cb8804833b20d4423819d0fe508261be8208858f25b42e785d1041e16aa10ac48d0472155c26f8105083d01ee14f807a838322b40e08400837f06fc1008480840b05f427e8204841b0b1405082ba83f7115c22d889c8143028416740fb824e03ea0fcc4930f8d072619088b90c2d064e013802d0f1504e63488695041e181207ec20d0bdd01ee0b3816900f60f0407e407b82c2018c1cb863500f6059c0098193072a0e4409c8493105104e63db8139034a17340e44139827207261fe849705d60d84434419382ce05841cb80630c6a01ec3db80eb0b9a064c45782c711f206f408886ca83270b1407f81bf0d6607da09cc2cf0346173204cc3dd094a07e4316407b81320e5c03d890902720f7c321413983f601ee04c839702c2059c0b48193027225ac0d281ad053601ec2e683dc827304e446386a6832702641cb816102ce05a41c3819312d607220fcc1f9042e0f720e4c1cf059e068c2e6849703921afc1d341c98a8e13940d781c907b9064e04c83970c86049c363418f831e215204cc1610c6a02640318167042a0e1c1c0801312ee064c1aa850a842b02640fdc493084a0fcc00983f5002902661b8806302ce05a41c381fb03ee062c0d281ad013107ee42a8797070201740c7c85108162162075c21501d6063c0fd450b87be064c0f8835b0a151b1e35380fb0c8508560c7821501d50b1e3e180ff058d183e106860e8d6b20c440781470f250ce619c86448d5f10bc0b887b4818303040e64667875606ba31ac33906e2124c1848111105a0db41a881728b9b08141018475021a0c22279c0550b99129636386da88ff12cc210c05b00aa10821ffc47707fd0f26009817f040615e41e4424f8f4e21c40a3881a80f71f6440e824f09e6129431a87fb0faa01ec3ff43ff88f611fc1ff463581da03c43f2460b8c6a17ac107863684eb027c0c341d983b2182a124c3bb0635091e13a82470491185630a87ad0cce21ea349c1e703b21aba344c6cd0b65199e13b887e8c87189c42e46338b66168410e85be84eb21f413a87a8850718cc44187ad050621ea1eac3d507c20caa319c63310fa0a143d4463384fe0a043d7462f8636078a30fc66d05d2199a30ac7ab0c5e1ea2224c693110d078e0f186430c650ff630a861e87530fe44ab431f8d6a079c18f43818b6a195c33283a90cd5075e1c084488093012c0eb826b00920d5c0e5427d8f3e09f443143cf87fa071a1e4c11502e50dd6277840b06e902c61e7830f07910086058802083cb0c4c16241e383c6079c0ec868883a324640f181d08037006c0f247ab850209cc3d541e583ca19b2322c34f06d907460e886448d7f12cc24b87df06c6187e30f86bf042e1bc2313c6270db6087c30c47ed8db20d8c36b46278436086431346a79226225c35347df8966125c1b186148d9714bc0b9437984520de2265c21d0d950c7648f84cb129906460c8831c8fb31f7c3f680f10fb1187e30a861e8fbf03cc076880a81331f7c41587f51092026442940f7822603da1bcc39711210be61bc82f890f30f7c1674315862a2342436c4931345209e0fb81f109261fe61fc84248d731fe4413456f8ade1ae20f2c1e50c711b3e43689648c87078c321409981de0262285c13d0a151516295854509ad1af600d86bd03d6256235ec6bd0cc1144e04f86ce883f12dc2894193883e064a436c86d10fa09cc440486d84f209fc43c456f86ce15bc37646b98ade197a359c4930849118e2478462863f1acc35a41ed83da1ae432f41ed83da267a18bc31f062e0db216ec2dd01592076015881c902f11ec23a84248d83191c0ea86588c5b087435d45958b2a18b41b385fa8d7307ac34145838fe2205a2b7c36506c2198227ec47b0d81110e1fe85828883121c09841938832) (ReplayFast.packedGroup 6 0x33c001c06d06060c143a98749055e027404b8747034e08d4257400181ce0184000876d01da13fc27b803d006e0382000c061053a03cc00084f90a02000c1398783132e1dda001c49509d2002427c8501060e0c0c001830d051500264a7877a8003018414e830706060c140e4803d00de09cc132826300120004185825309d213d4146871d00821d82081c1fb08ae05e2079c16900c103b603082a3053a1dc44cb876a81c31cdc3af80cb01c1039e1508060806f00f43af803700c209ec070c0410e35026e1508736807300e4398406f80c21c7c020876280c301840fc806f0e7e026c13f827305021d0439c84c50e2d026e04d830706061bd204dc06100de040c0fc872505361d0c46484e9092a026c39c81c900c61c5a04dc06d00c201bc04d87410676040c27380e9069e0ae414a409b83f20184037873f060e0c1413f80d30de501be03780d300c201bc07081f90e4a11c418383050c521bcc36e80ed0e1101be04d810303f21c942388307060601bc37a86df0e1e039c076c0ed01de08c42b340e783f21c9446484ef0a4e0c0c18083bf0ec9026e081809b05361c940fc802b06061e143c1878701ce10fc079409b820607e4181829b0f0a1e0c07383010a46149c28684ef01360ac43bf827304b21dca081c72500c205ec39740e780c21c943a180ef0f090186053806d05820184183830301a61c3c36f86f50bce039c184810f0c02107c38840e788e20c1c18181090926158438840d387fa11dc073406183f211c418383030206041c08483050e0e1c242f286f30dba243c364806111aa18a4107856704fe034a030c305060e0c0c383890f0d9211c423a849109262294386870b0c520844030423580da0c1c18183050582243c234870683f31c943a6806d05860a6415e81f906061de439d850f0ee907e64ca850309361cbc11a809b0ef905ee3ab82350ea1039e23a843681c3038409380f8806f0c1c18280e704ca1c6c01b822282c71d34161806c813b0ecc04e824081e709fc2ce406d82f6058c079872d00da1d74395898b05321ca20b1c2a100d9039e1838305131101b607382db004e0ad40b1829d00d9058e16d80e7004e0ad407981f90f0901b63ae8337116a13bc29384e909ea03cc181828f05fe1dec228806d0ed2058c3b342db8eba03cc3b8876f13161dac0bd829d0e4d039e0bd80f30eba039c39387710ede262c14e876a81cf039c3ab41f983f20a743bc40e78eaa03cc3ad875d066e2664073852709de093413987590e3213143a7428f866e0a3a15ac75d066e05ec079872d0e560a3e208899884ef009c016871683f30e0c4cb417b8eba07e40bd802b066622d413b84ee82f705ec3a682990ea105ee3ae81f9060e05ec28182778a4e26643ab403d860e0c1401e423580d20c1c1818991046907e607981f90ee20a643bd806901e607e43b8875d060e0c0c14685030936149c4cd877f057e1d0c11a878483f303cc3ae802b0f0607e43c382770ee6131412c87230efe0a04147427781e61d7413982db09d212540e480630e4509661838303098a0d3c391826b0502091e15a86f481cf0c14205827f05da146407341f9860a07e211ac303132508c613f878083f309fc1ba82da81e705a43ae816702c20a7c392874d0e8a1d2c3ab833700ce03cc26741f3892616420ecc02b066a094a0e4c307060a00ec13b8264838f141c28e82a908da0bc2069c057073e12a4069419583ce1b6a0c1c1e703b103c615586308167091c09c4029805202cc1eb8370816702cc1f18028816700a41eb83970052095c493849105420a641848111016607dc1da801301e2060c0b6819502d5060e00985930305065622c815d06b20f52078c2c30092012c0ee859301e20fcc421418391d20d741bd40b38052004c2bd402980520e5c4464029872e02cc0e385e10052060c0f8890a83070744248845f08ce060c493843d041615ac0f9819503a208c40f485c30c0a1a8434a868b0aba1b141818235016e138c08580870d3d02ce248845f08ce071c4938257002610e4014844b006a0afc059809705420a640e481f903e60744421832d02ba21143ee8811071a14ec420883b062220f20e4c1c70bc207c41ff41c78922117c233843d04ae004c1a689410bc207240e38187017a04f43c741c782ba230a014c397002600a412c85e10922117c21e8257069a07244a08439002607dc09e8443038e00740c341c984ae004c24888e1053e0f04087856b08be0d341a8834f0b320b8c21e8905126207241644029805207c41cb85e107ff242c1b84029872e00a4248845f0872095c00981f903e6054e0a9855c8053259c248839708be060c21c816502ba095c0098927089609640fc81f303ba21143ee8029057e066c007822307fe09b413c402990021ae419680290d4a103a22dc5c30d3e1a5449586a285bf25c431d42d7928a0b7a143c28704ba0b5c27d443792020ad4437439f8242236216ec39f05b9085e18f82170d2612ca13ec27d0ade195a13ac9a10346108c0aa816f04e90eee0f58234841b20341eb843b086e0832097c33f025e0eec457832b08ae116c1ac44498892132413d82730f61132644282810f650a4e19a84c9052514fe19e8644881b00d4499415382a6103441f45338026057c03f80e28a4b23cc4a3442d929610b21ffc3ff0ae912d60a3862088cb)))) (q (q (ReplayFast.packedGroup 6 0x46c00b8185077a0c641908889030203fc03d890b112605840b380fb0412044c170812f00620b2200bc29f0236028c031801701fe00b404f802f0691027e0518063002e046c07f807b013e1854107860104e1027e08d81e2805b027c03d806302360744016883e825f051410a883f03f6187a08dc07b042e21b410f88e1071e046c0f2810f025e072a10fc07b042e21b445781e4843304f400a41e580f60a7c14d850b03c9085e03d81ed06e1004e1d08012841b011c4244109876e111408441938cde01542f1402583260092009c01305b907ce00982f8830f004c2cf415b802611e2060c0130181050e00983ce81cb004c07240218026008209bc0130ff9046e0098392822f004c3e3401580260052085c0130b110426009832a81b708bc06d40f9828a03b40a140cd83e603b406640c78bbe031c38086d70246160c49284e3095a045c29586f6818f242407c86fd0dae040c38180c70ded040e00983d70052040c16780a100f6119c406820d03520df420181f081f3042407c8702821304241cb83728213034c37d8013041603e4381843b0052042c40683d700f602b4084410b81721b5c380858312be0ba423e81870a4a0f0c26f80a705b20b3207cc5df0dae121c37b80870aae0312063c62302360bf406e8487043a22ec27185df095a021c09b852b018e0912030c0a7018e0182023c047053e215a023c85100c61e5c07c804704f60a1442588550007000c0ad4047808e0b0c3fa885100c6042a023c0f9109e0e1c009885910a6119c226859b008e0cf414c884d047e0bbc1a182f50dfd011e42c8853089a03e442882c9070e119c42783af00c61e5c42a818f065e1c142a4854b0856125424c82d3096a212c409835b008e0eb207cc85100c61e5c15f80cb0fe9036635e81e31196226a030c073011a03e406c806081130d2c42d4011803a004404440db81b6018210ac1cf08561af2109c6550d2908461b0836502c507ee175816283db21b41fc80ed1215011e02382bf0c010036033800d129905e62d980570cad040e247810282871e9c0a1884682e7016c06240c980c6032208bc055018902260ab808881db03b41b8402d805a1fca076c41706460cec07681ed054e0c6c0e5811702e605540bc41ed80da05c412440ed867620b415380ed036306c42c940ed86760a9c41680ed02aa05cc0d8c11111f103b6191833b054e03b40bcc3df048503b6191806306761074153841701da243419180630f2a235423f883481db0cec1b6834f083a0c8c44c817903620f64161844911aa03b20edc12111dd047e3fa810b81961e5a012c0250fed040e0568429127e04242f0403f835600fc1154037891e00dc412897507ea040c214403782ce00da062c5bb0cbe19ac062841f02c5031608581ed0cf6238408781db124e004c1fb82e310ea0fec0258339087a03141ee811f0c9107b6085866b00520b440f68163072e08320f6c2e50cbd042e32f82110cd61a1424381ed0bf60bf40fd848703da17ec2dd81250cea021c335810b0172111c17383a70972058c0e78867075218f20f6c6750b76242408581ed02610846031810b0f41047e2fd865f0416046c0ea823309c616ec25685fb023e19d4085852a841f0d3c44941bb8556029c16441498292051c0dd420185d610920fdc1fb0402083c32e867f0b7208744b88672841f034c32d85b70cf621844b88670840317dc06985f883f71a04069867c83f3187c069866883930fe41ef81ef121504a609481ba82ff079c0bf41a7843e0c92061c2e7018506761fa842c81bf123406f418782460eea0c1c23d09d505fe091821482f3073c20040078026001a071c01301c5025e04b852882c719840b189270bfa047c341848d02f208dc0bf866c82f3058c49385fd0922060c3308219041e1574329843d1259058e0bc816301f6184a0c1c20b02c719b433081630d0505fe3308683091a16f42b1867682f7089c0ce41798d0e17f433686830cc208740b1c5bd12e219da085c5bb00ae19aa06bc0d7131a18e2015c02b0f32008c3f04109891e0f4a083c2e70b1d03f620a88d2806f0f5c01b40f387d610c41e284830082104a076c217030612ca016c0cb0f290096016802481cf05741c240e1918a252a06fc48b090e1c5206bc05b131d033e2408201030d00ae01580270f11030e05c812100ae0f2a00fc2e70172048c0ea83f1035e137c25b8515003e035a04ec25b05c5026e17583aa812f05fc1e3406f8c1601bc2f882130c9901be10c80fc80db004c2bc400180022452030c0010215010e000847280830004298403f88ba1164240403d868e139201cc03f044500de2138462805f09bc13640098d4e037c3214003869e030c07440018eaa000c065871900c200bc000874e80070184001809b02c6000e03680030582002438b8281060e0c1437980090e2e0a0400183070606091a004c0010e7200bc0304003800201840018739005e000c39e830504ee1c5c00482810e8200f42cb82ec8013000c38b873d0012033c39a400980da0c0c182825109d2130c28682af013a025c39984af036e06f401c40038012000418287590e9e1d4c1a780370e32009c140803d05da033c20280031126126c3ad84ef04a900f618183050a2e146c28684ef055a0c3c1294009801200de00080430e9d002638c827f0662009c12984e90a1a) (ReplayFast.packedGroup 6 0xa8414c833d11f20444086807102de0a9c0084049810a25da023c36300b9010e2da8029805200ac02d816302e608441008172805300a40b1801d0056037c09181e70472138c2568043042217a42358712805300a4021c06306e21e8a01fc155092d00f61108018805700ac078803d00aa174a01ec0f100b200f2015c0630f42011c47c8111021e124c0318909008600ac125805f003a03c401f80490a5e0d24025897b0aaa205c1ef8092809303c402f8047092623e4087803f00c624240f4804306ca00ac125801d062e03b403282c5055603a43e2806d0092175417380b9050d01b637286dd089a0b9c3e7403f921207a400e80d305c600fc12d855f01fe0d4c37240498b4a157c12e84850dd1010e023804900be007405984850ba604842c68047005608ec03683350712010c17e86d5049a034c27486d10da60e74295855f04c2129c260850707de15a4000828905f61aea021c05f00da0074059805f0712011c0158335090a174c090858d0476101412680630f921c8427484ef0da2146c1ce852b0abe0bb425582d504c223b4021406d803a02cc24285d302421514368404992121862023c0470db2017c2ed801d0de2121407881210b4a1b8a023c06304fa0dc402f80f10f960bac2e981210db21224368403f8bba175c17e85a6805723e40878049092600ac17b853f05c500ae02480f100c6011c47c825705420a6414f81270222043c249801d013200ac16483df07a201b401f863f01b21e5201fc41903e206f401f406d812601b42aa403f83e207340b8813d0156070c084803e80570af440b885b0056045a04cc34b094a0264164809d03920a442c981b2813b006418988ac81330f0c19180f88093011c031805f01e201243de88f906ca1e3409388790425012602380ed059d011e47c80470926018c00e810f0222012414c834b0a7e129419e8035057e01341b680e50aaa0382024c05f00c6011c0878119062e1eec07687c10f72124c00e804900ca1efc22685dd0dca0b9c2af809d0dd1019603d8395030d01262e980b30da212142268544808f23e4093810d0232124c031805f003a03c403280bd053e0b0c2158827102e267402481a9008e081c04c83650f961f4417380eb0dd102f6031805f003a03c43de87bb06ca02cc30c889905fa1e5436a81f1012a06a405e4065814e124c00e87f910da0f0c16181ad00f61ef400c87bf06ca189c16083a5016618643cb84bd00ca1b52043c39d0a09017e02f86eb018e176437080d301861b9a02fc5d901e2031c02c801d0dde018c090805f1212187417e80dd0f920b9c37388f90dc2043c043852b05c61804253825b0556071a02fc5d900c603c406380590dda0dc413e805e81ff175c36f80550abd03f6113801881e3195c07e82eb01fa101413e837102f203c207ec1630b660484062865702f223e432c855f021e096c171868e81e3018c3e540d788de0e6c0944029880a00a204dc66503b616d2041c0af003100de0cb81b5003100c60188019803200da020c40700810066078855d1212035c041809b00320b7c00c801d0331013e043839d091a049411684e309b6138425685090a8214ac15484d7009e0d141c583890a5a0da42188537008212541f7826681e3026c20f80d7803218e2041c0c50033079c04d801901ae031c02c808281af026c24683650d3e035c098401981e2026c22d805900c6020c48480188107026c00e86ad08821aa200cc09b00b2049400e848d0032158c194814d120e1aac3038399026a020c10e85930f2d03c60fb80f0813700dc04d85ad03ce03c606b855a8137073c04d8037024600742e585c31212168c3e684df09c612dc26c85ad03e211ec2e2801d0b96034c23480f10b8d026e13480370aba17240d7809b0b85027e46580ed127d01263e1885b097d00ae0ac838480530d9c04f401d803a0f5c1f181f7003a03b4112839700520f5c1f189270896012409c801b00c6183441a816502ba00ac07e8253106d03f6276853d103e1544422404980c60074076802907ae0f8c1a4804903ba0a0a00ec491005203f400e839712ce059414b40fd80520b3c4b380290922249c1cb822912aa066c14b40eb88a6114443940b38166178c06386db0032138c2568121032614ac37c40bd81321e5a059c1950cdd028e091823909be12dc2a68906813f0844062406f82ca05a423380ed11b610e41f088dd1122249c248802f005207dc35e806300de051441782d7016501be0378834810b02143f34093845603aa042c44f049d00f602d85b28073021404940378d2e1a641ce85c1010e00dc34e8695020615842ae40378d2e1a642e080370c06047424286950b4a18da01bc9090d2e1a641ce85c1010e15742b08694806308a4017c3dd00f600da016c36b041900260c58008802f051c01e401586de0812007c1650a650026007800900f6005448583f5104900561b8800f801201ec215800f02ce06340a94009872e0cfc00b801507ce0c5420a829f0aa609ac03d800903ba1b3a004c1d300110056076807b0c7e232c249819d076a005200bc00f00f622c419f8391028607141d68113021e02f400b8321077223e407e81f3053e24ec01c834900360026007807b02c2059c0048834802f0cfc007807b072208640a1400f823603fc00b818503022224190802d01f6050400782c8805b)) (q (ReplayFast.packedGroup 6 0x87448483cc801f002c00d8898801b00ac01880010006082c0b2815d02ce00f407e81e90016031c059869b09be13842698541013e004c24980cd03da120402288990d6e0fa441c855b108a1f7440f823d0076008c279812b001a05240dc808702ee1b0a005c02b0002000c02d81e70ab500164228847089a2102001c015001601ec00280ed0006003c0508020801f005403d800506e2003c0058923083602ac0b582750081003e03d80050016248c000837100560054053820b08360d7c0e7849d09be131c268814b033e04d40ba8040801700540418015004a057c03d800506e2003c2cc88a1002200c4031835f039e0a7400588f9021a233a005c02b00321e5c106801f00150096008807b000a0dc401880ed0b32000c0b5816f02aa22f40eb82c505e60a9200ac07b000a03b400182ce802301ec00283710006004400a400b804e002a00cc037092d004e00980188043062c159401b8392006200bc18b0035005643c8018802306a400c400f83de0062003c02b03be0002002c063000a242400340058022001c0178005001e00b40158001003e04cc4ae400f8022001c01780050316031c32180b30f2e083442b838b004e003c055815f053a002a008c007000a062c00e822b02ba124c0f888270a5e226c0df83db007d003e1068797004e215410687971026005c129400b90ae2084149884c800f13f4002c00100c600640218007034606b4002815f02da1f9c2b986b50092093c1d8808b102a05b44bb80a702aa002c01780af004200aa005c16d02ae0554057803512ee06b40d181f500720092002c019000e06b40d18043000a1f9c4bb85710d6a04b41274005800e010c00c816b010201cc0d681a3039e001420281ef005e205c217888f04f2002c106879709422162005c00f005500160038043003205ac0198081035a068c01481f5027606dc071800500de0092002c18f041a2164002882a800f002c00c800702be05b4021815902aa0f7c00c83e3003206944bb802507ca03dc0ad81f48017001c00c804302da055412780490366057c2b989770fce0de400881ef0312002c0bd8420802300a4059400b8f160adc3ce40078032010c00581a5009600440b58073039e00ac0408015005e0d04003800f88420b1c0808496800f003c003813f079100560b58081034a00541bc802588421afc3d1401580fe01f409b81f5001e04ec00a4011823e2142005c0430022002c3cb40118032012c0128097008606cc02681bd02e20dfc40b8010809b20542a180490a4215c2025c043054205aa005c7a50f461e7c3c587a70f22102c22780b10a92153c29c84b106ee05440a78511001624e40154043803206840d481ab02ca057444f804f0086012c0268067129a1334251805500f1013e3c487a70f3e1e943d187930f160c743c8404d9046032c3f7404b90d6032c40140438faa032c3f14037858e24ac01b4041839a043c47c403f9186042201cc4610181008601f817f058d007e02d80008023068c0d2851305960c9c0c480951032008415d8113116e0b8a000c00112120044000802b003a031400f820b033212cc0aa804f007217fc325831f016e024433c4039800200ac09180c5003e082c00e819909660554027821d0bda07544b784e3095a00443ed808f0ab601cc03d816a803f004401580c5003e17cc4b885f4803f018c00e802b0002004400f80c502461a6c2708541080a00e42be85810096199201cc0c50056048c000869b09b6135427184ad09be12dc008805712e20e7c026808f00721e5c2c38585020a006403b82210392194432386c1086a07f40ff855b01a205dc03d80ef001a1f4a00fc0c50cde25c433c4011800224242da802b003a16fc31985a1018a048c000869b09c612ec008801907be07242d78689003e16e417e851f037603d200fc0b7018a048c34d84e30976004400c84df09a6145425b856d01a602542db85b105ce02ec00f88bf086a07fc06d805302ee159c12f806b01ad0046062848d0152069c2dc80d3020e16da000c0430022049c0b1802b018a25cc270854109c6142425684df096e136c20f81eb02461234116801d0afa19bc07d864f013619941ce8569128614ac043800100d20144030840907da060c05a80d48023058c015841f0be6058c015841f003a02cc0b1802b018a107c0f58011018a00ac0b1841f12e6138c02c838b071216042be8509095a07ac246822d074601040fc80a301e6026c332808d00ea127a020c4dd0a6a136c11684330082115202cc02b043a0e02027c17d06de044c101404d80ae0e7c08281e08097013c043403789961192010c555022a240a001c0ed06e20084056893f000600dc19e8493030e0a6414f80e680430084001806300960064026853f0381013602583710846000c19e836d0a7e252c16480bf06ae0bcc45c404b86e2000c15081ef0112013425281b080430dc425280030042012c15081ef011206c4026c07b036605ac0aa81890591012e00e80b304960064025802b04360832025c04b06e2008420d84230006022406780a50591012e00c83710042108c001833d032205741b6894b118607c2010c003019100464958664800712941b8802105860224008841b006a000c48481f1081a0302010c33d05860c5c085890a80070cf415f800311f2043c088806300960084153804c8097) (q (ReplayFast.packedGroup 2 0x5c006400180160004001802b000e156c02d8005005e20d410d80b2800b0004001800b000e156c02d8009108a05940ae87dd103e008c4a68377099a13c40ec8837003a02cc1aa86a505860012005c0010006002c01487f1001b031c1b880010ab6011c421400b8062000c015800d001602cc007855b106a) (ReplayFast.packedGroup 0 0xc00580010052)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12942 : (runProg 6 (evenMask 217) (s12942,get4 s12942 0) p12942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  intro h12 h18 h76 h82 h84 h86 h88 h96 h102 h104 h106 h108 h112
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u100 := (R u112 (R u104 (R u102 Z2067 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u102 Z2385 102) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u87 := (R (R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96) u120 120)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u23 := (R u87 Z1129 87)
  have good : Claims4 f s12942 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7050 u18 18) u82 82),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1480,(R u127 Z3062 127),Z5103⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z7657,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,Z1833,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R Z5306 u84 84)⟩,⟨(R u15 Z728 15),(R (R (R Z2370 u38 38) u42 42) u48 48),Z3665,(R (R Z5786 u100 100) u120 120)⟩,⟨Z1282,(R u113 Z2744 113),(R (R Z4215 u84 84) u100 100),(R (R Z6675 u108 108) u110 110)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z7191 u18 18) u82 82),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u86 Z1531 86),Z3112,(R Z5147 u96 96)⟩,⟨(R u65 Z441 65),(R u104 (R u102 Z1963 102) 104),Z3372,(R Z5546 u100 100)⟩,⟨(R u15 (R u12 Z763 12) 15),(R u113 Z2531 113),Z3739,(R Z6013 u110 110)⟩,⟨Z1315,(R u127 (R u87 Z2850 87) 127),(R (R Z4751 u72 72) u84 84),(R (R (R Z6760 u18 18) u82 82) u110 110)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z7234 u18 18) u82 82) u110 110),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u49 (R u1 Z1679 1) 49),(R u127 Z3163 127),(R Z5234 u84 84)⟩,⟨(R u79 Z555 79),(R u106 Z2172 106),Z3465,(R Z5662 u96 96)⟩,⟨(R Z967 u84 84),(R Z2593 u82 82),Z3823,Z6159⟩,⟨Z1375,(R u113 Z2958 113),(R (R Z4815 u72 72) u96 96),Z6847⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z7255 u18 18) u82 82),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,Z1782,Z3225,(R (R Z5266 u84 84) u96 96)⟩,⟨(R u79 Z648 79),(R (R Z2238 u108 108) u111 111),Z3617,(R (R (R Z5729 u96 96) u103 103) u120 120)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z2664,Z3875,Z6263⟩,⟨(R u12 Z1406 12),(R u106 Z3008 106),(R (R Z4866 u72 72) u100 100),(R (R Z6907 u18 18) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z7114 u110 110),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1497 u95 95),Z3079,Z5114⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z7694,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,Z1871,(R u63 Z3269 63),(R Z5510 u96 96)⟩,⟨(R u15 Z739 15),(R u112 (R (R (R Z2503 u108 108) u110 110) u111 111) 112),Z3686,(R (R Z5825 u103 103) u120 120)⟩,⟨Z1287,Z2755,(R (R Z4242 u84 84) u120 120),(R (R Z6714 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7215 u18 18) u82 82),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u86 Z1544 86),(R Z3120 u108 108),(R Z5166 u103 103)⟩,⟨(R u12 Z471 12),(R Z2002 u40 40),Z3394,(R (R Z5563 u103 103) u120 120)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2537 113),Z3756,Z6071⟩,⟨Z1326,(R (R Z2883 u24 24) u40 40),(R (R Z4758 u72 72) u100 100),Z6819⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7238 u18 18) u82 82),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u113 (R u65 Z1705 65) 113),Z3175,(R (R Z5244 u84 84) u120 120)⟩,⟨(R u12 Z579 12),(R (R (R u106 Z2185 106) u108 108) u110 110),Z3517,(R Z5681 u103 103)⟩,⟨Z990,(R u49 Z2610 49),Z3842,(R (R Z6187 u18 18) u82 82)⟩,⟨(R Z1390 u95 95),(R Z2988 u42 42),(R (R Z4823 u72 72) u120 120),(R (R Z6874 u108 108) u110 110)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1791,(R Z3229 u110 110),(R (R Z5272 u84 84) u100 100)⟩,⟨(R u79 Z659 79),(R u12 Z2252 12),Z3632,(R Z5742 u96 96)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z2671,Z3884,Z6527⟩,⟨Z1412,Z3018,(R (R Z4901 u72 72) u120 120),Z6971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7176 u18 18) u82 82),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1504,Z3091,(R Z5130 u103 103)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z7739,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R Z1896 u38 38),(R u127 (R u112 Z3293 112) 127),(R Z5522 u100 100)⟩,⟨(R u79 Z744 79),(R u49 Z2518 49),Z3703,(R Z5830 u103 103)⟩,⟨Z1294,(R u102 (R u86 Z2789 86) 102),(R (R Z4524 u96 96) u103 103),(R (R Z6749 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7224 u18 18) u82 82),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u63 (R u15 Z1572 15) 63),(R u63 Z3125 63),Z5192⟩,⟨(R u106 Z505 106),(R Z2107 u42 42),Z3418,(R (R Z5598 u96 96) u100 100)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u49 Z2544 49),Z3769,Z6107⟩,⟨(R Z1335 u82 82),(R u49 Z2921 49),(R (R Z4772 u72 72) u84 84),Z6829⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u12 Z152 12),(R u12 Z152 12)⟩,(R Z1735 u38 38),Z3196,(R (R Z5250 u84 84) u103 103)⟩,⟨(R u12 Z586 12),Z2189,Z3566,(R (R (R Z5709 u96 96) u100 100) u103 103)⟩,⟨(R (R Z1046 u22 22) u23 23),(R u113 Z2624 113),Z3854,(R (R Z6203 u18 18) u82 82)⟩,⟨(R u12 Z1397 12),(R u106 Z2994 106),(R Z4848 u72 72),(R Z6878 u110 110)⟩⟩,⟨⟨⟨Z244,(R (R Z7291 u18 18) u82 82),Z244,Z244⟩,(R Z1815 u100 100),(R u63 Z3244 63),(R (R Z5286 u84 84) u103 103)⟩,⟨Z690,Z2318,Z3639,(R Z5752 u96 96)⟩,⟨(R u88 (R u87 Z1162 87) 88),(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R Z4012 u72 72) u100 100),Z6563⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R u63 Z3037 63),(R (R Z5062 u84 84) u96 96),(R (R Z7040 u18 18) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7186 u18 18) u82 82),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1512,Z3101,(R (R Z5138 u96 96) u100 100)⟩,⟨⟨(R u1 Z414 1),(R Z7788 u108 108),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u104 (R u102 Z1951 102) 104),Z3320,(R (R Z5539 u96 96) u120 120)⟩,⟨Z758,(R u113 Z2527 113),Z3726,(R (R Z5963 u18 18) u82 82)⟩,⟨Z1301,Z2806,(R Z4584 u100 100),(R (R Z6754 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7229 u18 18) u82 82),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1631 u24 24),(R u127 Z3152 127),(R (R Z5225 u84 84) u100 100)⟩,⟨(R u15 (R u12 Z519 12) 15),Z2121,Z3437,(R Z5615 u100 100)⟩,⟨Z941,(R u113 Z2568 113),Z3794,Z6135⟩,⟨Z1364,(R u113 Z2946 113),(R (R Z4779 u72 72) u84 84),(R Z6843 u108 108)⟩⟩,⟨⟨⟨Z160,(R (R Z7247 u18 18) u82 82),Z160,Z160⟩,(R u106 (R u102 Z1756 102) 106),Z3210,(R (R (R Z5260 u84 84) u96 96) u103 103)⟩,⟨Z618,Z2212,Z3613,(R (R Z5715 u96 96) u100 100)⟩,⟨(R u87 (R u86 Z1053 86) 87),(R u113 Z2635 113),Z3864,(R (R Z6223 u18 18) u82 82)⟩,⟨(R u12 Z1402 12),Z3004,(R (R (R Z4856 u72 72) u96 96) u120 120),Z6891⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z7643,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,Z1826,(R u127 Z3250 127),(R (R Z5291 u84 84) u103 103)⟩,⟨(R Z719 u110 110),(R (R Z2344 u110 110) u111 111),Z3645,(R (R Z5767 u100 100) u103 103)⟩,⟨Z1259,(R u49 Z2719 49),(R (R Z4210 u84 84) u96 96),(R Z6615 u110 110)⟩,⟨Z1447,(R u127 Z3051 127),(R Z5068 u84 84),(R (R Z7044 u18 18) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7051 u18 18) u82 82),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1494 u95 95),(R u127 Z3063 127),(R Z5104 u96 96)⟩,⟨⟨Z300,(R Z7679 u108 108),Z300,Z300⟩,Z1834,(R u63 Z3265 63),(R (R Z5310 u84 84) u120 120)⟩,⟨(R u15 Z730 15),(R u63 (R u15 Z2417 15) 63),Z3666,(R (R Z5787 u100 100) u120 120)⟩,⟨Z1283,(R u113 Z2745 113),(R (R Z4216 u84 84) u100 100),(R Z6683 u108 108)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u86 Z1534 86),Z3115,(R (R Z5154 u100 100) u120 120)⟩,⟨(R u65 Z446 65),(R u104 (R u102 Z1966 102) 104),Z3378,(R (R Z5548 u100 100) u120 120)⟩,⟨(R u15 (R u12 Z764 12) 15),(R u113 Z2532 113),Z3742,Z6023⟩,⟨Z1317,Z2860,(R Z4754 u72 72),(R (R Z6761 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7235 u18 18) u82 82),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u113 (R u65 Z1695 65) 113),(R u127 Z3164 127),(R (R Z5236 u84 84) u96 96)⟩,⟨(R u79 Z556 79),(R u106 Z2182 106),Z3498,(R (R Z5664 u100 100) u103 103)⟩,⟨Z978,Z2594,Z3829,Z6163⟩,⟨Z1376,Z2965,(R (R Z4816 u72 72) u100 100),(R Z6851 u108 108)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R Z7260 u18 18) u82 82) u108 108),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,Z1786,(R Z3226 u110 110),(R (R Z5267 u84 84) u96 96)⟩,⟨(R u79 Z656 79),(R (R Z2240 u108 108) u111 111),Z3618,(R (R Z5730 u96 96) u103 103)⟩,⟨(R u86 Z1110 86),Z2665,Z3879,(R Z6275 u108 108)⟩,⟨(R u12 Z1408 12),(R u106 Z3010 106),(R (R Z4867 u72 72) u100 100),(R (R (R Z6912 u18 18) u82 82) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z7133 u110 110),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1500,Z3085,(R Z5116 u96 96)⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z7700 u108 108),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,(R Z1892 u38 38),(R u63 Z3271 63),(R Z5511 u100 100)⟩,⟨(R u15 Z741 15),(R u49 Z2509 49),Z3688,(R Z5826 u103 103)⟩,⟨Z1288,Z2764,(R Z4246 u84 84),(R (R Z6731 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7216 u18 18) u82 82),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1549 u96 96),(R Z3121 u108 108),(R Z5171 u103 103)⟩,⟨(R Z484 u42 42),Z2083,Z3395,(R Z5565 u103 103)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u113 Z2540 113),Z3763,(R Z6087 u110 110)⟩,⟨Z1327,(R (R Z2884 u24 24) u40 40),(R Z4767 u72 72),Z6820⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7239 u18 18) u82 82),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1712,Z3177,(R Z5246 u84 84)⟩,⟨(R u12 Z580 12),(R (R u106 Z2186 106) u108 108),Z3522,(R Z5686 u103 103)⟩,⟨(R (R Z992 u18 18) u24 24),(R u113 Z2621 113),Z3843,(R (R Z6191 u18 18) u82 82)⟩,⟨(R Z1392 u95 95),(R Z2989 u42 42),(R Z4825 u72 72),(R Z6875 u108 108)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1812 u100 100) u103 103),(R u63 Z3234 63),(R (R (R Z5274 u84 84) u100 100) u120 120)⟩,⟨(R u79 Z660 79),(R u12 Z2262 12),Z3633,(R (R Z5744 u96 96) u120 120)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z2694 u100 100) u120 120),(R (R Z3982 u72 72) u84 84),Z6539⟩,⟨(R u12 Z1413 12),(R u63 Z3019 63),(R Z5059 u84 84),(R Z6978 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7177 u18 18) u82 82),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1506,Z3094,(R Z5135 u120 120)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z7760 u108 108),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,Z1897,(R u127 (R u112 Z3296 112) 127),Z5531⟩,⟨(R u79 Z747 79),(R u49 Z2524 49),Z3716,(R (R Z5835 u103 103) u120 120)⟩,⟨Z1295,(R u102 Z2796 102),(R Z4536 u96 96),(R (R Z6751 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7226 u18 18) u82 82),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1627 u24 24),(R u63 Z3127 63),(R Z5222 u84 84)⟩,⟨(R Z506 u76 76),(R Z2108 u42 42),Z3420,(R Z5606 u96 96)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u49 Z2546 49),Z3771,Z6119⟩,⟨(R Z1339 u82 82),(R u49 Z2932 49),(R (R (R Z4773 u72 72) u84 84) u96 96),Z6830⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R (R Z7244 u18 18) u82 82) u110 110),(R u12 Z156 12),(R u12 Z156 12)⟩,(R Z1736 u42 42),Z3197,(R Z5256 u84 84)⟩,⟨(R u12 Z587 12),Z2191,Z3575,(R (R Z5711 u96 96) u100 100)⟩,⟨(R Z1048 u22 22),(R u113 Z2632 113),Z3858,(R (R Z6211 u18 18) u82 82)⟩,⟨Z1399,Z2995,(R (R (R Z4849 u72 72) u96 96) u100 100),(R Z6879 u110 110)⟩⟩,⟨⟨⟨Z247,(R (R Z7292 u18 18) u82 82),Z247,Z247⟩,Z1820,(R u63 Z3247 63),(R (R Z5287 u84 84) u103 103)⟩,⟨Z691,Z2338,Z3641,(R (R Z5762 u100 100) u103 103)⟩,⟨(R (R u87 Z1181 87) u95 95),(R (R (R Z2699 u84 84) u100 100) u120 120),(R Z4148 u96 96),Z6595⟩,⟨(R (R Z1443 u76 76) u96 96),(R u127 Z3045 127),(R (R Z5063 u84 84) u100 100),(R (R Z7041 u18 18) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7187 u18 18) u82 82),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1513,Z3106,(R (R Z5140 u96 96) u103 103)⟩,⟨⟨(R u1 Z415 1),(R Z7789 u108 108),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u104 (R u102 Z1953 102) 104),Z3324,(R Z5540 u96 96)⟩,⟨(R u15 (R u12 Z759 12) 15),(R u113 Z2528 113),Z3729,Z5991⟩,⟨Z1304,(R u63 Z2811 63),(R Z4585 u100 100),(R (R Z6755 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7230 u18 18) u82 82),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u49 (R u1 Z1669 1) 49),(R u127 Z3153 127),(R (R Z5227 u84 84) u103 103)⟩,⟨(R u15 Z531 15),Z2135,Z3456,(R (R Z5653 u96 96) u100 100)⟩,⟨(R u87 Z960 87),(R u113 Z2569 113),Z3810,Z6139⟩,⟨Z1366,(R u113 Z2947 113),(R (R (R Z4781 u72 72) u84 84) u120 120),(R Z6844 u110 110)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z7248 u18 18) u82 82),(R u12 Z161 12),(R u12 Z161 12)⟩,Z1765,Z3214,(R (R Z5262 u84 84) u96 96)⟩,⟨(R u15 Z621 15),Z2214,Z3614,(R (R Z5716 u96 96) u100 100)⟩,⟨(R u86 Z1057 86),(R u113 Z2636 113),Z3866,(R (R Z6227 u18 18) u82 82)⟩,⟨Z1403,(R u106 Z3005 106),(R (R Z4857 u72 72) u96 96),(R (R Z6901 u18 18) u82 82)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z7647 u108 108),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,Z1827,(R u127 Z3253 127),(R (R Z5300 u84 84) u120 120)⟩,⟨(R Z721 u110 110),(R (R Z2345 u110 110) u111 111),Z3652,(R (R Z5776 u100 100) u120 120)⟩,⟨Z1260,(R u113 Z2727 113),(R (R Z4212 u84 84) u96 96),Z6623⟩,⟨Z1452,(R u127 Z3056 127),(R (R Z5070 u84 84) u120 120),(R (R Z7045 u18 18) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7052 u18 18) u82 82),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1495 u95 95),Z3071,(R Z5105 u100 100)⟩,⟨⟨(R u15 Z305 15),Z7688,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1838,(R u63 Z3266 63),(R (R Z5311 u84 84) u120 120)⟩,⟨(R u15 Z735 15),(R u63 (R u15 Z2420 15) 63),Z3668,(R Z5788 u100 100)⟩,⟨Z1285,Z2750,(R (R Z4221 u84 84) u103 103),(R Z6695 u110 110)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7199 u18 18) u82 82),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u86 Z1535 86),(R Z3118 u108 108),(R Z5155 u100 100)⟩,⟨(R u65 Z452 65),(R (R u102 Z1975 102) u110 110),Z3380,(R Z5549 u100 100)⟩,⟨(R u15 Z766 15),(R u113 Z2533 113),Z3745,(R (R Z6035 u18 18) u82 82)⟩,⟨Z1318,Z2870,(R Z4756 u72 72),(R (R Z6762 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7236 u18 18) u82 82),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u113 (R u65 Z1701 65) 113),(R u127 Z3165 127),(R (R Z5237 u84 84) u100 100)⟩,⟨(R u79 Z557 79),(R (R (R u106 Z2183 106) u108 108) u110 110),Z3500,(R Z5667 u100 100)⟩,⟨Z979,(R u49 Z2597 49),Z3830,(R (R Z6175 u18 18) u82 82)⟩,⟨(R Z1388 u95 95),Z2966,(R Z4820 u72 72),Z6854⟩⟩,⟨⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R Z7262 u18 18) u82 82),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,Z1787,(R Z3227 u110 110),(R (R (R Z5269 u84 84) u100 100) u103 103)⟩,⟨(R u79 Z657 79),Z2250,Z3619,(R (R Z5731 u96 96) u103 103)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z2666,Z3880,(R Z6335 u110 110)⟩,⟨(R u12 Z1410 12),(R u106 Z3011 106),(R (R Z4877 u72 72) u103 103),(R (R (R Z6913 u18 18) u82 82) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7173 u18 18) u82 82),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1501,Z3086,(R Z5127 u96 96)⟩,⟨⟨Z354,(R Z7724 u108 108),Z354,Z354⟩,(R Z1893 u38 38),(R u63 Z3273 63),Z5519⟩,⟨(R u79 Z742 79),(R u49 Z2510 49),Z3697,(R Z5827 u103 103)⟩,⟨Z1289,(R (R Z2778 u22 22) u38 38),(R (R Z4513 u96 96) u100 100),Z6738⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7218 u18 18) u82 82),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u63 (R u15 Z1563 15) 63),(R Z3122 u108 108),(R Z5190 u120 120)⟩,⟨(R u106 Z495 106),(R Z2104 u42 42),Z3397,(R Z5585 u120 120)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u49 Z2542 49),Z3765,Z6095⟩,⟨Z1330,(R (R Z2885 u24 24) u40 40),(R (R Z4770 u72 72) u84 84),(R Z6824 u108 108)⟩⟩,⟨⟨⟨Z139,(R (R Z7240 u18 18) u82 82),Z139,Z139⟩,(R (R Z1733 u38 38) u42 42),Z3194,(R (R Z5247 u84 84) u96 96)⟩,⟨(R u12 Z581 12),(R (R u106 Z2187 106) u110 110),Z3524,(R Z5706 u120 120)⟩,⟨(R Z995 u24 24),(R u113 Z2622 113),Z3847,(R (R Z6195 u18 18) u82 82)⟩,⟨(R Z1393 u95 95),(R Z2990 u42 42),(R (R Z4828 u72 72) u100 100),(R Z6876 u108 108)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1813 u100 100) u103 103),(R u63 Z3238 63),(R (R Z5275 u84 84) u100 100)⟩,⟨Z688,(R (R Z2263 u42 42) u48 48),Z3635,(R (R Z5750 u96 96) u120 120)⟩,⟨(R u88 (R u87 Z1156 87) 88),(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R Z3983 u72 72) u84 84),(R Z6551 u108 108)⟩,⟨(R u12 Z1414 12),(R u63 Z3024 63),(R Z5060 u84 84),(R Z6997 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7178 u18 18) u82 82),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1507,Z3096,Z5136⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z7761 u108 108),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,(R u102 Z1905 102),Z3318,(R (R Z5532 u96 96) u100 100)⟩,⟨(R u79 Z748 79),(R u113 Z2525 113),Z3719,(R Z5872 u120 120)⟩,⟨Z1298,(R u102 (R u86 Z2798 86) 102),(R (R Z4544 u96 96) u120 120),(R (R Z6752 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7227 u18 18) u82 82),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1629,(R u63 Z3128 63),(R Z5223 u84 84)⟩,⟨(R u15 (R u12 Z513 12) 15),(R u106 Z2110 106),Z3432,(R Z5607 u96 96)⟩,⟨Z917,(R u49 Z2547 49),Z3773,Z6123⟩,⟨(R Z1340 u82 82),(R u113 Z2940 113),(R (R (R Z4774 u72 72) u84 84) u100 100),(R Z6834 u108 108)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z7245 u18 18) u82 82),(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R Z1737 u38 38) u42 42),Z3200,(R Z5257 u84 84)⟩,⟨(R u12 Z588 12),Z2197,Z3589,(R (R Z5712 u96 96) u100 100)⟩,⟨(R u87 (R u86 Z1051 86) 87),(R u113 Z2633 113),Z3860,(R (R (R Z6215 u18 18) u82 82) u108 108)⟩,⟨(R u12 Z1400 12),(R u106 Z2997 106),(R (R Z4853 u72 72) u96 96),(R (R Z6884 u18 18) u82 82)⟩⟩,⟨⟨⟨Z249,Z7426,Z249,Z249⟩,Z1821,(R u127 Z3248 127),(R (R (R Z5289 u84 84) u103 103) u120 120)⟩,⟨Z694,(R (R Z2342 u110 110) u111 111),Z3642,(R (R Z5763 u100 100) u103 103)⟩,⟨Z1235,(R u49 Z2706 49),Z4168,Z6607⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R u127 Z3049 127),(R (R Z5065 u84 84) u103 103),(R (R Z7042 u18 18) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7189 u18 18) u82 82),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1516,Z3108,(R (R Z5145 u96 96) u120 120)⟩,⟨⟨(R u1 Z426 1),(R Z7790 u108 108),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u104 (R u102 Z1954 102) 104),Z3325,(R Z5541 u96 96)⟩,⟨(R u15 Z760 15),(R u113 Z2529 113),Z3733,Z5999⟩,⟨Z1307,(R u63 Z2814 63),Z4688,(R (R Z6758 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7232 u18 18) u82 82),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3154 127),(R (R Z5232 u84 84) u120 120)⟩,⟨(R u79 Z550 79),(R u106 Z2170 106),Z3458,(R (R Z5660 u96 96) u120 120)⟩,⟨(R u87 Z961 87),(R u113 Z2570 113),Z3813,Z6147⟩,⟨Z1369,(R u113 Z2953 113),(R (R Z4782 u72 72) u84 84),Z6845⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z7252 u18 18) u82 82) u108 108),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,Z1770,Z3216,(R (R Z5263 u84 84) u96 96)⟩,⟨(R u15 Z622 15),(R (R Z2236 u108 108) u111 111),Z3615,(R (R Z5726 u96 96) u103 103)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z2645,Z3868,(R (R Z6231 u18 18) u82 82)⟩,⟨(R u12 Z1404 12),Z3006,(R (R Z4858 u72 72) u96 96),(R (R Z6905 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u102 (R u86 Z283 86) 102),Z7649,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,Z1828,(R u127 Z3254 127),(R Z5302 u84 84)⟩,⟨(R Z722 u110 110),Z2358,Z3661,(R (R Z5780 u100 100) u120 120)⟩,⟨Z1262,(R u113 Z2731 113),(R (R Z4213 u84 84) u100 100),(R Z6659 u110 110)⟩,⟨Z1470,(R u127 Z3057 127),(R Z5071 u84 84),(R (R (R Z7048 u18 18) u82 82) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7107,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1496 u95 95),Z3073,(R Z5107 u103 103)⟩,⟨⟨(R u15 Z309 15),(R Z7692 u108 108),(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1843 u40 40),(R u63 Z3268 63),(R Z5312 u84 84)⟩,⟨(R u15 Z737 15),(R u63 (R u15 Z2421 15) 63),Z3680,(R Z5823 u103 103)⟩,⟨Z1286,Z2753,(R (R Z4223 u84 84) u103 103),Z6703⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7201 u18 18) u82 82),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u86 Z1543 86),Z3119,(R Z5156 u100 100)⟩,⟨Z459,(R Z2001 u40 40),Z3392,(R Z5550 u100 100)⟩,⟨(R u112 (R u79 Z788 79) 112),(R u113 Z2534 113),Z3746,Z6063⟩,⟨Z1324,(R (R Z2882 u24 24) u40 40),(R (R Z4757 u72 72) u96 96),(R (R Z6763 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7237 u18 18) u82 82),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u113 (R u65 Z1704 65) 113),(R u127 Z3166 127),(R (R Z5239 u84 84) u103 103)⟩,⟨(R u12 Z567 12),(R (R (R u106 Z2184 106) u108 108) u110 110),Z3510,(R Z5671 u100 100)⟩,⟨Z980,(R u49 Z2598 49),Z3832,(R (R Z6183 u18 18) u82 82)⟩,⟨(R Z1389 u95 95),(R Z2986 u42 42),(R Z4821 u72 72),Z6871⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z7264 u18 18) u82 82),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1789,(R Z3228 u110 110),(R (R Z5271 u84 84) u100 100)⟩,⟨(R u79 Z658 79),(R u12 Z2251 12),Z3620,(R (R Z5740 u96 96) u120 120)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z2667,Z3881,Z6343⟩,⟨(R u12 Z1411 12),Z3013,(R (R Z4878 u72 72) u103 103),(R (R Z6914 u18 18) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7175 u18 18) u82 82),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1503,Z3087,(R Z5128 u100 100)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z7736 u108 108),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R Z1894 u38 38),(R u127 Z3291 127),(R Z5521 u96 96)⟩,⟨(R u79 Z743 79),(R u49 Z2511 49),Z3701,(R (R Z5829 u103 103) u120 120)⟩,⟨Z1292,(R u102 Z2787 102),(R (R Z4516 u96 96) u100 100),(R (R Z6748 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u63 (R u15 Z1569 15) 63),(R Z3123 u108 108),(R Z5191 u120 120)⟩,⟨(R u106 Z504 106),(R Z2105 u42 42),Z3399,(R Z5587 u96 96)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u49 Z2543 49),Z3767,(R (R Z6103 u18 18) u82 82)⟩,⟨Z1333,(R u49 Z2920 49),(R (R Z4771 u72 72) u84 84),Z6826⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z7242 u18 18) u82 82),(R u12 Z146 12),(R u12 Z146 12)⟩,(R (R Z1734 u38 38) u42 42),Z3195,(R (R Z5248 u84 84) u100 100)⟩,⟨(R u12 Z585 12),(R (R (R u106 Z2188 106) u108 108) u110 110),Z3553,Z5707⟩,⟨(R (R Z1045 u22 22) u23 23),(R u113 Z2623 113),Z3848,(R (R Z6199 u18 18) u82 82)⟩,⟨Z1394,(R Z2991 u42 42),(R (R Z4838 u72 72) u96 96),(R Z6877 u108 108)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7290 u18 18) u82 82),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1814 u100 100) u103 103),(R u63 Z3241 63),(R (R Z5276 u84 84) u100 100)⟩,⟨Z689,Z2300,Z3637,(R (R Z5751 u96 96) u120 120)⟩,⟨(R u88 (R u87 Z1159 87) 88),(R (R Z2697 u84 84) u100 100),(R (R Z4008 u72 72) u96 96),(R Z6555 u110 110)⟩,⟨Z1424,(R u63 Z3030 63),(R Z5061 u84 84),(R (R Z7038 u18 18) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7185 u18 18) u82 82),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1510,Z3099,Z5137⟩,⟨⟨Z406,(R Z7762 u108 108),Z406,Z406⟩,(R Z1923 u103 103),Z3319,(R (R Z5534 u96 96) u103 103)⟩,⟨(R u79 Z751 79),(R u113 Z2526 113),Z3725,Z5959⟩,⟨Z1300,(R u102 (R u86 Z2799 86) 102),(R Z4552 u96 96),(R (R Z6753 u18 18) u82 82)⟩⟩,⟨⟨⟨Z88,(R (R Z7228 u18 18) u82 82),Z88,Z88⟩,(R Z1630 u24 24),(R u127 Z3151 127),(R (R Z5224 u84 84) u96 96)⟩,⟨(R u15 (R u12 Z518 12) 15),(R u106 Z2112 106),Z3434,(R Z5611 u100 100)⟩,⟨(R Z940 u23 23),(R u49 Z2549 49),Z3793,Z6131⟩,⟨Z1341,(R u113 Z2943 113),(R (R Z4778 u72 72) u84 84),Z6836⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z7246 u18 18) u82 82),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u106 (R u102 Z1755 102) 106),Z3208,(R (R (R Z5258 u84 84) u96 96) u100 100)⟩,⟨(R u12 Z590 12),Z2211,Z3591,(R (R (R Z5714 u96 96) u100 100) u120 120)⟩,⟨(R u87 (R u86 Z1052 86) 87),(R u113 Z2634 113),Z3861,(R (R (R Z6219 u18 18) u82 82) u110 110)⟩,⟨Z1401,(R u106 Z3003 106),(R (R Z4854 u72 72) u96 96),Z6889⟩⟩,⟨⟨⟨Z258,(R Z7639 u110 110),Z258,Z258⟩,Z1822,(R u127 Z3249 127),(R (R Z5290 u84 84) u103 103)⟩,⟨Z718,(R (R Z2343 u110 110) u111 111),Z3644,(R (R (R Z5765 u100 100) u103 103) u120 120)⟩,⟨Z1247,(R u49 Z2707 49),(R Z4202 u84 84),(R Z6611 u108 108)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R u127 Z3050 127),(R Z5067 u84 84),(R (R Z7043 u18 18) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7190 u18 18) u82 82),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1519,Z3110,(R Z5146 u96 96)⟩,⟨(R u65 Z440 65),(R u104 (R u102 Z1962 102) 104),Z3326,(R (R Z5543 u100 100) u103 103)⟩,⟨(R u15 Z761 15),(R u113 Z2530 113),Z3735,(R Z6011 u108 108)⟩,⟨(R Z1309 u18 18),(R u127 (R u87 Z2847 87) 127),Z4692,(R (R (R Z6759 u18 18) u82 82) u108 108)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z3162 127),(R Z5233 u84 84)⟩,⟨(R u79 Z551 79),(R u106 Z2171 106),Z3460,(R Z5661 u96 96)⟩,⟨(R u87 Z962 87),(R u113 Z2572 113),Z3817,(R Z6151 u108 108)⟩,⟨Z1371,(R u113 Z2956 113),(R (R Z4783 u72 72) u84 84),Z6846⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z7254 u18 18) u82 82),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,Z1774,(R Z3224 u110 110),(R (R (R Z5265 u84 84) u96 96) u120 120)⟩,⟨(R u79 Z647 79),(R (R Z2237 u108 108) u111 111),Z3616,(R (R Z5727 u96 96) u103 103)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z2647,Z3874,Z6255⟩,⟨Z1405,(R u106 Z3007 106),(R (R (R Z4865 u72 72) u100 100) u120 120),(R (R Z6906 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u102 (R u86 Z292 86) 102),(R Z7655 u108 108),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,Z1832,(R u127 Z3257 127),(R (R Z5304 u84 84) u120 120)⟩,⟨(R Z723 u110 110),(R (R (R Z2369 u38 38) u42 42) u48 48),Z3663,(R Z5782 u100 100)⟩,⟨Z1268,(R u113 Z2743 113),(R (R Z4214 u84 84) u100 100),Z6667⟩,⟨Z1471,(R u127 Z3061 127),(R Z5072 u84 84),(R (R (R Z7049 u18 18) u82 82) u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12942 ok12942)
