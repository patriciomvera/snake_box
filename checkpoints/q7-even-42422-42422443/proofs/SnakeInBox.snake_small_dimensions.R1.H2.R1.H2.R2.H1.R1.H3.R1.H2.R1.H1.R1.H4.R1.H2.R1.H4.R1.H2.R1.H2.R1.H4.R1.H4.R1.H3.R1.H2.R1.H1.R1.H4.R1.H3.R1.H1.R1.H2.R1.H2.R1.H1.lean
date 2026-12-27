import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s35333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522863) (lf 828752495148040200) (lf 57349)) (node (lf 1237135) (lf 117660831318102) (lf 1044928579018293290) (lf 1237135)) (node (lf 7315529803) (lf 9150404811357684154414) (lf 7315529803) (lf 7315529803)) (node (lf 68727060930605) (lf 1004413777510744084) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403029131) (lf 3424599) (lf 738667307924226060) (lf 10403029131)) (node (lf 127555698213028) (lf 8265006115321614434320) (lf 945857082321141816) (lf 127555698213028)) (node (lf 64327672045651) (lf 7600923349557583544374) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 122606687223846) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422773267) (lf 13087408144) (lf 9003074034455920082956) (lf 3422773267)) (node (lf 133603213598867) (lf 7600878297068635340824) (lf 9003002015344788996178) (lf 133603213598867)) (node (lf 53332555767837) (lf 981902374027870294) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 1062972119552196658) (lf 16846119099) (lf 16846119099))) (node (node (lf 828750302635278484) (lf 927848737299611694) (lf 8707628904894762926116) (lf 828750302635278484)) (node (lf 532543) (lf 981880382318559276) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 134155384815624) (lf 7315693605) (lf 7315693605)) (node (lf 17249050849) (lf 1098989372571549770) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597579) (lf 3391803) (lf 97859890708488) (lf 1597579)) (node (lf 6510092321) (lf 684626313834856464) (lf 945857082320945200) (lf 6510092321)) (node (lf 7315431437) (lf 105565330604086) (lf 7315431437) (lf 7315431437)) (node (lf 7449731119) (lf 1098959680724262932) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720907) (lf 3195235) (lf 9002776796880513089548) (lf 86321394720907)) (node (lf 8633913991695749628042) (lf 8265105194513416765456) (lf 909834882237677636) (lf 8633913991695749628042)) (node (lf 14430134471) (lf 981886979388637242) (lf 14430134471) (lf 14430134471)) (node (lf 16712130743) (lf 1004410480452206634) (lf 16712130743) (lf 16712130743))) (node (node (lf 46730922074117) (lf 10939990040) (lf 882786895388868628) (lf 46730922074117)) (node (lf 101717107859607) (lf 963853888913047576) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553297944732) (lf 122606687084582) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719069) (lf 909834889686761540) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 14630469667) (lf 7453367401470543560740) (lf 14698373275)) (node (lf 565315) (lf 864791188308672556) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 1004403881369075724) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 1004423677276291154) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 1098986069003108360) (lf 11074117765)) (node (lf 1351843) (lf 927820693310373904) (lf 1062960569982206000) (lf 1351843)) (node (lf 8781650092016033906830) (lf 136352327729216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184944) (lf 891802892548751396) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 9731956875) (lf 3277173) (lf 828739302619283468) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 702645112269930520) (lf 8707908145663846449220) (lf 91277957943850287122169870)) (node (lf 136354475983000) (lf 9298167925027583557696) (lf 136354475983000) (lf 136354475983000)) (node (lf 136905775554793) (lf 122608700391472) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838675991) (lf 878307490923020316) (lf 882786896194338836) (lf 5838675991)) (node (lf 12953526455) (lf 95667980976156) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450596896) (lf 105014769303560) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1007711) (lf 1098986074036666436) (lf 1007711) (lf 1007711))) (node (node (lf 88521223348365) (lf 963877534855512118) (lf 9002956954059747770404) (lf 88521223348365)) (node (lf 47834057990151) (lf 113255335444524) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642341) (lf 990896930777956364) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408153) (lf 1062977062656868447) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355901063) (lf 3539279) (lf 1099005860212703240) (lf 13355901063)) (node (lf 10847144907794593103878) (lf 105562780467216) (lf 990889780731052082) (lf 10847144907794593103878)) (node (lf 63228026200147) (lf 123159664394326) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662515) (lf 1062939679261450276) (lf 16443662515) (lf 16443662515))) (node (node (lf 26940249612297) (lf 3441021) (lf 8560199054298754662412) (lf 26940249612297)) (node (lf 62125695688721) (lf 6862972505321892069400) (lf 9002956974950468698186) (lf 62125695688721)) (node (lf 8191345281055680184474) (lf 9150593980134220103758) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360888) (lf 129749620613168) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31337759301641) (lf 113262784528428) (lf 1062930883168305172) (lf 31337759301641)) (node (lf 12550824107) (lf 8265069172313467502620) (lf 12550824107) (lf 12550824107)) (node (lf 1925351) (lf 122609103093768) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 1062972120894373958) (lf 1958111) (lf 1958111))) (node (node (lf 221199) (lf 1116999922857476160) (lf 9002956955159259398182) (lf 221199)) (node (lf 15570878660) (lf 1135030259721961516) (lf 15570878660) (lf 15570878660)) (node (lf 8255266891) (lf 860280997248581652) (lf 8255266891) (lf 8255266891)) (node (lf 3260709) (lf 1098955282677071880) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286727) (lf 3309873) (lf 90165322481672) (lf 286727)) (node (lf 1826959) (lf 1135026965952036954) (lf 9003001993354556440618) (lf 1826959)) (node (lf 5033730061) (lf 9150449847353957941294) (lf 5033730061) (lf 5033730061)) (node (lf 110016824881924623630630956) (lf 945860935041040404) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624270987) (lf 3391835) (lf 738667310071709708) (lf 13624270987)) (node (lf 32438747504683) (lf 927820693713305616) (lf 1098979471933440056) (lf 32438747504683)) (node (lf 64327135158293) (lf 9150449851752004452406) (lf 64327135158293) (lf 64327135158293)) (node (lf 138555110105330) (lf 1044940128051331110) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12013707411) (lf 927831143100301328) (lf 7231862348601457147924) (lf 12013707411)) (node (lf 1089973376418857106) (lf 837753101091291160) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8389369941) (lf 9298167937122211463254) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366109) (lf 1004411580903374904) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 1008913530592428078) (lf 882795691481890852) (lf 6107144219)) (node (lf 1581247) (lf 1135002771930857516) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 860277698176778252) (lf 15906709733) (lf 15906709733)) (node (lf 17248821441) (lf 122609640030288) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1089541) (lf 3375425) (lf 120952453464072) (lf 1089541)) (node (lf 15100813469) (lf 9150269686876188377104) (lf 909834881834975280) (lf 15100813469)) (node (lf 44535523139655) (lf 136351656640566) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 860280998322323492) (lf 16040911055) (lf 16040911055))) (node (node (lf 79174300680324) (lf 3211625) (lf 909804095509233676) (lf 79174300680324)) (node (lf 24741897609229) (lf 9298140877041540218896) (lf 8707773037675025088580) (lf 24741897609229)) (node (lf 14430036119) (lf 927847083871420480) (lf 14430036119) (lf 14430036119)) (node (lf 16577781943) (lf 990896932791222314) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981044251920580612) (lf 963859940656201752) (lf 1044916484390125588) (lf 10182981044251920580612)) (node (lf 135801968320663) (lf 8265105198911463276568) (lf 135801968320663) (lf 135801968320663)) (node (lf 778331) (lf 129755190755423) (lf 778331) (lf 778331)) (node (lf 17249050845) (lf 107758515519556) (lf 17249050845) (lf 17249050845))) (node (node (lf 51129237020685) (lf 15033983072) (lf 8560172045895129923620) (lf 51129237020685)) (node (lf 1614019) (lf 100063074762796) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 891817738975625228) (lf 7449927719) (lf 7449927719)) (node (lf 3326217) (lf 1098993770618060882) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 1062960569982205960) (lf 13221798021)) (node (lf 1351717) (lf 1008885487811002384) (lf 127550328799280) (lf 1351717)) (node (lf 62128917192783) (lf 119860592590926) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279994892218925104) (lf 1004413778584485924) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 11745222795) (lf 3375481) (lf 9002839847275296391180) (lf 11745222795)) (node (lf 131403384971407) (lf 819738698689380376) (lf 990900775847329862) (lf 131403384971407)) (node (lf 67626072694859) (lf 963883575726997582) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775456441) (lf 5369225264) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268893319) (lf 981891931620196380) (lf 8707745989688981749780) (lf 10268893319)) (node (lf 16711622839) (lf 105563585773596) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 14965669896) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 909835982755938374) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682637) (lf 1116999922186387510) (lf 9003074047650059616292) (lf 121506840682637)) (node (lf 12027736550504384708614) (lf 119852807913516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361844068098150) (lf 1044912086343999500) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375389) (lf 1099008064269221996) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9739988966106397196292) (lf 3293521) (lf 6272559594774731063308) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 119856431841296) (lf 7453367412465659838520) (lf 15503581351)) (node (lf 102157552558725185994768402) (lf 123159932829786) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315699) (lf 1099000915631702052) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849072136) (lf 3383707) (lf 990868890010124300) (lf 82209907429036952849072136)) (node (lf 62126769446929) (lf 783709905562746904) (lf 9003074068540780544074) (lf 62126769446929)) (node (lf 1810525) (lf 1008923970718318676) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 882810542271004722) (lf 8389615707) (lf 8389615707))) (node (node (lf 31338296188937) (lf 123156241842220) (lf 9002956945263654748180) (lf 31338296188937)) (node (lf 9224227823600260169882) (lf 85769423847452) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 122609640030216) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 111057050402890) (lf 2105473) (lf 2105473))) (node (node (lf 778263) (lf 963883583041880142) (lf 828755793683021866) (lf 778263)) (node (lf 58829174300683) (lf 100067235512366) (lf 58829174300683) (lf 58829174300683)) (node (lf 15906726091) (lf 860285395295158292) (lf 15906726091) (lf 15906726091)) (node (lf 3211559) (lf 828743699054886920) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 1098968476816801800) (lf 1204357)) (node (lf 2214830097) (lf 1135030264486920288) (lf 882803388063301680) (lf 2214830097)) (node (lf 6241787973) (lf 1008901980485746734) (lf 6241787973) (lf 6241787973)) (node (lf 16913375466) (lf 990873288258060308) (lf 16913375466) (lf 16913375466))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 747674509326467084) (lf 7453250302387237781643)) (node (lf 90068884532266470469812234) (lf 927820695592353808) (lf 8707908139066776682552) (lf 90068884532266470469812234)) (node (lf 64327135043605) (lf 9150512902146787754038) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 1098983323579875366) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1008895936393117712) (lf 8707601874500905631764) (lf 12013756563)) (node (lf 31339772796951) (lf 864774698855563288) (lf 31339772796951) (lf 31339772796951)) (node (lf 139103322218715) (lf 1135026961187209306) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020088513050675347548) (lf 1004418177973239864) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10537361555) (lf 12215148598) (lf 990882084149395492) (lf 10537361555)) (node (lf 1581121) (lf 13825065004) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1004393985764278284) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 127550328922192) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 1062950674377408520) (lf 4630585349)) (node (lf 12953329809) (lf 7895909104260166680592) (lf 1062957271447273520) (lf 12953329809)) (node (lf 131405532717255) (lf 12483166266) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 860285396368900132) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 3211631) (lf 1044912086343614476) (lf 1171471)) (node (lf 59926672416805) (lf 1116971880479064080) (lf 1062957271447371844) (lf 59926672416805)) (node (lf 1843415) (lf 105560633147456) (lf 1843415) (lf 1843415)) (node (lf 66528440393833) (lf 1062972119015325738) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 702645114753925252) (lf 1008913529116033048) (lf 7305739396888977145876) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 981868289167409176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 81368088477704) (lf 1827035) (lf 1827035)) (node (lf 16980484317) (lf 1004418178778546244) (lf 16980484317) (lf 16980484317))) (node (node (lf 10478164982626875817996) (lf 1597552) (lf 8117477209723059650596) (lf 10478164982626875817996)) (node (lf 1613893) (lf 927847081589604396) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 909804096918732812) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 1044956066809110620) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543577607) (lf 3244363) (lf 127550328799240) (lf 1543577607)) (node (lf 1315106069256880132) (lf 95667175669776) (lf 1062964968028782640) (lf 1315106069256880132)) (node (lf 6510223377) (lf 138552290541646) (lf 6510223377) (lf 6510223377)) (node (lf 7852679251) (lf 945860936114782244) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 3473785) (lf 8117450174931155845132) (lf 13892968591)) (node (lf 1071961176664260750) (lf 963853888912719896) (lf 8707854103567829532742) (lf 1071961176664260750)) (node (lf 104576584825608357357895706) (lf 1117005965339295822) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283577) (lf 115455096930352) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 1335340) (lf 9002902902068126203924) (lf 14429642899)) (node (lf 16711622809) (lf 136349911810076) (lf 16711622809) (lf 16711622809)) (node (lf 843811) (lf 122607894986760) (lf 843811) (lf 843811)) (node (lf 2105535) (lf 122608834707526) (lf 2105535) (lf 2105535))) (node (node (lf 14832345237) (lf 1008913531397734458) (lf 1062940778772693030) (lf 14832345237)) (node (lf 13893165191) (lf 138546787287084) (lf 13893165191) (lf 13893165191)) (node (lf 16712016101) (lf 1062972117002059788) (lf 16712016101) (lf 16712016101)) (node (lf 3522845) (lf 738667307118723080) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1188963496839159812) (lf 3227987) (lf 7453151215494289850380) (lf 1188963496839159812)) (node (lf 8486322024707295297670) (lf 138548129792016) (lf 8707746009480191049784) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 15033303136) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306159701) (lf 860285396503117862) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731948684) (lf 3506559) (lf 8117513225325939146764) (lf 9731948684)) (node (lf 1466419) (lf 105563317338136) (lf 1098993765584617552) (lf 1466419)) (node (lf 53332555816989) (lf 1008926169741606996) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 1004411580500721714) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598984) (lf 136350381572140) (lf 8707908119275567382548) (lf 10330428900450345598984)) (node (lf 16980123805) (lf 9150548916650155622428) (lf 16980123805) (lf 16980123805)) (node (lf 8929278100447367282850) (lf 122610311200776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 990902975072010314) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319063) (lf 113260637323342) (lf 990885382684278826) (lf 1319063)) (node (lf 120410416439435) (lf 11677630510) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 882810540257738772) (lf 16846250187) (lf 16846250187)) (node (lf 3326247) (lf 81369229328392) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 909820588183601160) (lf 1204359)) (node (lf 4362346521) (lf 83572547584016) (lf 1062947375842476080) (lf 4362346521)) (node (lf 6241787917) (lf 1008901981559586862) (lf 6241787917) (lf 6241787917)) (node (lf 7584211023) (lf 1062954525352886292) (lf 7584211023) (lf 7584211023))) (node (node (lf 1946296333) (lf 3490145) (lf 6789167508031340363788) (lf 1946296333)) (node (lf 837765199679471754) (lf 1008885487811330064) (lf 891820483728162884) (lf 837765199679471754)) (node (lf 65426781003847) (lf 8043744286519220420662) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 860285396771553322) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 1135014318145765392) (lf 8707610881700160389140) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 8043708241229526974488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553499295962) (lf 9298276029010826690656) (lf 138553499295962) (lf 138553499295962)) (node (lf 139105067180253) (lf 1099000916973879352) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627475) (lf 12885450816) (lf 7231952429390097743908) (lf 12550627475)) (node (lf 12953526433) (lf 15033172012) (lf 12953526433) (lf 12953526433)) (node (lf 16443547813) (lf 122604942131212) (lf 16443547813) (lf 16443547813)) (node (lf 3326211) (lf 134148203995216) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 945863679390810120) (lf 2483200005)) (node (lf 303139) (lf 9664036880) (lf 1062958370958917680) (lf 303139)) (node (lf 1071978770998051014) (lf 117660629778496) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084186161) (lf 882810541331480612) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5301739535) (lf 3482023) (lf 8560090967907697573900) (lf 5301739535)) (node (lf 11068532859376786243596) (lf 85772107743256) (lf 8707809066472044118084) (lf 11068532859376786243596)) (node (lf 1761433) (lf 8265123235300205346880) (lf 1761433) (lf 1761433)) (node (lf 66528306077753) (lf 105015708942384) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85771907383428) (lf 10940022812) (lf 8560117993903508357140) (lf 85771907383428)) (node (lf 66524279136281) (lf 1134990677303492632) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695248) (lf 90166329114632) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1056879) (lf 1044942872669577284) (lf 1056879) (lf 1056879))) (node (node (lf 10537361557) (lf 16913031292) (lf 1044925280483409956) (lf 10537361557)) (node (lf 15369543813) (lf 1008911876090232876) (lf 15369543813) (lf 15369543813)) (node (lf 16577781927) (lf 122604942393356) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 1098999268176199772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 1044956066809085960) (lf 4765048839)) (node (lf 1368103) (lf 783705507516235792) (lf 1098999263142838320) (lf 1368103)) (node (lf 1728595) (lf 917588) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 990882084351082532) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361898505) (lf 3219847) (lf 8560181039900245147660) (lf 44531361898505)) (node (lf 26941189365777) (lf 1116976278525018136) (lf 1044946171204337738) (lf 26941189365777)) (node (lf 121510733373595) (lf 9150548944137946316878) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018089) (lf 122610311200816) (lf 17249018089) (lf 17249018089))) (node (node (lf 7896026202252887867526) (lf 107214866432044) (lf 9002920916466635718676) (lf 7896026202252887867526)) (node (lf 67623924949035) (lf 7600923335263932383260) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 108864469516296) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 1004423676470984774) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 963877535526600768) (lf 9002893904764476096550) (lf 270359)) (node (lf 1630405) (lf 1008926169741606956) (lf 1630405) (lf 1630405)) (node (lf 7449976939) (lf 860277698713649172) (lf 7449976939) (lf 7449976939)) (node (lf 3522847) (lf 76971182751752) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2885804043) (lf 3375445) (lf 8559955859918876213260) (lf 2885804043)) (node (lf 15637880997) (lf 7600923328666862616592) (lf 9002902921859335503928) (lf 15637880997)) (node (lf 1089988771729391762) (lf 16912449648) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936103172250681444) (lf 882810541465698342) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1204243) (lf 79169333854224) (lf 8707854071681992327180) (lf 1204243)) (node (lf 11289920813158002606098) (lf 10201464856) (lf 1062977062656868432) (lf 11289920813158002606098)) (node (lf 6241869853) (lf 1117015860944044116) (lf 6241869853) (lf 6241869853)) (node (lf 16846315739) (lf 945860937054306354) (lf 16846315739) (lf 16846315739))) (node (node (lf 101715631349909) (lf 11678277678) (lf 6789167521225479897124) (lf 101715631349909)) (node (lf 138551351525532) (lf 11677319212) (lf 138551351525532) (lf 138551351525532)) (node (lf 7047258181) (lf 129749620613128) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 1044957722653294666) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269911) (lf 123158389325908) (lf 9002839863767970807850) (lf 1269911)) (node (lf 1053962173196812426) (lf 138550143057966) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584194667) (lf 891794096455729172) (lf 7584194667) (lf 7584194667)) (node (lf 3457325) (lf 1062930883167813640) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 882795691481792520) (lf 155653)) (node (lf 1564823) (lf 1135024766928781398) (lf 1062942977796210730) (lf 1564823)) (node (lf 5436432397) (lf 864786791604420654) (lf 5436432397) (lf 5436432397)) (node (lf 7584194605) (lf 105013293219860) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 3473751) (lf 6789140486433576091660) (lf 11476770955)) (node (lf 15570763942) (lf 864770300809052176) (lf 990893079265935416) (lf 15570763942)) (node (lf 51132995624981) (lf 864791189650931766) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028069) (lf 945860936248999974) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570453523) (lf 878301992559493136) (lf 6272631656766815633428) (lf 5570453523)) (node (lf 837769598262853778) (lf 8264961083723387158552) (lf 9003056058540317540434) (lf 837769598262853778)) (node (lf 8389402717) (lf 9150566962934502342742) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 1098983324385181746) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 107214061338670) (lf 9002776810074652622884) (lf 1269787)) (node (lf 516155) (lf 1008901980485435436) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 860268902083624972) (lf 7852564549) (lf 7852564549)) (node (lf 17249050817) (lf 1098989367538212938) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335443) (lf 3440955) (lf 101158828245000) (lf 1335443)) (node (lf 10805813401) (lf 8043465042451602014224) (lf 990893079265738800) (lf 10805813401)) (node (lf 7315628045) (lf 12214501430) (lf 7315628045) (lf 7315628045)) (node (lf 110620845065368920025317422) (lf 1099000914557960212) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321394720901) (lf 3309923) (lf 828739301008605196) (lf 86321394720901)) (node (lf 26941055131685) (lf 963849492611383312) (lf 7748542345840383574084) (lf 26941055131685)) (node (lf 16577650899) (lf 8265105217603160948794) (lf 16577650899) (lf 16577650899)) (node (lf 16577880279) (lf 1004411579963850794) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190509573) (lf 878301993096364056) (lf 81369229557780) (lf 46731190509573)) (node (lf 135802102669479) (lf 1008889885857841176) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553499295900) (lf 107764958093380) (lf 138553499295900) (lf 138553499295900)) (node (lf 17249050869) (lf 909834883244310596) (lf 17249050869) (lf 17249050869))) (node (node (lf 1286173) (lf 14631067738) (lf 882795692287361060) (lf 1286173)) (node (lf 581699) (lf 927841584031383596) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 882810539720867852) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 1044950569250971730) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 990900775847247880) (lf 13221601413)) (node (lf 1368227) (lf 79170474704912) (lf 1098989367538040880) (lf 1368227)) (node (lf 6510223439) (lf 138551351017536) (lf 6510223439) (lf 6510223439)) (node (lf 111225344864161882050265136) (lf 1004411579561197604) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9731956871) (lf 3309941) (lf 8117396131735627300876) (lf 9731956871)) (node (lf 91277957943850287122137102) (lf 9150287705672744402968) (lf 9003056050843736145988) (lf 91277957943850287122137102)) (node (lf 1794139) (lf 1116998268758130752) (lf 1794139) (lf 1794139)) (node (lf 16712130805) (lf 122608834625584) (lf 16712130805) (lf 16712130805))) (node (node (lf 5838659591) (lf 927848736091652124) (lf 7748515297854340235284) (lf 5838659591)) (node (lf 106115288719513) (lf 7084333436405832597532) (lf 106115288719513) (lf 106115288719513)) (node (lf 17248821469) (lf 122606955347976) (lf 17248821469) (lf 17248821469)) (node (lf 974943) (lf 1098986069003329604) (lf 974943) (lf 974943))) (node (node (lf 10805813397) (lf 981891933365026870) (lf 8707854084876131860516) (lf 10805813397)) (node (lf 12027736550504854511682) (lf 963883575726948396) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 990868890211549196) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424537) (lf 1062977070374420584) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3178833) (lf 1099008059235991560) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 113259361976336) (lf 1044932977064804402) (lf 10847144912192639614982)) (node (lf 63228026216531) (lf 14362214486) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 1062972118612672548) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398537) (lf 3506557) (lf 8707773006888699510796) (lf 44533509398537)) (node (lf 35737416605713) (lf 7084333434206809341976) (lf 8560280153176907939914) (lf 35737416605713)) (node (lf 9224371956933029675162) (lf 9298167932724164952142) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 129757338239024) (lf 2056315) (lf 2056315))) (node (node (lf 18143619751945) (lf 117660831105068) (lf 1098959680724140052) (lf 18143619751945)) (node (lf 16845856947) (lf 927827292662120476) (lf 16845856947) (lf 16845856947)) (node (lf 1990887) (lf 12818448392) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 1098987173548294214) (lf 1958079) (lf 1958079))) (node (node (lf 516123) (lf 1135014321366990912) (lf 9003001991155533185062) (lf 516123)) (node (lf 1663051) (lf 136347495825452) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 105013292957716) (lf 7181262891) (lf 7181262891)) (node (lf 3309861) (lf 738671705165299720) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 990882084149297160) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 123156241973344) (lf 8707908131370195288106) (lf 8191210140627507527822)) (node (lf 7315628107) (lf 9298023799943902789678) (lf 7315628107) (lf 7315628107)) (node (lf 138554371817700) (lf 945837291984273428) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476885643) (lf 3473755) (lf 8560027917512914272268) (lf 11476885643)) (node (lf 32438747488267) (lf 7896134284241535614992) (lf 9002956965054864048184) (lf 32438747488267)) (node (lf 64327672045637) (lf 927841584434233398) (lf 64327672045637) (lf 64327672045637)) (node (lf 136355885498596) (lf 1044957720237375526) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14161191059) (lf 107212048072720) (lf 738671708118220820) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 7600923333064909127704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241820701) (lf 9298276023513268551766) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658419804) (lf 105015709139000) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959644179) (lf 95668451278894) (lf 891802890870849572) (lf 3959644179)) (node (lf 1564859) (lf 12214255660) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 738667311078342668) (lf 16443580645) (lf 16443580645)) (node (lf 1157563659344150720) (lf 120952655151184) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 872488965) (lf 3408193) (lf 129749620228104) (lf 872488965)) (node (lf 10805780625) (lf 85771570872336) (lf 107757508788272) (lf 10805780625)) (node (lf 100949364644900102929465414) (lf 138550679928886) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 105014366699556) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771571798154) (lf 3309929) (lf 76971183046668) (lf 85771571798154)) (node (lf 59926403964965) (lf 1008885488885170192) (lf 9002920942854914785348) (lf 59926403964965)) (node (lf 16577650839) (lf 9150512907644345892928) (lf 16577650839) (lf 16577650839)) (node (lf 16577650871) (lf 990885382885965866) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046450943836164) (lf 963877532842246168) (lf 1062930883168043028) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 963853890657894424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 105012755791880) (lf 778327) (lf 778327)) (node (lf 139104664527069) (lf 122608700489796) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10477894764999764770828) (lf 917539) (lf 8707745998485074772004) (lf 10477894764999764770828)) (node (lf 1630403) (lf 1116992771199516716) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 891789698409218060) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 1098993765584724050) (lf 3293453) (lf 3293453)))) (node (node (node (lf 882795696851353733) (lf 3342663) (lf 1098989367538040840) (lf 882795696851353733)) (node (lf 1315075282931302404) (lf 79172353753104) (lf 129749620490288) (lf 1315075282931302404)) (node (lf 53331750412305) (lf 123159127523406) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 105014366961700) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 3408249) (lf 7453367388276404027404) (lf 13892706443)) (node (lf 131403384938639) (lf 864774695634173976) (lf 1044943972181082182) (lf 131403384938639)) (node (lf 67626072694811) (lf 981897974504915022) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130745) (lf 12818448432) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282175639) (lf 1008895937198424092) (lf 9002893894868871446548) (lf 12282175639)) (node (lf 12953526425) (lf 10469670940) (lf 12953526425) (lf 12953526425)) (node (lf 942181) (lf 105015306240008) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 1004413780866187334) (lf 2105591) (lf 2105591))) (node (node (lf 14832378013) (lf 1135014320695902262) (lf 828753594659766310) (lf 14832378013)) (node (lf 98531217821735768159698950) (lf 123151745450028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361844068098148) (lf 1044957718492545036) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3391773) (lf 1099008059235991647) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188959098322862084) (lf 3342673) (lf 666609713886167052) (lf 1188959098322862084)) (node (lf 12282290311) (lf 123154966773776) (lf 882806687403638840) (lf 12282290311)) (node (lf 102158438002440724053245970) (lf 14630649946) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 1004396186532397094) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849055752) (lf 3408255) (lf 1044912086343876620) (lf 82209907429036952849055752)) (node (lf 11215908654132681342992) (lf 9150368770466037219352) (lf 990907372917112912) (lf 11215908654132681342992)) (node (lf 53332555817045) (lf 117655261069396) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615675) (lf 882803389875388466) (lf 8389615675) (lf 8389615675))) (node (node (lf 84626873552489231146975240) (lf 123158389325868) (lf 8560280123490093989908) (lf 84626873552489231146975240)) (node (lf 12953542813) (lf 8043744272225569259548) (lf 12953542813) (lf 12953542813)) (node (lf 1925283) (lf 120952453586952) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 122609103142986) (lf 8658067577) (lf 8658067577))) (node (node (lf 778255) (lf 981897981551394894) (lf 882798990016774186) (lf 778255)) (node (lf 58829979607051) (lf 102266258800686) (lf 58829979607051) (lf 58829979607051)) (node (lf 15906726059) (lf 1004400583371014164) (lf 15906726059) (lf 15906726059)) (node (lf 3227943) (lf 882786895388639240) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 1044926379994693640) (lf 1335429)) (node (lf 4362346525) (lf 136352529055856) (lf 97861903990832) (lf 4362346525)) (node (lf 7315529797) (lf 1116988373153251374) (lf 7315529797) (lf 7315529797)) (node (lf 138554371817700) (lf 1004423673115541524) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1155085) (lf 3408225) (lf 8560036924712169029644) (lf 1155085)) (node (lf 102816082649227) (lf 9150512881256066826256) (lf 9003056044246666379320) (lf 102816082649227)) (node (lf 12544308438262509879364) (lf 963870381587464246) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121147495) (lf 1099000915765919782) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 1008913528579162128) (lf 9002749779680795328532) (lf 14161240211)) (node (lf 30239992635415) (lf 9150449835259330035736) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890977949) (lf 9298276025712291807322) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025498824900700) (lf 990896933730746424) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10537361547) (lf 12483584058) (lf 1044925280483147812) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 688172) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906676933) (lf 860280996711710732) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 127558314950736) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 1098979471933243400) (lf 1409392645)) (node (lf 15100813457) (lf 8264843985735028801552) (lf 1098986069003108400) (lf 15100813457)) (node (lf 113813078204559) (lf 136351925076026) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856913457) (lf 1004400584444756004) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1140973579) (lf 3285391) (lf 1062926485121531916) (lf 1140973579)) (node (lf 59926672416781) (lf 1134986279256981520) (lf 1098986069003206724) (lf 59926672416781)) (node (lf 16711950551) (lf 1116998268757901376) (lf 16711950551) (lf 16711950551)) (node (lf 66528440295481) (lf 1098983323848310826) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 702645114753925252) (lf 107212585173016) (lf 828743700665794580) (lf 702645114753925252)) (node (lf 1515577) (lf 1008889886931681304) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 105013292728328) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131228) (lf 990899682979577924) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164980977407000588) (lf 16643981347) (lf 8707773020082839044132) (lf 10478164980977407000588)) (node (lf 6778691653) (lf 105558753935404) (lf 6778691653) (lf 6778691653)) (node (lf 16040911047) (lf 1004413776973873164) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 1044957723861254236) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3260747) (lf 129749620490248) (lf 2617319431)) (node (lf 10773348923200854310916) (lf 7084333429808762830864) (lf 1098993765584617520) (lf 10773348923200854310916)) (node (lf 7583965201) (lf 14362001492) (lf 7583965201) (lf 7583965201)) (node (lf 7852679219) (lf 945846088077295652) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 8707745985290935238668) (lf 7600842263877932630150)) (node (lf 1071961176664227982) (lf 981868287690637336) (lf 9003002008747719229510) (lf 1071961176664227982)) (node (lf 121510733439179) (lf 8043744299713359953998) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114409) (lf 122609640030256) (lf 16712114409) (lf 16712114409))) (node (node (lf 12282159239) (lf 548908) (lf 909808493958610964) (lf 12282159239)) (node (lf 1116998273120780440) (lf 138548935098396) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 942115) (lf 107764957872136) (lf 942115) (lf 942115)) (node (lf 2056439) (lf 945864779774967878) (lf 2056439) (lf 2056439))) (node (node (lf 14832345229) (lf 1135014320964337722) (lf 828753596270444582) (lf 14832345229)) (node (lf 14430036103) (lf 1008923970718318636) (lf 14430036103) (lf 14430036103)) (node (lf 1908965) (lf 1098983321835044876) (lf 1908965) (lf 1908965)) (node (lf 3359007) (lf 76969035268104) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1138699) (lf 3277139) (lf 666609716033650700) (lf 1138699)) (node (lf 12416508069) (lf 7084369458605781860368) (lf 9002893914660080746552) (lf 12416508069)) (node (lf 120410953375891) (lf 136354475212896) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867109) (lf 1004400584578973734) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 87970662170764) (lf 3539327) (lf 8560235083095773691916) (lf 87970662170764)) (node (lf 32439284424723) (lf 113259898847256) (lf 1044956066809086032) (lf 32439284424723)) (node (lf 6241869909) (lf 119854284357716) (lf 6241869909) (lf 6241869909)) (node (lf 16980599019) (lf 909832140035276850) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715094462613) (lf 136352529055788) (lf 9003056024455457079316) (lf 101715094462613)) (node (lf 12886425756) (lf 8265123215508996046876) (lf 12886425756) (lf 12886425756)) (node (lf 1876069) (lf 127556167467016) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 1004423676739420234) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319055) (lf 113262784806990) (lf 1062942977795948586) (lf 1319055)) (node (lf 1053962173398212802) (lf 123156980039726) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250155) (lf 882786897200971796) (lf 16846250155) (lf 16846250155)) (node (lf 3162411) (lf 945837291111350280) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 990885382684229640) (lf 1597575)) (node (lf 6509830169) (lf 6715299469142098378768) (lf 882806686598234160) (lf 6509830169)) (node (lf 7315529741) (lf 1116988373153480750) (lf 7315529741) (lf 7315529741)) (node (lf 7584210991) (lf 1062930883168428052) (lf 7584210991) (lf 7584210991))) (node (node (lf 3020038157) (lf 3514795) (lf 765688907835981836) (lf 3020038157)) (node (lf 1053944579064422562) (lf 79172354080784) (lf 8117459212916736180292) (lf 1053944579064422562)) (node (lf 12618104422856248672326) (lf 1008906379606097974) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130803) (lf 860288695306485802) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944596496403) (lf 89620398571544) (lf 9002758786880050085908) (lf 15944596496403)) (node (lf 101717107957927) (lf 8265069170114444247064) (lf 101717107957927) (lf 101717107957927)) (node (lf 123160135155868) (lf 1135043453861691504) (lf 123160135155868) (lf 123160135155868)) (node (lf 16980599021) (lf 891820491177246788) (lf 16980599021) (lf 16980599021))) (node (node (lf 14698111123) (lf 13087801408) (lf 7305739405685070168100) (lf 14698111123)) (node (lf 17248559289) (lf 917548) (lf 17248559289) (lf 17248559289)) (node (lf 15369543845) (lf 860285394758287372) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 134155384815696) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 990899676335603720) (lf 4630683653)) (node (lf 319523) (lf 819734300642869264) (lf 111056043720752) (lf 319523)) (node (lf 999912930287337614) (lf 119859653066816) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722499121) (lf 882795693293994020) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5301723147) (lf 3506545) (lf 9002812825677532119052) (lf 5301723147)) (node (lf 1433647) (lf 6715317487938654404632) (lf 9002956971651933814852) (lf 1433647)) (node (lf 2040033) (lf 981890279399964736) (lf 2040033) (lf 2040033)) (node (lf 13872528070710259515496) (lf 122607894986800) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85772108734596) (lf 13087506460) (lf 8707691946493453205524) (lf 85772108734596)) (node (lf 66524816023577) (lf 10469343260) (lf 66524816023577) (lf 66524816023577)) (node (lf 12986944728738600452128) (lf 122606552645640) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1056863) (lf 1062957277017636932) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230805) (lf 878304194132918326) (lf 1062939679261327396) (lf 121506572230805)) (node (lf 125357547602052) (lf 105560632983596) (lf 125357547602052) (lf 125357547602052)) (node (lf 15503777959) (lf 945860934504169484) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 1098999263142862940) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3440975) (lf 1062970465587003400) (lf 11208351879)) (node (lf 30239724199943) (lf 9297942718657935556624) (lf 1062977062656868400) (lf 30239724199943)) (node (lf 50033618231379) (lf 16643981396) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 1004423674189283364) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175837705) (lf 3375485) (lf 9002902897670079692812) (lf 26939175837705)) (node (lf 62125695688749) (lf 1134990677302935576) (lf 1062960569982255178) (lf 62125695688749)) (node (lf 138003407855819) (lf 9298122896727891165262) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956185273) (lf 127556167467056) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1253401) (lf 105564055535660) (lf 945837291111841812) (lf 1253401)) (node (lf 67623924949019) (lf 8265006121918684200988) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990885) (lf 108858027065352) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 1044943972181205062) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 981891934036115520) (lf 990883183661285414) (lf 270351)) (node (lf 15637995717) (lf 1117012562409111596) (lf 15637995717) (lf 15637995717)) (node (lf 8255283307) (lf 1004392886789505044) (lf 8255283307) (lf 8255283307)) (node (lf 3178789) (lf 990868890009567240) (lf 3178789) (lf 3178789)))) (node (node (node (lf 5033287691) (lf 3391829) (lf 8707529812508821061644) (lf 5033287691)) (node (lf 12349391012) (lf 864770298930003984) (lf 909828285167910968) (lf 12349391012)) (node (lf 1089990970752647314) (lf 138555109113976) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724918087124272316500) (lf 1004410480183771174) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1812111379) (lf 107212047745040) (lf 9003001976861882023948) (lf 1812111379)) (node (lf 11289920815357025861650) (lf 136349643374616) (lf 1099005860212703312) (lf 11289920815357025861650)) (node (lf 68725718605853) (lf 136347495825492) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 990896933328093234) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805780629) (lf 11677491246) (lf 7453250307880231714852) (lf 10805780629)) (node (lf 16912957596) (lf 864786790262095916) (lf 16912957596) (lf 16912957596)) (node (lf 7047258149) (lf 129757338238984) (lf 7047258149) (lf 7047258149)) (node (lf 8657969217) (lf 1062960575552520266) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269903) (lf 13087146068) (lf 882798990822244394) (lf 1269903)) (node (lf 8634058124478159274122) (lf 7084369475098456277038) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389501035) (lf 1004411578487455764) (lf 8389501035) (lf 8389501035)) (node (lf 3359023) (lf 1098959680723648520) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 891802890870751240) (lf 548869)) (node (lf 1826967) (lf 1008926176385433690) (lf 8707809052178392956970) (lf 1826967)) (node (lf 6241738821) (lf 7896071250339426730030) (lf 6241738821) (lf 6241738821)) (node (lf 8389501029) (lf 81370236452884) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624254603) (lf 3490135) (lf 7231862344203410636812) (lf 13624254603)) (node (lf 15570763940) (lf 9150449830861283524624) (lf 1044936275599687736) (lf 15570763940)) (node (lf 64327135158341) (lf 8265006136212335362102) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 1004418176765280294) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10134659219) (lf 878304191582781456) (lf 738671705970737172) (lf 10134659219)) (node (lf 1089973376620322978) (lf 819738702581776408) (lf 9003074078436385194076) (lf 1089973376620322978)) (node (lf 6510321693) (lf 9298140915524447191126) (lf 6510321693) (lf 6510321693)) (node (lf 68727732084845) (lf 882810542673657912) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946378251) (lf 963877534318641198) (lf 801730896981262372) (lf 1946378251)) (node (lf 516151) (lf 95665028186156) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 666609717040283660) (lf 7852564517) (lf 7852564517)) (node (lf 17249018081) (lf 1099000918181838922) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3506491) (lf 107756703318024) (lf 1597587)) (node (lf 10805813393) (lf 8264825971336519286800) (lf 1062950674377408560) (lf 10805813393)) (node (lf 12249124504285802479628) (lf 123157516910646) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16040943823) (lf 860278799299035172) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 3342691) (lf 882782497342357516) (lf 702640716170477700)) (node (lf 26941055131661) (lf 8265123208911926280208) (lf 8117477227315245695044) (lf 26941055131661)) (node (lf 14430134423) (lf 927847081992372288) (lf 14430134423) (lf 14430134423)) (node (lf 16577880247) (lf 909832139498405930) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182728842672787832836) (lf 878307490654584856) (lf 945837291111579668) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 83570400591896) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 122608834625599) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 1004413780731969604) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15944730714125) (lf 14631329882) (lf 7748515306650433257508) (lf 15944730714125)) (node (lf 614467) (lf 100061195714604) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 882782499154460684) (lf 7047274567) (lf 7047274567)) (node (lf 3260681) (lf 1062964968028889170) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 1098987168514752520) (lf 11074183301)) (node (lf 1400995) (lf 963849490866208784) (lf 115454224498736) (lf 1400995)) (node (lf 7583965263) (lf 13825114190) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991998988336) (lf 909832139095752740) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11745239183) (lf 3342709) (lf 8560117989505461846028) (lf 11745239183)) (node (lf 96218744414351) (lf 783709901133545496) (lf 9003074065242245660740) (lf 96218744414351)) (node (lf 51133398278219) (lf 1135012667536048192) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 111063492804656) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 107212853379100) (lf 8117450179329202356244) (lf 5838921751)) (node (lf 136902151184567) (lf 783712102706954268) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304993) (lf 12818186248) (lf 15101304993) (lf 15101304993)) (node (lf 909407) (lf 1099000917779185732) (lf 909407) (lf 909407))) (node (node (lf 121506840682645) (lf 1008913531129298998) (lf 9003001990056021557284) (lf 121506840682645)) (node (lf 12027664488512300269574) (lf 1008919572671741996) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621357445551800420) (lf 1004423672578670604) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490073) (lf 1099005865245966440) (lf 3490073) (lf 3490073)))) (node (node (node (lf 891803995751956615) (lf 3211601) (lf 6051198665889813790732) (lf 891803995751956615)) (node (lf 12282355879) (lf 9664364560) (lf 1062947375842721842) (lf 12282355879)) (node (lf 63227757748243) (lf 136353804124246) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880243) (lf 1098983323445657636) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907356971112272592904) (lf 3539325) (lf 9002920912068589207564) (lf 82209907356971112272592904)) (node (lf 62126769446957) (lf 783709903683698712) (lf 8707854105766852788298) (lf 62126769446957)) (node (lf 9224371956933029609626) (lf 1117005965339525198) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615731) (lf 134153237332016) (lf 8389615731) (lf 8389615731))) (node (node (lf 31338296188949) (lf 119857706909740) (lf 8117513229723985657876) (lf 31338296188949)) (node (lf 12550758555) (lf 981870486714220572) (lf 12550758555) (lf 12550758555)) (node (lf 1892547) (lf 6375997448) (lf 1892547) (lf 1892547)) (node (lf 1827007) (lf 1098987168514957382) (lf 1827007) (lf 1827007))) (node (node (lf 778267) (lf 113255335444515) (lf 8707908129171172032550) (lf 778267)) (node (lf 6107553867) (lf 138546787516460) (lf 6107553867) (lf 6107553867)) (node (lf 16040960235) (lf 81370236190740) (lf 16040960235) (lf 16040960235)) (node (lf 3326245) (lf 765693303332175880) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 1044925280483049480) (lf 1106053)) (node (lf 1318945) (lf 123158389456992) (lf 9003074050948594499626) (lf 1318945)) (node (lf 6241738765) (lf 927837188266770478) (lf 6241738765) (lf 6241738765)) (node (lf 138554371817700) (lf 1004418175557320724) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624369291) (lf 3490139) (lf 8707601870102859120652) (lf 13624369291)) (node (lf 58827831894059) (lf 8043708236831480463376) (lf 8560280143281303289912) (lf 58827831894059)) (node (lf 51132995510293) (lf 8265069186607118663734) (lf 51132995510293) (lf 51132995510293)) (node (lf 138554908754148) (lf 1062954526560845862) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12013723795) (lf 963877532305375248) (lf 7748371182666264117268) (lf 12013723795)) (node (lf 1499191) (lf 864774696976515096) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 1008926170815397978) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227619420) (lf 101161445752888) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107127819) (lf 107214061568046) (lf 909817289648767012) (lf 6107127819)) (node (lf 1564855) (lf 12482723884) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 1004392886252634124) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 122610311200848) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 134148203610120) (lf 1409359877)) (node (lf 12953329817) (lf 7084252365015470014480) (lf 945863679390810160) (lf 12953329817)) (node (lf 100949364644900102929465358) (lf 12482936890) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 90166329212964) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771370446980) (lf 3342697) (lf 945832893065068556) (lf 85771370446980)) (node (lf 59926403964941) (lf 9150593946049359642640) (lf 990899676335702084) (lf 59926403964941)) (node (lf 135804116164807) (lf 963875879145603136) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 1044940128319766570) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321931657363) (lf 981891931351760920) (lf 1098959680723877908) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 9150548914451132366872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 76972189384712) (lf 778319) (lf 778319)) (node (lf 16980549869) (lf 945863686705791044) (lf 16980549869) (lf 16980549869))) (node (node (lf 85837127537679366701088780) (lf 1335408) (lf 9002893903664964468772) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 864793387331960876) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1004411577950584844) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 1099000918718709842) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3162443) (lf 115454224498696) (lf 1105927)) (node (lf 1315106069726666786) (lf 1116971880478507024) (lf 134148203872304) (lf 1315106069726666786)) (node (lf 62127843434513) (lf 13825343566) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986913395) (lf 90166329475108) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222791) (lf 3424633) (lf 882782498147827724) (lf 11745222791)) (node (lf 855780147877691534) (lf 927825091356885016) (lf 1062958370958999622) (lf 855780147877691534)) (node (lf 67626072629275) (lf 1008919572671791182) (lf 67626072629275) (lf 67626072629275)) (node (lf 141303956283625) (lf 6375997488) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429659287) (lf 107212853608476) (lf 891794095449096212) (lf 14429659287)) (node (lf 16711688377) (lf 123155772080156) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 122607492284424) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 108864469598278) (lf 2105583) (lf 2105583))) (node (node (lf 10537312397) (lf 963877535123947578) (lf 891803990382477350) (lf 10537312397)) (node (lf 14430101703) (lf 7516880940) (lf 14430101703) (lf 14430101703)) (node (lf 16712016103) (lf 1062954524816015372) (lf 16712016103) (lf 16712016103)) (node (lf 3440925) (lf 1099008066416705644) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188963496369373188) (lf 3162451) (lf 6789068428839538032652) (lf 1188963496369373188)) (node (lf 15503646887) (lf 9664593936) (lf 7748515317645549535288) (lf 15503646887)) (node (lf 102158438020455122562727954) (lf 136354072559706) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9224480056519836713138) (lf 105014500917286) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87970662170764) (lf 3441023) (lf 1062926485121794060) (lf 87970662170764)) (node (lf 11216124835161333678124) (lf 9297942723055982067736) (lf 1044950569250865232) (lf 11216124835161333678124)) (node (lf 6510321755) (lf 1117010363385823316) (lf 6510321755) (lf 6510321755)) (node (lf 8255332411) (lf 1004410480989077554) (lf 8255332411) (lf 8255332411))) (node (node (lf 10330320810210796666888) (lf 7516553251) (lf 8707854076080038838292) (lf 10330320810210796666888)) (node (lf 16980123835) (lf 8265105201110486532124) (lf 16980123835) (lf 16980123835)) (node (lf 1990851) (lf 120959097602056) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 945866978798223434) (lf 8658067569) (lf 8658067569))) (node (node (lf 86441664369572614215221262) (lf 1008919577168183374) (lf 891806189405732906) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 105564793733166) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 860288693830090772) (lf 16040943819) (lf 16040943819)) (node (lf 3260711) (lf 891794094777597960) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1062940778772611080) (lf 1597573)) (node (lf 6509830173) (lf 5756068777307456864272) (lf 945853783786012720) (lf 6509830173)) (node (lf 5436383245) (lf 963865985285799982) (lf 5436383245) (lf 5436383245)) (node (lf 16913375460) (lf 1044940126843371540) (lf 16913375460) (lf 16913375460))) (node (node (lf 1140957195) (lf 3440993) (lf 9002758782482003574796) (lf 1140957195)) (node (lf 129205167055019) (lf 963849490866536464) (lf 9003074058645175894072) (lf 129205167055019)) (node (lf 12544308438262509764628) (lf 1008906378532257846) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121147479) (lf 105014769352746) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 89619862257680) (lf 7231871355800711905300) (lf 14161436819)) (node (lf 65424633258023) (lf 927825091759816728) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053766813) (lf 1117015860944175200) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245805) (lf 1004423675531460664) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550643867) (lf 12885426211) (lf 1062939679261065252) (lf 12550643867)) (node (lf 11806492703664705503264) (lf 14362001452) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15906676901) (lf 1004396184787566604) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 129749620613200) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 909834881834975240) (lf 2483134469)) (node (lf 15101075617) (lf 702640714223419408) (lf 108857020432432) (lf 15101075617)) (node (lf 131405532717199) (lf 113262583201856) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695761) (lf 860288694903832612) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973575) (lf 3375473) (lf 1098955282677366796) (lf 1140973575)) (node (lf 59926403915789) (lf 702645107706527768) (lf 8117513256112264724548) (lf 59926403915789)) (node (lf 15101255833) (lf 8043744292016778559552) (lf 15101255833) (lf 15101255833)) (node (lf 70926621122665) (lf 1099000916034355242) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85772108734610) (lf 1116999920173121560) (lf 7748461254658811691028) (lf 85772108734610)) (node (lf 35737953558553) (lf 9150593950447406153752) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 81370235961352) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 990899676537126980) (lf 1056891) (lf 1056891))) (node (node (lf 10478164982626875768844) (lf 16643981379) (lf 945846087204864036) (lf 10478164982626875768844)) (node (lf 5704818693) (lf 963875879145439276) (lf 5704818693) (lf 5704818693)) (node (lf 16040911015) (lf 76971183169548) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 1062970465587028060) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 134148203872264) (lf 4764803079)) (node (lf 15369281669) (lf 7895990169053459496976) (lf 1044956066809086000) (lf 15369281669)) (node (lf 62128917192721) (lf 14630469716) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255332435) (lf 1004418176631062564) (lf 8255332435) (lf 8255332435))) (node (node (lf 1187857) (lf 3539321) (lf 9002893890470824935436) (lf 1187857)) (node (lf 8781505959233624260750) (lf 1008889885857513496) (lf 9003074066341757288518) (lf 8781505959233624260750)) (node (lf 121510733439131) (lf 8265105228598277226574) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238713) (lf 120959097602096) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642887) (lf 1597484) (lf 8117477200926966628372) (lf 14429642887)) (node (lf 1531963) (lf 7084369465202851627036) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 107758515421192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 1004418178912763974) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 927848738507571264) (lf 882796791798988838) (lf 8117288054694580748428)) (node (lf 127008023109831) (lf 117655261069356) (lf 127008023109831) (lf 127008023109831)) (node (lf 2040041) (lf 1098955282677751820) (lf 2040041) (lf 2040041)) (node (lf 3440927) (lf 882782497342062600) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2885787659) (lf 3293523) (lf 7748299120674179547148) (lf 2885787659)) (node (lf 15637733541) (lf 819734304535265296) (lf 891813886658396216) (lf 15637733541)) (node (lf 1089990970954113218) (lf 138553498501216) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867093) (lf 860288695038050342) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10738606222) (lf 878287698908119056) (lf 9002956940865608237068) (lf 10738606222)) (node (lf 63225878470707) (lf 10201235480) (lf 1062970465587003472) (lf 63225878470707)) (node (lf 68725718605909) (lf 1135026961187029076) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599003) (lf 97862910869554) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893333) (lf 138549404860460) (lf 9003074038853966594068) (lf 10268893333)) (node (lf 16913006778) (lf 1008892085954936860) (lf 16913006778) (lf 16913006778)) (node (lf 7315726437) (lf 127550328922120) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 1044946177043005514) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564833) (lf 119859854393428) (lf 828755795293700138) (lf 1564833)) (node (lf 981897982089117834) (lf 11677859886) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15772246187) (lf 1004410478975811604) (lf 15772246187) (lf 15772246187)) (node (lf 3195179) (lf 990873288056143880) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 1044928579017981960) (lf 1204363)) (node (lf 4362346513) (lf 7084234350616960499728) (lf 909828284765110320) (lf 4362346513)) (node (lf 7315628101) (lf 1135002771931398190) (lf 7315628101) (lf 7315628101)) (node (lf 7449960527) (lf 1062972117538930708) (lf 7449960527) (lf 7449960527))) (node (node (lf 3020136461) (lf 3539297) (lf 8560054939110678544396) (lf 3020136461)) (node (lf 1053937981793255562) (lf 1134986279256752144) (lf 8707755023276515573828) (lf 1053937981793255562)) (node (lf 12618104422856248672278) (lf 9150593966940080570422) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130791) (lf 882810541734133802) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190509587) (lf 107212584615960) (lf 8707628896098669903892) (lf 46731190509587)) (node (lf 101717107957911) (lf 927825093638864920) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232520860) (lf 105012756471820) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599005) (lf 891820484734795844) (lf 16980599005) (lf 16980599005))) (node (node (lf 12550627467) (lf 13826023502) (lf 828752496758816804) (lf 12550627467)) (node (lf 1153027620231119008) (lf 16643981356) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9003074085041038983332) (lf 1004400582834143244) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3482023) (lf 990907379560972370) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 1044942872669356040) (lf 4630814725)) (node (lf 352291) (lf 837748699420786704) (lf 945866977925742640) (lf 352291)) (node (lf 1071978770998050958) (lf 123158187999296) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129454063665) (lf 1004410480049553444) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301723143) (lf 3539313) (lf 7231952416195958210572) (lf 5301723143)) (node (lf 26941189349415) (lf 7084252369413516525592) (lf 8707854102468317904964) (lf 26941189349415)) (node (lf 1843353) (lf 1008911877164236864) (lf 1843353) (lf 1843353)) (node (lf 13872528070710259515448) (lf 107764957872176) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237015) (lf 878301993364799516) (lf 9002839851673342902292) (lf 1237015)) (node (lf 1405158271937331224) (lf 927827290380140572) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12987084341976450695200) (lf 105014500835336) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 1062957271447494724) (lf 1007735) (lf 1007735))) (node (node (lf 10537361549) (lf 878307492667850806) (lf 1098968476817162276) (lf 10537361549)) (node (lf 1630279) (lf 1116998268757737516) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 945832893937762316) (lf 1908841) (lf 1908841)) (node (lf 3326229) (lf 1099000919389798492) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 1098999263142838280) (lf 13355835527)) (node (lf 56628540203047) (lf 100065222246416) (lf 1099008059235991600) (lf 56628540203047)) (node (lf 63227757764691) (lf 16912449620) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846332147) (lf 1044925280483532836) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361882121) (lf 3391869) (lf 909804095912099852) (lf 44531361882121)) (node (lf 35737416622097) (lf 95667712540696) (lf 1098989367538090058) (lf 35737416622097)) (node (lf 138003407855771) (lf 8265123242996786741326) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249018041) (lf 127550328922160) (lf 17249018041) (lf 17249018041))) (node (node (lf 13745439023113) (lf 107215269134380) (lf 990873288056635412) (lf 13745439023113)) (node (lf 11585104751532957909018) (lf 9150449837458353291292) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876163) (lf 122608834625544) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 1062958376529264710) (lf 2023647) (lf 2023647))) (node (node (lf 778273) (lf 1008913531800387648) (lf 1044926379995037734) (lf 778273)) (node (lf 1908935) (lf 1135026961187029036) (lf 1908935) (lf 1908935)) (node (lf 7315742795) (lf 860278798225293332) (lf 7315742795) (lf 7315742795)) (node (lf 3195173) (lf 1044912086343319560) (lf 3195173) (lf 3195173)))) (node (node (node (lf 5033517067) (lf 3359063) (lf 9002677717688710758412) (lf 5033517067)) (node (lf 127555698213028) (lf 7896071233846752313360) (lf 8117477220718175928376) (lf 127555698213028)) (node (lf 8929206034056095482002) (lf 7084387493895012302902) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936101522781798484) (lf 1004411579695415334) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3422724115) (lf 878297594512916496) (lf 8707908114877520871436) (lf 3422724115)) (node (lf 102816619585683) (lf 138548666662936) (lf 1099008059235991632) (lf 102816619585683)) (node (lf 6510321749) (lf 138546787516500) (lf 6510321749) (lf 6510321749)) (node (lf 16846250203) (lf 1044940128856637490) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416393365) (lf 878301994572759086) (lf 765702101975515172) (lf 12416393365)) (node (lf 16913006748) (lf 927837185984806956) (lf 16913006748) (lf 16913006748)) (node (lf 7852630117) (lf 134153237331976) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 1062960569982378058) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564827) (lf 981902379597906006) (lf 8707755008982864412714) (lf 1564827)) (node (lf 5436432453) (lf 819750795330633774) (lf 5436432453) (lf 5436432453)) (node (lf 68726792478765) (lf 909832138022010900) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408175) (lf 765702099425329160) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155655) (lf 3244337) (lf 909817289648668680) (lf 155655)) (node (lf 1564815) (lf 119859854573658) (lf 8707854088174666743850) (lf 1564815)) (node (lf 7315480645) (lf 864786793483468846) (lf 7315480645) (lf 7315480645)) (node (lf 8389500973) (lf 122605479264276) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476787339) (lf 3359067) (lf 7305649320498383061004) (lf 11476787339)) (node (lf 1400875) (lf 9298023783451228373008) (lf 1062950674377605176) (lf 1400875)) (node (lf 46734814781461) (lf 864791191529979958) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863588) (lf 1004423674323501094) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10403094675) (lf 878307490117713936) (lf 6789140490831622602772) (lf 10403094675)) (node (lf 1089971177395601554) (lf 7084387477402337886232) (lf 9003074085033454960744) (lf 1089971177395601554)) (node (lf 68725987057693) (lf 1008923971792142422) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558125) (lf 1004410481391730744) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959660571) (lf 981891932828155950) (lf 828752495148138532) (lf 3959660571)) (node (lf 516143) (lf 1116988373152940076) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 1004384090159480844) (lf 6778560549) (lf 6778560549)) (node (lf 17249018049) (lf 115455096930384) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 5369102344) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 684626315713904656) (lf 1098979471933243440) (lf 12953329821)) (node (lf 1695823) (lf 12214730806) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 1004393987374891044) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 3178857) (lf 891789696731316236) (lf 702640716170477700)) (node (lf 59926672416811) (lf 981863891120898064) (lf 8560199085085080240196) (lf 59926672416811)) (node (lf 16577650887) (lf 8265069192104676802624) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 93464864358442) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 927848735823216664) (lf 990873288056373268) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 8043744270026546003992) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 111063492976714) (lf 794719) (lf 794719)) (node (lf 17249050861) (lf 107764957970500) (lf 17249050861) (lf 17249050861))) (node (node (lf 18143888187405) (lf 15033720928) (lf 8117450188125295378468) (lf 18143888187405)) (node (lf 680003) (lf 963870381587218476) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1004410478438940684) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 1062972121699680338) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 111056043720712) (lf 13221666949)) (node (lf 1466531) (lf 981863889644126224) (lf 120952453726256) (lf 1466531)) (node (lf 5436465169) (lf 117661569302606) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991730552880) (lf 909817291058266148) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13892722831) (lf 3252619) (lf 8707691942095406694412) (lf 13892722831)) (node (lf 131403384971431) (lf 10200907800) (lf 945864778902536262) (lf 131403384971431)) (node (lf 51133398278171) (lf 9298276011418640646208) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130793) (lf 122609103093808) (lf 16712130793) (lf 16712130793))) (node (node (lf 10268893331) (lf 963877533110681628) (lf 8560172037099036901396) (lf 10268893331)) (node (lf 12416639129) (lf 100066027552796) (lf 12416639129) (lf 12416639129)) (node (lf 1153045214564941984) (lf 6375735304) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138689183988937637950) (lf 909835989198389318) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805813389) (lf 107214598438966) (lf 8707908128071660404772) (lf 10805813389)) (node (lf 12027736546106338197510) (lf 1117005965339246636) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598311524) (lf 1044940126306500620) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3522841) (lf 1099005860212703327) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9739988966106397196292) (lf 3244369) (lf 6124985642184786214924) (lf 9739988966106397196292)) (node (lf 11745419399) (lf 117657408552976) (lf 9003001997752602951730) (lf 11745419399)) (node (lf 102158438020456222141603906) (lf 138552827412566) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 1098968476817285156) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072140) (lf 3359103) (lf 945832893065330700) (lf 82209907429036952849072140)) (node (lf 62125695672337) (lf 8264925054926368129048) (lf 9003002010946742485066) (lf 62125695672337)) (node (lf 9224371956382669815962) (lf 981902372551442516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615723) (lf 134155384815664) (lf 8389615723) (lf 8389615723))) (node (node (lf 31337759285257) (lf 119859854393388) (lf 8560235087493820203028) (lf 31337759285257)) (node (lf 16845856939) (lf 1008892084881096732) (lf 16845856939) (lf 16845856939)) (node (lf 1990891) (lf 14965932040) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 1099000917913403462) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188431) (lf 113262784577614) (lf 9003074048749571244070) (lf 188431)) (node (lf 7181295691) (lf 1135043453861691436) (lf 7181295691) (lf 7181295691)) (node (lf 16846266603) (lf 122605479002132) (lf 16846266603) (lf 16846266603)) (node (lf 3162407) (lf 81367081844744) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 1062939679260966920) (lf 1138821)) (node (lf 2214830105) (lf 1117015865977405536) (lf 828760191729549360) (lf 2214830105)) (node (lf 7315480589) (lf 981880382318870574) (lf 7315480589) (lf 7315480589)) (node (lf 15906717924) (lf 990896931314827284) (lf 15906717924) (lf 15906717924))) (node (node (lf 13624500363) (lf 3318163) (lf 9002749775282748817420) (lf 13624500363)) (node (lf 90068884478223274941366282) (lf 8265069165716397735952) (lf 8707854095871248138296) (lf 90068884478223274941366282)) (node (lf 64327672045589) (lf 927841586313281590) (lf 64327672045589) (lf 64327672045589)) (node (lf 138555110105316) (lf 1062972118746890278) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14161207443) (lf 981891930814890000) (lf 8117306064141126238228) (lf 14161207443)) (node (lf 31339772796967) (lf 8265006119719660945432) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369885) (lf 9150593986731289870426) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025499227553884) (lf 122607895183416) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 6107389979) (lf 1135014320159031342) (lf 90165322580004) (lf 6107389979)) (node (lf 1564847) (lf 12885426220) (lf 1564847) (lf 1564847)) (node (lf 15638241445) (lf 860278797688422412) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 127556167467088) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 101160438923272) (lf 2483101701)) (node (lf 15100813465) (lf 702640712344371216) (lf 990899676335603760) (lf 15100813465)) (node (lf 100949364644900102929432590) (lf 123157785346106) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1076488969238724782) (lf 122606552743972) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85771571798148) (lf 3244397) (lf 990868890009862156) (lf 85771571798148)) (node (lf 26941055082509) (lf 9298167898639304491024) (lf 1044942872669454404) (lf 26941055082509)) (node (lf 9076798001593970114710) (lf 1008911876090396736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 1062954526829281322) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657349) (lf 1008895936929988632) (lf 7231952420594004721684) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 8265123213309972791320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 122604941836296) (lf 1843423) (lf 1843423)) (node (lf 16980549853) (lf 945863680263340100) (lf 16980549853) (lf 16980549853))) (node (node (lf 10478164982626875818004) (lf 917571) (lf 8707755005684329529380) (lf 10478164982626875818004)) (node (lf 1728707) (lf 102260219002924) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 909832137485139980) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 1044956072647655516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3195211) (lf 120952453726216) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 1134986279256424464) (lf 990907372917112880) (lf 10773348923200854310916)) (node (lf 7584096337) (lf 136353267253326) (lf 7584096337) (lf 7584096337)) (node (lf 8255348851) (lf 122606553006116) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892706439) (lf 3449251) (lf 7748515293456293724172) (lf 13892706439)) (node (lf 1071961176664260774) (lf 83568521216024) (lf 1098987168514834502) (lf 1071961176664260774)) (node (lf 104576584825608357357961242) (lf 113257214541902) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018101) (lf 14965932080) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282159251) (lf 360483) (lf 8707754996888236507156) (lf 12282159251)) (node (lf 136902151184537) (lf 10469900316) (lf 136902151184537) (lf 136902151184537)) (node (lf 843843) (lf 105015708942344) (lf 843843) (lf 843843)) (node (lf 2105567) (lf 108858027147334) (lf 2105567) (lf 2105567))) (node (node (lf 121506572181645) (lf 981891933633462330) (lf 91264834207782) (lf 121506572181645)) (node (lf 15503843527) (lf 136347495596076) (lf 15503843527) (lf 15503843527)) (node (lf 1908967) (lf 1062926485121916940) (lf 1908967) (lf 1908967)) (node (lf 3490077) (lf 666609712007053320) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188963496839159814) (lf 3195219) (lf 7231790286609372577804) (lf 1188963496839159814)) (node (lf 100617059360903) (lf 136349106503696) (lf 8117450199120411656248) (lf 100617059360903)) (node (lf 102158438020456222074355730) (lf 138553095848026) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007157) (lf 122606686961702) (lf 2007157) (lf 2007157))) (node (node (lf 87970662170764) (lf 3473791) (lf 1098955282677628940) (lf 87970662170764)) (node (lf 11216124835161333661712) (lf 100065759117336) (lf 1062964968028782672) (lf 11216124835161333661712)) (node (lf 68725987057755) (lf 1135024762163740756) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 891817741525762098) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598996) (lf 10939662380) (lf 9003001981259928535060) (lf 10330428900450345598996)) (node (lf 16980074653) (lf 963856089681149980) (lf 16980074653) (lf 16980074653)) (node (lf 1990819) (lf 120952655151112) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 1004418179181199434) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319067) (lf 1008919579315667022) (lf 93463857463338) (lf 1319067)) (node (lf 129207314800843) (lf 113261375242286) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 1004403881905946644) (lf 16040943787) (lf 16040943787)) (node (lf 3309863) (lf 909808493555515400) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 93461709930504) (lf 1138823)) (node (lf 2214797329) (lf 684626311150501904) (lf 990889780730806320) (lf 2214797329)) (node (lf 7315628113) (lf 9298140893534214635566) (lf 7315628113) (lf 7315628113)) (node (lf 1957999) (lf 1044916484390510612) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 3473761) (lf 765688905688498188) (lf 24740957921293)) (node (lf 129204361715851) (lf 981863889644453904) (lf 7453376426261984362564) (lf 129204361715851)) (node (lf 1761367) (lf 1116992771199762486) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 122606955397162) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 107212048302096) (lf 7748380189865518874644) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 7896134288639582126104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218653) (lf 1135030259722092640) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599029) (lf 1062972119954849848) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698127515) (lf 12886237248) (lf 1098968476816900132) (lf 14698127515)) (node (lf 96718788228421268019740704) (lf 14630469676) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443547845) (lf 105012756086796) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 129757338239056) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 107757508788232) (lf 4630618117)) (node (lf 8265006124671490523280) (lf 783705503087034384) (lf 990900775847247920) (lf 8265006124671490523280)) (node (lf 131405532684431) (lf 12885590080) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722695729) (lf 1004403882979688484) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3154255887) (lf 3457393) (lf 801717704855011340) (lf 3154255887)) (node (lf 11068532859376786292748) (lf 6420169582758764707864) (lf 8560235113882099269700) (lf 11068532859376786292748)) (node (lf 2040023) (lf 963875880890449984) (lf 2040023) (lf 2040023)) (node (lf 70926621122617) (lf 105015306240048) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 83572884127876) (lf 89620667007004) (lf 8117396136133673811988) (lf 83572884127876)) (node (lf 66524816023607) (lf 1116976278525575192) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 105014366601224) (lf 1843297) (lf 1843297)) (node (lf 1056887) (lf 1004423676336767044) (lf 1056887) (lf 1056887))) (node (node (lf 86322065875085) (lf 16912769148) (lf 990882084149657636) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 981890277923356716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 76972189941772) (lf 16577781959) (lf 16577781959)) (node (lf 3195157) (lf 1062972122370768988) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764852231) (lf 3359055) (lf 1098993765584617480) (lf 4764852231)) (node (lf 125355399856260) (lf 8264925050528321617936) (lf 1062970465587003440) (lf 125355399856260)) (node (lf 12396716473473078771728) (lf 15033172052) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8255332403) (lf 990896932388569124) (lf 8255332403) (lf 8255332403))) (node (node (lf 26939175854089) (lf 3187075) (lf 891789697402585100) (lf 26939175854089)) (node (lf 35737416622125) (lf 83570400264216) (lf 990902974870585418) (lf 35737416622125)) (node (lf 138003542139083) (lf 963883577471844430) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712114361) (lf 120952655151152) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429905047) (lf 107214597963820) (lf 8707773011286746021908) (lf 14429905047)) (node (lf 32439015923739) (lf 9150404801462079504412) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 122608700391432) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 990900776048754758) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 963875884313002048) (lf 7748515307749944885286) (lf 270363)) (node (lf 8486466157489704943750) (lf 1117010363385823276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 1099000914021089292) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 891789696731021320) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033271307) (lf 3342675) (lf 8117234002149041668108) (lf 5033271307)) (node (lf 15637880999) (lf 9150404794865009737744) (lf 8707755016679445807160) (lf 15637880999)) (node (lf 981902380672499858) (lf 16643981424) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389332) (lf 1004403883113906214) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10738606220) (lf 89619861700624) (lf 8560280119092047478796) (lf 10738606220)) (node (lf 11289920815357227327522) (lf 123155503644696) (lf 1098999263142838352) (lf 11289920815357227327522)) (node (lf 8389369947) (lf 123152819290196) (lf 8389369947) (lf 8389369947)) (node (lf 16980598971) (lf 122607492530226) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393367) (lf 11677319203) (lf 765702099828031524) (lf 12416393367)) (node (lf 138551351525532) (lf 9150593952646429409308) (lf 138551351525532) (lf 138551351525532)) (node (lf 7852597349) (lf 129755190755336) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 1044946171204460618) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826977) (lf 123156241842260) (lf 8707691958588081111082) (lf 1826977)) (node (lf 1053955576127045770) (lf 136351119769646) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 891817739512496148) (lf 1941613) (lf 1941613)) (node (lf 3391789) (lf 1044916484389896200) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 1062942977795899400) (lf 1335435)) (node (lf 6509830161) (lf 7600743184681767469072) (lf 101160438923312) (lf 6509830161)) (node (lf 6241689613) (lf 102266795671606) (lf 6241689613) (lf 6241689613)) (node (lf 7449927727) (lf 1098983322371915796) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 3162467) (lf 8707628891700623392780) (lf 80999653353768227677749252)) (node (lf 1053944578863022218) (lf 8043744265628499492880) (lf 9002902928456405270596) (lf 1053944578863022218)) (node (lf 12618104422856248573974) (lf 1116992771199991862) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130775) (lf 882798991828877354) (lf 16712130775) (lf 16712130775))) (node (node (lf 46731190542357) (lf 878297595049787416) (lf 828743699055116308) (lf 46731190542357)) (node (lf 135802102669491) (lf 9150512885654113337368) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266232520860) (lf 122606552866852) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719085) (lf 1004411581708681284) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111115) (lf 1597524) (lf 8707691955289546227748) (lf 14698111115)) (node (lf 1597507) (lf 16912449580) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 860288693293219852) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 990907373118521426) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 1062957271447273480) (lf 10000375941)) (node (lf 417827) (lf 864770297587662864) (lf 990902974870536240) (lf 417827)) (node (lf 1071978770998018190) (lf 12885819456) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111225898279995991999184976) (lf 891817740586237988) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301985295) (lf 3178869) (lf 7453313345080875483148) (lf 5301985295)) (node (lf 61026049777679) (lf 8264843990133075312664) (lf 9003002007648207601732) (lf 61026049777679)) (node (lf 2039961) (lf 9150593972437638709312) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259417144) (lf 107758515421232) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3691192343) (lf 878304192388087836) (lf 7453367392674450538516) (lf 3691192343)) (node (lf 1405189058732695576) (lf 1008892084880769052) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 106390194929471084095471648) (lf 122606686879752) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007727) (lf 1062972120760156228) (lf 1007727) (lf 1007727))) (node (node (lf 14832345243) (lf 927848737836482614) (lf 8117513238520078680100) (lf 14832345243)) (node (lf 56630687948871) (lf 1135012667535654956) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 1004418175020449804) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375385) (lf 1062977068226936936) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 1062977062656868360) (lf 11208417415)) (node (lf 10847144912193109418018) (lf 102264245534736) (lf 945853783786258482) (lf 10847144912193109418018)) (node (lf 47834460741651) (lf 119861129461846) (lf 47834460741651) (lf 47834460741651)) (node (lf 16443662547) (lf 1062954526426628132) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398541) (lf 3416479) (lf 8117477196528920117260) (lf 44533509398541)) (node (lf 62126769446959) (lf 6715398552731947221016) (lf 8117513259410799607882) (lf 62126769446959)) (node (lf 9224371956933029675210) (lf 1008919573745631310) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712016057) (lf 129755190755376) (lf 16712016057) (lf 16712016057))) (node (node (lf 31337759301653) (lf 113260637044780) (lf 1044916484390387732) (lf 31337759301653)) (node (lf 11585104751532957843482) (lf 7896134290838605381660) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876131) (lf 111063492804616) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 1062958370959122502) (lf 2023615) (lf 2023615))) (node (node (lf 221207) (lf 107215269527616) (lf 1062940778772955174) (lf 221207)) (node (lf 1908933) (lf 123152819290156) (lf 1908933) (lf 1908933)) (node (lf 7315742763) (lf 1004393986301149204) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 1062926485121237000) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597722763) (lf 3408215) (lf 6272631652368769122316) (lf 9597722763)) (node (lf 15570616484) (lf 8043645186436697161744) (lf 8707773031077955321912) (lf 15570616484)) (node (lf 51132995625029) (lf 837769591886659638) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250566740) (lf 1004413778718703654) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5570207763) (lf 10939924496) (lf 9003056020057410568204) (lf 5570207763)) (node (lf 133603213631667) (lf 7084369463003828371480) (lf 8707854110164899299410) (lf 133603213631667)) (node (lf 68725987057749) (lf 8265123247394833252438) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 1062954527366152242) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416458905) (lf 878304193596047406) (lf 8560054952304818077732) (lf 12416458905)) (node (lf 1564735) (lf 95663149137964) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 134148203995144) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 1062972121162809418) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826971) (lf 1008923977362178134) (lf 8707773023381373927466) (lf 1826971)) (node (lf 6241787979) (lf 819750797209681966) (lf 6241787979) (lf 6241787979)) (node (lf 8389533805) (lf 909808494965243924) (lf 8389533805) (lf 8389533805)) (node (lf 3506479) (lf 90163174998024) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p35333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x445688a91170922475a88ac489090a4452a21c213030e06ba95ac48925694ade2488489256d51063ba852b287a116c443888911d2237c448887f0a7a076424e543f8eea1404a1b8215113a06bc3e8c8350fa150b6110942ca87b063c377845b099d505ea0b91a52212120c8d345418a4e1502a1dc5270eea14f435d9439912a233646788cca86f149c10a85010a7932ee6588cb708b632eaa1ac40708424392a19d16f257e121c98051e18e961d4c39951d9874200ec09493e9076d11e63358478a237446c8f0848723b150c67118fad090e3d12a17d233225a121c9294479822a11e25bbc50b09fa2ddaa16c5270efa14f49cd8394a8570eb42fa8570a85307bc0fc8180a84f07dc1028180a84b01241dd5423821611eaa10c5330a5e1302a0fc5310a6611d2a0ec5b90b6a1d9a17cc23f05f1506e1118180a8330ebc0858478a82f505c886847f221d505e2468487237d50561d78478a827169402a85c700da504645587a7911e1e9a94fd29f255610a4959540f816e0b0aa06c5f5011e0a7a169c38f05a5095e120859904ad502e2bc85c6a81318ac3138570a80708f403a8290873b1e241ce5401a802500c868840721f1500ea009403080a434aa03c579076d50161208273065a09c2a01c40b2803438c86f841d21954ffe20c841508064a929fed3fd27fe308419d8c28a7ff0cd419c8c40a7fb2bec577833715e14fee0228130a7f31db438653f7871619743308368a7eb103420492bca7e708f403e8290a7df09049f7483d911e20f29f8c7b902511eee44787baa7df010412b53ed8b221cb434353eb8e5e1a229f4c83f0f7b209c3de53e78b1216c49df443d8a5e031c21e53e58c360e1c17080b705814f8e06280f2a7c3149c3bc84550a7d4f7e3f987daa7bb4efc3bf8766a7b70eac29a853307ad4f6611993ba8db71b2436d8766a7af01f4147480b91ae202a07bc6030bfe2f82078c0f703e603c29ead3d50b0a160496253d5a35615f48d653d3a7a64ac42c192fca7a715f42bf92b2a7a3045423e4317870a0c5a9e7c7a310714e5e1c0939680bb0eac02e80d107ad4e9e1d58535274e3a029e6c08507e94f2e0cb819307e94f2641487fb91d21fea9e3c1f5040e03ba9e2c5270a7e06b49e1c8932783237c3e5534fa69e215a9dfc6f30de215c29dec2312777031407a40af8bda18ba055c0ab001e02ba9dcc08507ed4ede925840724754ed69d992b127564a829d9d3b30812101c87653b3a5b6108486e53b18be20fdc1f9801f0df215c2823d03720a6101c82353af87120e729d6c3ab046203d402e80c707ad4eae207840721994d4e29a80d126a54ea604283f8a74f018c1eb53a5a74a4ac420f90eca74b107421190cca74743a497a842125594e862c4939f8bd2183a9cec52704424e5c29f939b9062226644d8898a73308c407a539784420e5a9cac66b022a0c1a9c9c0c5046203b29c8c65b0ae21a74345538f892203f4095538d8af609429c5c5ab00b20f229c4c24f270f01ac9c2c7dd0f4723643d1538380aa056c0365381834614829bfc1a309864df63818520a6f708e43ed8250a6f3074c056537790fa23a43df53758f1e20da9b9c7310c214dc6151824ea6df1c24247867c84a708e401a82b504a54db61b2820a915f231c457536b837a082a3cac795118219f29b4c6ab02ae0cb29b3c56d0ab60eea9b2c6690e020c229b1c48901fe04aa9b0c58504a54d7e10a81ed0a7a1f4c4748890a6bb04ac3dcc7e10d9b22cc3dc46c18d821b343b3535b82821a540b886bf26b31f1444d88d2a6af07cc0f882d30eb60cba9aac385027e1a5c18c86bf102a23a4464413b8dea138a09ac13b002204d29a5c08301494d2636386d90ecd4cfe1d685f5011e0fda082c107020a082a3f8c80b11ae22fa3f3d34b0fcd036606b80d901aa4cfc3f89348a6a718b421e42d1871e0b429a8c5350c5a110298ec24726394d0e29a843c8fe34d0c9a8479b8f361fc2424c88f10914d46018802d224200a40e680aea67f036499f802f005642229a7c8e91169213646b884c9083166c99a478f8f1e21029a6c8412697235c453533987524ce29a4c02f231d1fce46b87f2a68f102c9175345829a082a99fc0d7267e4d0e2cd83a900520eea439c79510e500160028001115316941e347938f2622a29a0c5c70a9a19da407c795101d210e3c98842a67f00c401590a48fd31fa446c880ca67b23643f4533b8b1e166c2ca92c0a673165c1dd42cd871e0b3299bc8d70fcd4cd61208256a667169c2e35331821604e2997c0eb265b225c3d7c8b90f5d185611280a303a905460a88155004d184630a85590c214cae0a9814f004d4ca60a48147004d4c9e37a819709c51e7e40f88e911b50e561c083948f3b186c22787790a5202dc10f853f1122225c3cf879d110e1ebc45b84d101ce103c322468f82120c1a344c68f0ab61a228f9d09f212e0ad48f9509f85620abc151909ea2ef42048ca82ad22ed4c968e491970566423a991c2b5056242d2990c63d0c764a4298fc41d209d4c760848661060d4c6e0c9819707f14c6698c927f084249a298cc40f081249c298bc31b06a5093e11c824ea62b090c2b182ff04e14c4e3a8874f2623016c02f820aa61f010c1dd530d807e04e2985d30b261a00ac0179064a61b4c2c7f180351f9d4c2e016803300723f42984c2210725) (ReplayFast.packedGroup 6 0x1f343e1816ea99b068427248e58e1e1f463e888e4a99731dca64c453088a29bc62794c7846652faa62c2b52135530e0c784d0a9830a741b454bf818e03d2a5ec76f0a06181ca5dd4470a7d52e60cb84e4a96f186421654b583f603baa59c6e909a152c6a068c4f17ee0344168549f842a527aa57c21f0c325226a448644a95b068438084e48e730f3421d4649823e06ba321c6490e72190aa55d4a1295320c444c8540a9270854282853f2932224c62093c129252bee3bd8394899f12f462d84cf15f5529e3d88830a94b031416854a38a2e08a42a347f9872a0ae43fc882ea9431df41ca549fa7c252769e181b0a93706240d854998efa0e549cd853ea92f02e42165495916e191aa49c36d173a30cc04e8187036152469178415215d523e04280aca91b104c852548b83624f0c29f4c65906622f262dc50b18b51f269e087c0899f083c11985470962144462d8c6518da047c0a0818908b606bc3e687c91102221c24e873d099d5226a418540a90f1f14418548582ea082aa41c8991175520642b87aca8ff18b4168547d8c420b0aa3dc873107551e637484cea88f1c3ca20c8c1112550f6460870e873b0e241ce540f906222648eb5407907a1f5a9fac79911214f9e1eb83e0a7af142462d53c58f2e1f5a9d8c22d275d4cbe22a932f27c14eae0f688a4a74f02642ff876d04221ece07386450f6622f29d2c58328a94e8e8c48583232d4e762429120a71f4d2c05280c905994e3645b8644a713045433583088f9708543e55371871e511a9a0c57726811e76276879ca6df1a54a205361842a4f129abc02f271114f63ba853ca6ab15f49b7530987024e72479c33926a923c69d293a291df14a4a1e48ed881e4fd2475c031280d0eee1d683ba91d30e1ca0748df84864f9a46ec533274d23662f193d691af07d49ab48a9874622a2467c03926c1231e11c938c917310049d5489b875a4ec2447c03b271d22362bd9370849708e4125439787020e5a160c38705810a4611e8290851f08f414743ed874a0fb229fc5270a7d0f0e1d183c287930e8c1e44319870a0c62131c23b04c5097e11d825e84c308ec13042c3870e0b0a128c23904a1093611c824c85f708fc17d42f7847e0bda41ac38126110e4e1c0839288d70e9c23543c587460f121e3c3a3078d0f2e1d183ca88cf0e9c233446f874e11ba234c3a708d1134629484d0885b14b421647d5906a1f52419c8351065206e41a881a900320d440047c7906a1f1a3d9c8350f6507b644d81ec8f9f226c3e7485f9136217a413c89b11191ec644d87b08f8b226c3e2400b904e002a3f2c8270fc91ea641387a89027209c4094797911e1e5a434c88f10d11eae44787aa90eb223c43a48b7917222da42ec8b910b91fe645c87f89103233c44048c191be2372444c8df111121ee46f887a90ab237c42a482191be20823fbc8df0fed228647488a08f3323a43cc488791d2221a43ec8e910f9215e4748856903f23a440f481591d22052459c8b311812076459881c90cf231c4334851918e2142403c8c7100d188e46c862290cb2364432480591b2201244fc8d7113d1e3646b878c90db235c436474791de1d1a473c8f30e8d22c64758746914b23c43a348a391da1d1a450c8e70e8d188e45886228aab22842aa489f913e15523ecc8a50aa91f5e451855483db1f5c0f647d58fb207b23e9c7d503d91e663e981ec80171e6400547978f2e002a3c8c79100151e363c6800aa8ef011ca37435d87060d721afc38306bd133e29484ce893714ac24d449d8a56127224fc52b093d10ae296842a885f14b4217446d874e11b2a3ac5270a7914e629385388a77149c29d544b8752512aa24c5312891475e11091d6827714c409d439d846a0e72987c3a9261d50961d49424a8570914a155423875e508a9f0c21f27c14e5e3be9396a7e7178c9f953cb875a4f2a9e6c3ad27994f4633593d0a7530eb49d454738b02094a9b2c24726c94ee61d693b8a7170e8c9c5536780864d9a993c515264d0b3e1c782ce85ab0e3c16a44418a6a110214cc24505310a76122829c8537091414d5471875a4c3a26fc53109bd51be1d483ba87f70eb41fd43f5875a0fd21f9c3ad07e51a3e123868e887714d421d44398a6a10e221fc535087d0cae1c6832a865f0e341974331871a0cc223ac3af08e90da61c5836884e3090c138429f848a0a7a181c24706050c1e123830688fb0ebc23e4477875e11da257c533095d0cb61c6832c8617091c1854305848e0c12184c24706110a8612282a087af0eac1eb43f7875a0fda1fcc3ad07f111ee1d7847a89cf14c427344e38a62138a270c53109c1139629884e4a6370eb498d45478a5e151aa22c3ab2889507e1d7941ea81b0914a065395848e4e529b4c38d26d151b60239338a8d7162c343535f83a603c23e5c5270a7a224c46f87cb0706061c9af81b10162024c076546982de519e44a87c3919e1f0aa32c4ff2859518e0dc820aa8c300ec1db545f825651769f483b6a8b72064442c89b1109205e4678816a8b3016c1055457845603d2a2ac67b28a70edca28c83d1185446e07e91d8a22b445488d544f8f76230aa26c5b90b621b82a25c593077551260cf813aa88f1d9c165820aa88b018c2dd83d6a88703340648026876f0e841db51d78a4e1df429e51178efa140408f94372786510a23cc3af08f1)) (q (ReplayFast.packedGroup 6 0x1694a05559f849209eaacec4a12831566e0858136ab331754370559791661f8273cc3df1cf15656329867aab271cb41ba4e7187160e3407c80fd060639c2ac8c699028a55bcac7d45b093d563632f9422ab170e0c37588a0ab13205441454a78ef6087417494a6ab0f091412182cea5bf088410f8a788cd3116c1f284f325bd19963348664ab0b1bac38755838072092a3cec2e10f3956061198546aaff1a540a0849eaa3f13bc374876f042a547c4d95527843e02e4a938540aafb00bc2c2957b80da55e69c28250aaef068438084e2aa431dbca9055758182030c0135513846a544aab9c4ed07ca110c96b5571843e112ca49556f8d32051418c556d846255961a69564aad70a24415556982821a5424e55678b0e0edaab2c787275d558e283860111c9206e2a0955f10362272aabc083015903deaab80f717bd558610a818909e25276a4e9474aa970ce4aa5555f867204fc34b8318a327557c15a82b32325557e85882b121155576aae90a30562420aaaec2b50566461aaadd0c7055e467aaacd1c724b60abc87e555781ee181c68b555582ae12baaa9c21b02e1554634a86bc974f04fc0a08ba6aa9704fcaa552a5a80223b4952842125c9044e089810f0415553e56d85ff15ad553630386031671552e3ba8c5b8436316aaa4c00d002e02b2aa3c38b032a082a98ac5130a8d0c9e98a8326aa8b1114670553baa763452556caad1a2a2ac42258ce4955b2ab422a844d19c12ab655684491525550e31680d1087d5146a288676aa2f0514a8b554183860412a9ec0832a7954fe11294beaa7b17ac14e54a184425282a9dc44319c954e6330868a8ffb1bbc3fe48b5914222d2a9bd32d01cd54d60a2869903da206418b53f58a4e05049fa8540aa67014c13155198c5a5462a98c2cd04020cc2a97c3050ab64fbaa96c5f3053d54ae374870ea99f533c0da5529813223929b2c75326ca0cb2a93c42d2a4b217444b552382120c0a9fcc4ff0dd64fe4a2093e0aa4351d4a8fd4410e1952ee3b794baaa3b510c169551b875e0eb4270551981a20b4a3fec28927ca1ff41af55178d320c5aa8ad353281a51fa3e4c7c9035521863ea8860aa271e242a355118e921d34272950f83f64d0aa86c341275e1d2c3a695048ffb20843fe48e5830e1bac47281b0a71b05f409a4b518c020b9c22a876f27c22d4444b873f2719542e3e8870caa131e4c2aa550384ca0b3c166875b2a05541e06d81b4aa0b0994169950384020cbaa3fc0d128fd54062e38793107153fe12c94fd8b7a0a0aa7dc043289553e6a209474a9ef07ec07a43d187a210eaa4cc22129314ede9db922aa9db15642b3868aa99b0a7414c85f5299953ae2ca9334a993220444a49b5936a10b2a58c11f0359528e4448892a93f0e540d887cf1061524e05c80e6a90353b41db544790fa22442a053d78322064c0134327864e0c1a9a2c88910b122d645a8644a137165c3454c418c3602dc44888970ff61ebc45b93e51882039a63dd0af214a10148544c77881248c2636c6a30ecd313e1f2862108591996332876698830ab43224c33808a4cd2614c5c717ef1e4c3ee4b9d973a107c2069228973b48bc204923e94df1f6c12749b5a902039a4d9c5070ede14fa415c1870dd60d7a40fc5eb05351fde157909a8c8714cc9a240eb843a0b8c07544cf825e04b401340eb8136529a06ccc7718da532463b80eb01b2511c62040d981d6036453784cf18da31dc5ce82db17ee0d763c482290a8e0ae60e99392856f228c440849e81d7133c63680eb050f1e04a5140eb98ee31ec30885ff2495036663b949318ee133c4da89b327ae0dc41b78c4118662e743bd821d0c06026c57d94eb294e20c4414882b105e2fdc05881e1016a02cc05c87b1103e1fdc45b8c4f01d60adc15c86450c8618b406c8287118e1cfc16a87db06ba09943c682f318514f5e63b8c7b0bfe133c5ce8611013642cc0e993d724ad524e1738b9c98e71e24a714c6d98ee133c6398779089e524c1b8836f18822e7411082e515f6526441784e9116e180c276864518da185c30c861b0dea065ca5884e4a92731ec6398c770a06524c2ff85030ef2133c1b58c330dd61c3c47188990a71524e62082212932511e1728b9c98b71504a33817096a31de4a2393e0899f527c62d949318e6133c5a854f584b209faa49cc77089e31dc5a88215173a527c3bc949305ca31041b68c33030e141404e948aa9a30b341698627053d524e3bc8b512926527a62dcc77293e2d445ce8a6f012e0b9c055860329a21cc462d90aea9e7061ca78c1b129df4f04449853aa9db1f9441f54eb85ce02dc14480e727ca1fec3d654e984565374a73c2010301532e37783e509a1133e3c084cea90f0e4ca438170a93f31ec5a894cb18e62e741be949f18ed539638084e6a9c708b41a593aea93f141ca4f8a6f0462538c22494bf189d538e283949f14de18043b782150a7e224c44b88c1116e1c3c39f864505b64ef45fb549f842a1154173809727c2527c44b81e10f5e039aa70c52309c9537e34c8145093d537611580eca9b711541749498a9b3052c19654978c32525aa6bd08921360a8c85554d5807e029aa53c395294e039a180c6fb0601534e06180f4860306641808368a99731ec63b85ff29962e7430894d124960b6c9ec8bf6a9a32d445ce809d14de02ac17390b2a99f) (q (ReplayFast.packedGroup 6 0x121c72b8e510da6197caf2407781fa03fc71895c11ca1019e6a7838d071e16c41388017009a003413a95e100ee019c2c195d31c7e34dc6ec803102ce1244afb9619a79e0edaae9c583007a09443f187a72c32574c0b38de31c0701ac0718e02ac33160c01e82510fc61e9c03695d39a661244b0d40679c72354c75e8df10b0a00bc0b382510fc61e9c03380d501b602a46d14077871a0e3c2d8827104ea586471c85851aa600bc12887e30f4e006400b804d001a01dcb0f806701aa574ab0fc1cd02b604ca03bc5851aa600bc12887e30f561e9c75e8019009a00346d182af01b6019c0ad8077013e068c099407780ea01dc74e8d771e41587600c800d026d58661c6838f0b6209c400c8017009a003413a85832c3258742458e571ada3b5401e82512afa1f8c0ad87a7026601ac06d81cd1b8158762c1961b00620edcb0b883f01aa1f94ae982511c56036c6c4561b8b063c2c69b5619871a0e3c2d882710032003474d561780620edc9e7806aac2b160c785c03d1e8d3a6e0e881389a9f09dc782838d071e09dc75c8d4f04ea38d401e85b104e201342c38e9b049e3c2c3f14e9b8546576c74d4f0b8f4e01ac0718f0aac27056c8ec561181b629b2b07c55727dd583619c833b1741582e51c8b7905ba2e3ab04c1d32661576e1c5838d071e0a6caed8298ac0f1e9cafb49b59a8226d469e56058ac2182a441c85d110557be2c895eeac070504aa89601a6b205baaffc5e9277157f62c8872b0d0957ee2698474abf31cb4344511b8922446a7aec03d1eba0942afbc05500d957d637095f38d720362af8c03902ce55eaaf7c60b2bdb159c3434fc582b656aa7dfc65f28313d8e1c583892b253d763ee87932b413d362428f47a90209422fcc5f9113d3bf602a816700d93be624394809ddf0c141818563003209c2757c38b071a3d04adf8ee89d4b020c1504e9983a6029a4dad5e107c122a601884130842101c2d280550fb61f8c3ee878f0f4e1e4c454806d00d6171410b80b90c6e18c44da4d7787160e3c6afc5f5011e0a826acc6370b89352e3f288c69a8334f4af0838b071a0e3c6af85570ae615642ad859b0b1a165c2c98271009a005c00c82a1061635046a58f631f8a3c0c7328fc91d660e8c2d2823f005e177c155824f0fb61e3c44f83c90cb2125ca0a8fa89a970e2c1c6830b071e0a846a58eef1c623bf474c8eff0746169411c802f0bbe0aac12787db0f1e227c1e486511df1352e3b182071ab2352c7df843f1f1e0fdc2008f749a970e8c329823f07160e3c15085a51aee1e3c44f8d4b11523abc21385dd07ee3a926bbc7db114e17146b98e5f0c6a392a6b9c02f118d352e2d283a31a9535663b182071e9a3d7421f83f708023d1a6a5c78f113e22a42f185df084e0fdc7bd4d419afa35dc6ac8d731a6e35046a585df0746169411c82ab0ca6227c3ed824cabd72fdc2e255e98bbe227aaf3c01128dd4dee3c6937aabcb1cbc3424d5f9abe34f2af1c873108d30a62bd8c29118d1e760c786ef0f3956b62c28250ab074e140364ef3a70a093a50dca1b066e28726b1c0fd2b59357e77995e107161d8c103838d071e5094a37800d001e00440148047008609c42b085630b3e173c1508d5f087e0fda43ac8750fc5357e1c5838d061657946af83a500ee380c6b18f4d1c9601541c5838d061608e4ac1878f0f1a0f2407f80fd1df3125ca0a8ef8ab071e843ed806b0136560a779d5e107161d8c103838d071e10fca12946f001a003c0088029008e010c13885610ac6173c15083f7061657942018d5f9bfa3d1c7528d5f1c8a3bcc1d1823d055201d402a80fd2bc6560aaf2cdc71b0636a46cd8daf1a5636246c983a3047e03f402a807d118e578e3cb87e295232aac2218a90abc30e341c795df8b76018c13855dd8072059cad655db8ac2576600b8270abaf17a49d455d5802e029aae9c1cd014d574601f81cf291d573ea40824eab9b16941e155cb89a64ea2304c6370c11572639881d306f1571e24883b6ab8b165c9874bfb90321f140b74ae397f60ce45714b0782ce2c1aae1c65f0d0957061c5838d022a19ac185559f8bd2182a746c58d261d3a266618339190d200640088e6960f0e2c1c78389160e2b8c1448aca9ce30e2c1c795b09cdb2ef419a8baa9c4b0e2c1c7881e9023194c07e8ddd05f2204440587bb117e04a419d867a9bbb0cdc19a8129289e19ea6c7c1cd06e534f6acf95c11ce23894ae18d3d0eb20e2c3a8838927de0dcc2cc81d30e6534f66c78e6d1bba036c69e4e75987e0b745fa4dddab823a2473a8ddd0406081c0fa8d3d030203b40b38a189d13363c7368e8d1ce2389410381f504f234f40768e8901b618dc53655c387160e241ba55c187160e241ba8e712b663892adfc661060956ceade838b03ea07f41c487312b6556f62ca93eeab3f567cadac38b07120dcaacfd59f071639c471280450eb21d441c493350b2a07443998374ab3f39c47128e91808a095a741c38d071205f473cc6d706a539c6ada8e792b3e56d469e802f0b0e09443f187bb071a0e2436f835302b605f46ee8e710252121c2488e831d22197caddc58b0d1556e60e7930cab6f1cac344545ba8b655baadac24904fd56ce0ea8372ab63020c14c55af835204aaad6c1290f72231aad5c6af06a556a62d295a780aa0f22ad2c0392b4704a43dc8250ab43) (ReplayFast.packedGroup 6 0x31fc6f6830f04a21f6c99b8e3104bd31fe36b93ed083a38625fec587007a0e341c480fd091a124412887db0fc64cdc3dd95b50346074c0928fb902b639e403385a71e260c3c72f825e86af084ca4f42f39ce2378424684911d523994759428d851a39c41c78389186e2fc45c982d71d290a361468eb700ce0e3c15e8bf0851b161c01e95d305e60d5c1468587007a573c1518ee486af161c01e806704a2194c07e87db0fc61f8440587bb11660be417d888f025219f433d830f062a0d5c107850f0ed606c435f88cd0f990bce17982a31bc50bce5fe806707160e3c5d78b7f05e60a2e1458c7e851b0a347578e65080a383a757c07d00ce0e3c2038eaf01fa2ff45f88c7f8b0e00f41d0823b04b64dea5fec38b071a0e3c63f8bfd05122e92757c38b0712564c77f428d851a161c01e8f631ef60aacae7428d9d5e391477f8587007a0a3412782a31dbd0a361d0828c9c8b1cb47224e578206395a796c587007a093a757c2ab0b0e00f41d08e651d5e093c146c28d0fb53abe20e8efa9ccb0e2c1c481d306ef1cbc1bb4e5f857a3b5272bc65908d90a36033823b07160e341c78c23185a2fc417a828c9ca3019c11d838b071e097412d87d90f1a175c03982a09c9739c474e4e458b22567a71ac2e104c138c615e8de29c571b5c3454dd98dae1a22409c83311a90de617d88130fb1059603d8e311c7205941bc8e349b9b131462a43799b120e2c1c483791b1e37621bccd891b9a03f471588c31c8a399432983789c8b0e2c1c48e449c570e2c1c487bb1c563994722c3750e5e1cb472b841d1cbd38ae1c58389111e068c1b943798b0600ec1c583890cfa1c0c1bc81a328bd38a6a29867c9b9b373424384851bb23a0c7324dcd9ca20e2c1c48dcd1cae074c1b94dcd891a376401f8dcc9bbb1564af64dcd839a4cc26d7d3cf00d905960b28d888f371e6c41f4ca184be1d962a682f882cb38ac72581650826397a0b2ce3100ce0c3c1c6838f1b5e38a415e8be880f701ec0b28d892b820e2c1c6838f07120c0ca918305003a159c33082a11c520dd47288e391bb2121c3ac838b0eca1d441c7838906e6074c9938e570e66575c72284c51942303c1448bc882cb0e2c1c68165060a156c6e693ef1ba537361c5838d06060c142ad8567071e0074150864b01f2579475780671b9a3cb49f78da31b26365c15e849100760e341c7838917d237745f64dcd87160e34182855b2bca3734796d3ef1b0537361c5838d06060c142ad8567071e0074150864b1b9a3abc79693ef1b453cb624893ef0742019c11d8d9f1b2609e42ef8d2b1b8e23ac2d394069b9b3cb46e6838b071a54ba796d5e51e593f2699b82609e5b0e2c1c495b306e93c9e0b391d89d5f01ec75785830afa38e46d195bd1e753abe03d961b0afe05947328dd32b7a3f2203dc2f100f6161c2c28eae9e37004400e80a89d4b00f41284c7d802e02a25c2c0111703007405346b780a655ea03dc07b007a5794ae0838b07121adc7048d8302ca387c242865104a21f846f188b30cfa1c0c1bc80670eb207f41c781d31ce2138c7078de109ee0af41518b808d6f01ec01e95c107160e3412887e3107a571c78584871e350bbe398861282cb0e2c1c695be80f7579475295c11a46368c7968df100722e14b0d816504a2194424480ff074e019c11d837f0fb61f8c3f0886d0f7622cc235846d26c604a433d867d0d2a050437484fb0312083c3b586bf26b6234c029882703da1e3403d84d082cb194424480d5007203fc1c5838d071209443ed87e30fc21f7c43687bb1166201c2369363025219ec33e84fb02ca0ce435b833b18fa3af479388e5056218ec1774b85970a3af2b0dc2f11d5d2e16033838f071239c474e82a3057a28dc5bd82e9170957961c5838d2a450a3612e828d113d2b7e19b833b15bd3a961c5838d2a463a9277cc6b90cf53a9675295c107160e3477c8e092bca1214adf8e1eabcb00f41c5838d071e0c0c182801d0ace0a846f083b7107e1f944468de2aba752044634ef99d4a00f446387e3107a571c01e88c72b820e2c1c68ef91e3756fc7d44ea5ab823cb41d38da300ce169c178823b07160e341c783032a460c1475780f9003a37c432585670072122415088c71d3a1f6c436889f08da177c2f184c31e76575c7904e3f9d3a380e15e8ebc9b5f0e2c1c785eb1d4935de15a824e9adb169402a85c500d611341e34d538b4a18d42e24d4f8b4a34f26a0d4110b8934f631e85c4980f0b641718c069a6f364c6bb8dae936b16942e2424b8cbe505203bc3351475019e69e8d41136a09d40338077049600f40188d3684970e341c785b104e200640068275049604e40e681d11b12107c72b424b8b0e092c1284d33839a02b2125c7e30f4e0e341c785b104e20134125806d071a0e3c2d882710032003409c81cd03a234ac20f8d6c84970e340ad838f0b625874138407780ce0e341c785b104e2006400682752bc23c6c71c8d531d7a00bc699824b0fc61e9cafb815b026d019e0338d4f071a0e3c2d88271009a09d403b8e391aa63af46f8802f02ce01b43d187dd049634ce15195db1d3901de1c6838f04ee16c4138804d00ee161c01e8e3f1a66378c12887e30f4e380a71fc5872be2080c0fa8181071a0e246be86d327f901de13a95e11c7e34dc6ec8e650062059c2c595f70f4a1b3403b8129091a)))) (q (q (ReplayFast.packedGroup 6 0x14c429a808f0bea0fea7e1c66106113ee66988fc29f531cbc28f4b2f9f522cba58cc5310a6a2c6422d8b149f5f03742148a1e9f5311245984f9d81fe51740934f818a6214d41fa83f3001e1564a374f7b889e2c7205ec52f0a6a2c8c58a8449164902ee05d80bd0f193d8e46686be905f0ba44174f419a6e56f40ea4f338b324fba789c5330a6237f2782c36106e53c0e19883529dff3a443994efb808e04da774d44f0cf92ca629785330a6a2c5c594844916553ace298852f03a2146a417c77b0c320874226882f072d3abea418646905f52544174ea9810617ac308836d053d3a9601580db055e3a0e77980709cf30af41304e658a6614c432586511b7e397e085847c9ca31cac28c4e3f8a6614c47044e3582124fea718c491090e375c6df8e198cbe507a704c10b08ed37f61d793d09adf171471a806a9ad736b4a228d909a6f165461948c59a6223145ce8dc49a6314c429a8c7b8bd20fca5cec52f0a621cc428c48c5880a107c6d948c38ede1c4a3dacb9d18f51c3e32b86eb05f50d3e116834f275d1a4e121824104f9132629384ff0cea14f4a1c86bc87730d1c19742ef83de52d20a1c05904c1015e02380571ff6011c0a18ff9008e106c7f84143808e0ee417784811fea13240a18fe48993011c1ec8fed07be3fdc2d28ff100923f8c2c280291fce18f4af5888c85df01240238fe3005200343878fe50992011c1dc82ef1fea10647f8461f87be0a12264c0750552175c2b085e91fde10347fa87310c3e132462e461f9fde19442c28239098629bc1d3884d10da227c1f68467084e0efc24b83d71fd913262fb86510b0a08e46988d35074e3154264824f0fb61f843f9889f11660a3c33d861f0ed61a4ca1e88b08e1f011c1dc800f08b217ac3878fef07f217ac0a19577053d1c3e02383b9028610347fa41438e62385202bcd371bfa012402b83b90286069c80384032011069e2f482ee8287012402b8142834b1bd426f4143a016106480440578912194407f83b9005208e42c28e0900ae4d8c3da86cd0f7621b43f088c308da233c33e82a90e06184c2f585e92036131480c40579c12161411c84890ca217dc07f83b900520e9c0d381a5035235bc6b588c51c2a406c1548075119e1f6c3f0886d0f1a22cc235846d028619f433d86e90ed61c3c47183d903da015c8214e158bd6184a462c58504721c0c33e88c50fca02744674e0980523822707c5eb0c1d3826ad685850912194407f8e089bfb34dc1dc8dfc9c0715ec1274dfda0aa37f482a85e90806412a6fec41905de41726fbc5e907ed34de1ef80490052003c6fb8d37201e106c8044d378912194407f85851a6e417ca3987db0fc61f8443687bb116611b49b193550cfa130c0d1937d20b134de2c284890ca203fc69b8dfd20b6380c704c7db0fc61f8443687bb116611b49b1937f0cf9380e11c88cf055e40aa6fec2390912194407f81a926c61ed4366886d0fc211b446784c3098a0aa4824901f1a9717d41fc4d378b0a122432880ff28e634dc6a587e30fc211ac23687bb116605049b193550cfa19ec0d381a50e0a1ae40b887bf110e103c2684df7809200a4831906120220ad482a83d9208a37c62ba8d5317ee093a6f6c15b098137a60bf81770415378628c81970a4537360cb84e69b83169c02982609b771c0c9c04d4b9a9621da6d4c5a500aa0f1a6cfc5a72a65364e2d285c69b074cf43c84d7d86360c1a69bd3f128e53286355955497fb00d40178fd48fd7201c3f547e9807e16a609c8377803a02b2145cd9b06ee37042c3803d00ce16a469b828b1b76197c741959d1b3e36a418785ab00b20944131933d0fb90a2e23f8103051516a66e0875903fa0f8c272958d1b7611fc6e6437787160e240e8837686ff134ca1143598b0e3a9218ac77705e70e4c40986bc851b0e2c1c495c884bf059403d8067051a3ba46d18df11ce200e407e8e9d05e6380c12f42f58b0a194c12882f910161f6a12fc2f50fb609442a5854905f21fa412f42f5a66e202c65042f382ca0bcc6d18e711d3a01ec77480391a46019c11d838b06fe0e3c1c4830f062a3c145fe8d7d1e821b5c4bd8beb17da1a2406c835905ea1cb43bb8f3b0d7a16042ef88c904a222843ed85a9113d35f62478f3303a656d25fec0671b4639c471f42f39b460bcc1c78bf085e739c474e8e0300cd0a360b2807b00ce00f42c3828d1b36360c07e8bfd05e6367a5fecbfd091a12446e08c7f1ba52ff603d8d9b17fa364c07e8587007a0e841c5838d071e308c6168bf105ea09443ed87e51ca12ff607e8bfd051534ae3cc88288517019c1c5838d071e308c616828b17e12ff607e8587007a12342488dc11ba62ff46cf8c7f8dae4faa5fec06705e70c3c12887db266e202c17c854d04c6014c695428d851a0bcc6f4848d09223bec7328f0285e70a341798bfd18fe1234245847f1c2a387c6f08e0898ff0a341798bfd18fe121c2488d7d1f723ebc7ce8de18b16197c369868a9afb124424380fd05e6161c01e83a100ce08ec3b1820704a21f6c7328fa91afa014c3c6807d1f02134cae593cd0ace11d4250843e98ff38547078e651c3e019c6f085ab07ba37da5fec0670b4e2ff463f8e0f1bc2399470f4de18b0e00f41d080670476194c24282511c121f6c44f85d70bc6572c6fe4c7f80ce169c2c3803d091611fc70f8e090cbe) (ReplayFast.packedGroup 6 0x39de9ed804d00d9239e29985351aba511469f48c58b4a152412887dd0f26172c31a88c526f60f647a848c58a6214d420393cd11cd154629985351e12511473b454f8a62575c5f3803f0a9e23146ca8eb11b963d9c2bb896d0a6614d42a894451c863d2c7788ea304720e9432985e30aaa1e4c7618d3d1ea115466e5896d1ece15dc7138e7f1ce639ac11c83a50ca6178c3ec87e51ae634fa2a7c8c517ce25b404f8dcb0a62167c2a8854f0b4e16947098d6b2bae239c74b8e7d1ce64f6c0268d3f005e35cc3ed87e30f4e01ac06a8eb31cd601f43c681031c7e3a12759c03f039a4d2a74bc03f1b9614cc29a94451d2e3ac60418d329d2f16943ab81ff06d23a8c2d2852f0a6207341bd87311d864cc41518e65972e2e642788b3a9ad714cc29a8d6a918b2f9c0be88c49cbf0984711d3370f4123165f38109118a387601f81cd026123165f3809f118a3bec6d34e138a6614d4a074e0d81060a72700c109039a4c326f5c6d726f9365668c8be7013e3654afc84bf1bcf073409a4d9d8f52212a6ccc3fd1f1936564628da69a3351b45f3c09f1b0e2f9c70e8d1929f637d429895d71c0210147288e129a33388c68c8531013e361c5f38e1d2bae38041d28dcb12da376c2bd82391bbe381c6ca8df50b2636642aa87931bce34f62bd8d3c9b332f9c70e85d70c1d365629895d707fa38025f3c09f1b0e14c429a8be70802381a68dc5310a6a02141fd4be7a79a38024b6c96d200e2f9a68cc5330a6219443298e0d1bfa37aa689cbe712da32ee0e7852f0a62146a4b6cbe7013e361c4b68c9783a24e324b6cdcb040a1d3c3ae8da112da0cbc6c8944f0dc2375c65d86b91b5a513c6eb8e3f1b7e01146898c97061e367468bc1091d35344e24283d91b4d32ee1de8da11b9625b46c885a70476345c6e885751c7e36fc1d3874f0eba1b846eb86b91cca50840ad8d130b8e3e044538db30bba227a60ec21f265d25b629a8533288a36b468b8dd11b961d3c0fb93af1b3218dc2d285751c7e36fc1d382090a6607dc2988d2f01da01546ac88a70f1e0f2468c8c1d1b2a32ec5538fd505c636cc2ee896d113d346671f8dbf0a62118c22e8cf29a2f23147f68da6983b08f42ba95e897cf1d5c3a78e971d623bfc7588e97013e2f9c60e8d170ec21d5c104874f03fe07349f7827305a60df41bd85590ab6538c1a093fb0d1e0074a604d179b8a37443848e911bad30767488c1c9a2737446d38d2f1b5a15d40189412983b30743a781f71bae07349d7837c983b1d3c0fb93af1a261c2460e8dd09a27371460ec1cd06f9305e183836897cf3ac474b874f008a372c297875d0a62095c60b86e1183a2f9c7738ebb0d7234642768d1297cf07dc3a793af1a2e18dc7e68f170d722f9c1728cc69a2f307429785311a2213b468b4c1d9f6e3b647de8f150c6e1ae468d4c17808a095c3b0820904e630cc16985730ab2156c2cd8e5f182e3edc76c8fbd1d0e3cdc6b88fa10c6e014c2428be5183a0b64b0b4c1784121d84169852f0a6214d41f98eb3182e3b1c27680f69d8f3dfc2628fa6982f2f7468882db182d3ace763840b1dc53ac674b809f0a6214d46c38e1d1c264f342058e009d2f027c69b95bd1b0d027e7598d31013d22be31a80dd154d027e04f8eb31f02108420d8f2a8f5700aca09409f9d66387404f8e630a6214d41f9855918651826328867a813f3acc6e58609115e027c70e8a6f0f563f947d34a6f8a6614d42d385a51ec11eae5378fd50f5615ec11c85310a6a3a5c2eb83f294df3f543d580350af629ba74bc3a70fe6227ca0186590ca20d5478090451f99027e04f8de71d66027c298853507e6156421094771d8122be7598fd5013e3a5a3d5c2b505523ac2304cd311d65027e7598d311d66027c7c086091f6e107c79f46098842108c79b409f9b9651743ef88af0fc61eac15780350af614bc298853507ea146c28c83f300e6068c38185d7013e037c3048f96a8bb00d42bd82af049d41862cd9424954f14cc2988aa6a0973b1c04982090a6607dc2988f6b01e6037c5534eb3a0c23acc8254aa795362a9c22d8aa29ec33d84a228e8ea89f074429785311f5150f62f5829ea81f169c2d293f19c4e51147215381874e1214475537f84421df4a078396a6fb05f4a104f938a5e14c47c95061a09638045ce840f1c39412e830904a8f8f1f1c0b74ddf8a6614d42d385a51bbe51146fd4a8d885203745465061a0c2103420c8f6a91cf14cc29a85a70b4a39fca228f4a90c3218421647c78f8e239a9bdc5330a6a169c2d2935b9cf6511478f4f678a6614d474994451ecd397e29985311cbd41867b9935b1fda41829adc40f1f6d4cc629985350b4e169474394451eb141862048f36a0b3520c322504b9c02103470950458cc23ee608483089f6714c429a93cc9f271cbc28c43c780b216ac1e34f798ca23ba49b14dcb9f263de46e5840308363ee27bcc5310a6a4f347bc83ff200e3eca821c477283e00642b193da951b14cc29885351516116c546501b84361dd4a3a94390d7d3ee67dc8f78a03322043e9500b8ca619f2803c52f0a62074c28d4cf5898a1c2467a4ff78a6214cc23b941f1feb156caf347958f2a20ea728c52f0a6239427f7c09303ee07fc298811903520754262848316c93fb62c994769fcb14cc298853507ea0fcc00e856708f93f8e00b94049fab)) (q (ReplayFast.packedGroup 6 0x237678881191ad2509c46e4b19856e0144243848309123d1479b8c7f11cf239c2ba8e511e7d2a362cc8e2a91cf355c0168119284e3c1c46ed42102ce1abca0942b780a20adc2cd855b283e165c473900711b90ade02885330a62509415b930f11ba579c23b48dd91ba35a42448f931b01237608c930b1f0208240fb88dd1b1a392472a80ef151a393a46ec57b11ba55e4afb48dd8af601340ad82510fba1e4c73785c6856f23744738b19090639546b48f89005e0154594806d02b6059c15b8f1096531e843c78da908523e047b74b1991ce013472d8d711f1a15ec0178b190f421ea43c788ad1b5211142e24b199ae201542a78e1300d9239e4738fbd09123e82473c48f09063eb246ec5330a6214d470c8477283e00742b383fb11ce123c7348d811f0a23747cd48e79cb635c47c68f7311bb10a4457cd731b52168e42487e28a9f3c546b8833f805a3bf2188c74f0a5e14cc3ae94270dc21302028c311067e01442bc8ec7009215cca3740518b7a0c4419f80510a9e25b473e811911ce1d3c29785330eba14c47a882730aa2509c0b384c116521b8470c8ddf08b62cbc58c454f86220cfc8308ec70742239c47588390f26013429785330a9e168c260454f80a239f42de8311067e25b408c8273284d01462de8311067e25b447381271bbe0e9c0288f670b32153c46e800d00924f6c763856311d620e43c988af0d152376188833f0b7a25b40288f670b32153c0938ddf074e239c016946f1d8e23ac41f88390f521e4c457942102b61a2c2b18e76915f01342d1c6af2815153e0938ddf090e153a028c1271bbe16f4188833f12da122409380511bbd049e2998531208501461d588af0b7a0c4419f896d11ba239c0168d210a4a0e9c2d186af0d6250840ad83d91d8e23ac41b883f10da1ef43d4846b08da049c0c480508b47239c02685c7115620f4475854f87b23b1a19fc5330a6a4fc2188c8e7009a16f4124857b0b46377c6b183111ece39ac19f8ea3013e35ac2a782849d47194401788dd09120944ad187e102b622cc33d8e6f8d5e5082735c02f0af635641588d77915a1f94701433f8a6614d47b043118b7a0c4419f8be69ac714cc29a8ec3288a39ba19fc2491bd60a12188c5a31bbe0c4424384831d8e0f64758431191ba168c6ef88e7005e15ecaee833f0622358c128815d0fb6202c4368e6a867f239c46e95dd0aa2384c47388dd2bba154433086d70a6614d46bb9445067d35de33093ed0af601347378e8f1ab22fdc6bb433f91ce00bc2bd8e7d1d860cfc18d8ea50ac20c146b58d1b06aa0d847a58ea3111a0a8c9ef93f28b4714cc29888e7005e013423b941f0032158c9ed85a29d8f14cc29a935a9d67042409c4eb19f263d62735c65905f211acab786992b1d237607f80fd11ba377c33583109c27056c15b4d779cfa239c017857b1c0635dc1558d6b1cd6020c1b0829f0612158400c93da94df15ecaee80072be12376299853101f203fc23e8dde918b0734a6a48af8a6614c432886531bbe4f4418846cd86361a3a2d1cf511d86167e2bd8d3d17ee094219fc761041239f418d8307060a00641b082d104e10c462998535067d0146038806d042201440279019093d0ade29785330dae1302026c5a50b4e14bc29985bd062201349bd88e7056e027c4b68be71ad6384c0be94fb005e130453786af11890ade2d285a70d9a3d9c2cf804d26f60f6473e83a9062234842d185a10a9215343b082090a661494298802d115e384c12887db0fc61f84405886d0f7622cc46e82b71bbe4f4423b941f1de203e400e80190ace0bec13883551c030a7c16842b781fe1224235812908da19ec33e81410d6a1ba415b48af8b4e1694188804d26f60f641398e7c8d9b01349bd85a50b4e0c442a486d71c3250846ef88e702b60f6407f802d1cfa22bc09486cd0fc23ac2457c5a5009a4dec18886d707b23d44a10815b115d01362d285a71c02013424884871ece38646ef4eb184a209cc70948dd861a0c6c77880fd05f10136700803b1d2e384c2d285a7062215242cf82731cfa4f6c46e804d11ce585c0718e6e9a4b00ec1db8837101603f417c955f23b1348629985351a4a51146904e978a923d1a700c5a50b4e0c442a485bd12da2f9c7098e3f1bd600f46ef8f4d1ecd36b6acb82509abb073c28d433f9de2511473943118b4e16942a8854906223c4c473833f1aba04640b394271bbe38049bd83d91ea22bd4457c3d90b4e1694473802d0a9222bc70995c504a236b43f180dd0f4e01c2700c0ff090e3c9a6efc5330a6a3a14a228f549abb169c2d283110b7a027c5f38e011ad50cfe2d385a50aa21d3c3ae85bd2bea3d9a188c5a70b4a154474b8ddf067e0c440168d5c8623169c2d285511d2e377c47381670622384ca13833f0e9e1d742de94210dc22bd4457c5a51c323d542d388e7041207dc243937b00925714a258f511b5a03bc4578a6e867f169c2a4859f0a6614c429a944527b639cc69f83d9003203f40b3937b23b2121c23b8e8486233a5c6ef85a70b4a15442a4859f0a6614d412887e30f4e0c44a228d3f02ce39da188c5a70b4a15442a482510fba1e4c3f0881d0fc61e9c3dd87db10163a5ca138ddf0a9a14946928ef101fa0bec17c831111ce059c0929421030e1abc2e5833f00e257c43bd8213016a0ba469583949d2f16f408c8d130509) (q (ReplayFast.packedGroup 6 0x1d9a713c697062d384e13d858f050537c6041807f05a137b629f9525085d36560cb84e29b2307e40f881d49ae317942c485709ad709ac1974d63844a030c1054d5d81fa126269fc5a704c1348651c8b9108962e62145c28b1b45347e29a80c7041518560fc86149a3708640b7492b84860eac2dd93be925324a449585709a33084c10e8219142933d65a48c37023e2bc2665c6250ae1322e17080b708aa54dc9f04615844a075430a80a126512cd63be9308965f02e42268619085d2ca604684d907f12c96041829e96331d343aa8732869f1e1c1a74aa789da4f82537c22329d2028c0508a21a65206024f2c1890361268610a81ae836308540d848e7866e0cd459a48a99fea11da2a7c0391ef10ade7c28fd51d69058e32982f8817b1dd410d94472ad100262de800902c60adc79f80bd1b29132e3308686893300e49ae8250817b002405e81631c7a00e40268f2b0b3e3b0215bc00902c63cac00481630a6214d42de82b7013e369c20093cd1e490ade00480bd02c638f402880391be20ac47604163817a0144297853502c6015426582b7005a153c2ba84991aa618d44558ccf19ee1e9c225806a8933013424c454f8996058c15b8597017a38642a78e4f1f2e29bc78786558dae57e22a7c2b700a208240fb930f01de153c2148f810a5e36cc7b780dd15321124825454f809a14bc29a8da9199a2a243c780dd08aa229c6c6857b0b89132e2de8d188933393c7358ece82c716f468c8e191ad2165ca3780431a5e3e4c7c08d711fde358205ece190016082429781f70a6a16f44b68119056e09cca139421017a058c6b48d671a9203d431e8aa7199e112c67b41638b7a25b40b38f111e1e08240fb8ebb01ea18f40718aa6817b08240fb8b25017a559407a8ecf161a0ba45104009801216f42658163115200242bc82b7007603fc1db883f0f7a1f9412884988997027c5f38d951ba2513c20e8dc482c7058c19988a9001201442bc804d0b7a25b415b803b01fe0edc41f88390f7a1ea43c98efd0b8e34bc35793eb2b5e153a24cc12b0a5e14c40d18fa91b1a06a472d4163801215e42de8163007a12646d0809f056e0edc41f87e528ba3aea24cc163007a15e42de8deb17ce0adc7a341638012002c0b18d8d04e636820b1c5bd013e0adc0b1804d0af216f404f8033076e20e43c985c70d5e0f2608c94272841058e028804d0af216f404f8033056e0edc41c87930b8e17143b9883f0f5220dc436878f115203fc337852511ce347c69d80551b5257dc1e496170c3205740b184992aa202e446488d50faa2284265865508d9239e139800a9153002402885791c3219bc02685bd1b7e027c01982b7076e20dc41f88390f1e1ea43c988a90b8e17143b98d6900aa57dc1e495692aa221f446448a98b7a027c01980510af20adc1db883f0f5200cc77e8d688013014400488a900760adc70c8d690af20edc41c8793107e1ea441b878f1ada3e22454c5790b7a25b45f38d951c7e3e9c72a803d04a222a46b4400980a2002447389a111ce002401d8579056e0edc41c8793009a171c35795f90af200ec15b83b7107e1f941288e62934315e429785330b7a3654731803d04a23d743f186af0f4e13040ad95f71af5239e00480510af2002c2de896d056e00ec1db883f0f5209ccade8d7b1dfa3c5a46ecc6b18e21d5e3ba956088c3333c67b844b153500260288579009a16f4004896d056e00ec1db88390f2617146a986371d9d002602880090af23c2c2308579076e20e43c98d531c9d002602885bd056e2f9c0048461806200f469d43e9839e04d2004c47f0af20e8c026853107d21d5c3c78461113e00241e4845b13411186299853108ba118462f47578a5e14c43ed82511aba396a1f4c5790bae177468d8e4904a222a46b0400b8b7a002c4b68be7013e364471f8e8507d2239c7498481200e3a1a1f4c5bd00162f9c04f8d9112da389c71f8e850af6279474988dd0ca2056c3ab8e7b07d239bca2a47579d2638fc74287570e9e14c47d9900729f639fc7438e8f0e6633d24f2c5bd001625b45f388e79bd60a0246ec5bd00162f9c4b6828102fa2bd2005c2b711ba002c73d857923b20adc028800b1cf616f41f48579076e20e43c9815b28421abcad0446382b639ba005c8e71d0a237415b80510a6214d469f8e81005a3e0473f84290016332c2ba84c51d1e2e74743400b80aa0e8c02685330a6214d421489e51992332c6d484631096210c00583eb0aa9239e15b811900a20814299875d0a6214d42de83af08b24f441988e811c32507c23b83110ace007419983fb1cfe10a46648c8b0d320514a2d849c91bb14cc29880ff01fa3a146fe8e7287d300ec01e896d1c4d0ade1f48e19163200e42bd82b700a214bc29988dd1e62355c24182511e6e1f8c47387a70dae37b4afb48dd9c3200e42bd852f0a66121c6b488dd04a21b5c3f184c10f4e4e0a1f4cb1900720adc028804d0a6614c429a8b291e8a12247988477283e03e400e864b0ace0fec79283e91aad2ca658c8039056e0464028804d0a6614c429a8491286211dca0f80f9003a192c2b383fb1f0a36041f4c57b04720e8c02a82510fb61e3c3c6889f07d236a258cc2b70b7a2c645948e3d092239a2594cb29165e12441398e92965f09cc73d4b2982320c4258ccb19056e014470c8f311caa3a142bc803b04e6) (ReplayFast.packedGroup 6 0x1f0c40b88cd02de557c35f8e23805a388aa6dc62d05b60b9c2cd94da80c318b43b1876107ae017400b8060a9b7297450c8a6b01b2298c09f86970ef2086c2248c5b0a82225440b88cd2abe1afc77c94cf8c6e4ac2a65c2e705ca2982a60c0d7296a0b6c17382e514c23c145f654b585ce0b942c783330ab2155c1a6834906a212ec25b8a61298218bc06394b4a9830b9417382db024318b409054b581e203d40e38cf5026a397ea6094b4824330d45788c3d184230e461b84490ef2086c09f869918b6150444a87c31102205c0b7849f0632048402a85ab1cbe01aa782c25504e61d6c78254c18c7a18ec8b854b5a2c218dc8af53ab8d2e04fc9d5549f8eea086c2a05495801a575206bc0d71735520e07880f50876089473b547381c61114520545b839a02aaa2ac1bd01492e0601f8b80a7e715642ab93f2a89f562c464406180c253449b682cca8231fbc424938a8fd709843f582eaa8071b5c2ce40d78ba6035c7aa53098ab60df477e9308a7bf02040de80aca64f174c7aa503d897a12ec1a94f55a07a3d548e3503d8c7618dc8dc41b1830e06c2809c0552c2d3fbeaaf958907253ef619b8ac89ec708cc2ac855727b24cba7b0c3650116534232bc365053d035e06b8b9a8c730e4c7b1882c8c2b08649ef40d7a80618542c785990e9a1d6c06b86e10c724ebc9e881f1045a18ec3ad91b1250a3fbc7b0463981ae1854a01858f0b321d6c3a686e10c764cec94240d78c2a500ca0880d70732095413980fba64e3ef206bc34106960d3413983330b1e166c06c80d720262b1c11d903d074215cc31c861714722e2c8d882170c5a2e4405c80fa81af0d2c5638333069a0d0406c857301ad038603983f681af18e430b8953129e28e45c591b101ae038431680fb1721176e2ff8b9e81f714b409f8697070a1afc47988d311921f1442f81ed102a22840b78b2f01f6389c2ed835b8cae16ac1ad8378a88f074409a54118c2a09cc12a94110d5e511aa25c0830599511e3ad9019171e0b7c7828b78a82318eca085309844a3ef2782d3091e09509ea348540a8230ccc06c8b8f06a22b1c10c93df09762e62a07cacb05d2285aa01c6150c6e2e6a9fdc5a70b894a461b880aaa3cb08849ef4f178432038c9ef84bb17bd185678b8b9b0b1e185494885990eb61d3437091e527a24cee06c8b8f05be0cec19b8b79158e0ee45c551e58b1e16643ad874d0dc24a4480c93af29c607c47b0832f04ca46c27b0c0d9158e0ce45c5463f844e02aa30acb9b0ab2155c31f861507324fca30ac63f01aa18547de822b044a163c82f827323ca014c2cc9307267615cc09a8f608c2b18fc06a858f20be09cc8f2805304aa1664983933b0aba15642b985570eaa1d843a693fb261218bc06386150e66585c2488f0122e14fee06a857306a2585c2488de722e13d867b0917091a30414098463f8b1e417c199861720320d341a080d90ee628e49fd80e30c7e23429fdcfa917153ef67de93f5840203b278bcf1717354fce9de932ea7e303147ae80f5164a0d840f8822b1e054fb68eb939b10694f7e3be94a910694f6ea08806aa6bb4ee496d4f179e2e4d729add35b01594f4611893aea6bb1d342cc858f0eb61b8431e935d01b14e0e5de937b85d229329aed2870d724bf29adc01d0102305a77ec2c70eaa1d843a6875b06ea0df40ca81c71dfa4dc278bcf1701e24d6a5c3c2e1170d4d6e31e8a39266343b406d9052a3632de41708a389e2f3c5c1a691b10732095413993278ab2155c993932fa97e18ba993c5591eba2c94041931586d602b28d8d0430c7a166458c91b1261b2e7c06c91938cea2e4a5c0c1cd170204c2782cf5d018a5374076835303e2089478283309e2f09cc31e859b2032464c06a8f168c2b0dd41be80a10c294c262ae85590ec23d740628b25010602b430ac1cd03a6071caa3932b0c2a0d4a8d8c59925f946865bc919385be2e3a825c20f299d3bf677e836896f72dec17082df147d2dee5bd82e9146d410e0e980aaa0332e3c1748a389feb055c7f7c265065d0ee613283b89f7b15642ab876305de03b468f80c50c5d3ea634b86be9f433e848d3840b23413e86203841d23613de6a1c85409ec31244b0b4f5d818a0b327acc8970c7f22dc31f4f558c7a46ea7a8c2c70c5d3d360628f4b844a03d27a3c4130836421278bd2b120a63be48ef4f15810602a2780c1cf0fd13bfe96292e90812440277ec10d060d3be60188e2380a63704711806a9de3194c07e82fa9dc708940764ed981fa058a6b7c053106e20fc41c93370f521e4c6b74ec7858e0a6a761c4891ef13ac62bc8f269d4714aca9a4e9b84364fd2620c2e718813a5e2bb8ef8851701ec1454e93807a3a5a264c76b099135662ba8d589d1f112ca93432780be0c9a6b8d1932ab1322e2d68d7093cb087c64544f189e22792745c03904a13a1e2bc94609aa715d46a94c4f817e313a742c18f29953a0610f94da8a7b149c29e4e6f8eea23ca6b5c2ad1cdd054e0a98d6a9c0700bc70143b982960ee25fec03d17f908a61149314936708544d948eb874223aa46cc23d11b1233e11c88ce906b1df441a4d138232344a73fc531264d002e0058e8a9cfb091c1228e7b86ea0df40ca83689cef010ca474e738b364fba2a7c4890a9d39be03a85df051d39ae26983f89cb7011474d4e51820a04e2715c5ad0b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x47fc2af8061049203842e9828506663d8c98c53318a121c4a996c50317a14c665cc844f23c935c62a088951122205c42b842f1ae22f1a8ffc55f01c24fcc5c7501d818e515a741c02f1d053f261e6862e9ad70cd45c54b7b8892552a53fd319218e42f420390be9443157c2ae8a2082d700bc7018055270d0386030824902d6174c070909f0ab2155c13f8285058e296414e83412bb10386030816b01c22e6a403c157065d038607082b1055e174c7e440e181c218b48d8425386e21a22070c5590aae18bc15d85d316f60e44124857304fe0b1c53f863704a61f6c3ef87f3100e35ac84e85df01c129fe2ac85570c5e0aec1c8857314fe51cc12787df100e4cc41754d71aabe2e8a6b5c2bb058e0bac6b580db20392dee124901905620abc2e98b7b1ae13f2687e8b7b8c7a43b2147cfc90fb5094e1278253005e3f72070cd6b11b20a3c07090e094ff00bc01a8fde85db2ec41748a4082d7018453f8b7b0ba61d34a718391049215cc2ab828504fe0ccc1a0834d04b247fc13882bb058e05ac15882a3202a29b4071920282d72b5c5258ba917c60bb410b955f027e201440c87dd0f8a093c017803902d52dee0308a7f0ba609242ab828504fe0d048ff8271265a0ac41518b7aa3ff1d8c3b0800d002e016c02f80a5044e4daa80ad01f058e40525bdc27f058e480c31e920a94ff29fc5bd8a590c5a018415182b10ba609243a6827f058e02ac82181c72406151c5484a7f96f601841738a590c5a0b9453c82a30562174c12485590eaa09fc16380ab2772410c0de91ff07ca139453f4b7b80c22e6c12485d304fe2dec996c2bb0c5a0b1c9ae9473265a480aa39c63d28e6417a9aec5590ae618ec31b9051240200bc12787db0fe623649dc92d8a65b156482992f9005e22343ed87f311b24d72072d32d01c9050e2d581428f7f2e841748a3a8e6f1efc39b8815063120d64198834a7e708c49f95403aaf201aa0ebc6df280506d60e99512836706cc0eb81b4ab7f00e4127426f8ec61d849959547041653440c8826f004d2f5625c8bd4ab6b077c0d753c38a0e26cc9e181b4ab670f8425c95afa88a017416655a3989a29b42258c709fc7568417391f49dfb0b941738a7a8c7f0b941738a8486b70a9c8bc40d783a60df2030c06101ae15642ab874d0eb60d6c31f93af27a207c41168e131dfa163c83f82c71d8e0a741b08017065a09c277ece130e9a1d6c14285990dc23f8c77e95a323ea099460355a385ce0b6cad0826514a1568606c8a19067229727f1c5590aae1d8c3ad82c71d8e0d847f1829cab2f532ca6d4efd9dfa431c15291f6ab270b9c5305487a1920acc94a4efd85660a9c84c463f8e9a1d6c0788a591c2618b413282c720fe166c2cc858f0dc20f84a2284b909624ff4a438a911df90d6e030874d06b64ebc9e8863ea3eb0364613833915f13bf694382a723e90d6e03080d70ba60a142cd8e1307c20d6c25c94450c5a10dca2b8a5994b20b9417382db14a50d6e142859b1c260f843ad874d0b321b842ad9487296a1d543a6862d04ca3bf4a2293fd0e6612c41ad5555a96a548e17282db17d9521e17282db26424ff41328beca6434c8494386372509460601f93dea0ff41fc8c054838432521a69fc0591a7d51560409454a64f0214054530995620b8c6614f479e8e46ac20a908c9a9f46ec159908880c3174c993806101ae353c13f51afa6121a0c1a94d4f8ab2155c3aa80f11a9e18bc8bdce0d018e03d4112822b046207bcac9859d07b2520a6a7c5592a4603c43aa80c5058e4ef407a955503de08ac11285732b2616741ec8e771a9e0a9c200917a9a9f471c8d991af0852353c9a68da8995332f42218ca8ab271b5c1b9931706d1563e0d08368ab13010c9ef557b9f4246cc8d584052385556602180aca64f018499380d6a3034604152908ca64f174c993855904fe548c60382c72aaa038c536544b8192512a3f3c5a71b821f9c2e25555a01e3ff61538ffca0ff0acc153907eaa4746ec78282b3058e38348444fef8eee08647f74a91952253061718ca9089632f2782d1bb054e45f207dc2190c710186a9194c12a46035c07d80611e0a52d2030c4b700c154de65891e519ed549e61f91e518e101867b1858f0b32166c19985590aae0f849d682732a4e018499755278eaa1d34112837d0e660d6e2748c3f27da31c2080c3330e9a185c4d78c3f01b226ac6388c4d29c60d04293821f0eea02e457c8c271d1e1504a938385027e1a5c44a8891102e1e64450955f1c4e04042f0835aaa4703ec2c7859b01ae155ca6d83992a6e09cca918c06aa6f536c1cc859b0b1e0f84199874d04e60954a718341069a54dc3168c06aa6f0ef42ae855b0ab2155c3b187610c5e3d8403084a90942082c05894432a6e55545558ab1144e2a6c53a8ab3043654d2aaac6172a4d54de1b8836d026a0c1408b55358d2e1322a93c0d918e231343ba821f0896549aa97c2e3197a32a4661821f0172112c3ba9527885e54942a04f6183f63d841664c07980e29b2a6dcc3f05c629b2a60c39927e5306665e82d7183152d661f82d717e9301e16c8bf494b3301c54182d714b103ee2c7859b0666035c3a682e705b609cc12a94b529820e64a71834101f6536c52885572a470f842588060a9b70b6c17394db14a153a652e8a1914d6036409f86972a961de410d8541112a) (ReplayFast.packedGroup 6 0x2b345648a1715a20e140a28697043e02e42a08e8f112a22441f1888111421e6424e84cd03061164569c4e715a553f63bc862d2baa543410d8541112a2334b1c94fd171558e610d87790a822254466950d0c4e18ac15d806106662e2c34b81e70d7a50444aa89510cde545c2b8550d86825434b1bc26511ad247625b80d90c5a5754357891cabab57545e2844d277a2922aeac44908aa4ef4520491d923a2e62a7fc7730436150444a8891119a215caea963929fb0ce44b9c1e729fe3ea248ec74d29c62b1c9de874d29c61dcc10d85411122215c44a88cd12e61d6cb1b862d0576247412c95d52c720ce4a7e8fa8ac730ccc5c88b2f29d1575651d8b2f174525ce24b82bb282224763ad96370e9a538c56387732ba9246e48d891d0ae125c64b889730ae125864af89610ae125ae4b4896b0ae158de1a08ff4977f13a42818b19177d545e34c81450eaa1d6c44088172a2d51a610d811f28d250dab1ac141017a55442449426ac6709141218f5cac6357645635517893a545c22c82f10cd958be32f868aaa0f1404a83816c91f723ec47b8570ac5b189cb10c0610c1d587eb108c0a9e0b587c78256298ede58a2b15c19703a910be37586750e1907660848e5a82871dd434b86bd11a6232444c885f102a15040ed81d9085e050c18c558bab16236ab14c5030a714d16043829c989f3a149a28c4eac4f139c0fc84aeac3f0ac4b0f5625823e2d02b11c21b027e4fcab10cc090cea300ab0fd203054646eab0ec67517e1586e11280acac1709741bc5601971e0cec56355f581fe1262998c8c1213d407e151901ea13f1dac33a93308fa3027408f87d0a0ff427c83f41b3823e06caa84d509136957b628a94b8abd7580435e554b8d2e562a3e8c6070a1e06cc3e88712a9f31dd42a054d181b2552c5c553f3a8d214ea461c15706610486a7c88c280c31d3409094e300c22be409093f329a153d60a2849ca9a3534417381210e9a538c0308a18a9a31d3409094e300c22b1aa25d44b29a101860308121170653d2af4c7312a2557965a7811f18b1576659d811f1725388e7119426a9eb5764af395d902420e4403085950b1216442b9862d29ea568cae98101050953d631682bb2bca576409080610b2a16242c895d329ea29ac1738b98a9eb03643b9815b29ea0b9c7f18a63089253a2a7acd2129ea5752af2d5d92bca579e8d88c07173546c68d88a5185b60b9c52855e580c2162409085950682099413e5183868a1b82847d183054a423aaecd3f302412d1e5a3811f184557565cc81e7171545e602a95a91b3b36740354101820229b284cd0eb0d7243ba841d17921060a8c84c5179855e0a948bc55d38e9a1d6c1a686e097074dcca894a5794ae0b9c1708b8294af295c16d8a48a82350440a155c7827e1dccaa595530c7a1f144698fa8ab830dc430855b3827e0b2aab0c23326e6151aa45ca2705c62c42a41c45b0939327e19d8335193d4dde9bb8170a613112410d93189ec70a1c3084f17866e3ea23e0c11f0f824f040d94cb383be4d823c8c7a30f211cde27284df03365052090d17b0c5a01842c985950b1209fcae0917b00c216542c4827f04ca1cdc09095c7191209641428333261232cc1718f171fde12f45134f17a2f618b409095c70e6e32cc171930900c216542c4827f04ca322416382590b26155c78b95b3144d3c5e1718aab0eee2a440f34cb382421cdcae3917b00c216542c4827f058e18b42c98cb307c212c4a224cb3950616542c4827f04ca322412c85930aae5304ad98bd4991329d41718c8699072ccc56095611661206e6478c9b0886206a5eaccc3162232f4589c77503cd206e6438b050c2a326a090c73705ca0b9c0908a6083cf086c40d41218e6e45ec03085950b1209fc132828503ce0d447b184b702411f263bc854082430aec19982e505ce0482165c20f0f9205ba0f3c73705ca45ec03085950b1209fc1658265050a0ccc316859303cd2c36282948a95ff09fcaea828483cf096430b80f11ec6515c07a8093041a08941f083bd15fe079c5898cbf19562d74659813f0ef211242a0811f28d1079e3b9869717aa2c2c55e8b0f161a140422481e70a812f563b9813f2abe23cc40c863d0f8a206c0b78b5b023e32ba57fcaff190232245aa8c8519061dcc280811f08924d840f08dec8e6f45ec03085950b1209fc1328259050a0cccae395d314962eec5d4821d17aa0d4456b813f1e2e520c39b817097ab292c5dd821d0b2a162413f826517520964142833317c61ddcaea8393105a205cab78bd4abab09941a955d3ab8e4062ae7c4bd281d572628884e4ab8f45ec030862d0b2a162413f85932b8216542c4827f05960994142945706a5079e6f6889503ce205c18c51ff97722b2c10d91feab830f8425b9444a3ff2b2c5dc8ba117622ef43bc8449103546be52c960aa2f7555480ad1a1173503865658ac505be2b5a030d1af0abe01848ff82a30562038406a82490ba609fc12c917b058e4054905802f00e21e8c3ee88c6a3fb3d8410551af8abe03848bd93bd0abe01848ff82b1049203842e9827f04b20a8c8bd9015005e0b1c9058265050a056c8d7859d2406167c2d283d923f955e62d28c28a2f7157c030824901c2174c13f82850ab2155c3aa862f22f603c2a39c05526d74f6c4da535d8d2e0ce435f53198ef23d642a051ff9736)) (q (ReplayFast.packedGroup 6 0x2f455a833315930b9c3168ac915a311245314ac985ce14dc15d94e8956b543405e94cb1523536c05e4a45950626f654891e492e7249419c89bc92e325c403096332812008400a80c501ea586c0784971817a01844b89409017a26c4173890092e326b417388fe92c7091412182472a6104863b784ff02412586395861292b7090c120827a8cdb11c4336491d843e112c2a0491b8ac6159c31748098a5a3a143778808906b083c41a839291af2e441f28b96906b20b441887c30f9e20d2401c13f0d2e57aa3e5c3af075632844b147c7840203d2387c443172102f605e8b9a84bb086ca7c943904b916fe2df94108d7f380c2d195a884bb1dd44b940bd817a46843a6825d0855170648d8bb084bb235c12e956d0e1d097646b870f046202f412e85630ace4cba12ec0bd04ba468218cc11f2bd5097606c880300c209741b8836b0d0e018418b87730c2e2e2c5cf8b8d0bb62e4c34b91930a1256147e5958a84bb0184387825d06321f243a6836d0ee64f4419988030c2e1a2caec8b190a222e2c59d8b8d172e0e1409f8697041e14a437787c6863301843438061062e056caec81350632464c5cf4319a2ea18ec8b1425d9006097406c8b990ee60dac1b886170a4e086c227854111222e2c5cf954b1719097606c880304ba2e6218bc5e50c1909763b9874d0e1e08c49e88333017a185c59d825d06da2e2c5c6813f0a0a1f2a12ecb3b06f60d545cf821b0a4e1dcc2838b8b16f2253c4a9947510b60e1409f8697112a224408d8817119a228418c83170d7e1b94373825d0b820de248dc2df16f923ee12182470655235e05e91a090b7083ca3a889511261f0c9e08835ab6a05ba386c6eb11b61c32404c8891161200e05e874d0e1e1efc8d047d3805e4e1c70147c98bca183a3dfc34127a11e663148cca8e1f02f48d846158ed619d435e40bd817a2e6a266c501023e14eca33816c877f055c1df8ca08783005401080ac817b02f425d80bd27b202f41e095cf0e9a10aea718ac687830f0480c80bd0c5a01843aa874d0eb654341ce8235174e0ccc06c87730856133431e854718fe2e2c7d488d31192221440a8e2705e219b422c9569148a11345e144cd873a0ccc5d38b8b172628e45c88697070a1dcc10b80b9172a13342dfc8cd2a2e19bcaa844cd8a5a1dcc3aa861710b6238445187d3085a060c26683e3172e13942888b9f0bb6427a215c6270c5625544a88570878312c405e43bf8cd60cc2176c26700c905161e08ca0817b02f45cc414384ca0cc47ae82ff164902f605e8143097e2b1a0a1c0bd077e10ac0a28143018a18b422494571599050e0a1875b267647920a1c75b00c218b43158627028a0bb406a877905762b2c5d88bbd05d62ed41dc880317424cdc307933b0c2e050c3379517177e225429c42edac6625844b8891b0ae211241dc895d12ae0cdc8f241458c4e18ac31680610eb64e0c176940f0c2a0ee43df869708921de40a282e904420cdc52287c9112a2334a8b866f0d7905161c284490ef2149c3aa8617147e2ed410f80b91d1e05143e483e3112a224444088a10f3212740c184cd08b2139c5db442b817a18b4215844909722b32215c3bf017a1d6c25c8acb15b2479419983371fea2b2205ec3bf017a10ac2df8ba70ef218b480c80c50e1e11245d88ba301ea0cd41128ab48e1f20246b58b8e8c2b23ec174895b12ba15c22dfc4b7017910ae132834903cf175414140bd8ef20efc31688d712d602f431e844917622f1c5d18fa9106a235205ec8d7077e25ac48e861504361f2444a88cd11ae2e9c1df896b0c5a0aec30b85bf04361f2444a88cd102e2204448877912d6509c29387bf08560e140f386971f52389c05e95512c6a127c45085c11a7e03f432887ed1166203c387867c8c2b185c15d862d077e235c24b842b018a25ac3bc8615089203d45d18225027e2ad659e9469178125aeb068e6c8c2b0efc30a891da3ca2ef230ac21b0f9222544668617057618b41df88d7092e16fc215d3830f7e0ce421545bf81aa18542df48f9827e571c0f38e231f5116fe0ad877905d62e848ff88032b8e3ea499b8dc08857086c3bc852727060bb43df869716f611241c2813f0f92079ca138895112208eca088053005a233442b88a1165e10ac0358fa90d7a193c2f088f90f4217042df889e91af09941df8061123a540c46b82c9203209ec9f780ec923b09941df86270eb640649f880f0901347945c747eba7de03c21e0c247075e19ac2b843bf8e9a538c313862b0c5a0184aea891d077e559411383c115aa25ac59f85d52ba62f2c3408135023e183472f43c1aaca089c0f7956d0e9a538c313862b0c5a01843aa86170ef20f04566891b142e2ad42ea95d30cde1a0432f8adb1d1e547c1f18ad2878354345d39565044e0834ab68541112a224c3e193c114722cec5c995d92a0d0efe5cc891d0c5a5754a86874d29c60e4415d86170a4e1de44048bd715b22f1c5d5814104360e1434c8541112a224444088171142127424f845907820efc5688a4d0fd64f44199956e95a3149c3aa861701723a3c3cc83e3099a060c2738bda90131de448e862d2baa54343a694e307220aec30b8ad101aa4f44175833310121e9c563821b174e316ca13802d00d6013c02a80531ae12b463bc891d0c5a5754a86874d29c60aec56894fd29fd2b4629387550c2e) (q (ReplayFast.packedGroup 6 0x3a2207dc77701f50b5e02f82d6978f08845e34bd5997a3fbc64d4bc7842a086c55e4bc3803a0c225dfc1f127e918be2ab862e9763454c8b0840722811f1e0f887c696b72c3c1078b5a975716b42da827e974732a42278445194d18be2ac862e85af1d8c3aa87610e9a0b5a5bec5ed07ed2dee61e8c7105be2fca5acc08100fe082a59fc7630ec20b1c16491fc96571d8c3b088f9268a4db24ded01f201d262e2f7829c90b70f8425c83d68237022c1054101820212f405e874d0202538c08d8a590eb60ee4316885b05c60b945588a75066e0b944de826e90b702f43a6810129c6046cac980bd0e9a0404a7194db0237040425e811a85af5074138411b82022cac05e811b05ae0b94080822b0e9a538c3ad8c191316263459f80bd05ca0b5c60d810117fe4074606833710b52d0e10a93c28237046c0808b2b818a515a08dcb2b0e9a046c0804b3f868e052c1968181021203d4078803f2ae92cf62d685b505052cae3a6810129c602f416d82bb2969216e22191e48237538c5f64101817a046c080880395ba0b6c57c435d83de53da0a1c5ed2771046e0a1811b06ba0dc405e810129690d7605e81012aaa200c1ae80d89007050c05e8101296a040408d874d10b60db447c93d106661efc03087c9028602f411995e50fd6151c83f84e90126309c09f904b169d046e05e8143020252d4401811b01b1200e3a688031656216a401c0d90e9a216c9e883330f7e050c4014b31aa9209c2597c03f015a2aae00e8132935f1ddc19d8aaa90b72cbc05e89af05b228620d8c5072ad6216c41282b30f9e06c24d7c101165e2b7242dd56b0f3f1e7cac245bf8a024fca1aec11b028604041ae8c710e9a4f441998371169e0b2c62c411b8236050c638411b823616fc0a1810110b526ae22194bc90b70e1c3a6835d169e0dac3df8c790eea086c29386171862309c3758697114222442819474823716fc0a18b2f03461d341bd835527a20ccc3ba821b0a4e0e1c30b89af135631e428387bf28ea216c61388951122046c34b813f102e233445086bd2abe389c37286e70ce6582a597c0bd0286040460347d1a2060a9c88845bf8202050c5fa435d980e02f2165c7750b7d050e05e82e505b604045f68143020246c405e874d0f7e0dc416d8b410e9a4f4419982db17d204fc04e835d17e1050e06c82cb017a0b6c08082e50e9a46c40a18c0b0ee6300cb0f87d116862cae119935f0a8d0b2e08080bd05b62fe403080bd062e0b6c3008101017a0184344961d17e20b2c1b588f9241a0a8c15291c927de440247cc5ef05350b2e09a962522e9050e08080bd2a4602f416d8bf30e9a46c49e88333017a0b9c16d87bf17d2113c47c4101817a0404165814316562c4459982e327b2289a595c1430596040405e82e505ce2c3c9ec8a1c9557047c285883495232214418435d823e142c825426f997a0b8c555414384de4f640a182cb152109be597814396564f64b168061165602f417282cb020232fc3168ca7018a09bc3138755195e180c0a1822501da4ee4af68cb909e60f940e992e4828732bcb1989dd2812189c3ad8b5b023e0274285835d028632121aec339027e412a137c35d165602f408082cb05ca4f646608601197e27741129633018a32bc07680a3014209bc64286970672232e30a933111952cae16594cb01790d761be82cb82020b2c1ae93d915ed0d761658af9059602f41738a188597036408082cb165631c41ae83710e9a31e41b58c310dd60e0c3b5862d189a14b430b950d14da309c10b80b90d2e04fc45281ed031e08a46354b2b96564f641658b2f820231c2595c2cb020202f45958c71073a0db4199950d186229b46138b4f2bca061c04b95b296570b2c0808c712a1a0e741998803984e2d3c63c8c590ed6200a56dc2b1055e41ea401c20f023e19d440142cba77a02f4a868fe30c5a185c165837106d61dcc1738a5d14c629c45328a5f0d2e14b4a2786148597543405e8fe315b60b9c515813f017a0b9c595836d14ca297c08f8187013a0b2a595c0bd05ce018418b8a710c0229c453281350d12047c33a917495b702f41738a5c95930b9c535497186720cec643425d80824d2a080c25d15f2040406c481baaba556a080cac904ba04044b885370c4e18b4030875b028603c48fa835327de0a1413d85bd04b239bc40d425d84ba0362569c2b10546447212ec0bd05ca09745648af0956b16f47d4425d956a1de405e82e5020203143168ac904ba18f42248c8106723ea407a88d3044a22645ac9437194909765648ab527fa02f41728ab51592097247cc21b29f22254466877911f116fea3481df0b7d09761a9825d18412b269de8100956b04044b886270eb6050e06280f501e207c40a145bf823e50fa080c0d90b7e04044b8862d017a1d543a686170eea2ad45648a27160a2c74171869716224ebc0f782271582025c48e8e8f0eae22541f18b311102139c22c847129ea2caa564cab50b7e040405e85370c5a3f8c61395a304b92ad62df80bd2a1a536a522c33904b916fe2df80bd1fc616fc56480bc8b7f02f4a8694ca820303645698ab5066625c429b862d017a04046448a450eea14dc31682bb0c2e0b8c10f94c117aa53e444a85bf2a5d04065698a6d15a62ad429b862d2b46087c1c88775066614dc31694f9112a233461386971f521af42bb810095a7) (ReplayFast.packedGroup 6 0x53f632e865b0ecd53e636a93ea902708743bb8813072d53de2cc868ca9e71bdc1b454e98dd213d4385547d817e51f2a6dc5330a6214d46238c4908b63112a65c69d0d3615c28d8c619089a191268dc2e9236120b60a086950eee0e5c41687c31102233468d956909121af2a5ec779297953163bf8732a9830f34aa154bd843e11542a0539786764e5a038c73103a901be038800100dd52ee2c1888f0ca63ba2a5ac5b70ecd064e097812d071e510c1058193099d0b5612182d4872b08741ca48018a5a0e1c310880105851ee60a58180824b00e412887b90249406680c8b9aa607197c23a4efda456491c246912294f729ec77e82e905c62f3253dd30314f552be55882e317c54c0e54d82e514853bf65d98efd1961330e98192c2977b2ef431f8cc2a957500491792590922449aa54c48d2459529e2ab9604a9131134a535481a45e493c2439126a8cf179c30651538442454a004c0091b9551662c3848701fe5692417cc59186e29944178c44a6d7015431b857526d533163bc876f19894dbe2488f2c8a9f16142a74327821a0c9a8bbc4eb26dd41fe83f91769ea317bc7a852738b0e49ca8d6c1cf23594a962fb92a499731dd465c4a2d842e28b25ffc77317fd514e37a95c8877f1aac1df4ec78bde3b1aa27c6f52bd9201e3558806a8931134a5748618a5a21821bcc23f06f142fe20d8401217d4fd6912921b0842428a9dad3b521c7438c209841b0802432a9e2d3c527ea104c20d90bca7eb4304210926aa78b4a1c9388415218d4aa631683ad28922df28f9c40124d1468620883ff245145de8bb91a123e60aa4859520ba78a4fd487682a92375471e2f683f2a1fb471c90590fca1c7438c20184152551438e86983fd21c5512600f9408a87f1624307542f8eaa1d6c25781f909c5504620290dca70713e42828cf0a19f12248675303a606121c8b951a5a34a4e0c88951a5890a1244886467f8b0600ec24894530cfd464e8d29193285d500e20c841f24555006a00912d09164482a00c48f091a48ca9fad3c524054fce5df832ea7e31cdc6fb801d282a512282cc77920b13d663bc8f590a7d3d462da8f50a78b4f1415594c4a78b4224156917ca38b15ec02a933a906b047c41a51a1a2ee0aac8f945bf842a047c2df4c658942045a57dcafb18ca46828dfc5930f91443e8df910f091247129e1cbcd179611245e0513d857a3be2796cf2d0b0e00f4a405135a25e44f42429134a74703fc24391d8a73b12149d253878b0a4972945c57b260d412682383fd08264122939c57f0af2471a8d9c3fd082646ca936c57b0b02161c960505780624e92820d3a30b0a161c9195039a0721244243928aa07349cc244926c9fe7016411d807d27893fae81c8feb1fe612147fd5039a07212442439056a07341042449038a707121c8e051ad807e32228d2d42f09121244916437780220dda884c6510cf9405e8d29109091246b27ffd02b1ffe0aac80b536da4960aac8f7534b8c4a4ea46014b01866e2c02905c2a92415262e163898aa67700bca015331807612449d251cd80aa014c8e64d718cd635c2997c58104a14a962bf93d4a41b08545814d4f9a9e0ac49064c8f8886323a906d0ed055e353a8ffd18f056a42aa8f6d07f017947ae20084132451462e8f582ab23113ef68c582ab23d92d6e301924a96af2d5c5ad4acb92d62b2a640c21529e522f63bd860311792f1e19c8c8095b325ac7de8ad89587431c201927e95772aec5614b038ef22c0a5adcbc716b547f6089847695770cec55d4c9d8026007c0564b03889e180ca4448e791ce327419d8b02926b248c49a5165a2ca12148a251b18ef60e5a858c505215d25ce85886b92169248e491833b12e546863bd8644a3274e748925153a9524e5a82fc7792911416682c853aa097083ca58501f84421df4a5548bd8c8a22f441983948c831dec3208c6515f53fd67e484c088fb139423e449b8d2a126a5abcbc70432084c55f4ac396ae0cd45614c9d91ce32724e4c44f2a7524d64e489349f9316cc7e4409183f208040489328961b087c5864ef38cea13fca9048eda8024a944768423083e4aa2586c09916193a2662182dd17f120ae02c82628c931434324479f8f3e20aa73ac513297132e63bb8cb8901313cc4044e6f850a0c8413f4e6d8c7a18ec9834e27923618bc3454813902655425d5c27f17560b5a516c219041e28b2711d41123cd2a1e10f94f894b7296c543476391821c2a16bc7630ec20b5ca2c827081cb039429f41458c4a0f340a24d71822a11ea65bc5110e6529de06c8a6106762862514ca6101b20cdc52e46398d2e0cdc31c4a1b9452286c19d833914e528a65428a29066a29da60ac899123930160f7854695671ddc3b98a8294fb39d417482e117d9296e52d82df156529566028a7d14a9301660282e105ba32da602cc0505d2305253eca7d05be2a8a6b5cef300d934fe009801f014d332e9d781f1065d330631e8e6e997b1d543ad962695772af419b8aba924725cc19b892299731dac66049c993c20cd44e44ca98b22182a64fc77b0725326e3bb83929913042c0994c5b8b260f8260dc5ff260930662d983d6981b17fca5d4c0b981618f431b90529817414431d905e9807031c21d4bff8eea1ddc65e4be9888a2d8231cc7770c710196061806497b701549ab4b05960a0cdc5884bd7993e)))) (q (q (ReplayFast.packedGroup 6 0x21a621e83d90092104c79a8417009110f60248413087a3e7c024843d049a219e20b841b28de010c6e1443d8092104c12688671e3a106c21e4867809218d42008d7f082615dc126852d0a4e0e8c2d295cd108e21143c7884310e6219c45384570b86106c06a8869087a3cbc7918da5010a3aaa434c577087a3c8c6d284d32b9635c47c185d71dd619c411f8554887b4c3c830886a834f01040524049834e012421e48638bd215c2024c24d1afe0124a37906129f63fb401483d910d621a4244848f10c521ae6968dab1b16168c6b9486387b20934a37800f29f6418443148698a5634d46fc80dd22f1218e4358d052b9a517442587e51a7101261268d7f10c651bc007804300920f644348f4310d61694ae6884b0f1e1f944538d051a7a34e66b98d469a0b362c7298e59080658d4723486b9eae36ac7a984032c6a3d22434c87710de1f9442195cd1dc235cc7204863849a51bc02180490832362c6968e211ae51f7e20c8dce887b069c1269061261e398471d8dcf01ba35e20d3c1a7082a069c21e8d7f0aee1f7c427cfab006235e23efc7df07fa3df23efc41107c63e947da8f6509a6159ca118fc71c3510f6126841107fa4e7c9b98f70834f093479e843d1b4a100c20c8f23034e3cd221ec24d087a1f7c30743ed8a5a14a403e85e307d91f7e29685290a4e175c2f485eb1e463a7c03e83ed109e210c43295cd1e3a1f7c05580d51ccd1f7e3ef944f0c211f7e29685290a56149c67f83cd19b910f61268d7f0a5a14a4295860f0bae15842f385e50bd217ac7918e9f00fa0fb442788432b9a3c7421e82871cea3e0c25884bb1a0a19d4681443d8156552421e859f89620f5a2b9c5610c1d09362cf859b0ae621ac749824d0fbe38b42b9859b1d2609344318d731d2618d42008dd5008614b429387db0fc61e3c43495cd08ae035469c83d91e9134e60428e9890c7105c76b47df8b3e21ac2b9859b1d26351c126c6350a5a149c1268d3901c6218c22b424d8c6a0ac43ef824d0fb61e3cae68ee187b2356a3efc52d0a4e038c3ef8e029d27164c2cd852d0a4e3984770863d1d2635e27afc01902653b7608481369c7714ac1ec8d791ebe00bc8bc4dd58b26166c6ea8e610836362a431c8630f1e57341ec8e409bab164c6ea8dcf1a5a00bc9978e218fb61e3cae683d91b5537562c9945d08363b82435c59f0b1a21ac6e4858d0b26106c7e0486b8b3e16342c98fc110d6105c0e98fb090d7167c021859b0b1a39742c98fc10ab235fc29685290a56149c76e863b0562375405380d508ae218c435886d0fca233c70b841708023ec47bb95cb27723e8c80e865108de03e40994dd5810a10047bb459f8ab235fc29685270b3e38ec9b98f3d083610046d28f23010a572c9dc93a91e5e1364710886f10ca51ec6ea8456a8bb14b4293863d28ba037c3ef548581c63afa733ce6708ad3aae0e98f43014e1224755547b81aa410a71dc59f1c763ce42c48f3d1f3f105c79a4eab807e37ca71dc59f1e6a105c79e85951c763afc29685270c7a3554749c0e308ae21ac3f28d729ccf18f475f45a38b4657322cfcd7f1cce51ec2cf488d88263ed22cfc59f082610447da459f8ab615642b98595082a10441fe8e591ee2370c01e93b91f563e7c446959d1c221244749859f1dad223601e8f572a865734a9e884b1d561f944468ed6a8f71054a3d8d7f0ae652147d58031082634e42ca8d78a90b51eca4285592ba2165472995cb07fa391aae8c4e90ab2104c1fe8f64a90b362c2ca84131b9d51ee73385bd04924dcc2ce4d27807e14940538b85010a01fc04081331a4e52127e5c1cf29a93f1e2488f829f77134c1fe8f769ccf35fc2098e669f0714a4295852719ce12c46784e678ae6399c01e8fab08223e0a7d5c4851f55399e7338fc10b2a39727c1c41507fa3e0a7d5c3b728f63d0a7c1c5591eca16246e48fb11eee572c7d14f659f6a373c7be95cb1f493d0e294852b0ca2119a733c5890b1e3982710c6511a46157c2ae85290a5611bc07c80ff1be600fc0e78027014e04cc0a4817b1a3d375631d8ebe9aff574471085290a5635fc7a1803b082a104420983fd1baa3eec7e58f830bd2572c7d580ff090e11a4439883b076e161cade8e669aff0f7c6bf8fc707b258747b2884b2bda01543d4946f00863754b02c0dd2c0957b62b9859b0b26399caf68fcaac6b17a473555cd8a5a14acae6562d90961ea419f5627a8f614a429580ff08d1587629583d91afe56a47b2561b8f1e56a2b06c05507895746ae8960d1f055746ae88f430802586ab06d61d2c1a3752b0fc7e51c055876ae88f430836586ab06d5d11e860214b0681cf1f76105cb0dcfed1f955836ae88f43008e02b2ae8c41508220ff46ea8fbb2ba23e0a3efc45710ce1f7ab05c65905f15816015806aabdb212c3c787e5114e380c30189b4abd71de429f55d588aa113462555d391f2357c9a155cf8a22544aae4c231297d571e34086830f31352e0478d4aab6b1a7c37055b38e9a10fa847d08f055e0a8c85055938026007c0545311a62209c2ac5c5690aba184aab5d54b1472556e04e8a2aaa97026404d8b3aaa630d9ca9654ffa9fe0b3aa97c6650609548e2ad86acaa4326e4a8f899ea2af45b48a4840522ad547e33a80d88ccf4cfca8383f68cc7199c3318766aa2f37dc99f950781920b42a7fc0c9053d) (ReplayFast.packedGroup 6 0x218e3a1825b0e76012433781c907861af446a88330a4a07742958397109e151cac081f303ea4d0c21f83cf14aa53f4a15947e909f12b41e181c90a5214ac2888d0108a6531c54f47df866e238446686148d4f106c20a8f3c89b7197432f8d9487870f0c256c25b086f1abc34480488787072429485270a5633fc37a80490e5e1cb41e186490b2e51c4219c86707ab1f7c7da43c38e6e197c427425b8392096c295852718c1096e0e48049097a14a429584bb1a062cb41148b710a16047c12d85110a8e38440f78fbf0275096e2958b71165a19bc3a081e503ba1cec2868d0a83f31bd4288876703ea151a0e4c25b096207240fc83d5094607e40e483d5086610e41f783ad0d4e1a7c1038525009253f40638527097210dc34285711cfe2444497894b07e234fc1e144378092165c2c583e088671d4c256843287ab081c10085250ece0f3425784db087107e63ad81c9040210dc25780490cbe0ebc21a80c70962149c26c89f6839312dc431825b07aa01241e6843b087e07242af856f0d1507261d6804903f2072432f84d30f3219dc2cb864883f31bd402481f9094a1cbc2714863809212dc34446fd8abe15bc34246498dfa223479a450d8a1a542c32446fd8822105c79e43d58c520f5421f4677875a164443144d9809216442cb84d91efa0ff479e44d98802104c791419b8336009a219c1fb0866139a1e1c11f01323612024c5290a4e0f0c0248c68849b10e421d875b02e30804257404982e201246bf86fd049a136421c843b0eaa07ec273424d8dfa05c433b843902e21bf433b8c03075e0f0c126852710d611c44fbc7991416114c488486b8a56149c4358d068cef19dc0248d7f07ba0f6479c848b1f763ec2435c52b0a4e300c2298aa090d31bd4273484f89be13843aa950e8f9b0684a7246fd8786149c2968c4a8cef0f0c0b8824d0dfa14b42948527199a27dc67889f9079a19dc65e84710f311bf61e1852b0a4e33a21e1c4b10a5214ac1e18c5e8df31e0437e43c382e20f0c37c87cd1e4610447b847cd87fa0ffc79a46f982e201241268868878712f42588171009209346bf83c30a221f3437c884f10d34c3c1ef8dc908063dda427c1710092093479c8f2307ba100421c83171e791f366bf83c302e214ac42783d90f99213e6018a95108f114c67547cd809235fc1ee84d91f763ce237ec511180a514a37cc411090a10541fe84911ee236c46ff91ad1ed919de21c934309420f540fd84e708af1be437e857082e305c40248457049a19dc208841707be4e7c79e467787be05c479a84131f6a17a4126860e88af09347d8841108323ce4a388dc8887b14ac293852d097633521e2c0c7087d0f0e296852b0a4e335425d85111992336433a8cda82e335fc126804902e2134c22b83df07863cbc20993a11f490f0e6bf804902e2134c26c824d08ae0f7c294852b0ca20f141e1884b108e1ea44398f4308de121400180071aaa521403543c59e3a10f46ad43c38a5a14ac1e183c50a92000402a8fab1aa9115e7d184d91eb614b429583e11aea115c02a8f432bc60f1226cc3d907ba35d479c8fa3087b00c4218c5831f5505c60b8828d8a5214ac62f417182e2096e2948527096231a20e4c75b086212ba0b8c4b11afe05c426981c909221214705825b082a36f212dc1cf097204d20e4c24d009207240b88413082a0a3412d860f1f810a3668e828d1a51096e12681c902e2104c269825b0c1e3e9212dc3ad039205c46bf84150826135c12d8dcf087a074c291443d89a639fc2c18fab097200c401d81351a69096e6bf8f4310da22fc328824d0a4e27dc12d85830a4a182c38187250cee1d9c7d586af020200c46a34171896205c21f8c013004604ca1ddc00f155505c626983bb1afe093402484d302e2115c0e483ad07e210f222bd47707be3e8c2448e16887b0f34024824d1afe14b4294852b1e723cbc78e8651091235546f98055078a212c42387a910e611bc0818eeb048e096c2578151007e58146d243bb83920eb4024824d0a5a149c1fb93b913da337c007845307762a3c79c83dd04b62efc257417189a612c40b8425b8b5e1a8c2b84171896e14b42938ccd009209346bf81dd03d21cec67c84b9079a2c8c6509543192a3044479935d0672096c46987c502e210f4987906107be39746e4858501ba4cea21ec52b1e5e3c747a195e3271507262f885e90bda072426983ef087a12c42968527199910f621e841b09d212c425b80491afe14b429281e503ba07a439d852719c219d46718e7f16c212e458d811f29621f343e188cd02de4d7419d8c8d194e0e3435587830ecd10f60248d7f1f823e941ef8f3d0b06213a0e4c5e9039201247e083df1e7a35fc25885290a4e33c428d84150922373c0e78e1a8393072425885290a4e180c5ec41c9896214a42938d0c809335fc29280490c6a104c21e886910d6348c200841b1e46369404288651e5e115c68284a7039217c42f687670a860f34296852719bd07262548d230a4a4ee49d4843309b2082c0e480aa9a0b3c8c04288651e5e34149d4852b0a4e341c29585450a26349c6f9848919d53416296852b0a4e158468283ef07ae335428994949a0b14a42958d0090cb12842698e6b0ace11d222bc4130c6a035429685271a0a21bc43284569a0b1944294852b1e8611bc24480f92b7237ca435c3d90879)) (q (ReplayFast.packedGroup 6 0x467415892868c7f2ef4a57863f26f52c8ea8c933e811b0e3c064808d04152c8639794f69637104c20092a695f717ac57d4b17818e03041fb4b0d9be202b257dd43d0536021c1694ad98b0e3c2a565c14126ee55fa461c0c505a5220e2f58b24885b1a540a0844d0c3202e4216888309390be632982f8909f1aac46147d789a635c23cbc22d0f71119694a884f2191117e02a83a70f1e1e3423295a880eb01542d283a7005615d411e80750bbe15543eb88430f2e117cad443cf80560f3a26bc5f109ae0fe2555cd4b28fe0fd2130c2bd04c12a86b0387e2953f1e3c6d44a9589a611ea547c26505a5295614c80cb2ba528c61c583891b1d282e269958c93ef14cc63649d989461ab2445c13529552176174844d15f5134604e835683b70f94377818f1d0a134444581db10ba10b24ebc5950509252e0828137027205d4a31492f97ae2cda3eac385027e1f5243dc87b1666111458d487b88863dea24ad475092a21ec449488d8172522229fc4ed07ca134629f94a309a121ae203934690cf114458648638af2585a427c2ad23f1046e14c80870235211e170882d8c361de4a5e84551d5d1e163bc94bd08aa31023a1d03922691d0631283c48cb7196c88090d5082643ba37cc3a92b164ed2353c419082e434a33bc1032c15196e32d841508424bf232dd2c508364aca324c219105916de2e685d10ae10a2e1458d888867104c2194437886e2b2a292c57f0af2160c983450d882a10848dd44db8ad6157c30542d5848a0b52259c6a1065909866c18260887b12cc79d8ebd087a0acc1538e4b1b4510f675e84b31e7610f41c5940d1ce23c842078da289b3024ca6e44cb866a2b5a259cebd1c4a3a7425982a300e238e2259cebd1c4a10f621e84ac80e30e2c0fa81fd071234dc1ba83732b7a01c2256c38f16f110f603382bd1d3910de1c88ad888670ec44788415082243e21f7c219043a289217cc5a7061e171c45393371016098c00382f887870fbc1e18f3687df3e341f78fb31a62371420d8fb687df3dcc1f78fb708023e321f7d4fb1f1a100c6e243d5847a01d43c643cf81b64daa1e1c535078614c46cc93cd1ee50f0e6e283c31ee6100c7c643c39a623edc2108f811e6d0c662c28dad22110bce01f8d32851f03fc244865108d90a362bd8e0317ee364a0fcc28f049d07a627a88ee83cb222443f41c9871e18ac3b3419f842a5272024c52d00920724294819f0a5612c46694049851a067c02481e5050e1a220f2c1f9033e072402481e50f021bd42a381ef09c6197c0f4864909624fc20f4c65f0b2e51bc00884b1282907960cf81c9009219bc3a0852d03ca077439d852b03d10a360cf81c9096610f20fcc19f0392012433787410a5a07940ee873b0a56144c28881e9896212f466d8b5f1992143458b413b8a2204ea0cfc1c90a5a149c2958cd5096e14ac293852d039233540fc8b61051a01243a181dd03d21cec6708ccd05e619bc33084b916360f3c18c419b833e066a179c52b0a4e14b466a84b70d1507e61e1852d0a4e07242948cdd05e6145467184e9051a14ac66a80490cde1d0c3a0873b096e12e43428ce109962c6c2b3865d0cbe37349dc81f90e16238446686bd079f0ccc19c9369191907e620d81f88787072429685290a4e33741798515051a14ac66a804928de003c25b86850ace197432f83f71b990bce1e1828d261e01241e1852d0a4e07242948cdd051a10cc26d819713de27b417943c38092072429685290a4e337426d8197051a27bc4f6864905e70bcc2b0872d19510bce22b867709c90a3626c80490b22165c2ac81c927720a3402485910b2e1a9a146cdcf03f3104c6d241c98092072436781f90e421a220b8c171098107e614681c9009254440fc86490b221c7cacf41f983920a34a8881f90092165ca3888670d0a1c7c1ea428d8a52149c634828d03921e0421b428d83920a34294852b0a4e33fc3c28d02851b12c40e480490a52149c3678d0e83f307243a6874b009219bc330865f03f20a343c2878902e21d2c3a1852903ba1cec2958cb51a060bcc2958529196a0ccc2db833729b23262146c52703f214a40e4874b0e9a012432f852b02e233fa0fcc28d03921d243a680490cbe07e4abb8d9509c607bc0fd843f03ba1cec295852707b219242fb871f079a03d46748d0916da328c550850b2a510a360e4804904b71e143c0868883f3072402487210d9e1a220b8c3cd02e210fa0e4c1f90392149c62b41f9896207e427481c9009219bc3a187410a521cec2958ce70a2233bc67585ff08a61c2c54a88e1097a12ec4668b2119da1af419d95c9195907e62589581039207e42958a9483f307242958846839314a429581c9078612b414381f916d61444ac08a3108a62dba0fcc1c904b60f0c024866f03f21d5442785472a2607bc11783cf2a36138c32f941500461e642cb828c879f1d0c29481dd03d21cec29585b706322c9a0fcc4ad00921cbc0fc81c904b60f0c25680490a4a151ca8981ef03e607d41179343087e53f41d683cf07b20a342db86f507de138c2b88023282916de294852b196a0cec593428d8092164432441f9895a0f0c02481f90b2e164414685110c910a360e4828c83f312b41e1804903f21cbca8941f9895a0f0c0e480490a5214942958863196a27644eb85110df207e41f785470cb615c40f985b7087d) (q (ReplayFast.packedGroup 6 0x5405680f0872701d44dc41af834601d40108015014e1be203ac075075e39fc1e081af00ea0bbc3d641af80ea0ebc73f81af127508be3c8806c835f01d442f80d913be01d43d6818310be26a4433890080eb269403a8781004200541d583ad050e13642a3958103e608bc053843b035e25144a188f509e60f9422392d6835f544c27c81af1216279c04c844721d106be4cd84f901b215b42ae85690aca06bc1c989290cd2249a1c9c777067620d20d7c99b042603643bb818f07560ebc65084b5126a0e4c41887cf104e06bc742811f124d12ae25586ac8a7f0eac1d686170c3210e44a144d980ea0a1c1d483ad07820b02220d0cd19de439a160c7312769076e22d94f481d30ea41d583e080eb136406c83ab075e076c4c08ce300ea27ec5068a07131a245c8bb8527031e02dc228821f14022a1c650889d138e1f5425c893280eb076c4c08ce313c20e0c06c80750a521bbc074890d13f226244ed89130e8e22c427980b705c2114c3d788b711121914a6188ef081e27fc07384b9042e24c2074c18f0dde14a467189e1070603641d583ad09da113c29c889d113203a445286170c3611044c188fd016245dc10f897d130a1f5425c891e81d31a5434b897d0f3a240a03ac38301b20ea41d583ad075e27d450289871012243c27e8527089e14e405b82e1108e186c10f89e51122225c82c87fb11421ebc207842105821bb4074929700ea4a8a0edc9e1075214fc15c873f0c3211140ed89f5140a261c48784fd05c2087c74789e520b2024c45c453f93c214fc0ed89f5140a281c48784fd088614e411082e91d1e225c82c87af1a0113664f08869130218844b382b9018a14fc0ed89f5140a252427e84430442061c88b94f109b224b24b3c9e10e7e18640ed8a051292067c4b3473f941a281c4c684431339188643489810e7e277430c8621131927764f081db13ea2814503898709fa0dc44cd82df285920261d583af0d2a1a5c4ee473f857221a44c089e10a7e076c5028a0704421cfc58189668e7f281c15c82e512cd076e39f84ed0886076a39fc38301b2243440489f88a7f1cfc30c8a0d140e0884221818f0a7d26064f0838301b2279c4f789f313d6149c8bb844f09d61bbc4df85390d2e225444c88a5119a186c4c082b9066e3c5c3198b3489bf0eb41d784e71bc2137a680c40f2ae133fe9a68d9299df12148774669875a0ebc3344ceda5fe4af4242930499cf086ca134cdf8af23a1c2d2940699bb1e0c9e849cb87560ebc34a89ca9407420c5014c4fa3d2461c15592248f0b087c3c24a03a3d2461c15490a293fb0314547490d87560ebc34a869712191be61d686f893d30f049da49bf87560ebc4df8ca113d1240e1d583af1205272e34b89ca92fb0eac1d7897d1942261249ec3ab075e1a5434b893c93bb27f465089c28ec71d8c449485d8c3221724edc6190c3627bc6718988901b02644f2435785c6025c1ab41ff83fe1d9a33bc30f0cee203499e882a88df14ac294846e905716ac41549cb93963284501499d89da313a434c3ab075a300a3d6c3ad075e21a215cc2b90f5a266c1e0939290bf144449242b98f5a266c112856d0aba00842b483710572337c1b59565053e1a1ca5289dd020254844ed47ad8f5a217c49d89011362338c4ce844d0aba15a41b889b912aa18341738601249531b60f98e0094270c2450749d5844e559242fc85f13a9283e1168343029631b419649e38686052c9b249d592aa24040d18021002a02942ae85690c1a025c4d882e7216618044dc485f8f5a217c0d18021002a02942ae80210ad200541b68731053e4cd483f8954921b271465089fe9207240c650890c90bf1eb44ea885e93c3277c50787791425277e3b98775141927762ae856907520eb40e6860d11d927561b889d493b70ea41d683af2956490c92c9253098a27d24eac55d004215a400a80a90c2633724aed2f5255a250620392d690bf008400a80a710bd24f649e8ca1128d24961d683af0349241e30c905e90bf0ea41d688ed0aba15a430747b1a1f6417406d92588f5b277c48387ad05ce25723d6c9dd19c627544ef8619120e11341d483ad13c21eb449287b1117619142ff89e32452217c28b886a90bf241c01083a9002a2504053809921491ec622680b90f62217c07394b701320f944ed89408f5b113405c87ad19ce039c492c217097a24924edc9db19d7144c66f4ce7889a02e42048421296e4d3c8d847ad8c321eb43d88857117652dc203864493c31dcc25d89e093bb241c67189d513be11341d483ad13ba1de4a2485f7276d307604c8c1c99c718b41d583ad01a2110266fc1972a35282628484f3141133761d483ad11d9336e068935099b3088caa34cd5844658aa38cc7250e321d9a669c66308f532f63a593d0833f061c282809d033d32d68b1848725e12d96276850509fa2d92632c30518c932b638d8610995317cc1b382a0993f34ac64f4ca38bca179c3b34c99827e0ce4aa94c95859e0db457d4c6d8e964eba62fd4090ae217ac1684c41abca2be2613d3d7044a082c07980a1265530162f285eb29492ef6a8c8b7d17792fdea98839b0ecd2efe203927a977b4cfc1674b71984e2be419a8c3e96df197c23d4b6da4da49cc8d5857523512dae34086830ae12d860f982d096bf31c42288a6c965b2cb431e94ce965b4abc31d92c0964f) (ReplayFast.packedGroup 6 0x62a1a1c3430f2d20d62bd8e8a87df08841f7480f843a346a404c77d19891ff604195308093012470247ed80923b323efc0491e511f2e0248d648f6701247c847ad80923e2a3cec0491de91e460248f0c8e8f0124753473f8092393239ac0491b6d1c4e0248f948e2301247b4470d80923e1a37cc0491f311bbe0248f4e8ddb005415d82c128851b9e1c293aa8dcb25c45ea44cd841e133234cc3b1209119a69a583c48c430e4455d460b8bde2caa07dc33b01f50516314814483631dbc0d845e38c324c222dac3851d4515b6285938285af16d416b4569866a3fba2b2c7771e2d1576a3f95ae8aab4db48c742898582264c14489508a7f063c3fe4517818e4d0a268c9ad089e269a16ac4530136180c3d942c3a9424f2416142c192f20b0428b963309a20b5422589148a2f25e4ac3875b12c626444bc82c10a2e265cac3824504860b340f9874d04824ebca719565066626b449080d90ef2527c44a827f119a2ad228bc2c10482090c8f2833304f50b5616a89f085830b044d344dfa9e60dca26cc40b08464372268c2c112f20b5426c84d112211366160897905aa115422689ec89a3112448444b5843a217216ac0d10c5a0b520f2c1e511dd0f0634c83c0858325e4b198243048a561c3a682cd03e615bc2af92a9096a151c69f80b10c2e0904009946f0582144426d907f21c625bc49b88f7017a4e9c4ba42c18026157ca3789792c66090c12295870e9a0b340f9856f255212d42a38d3f0582148225ac74d0abe004c143854709b651bc0e993b4885f15ac2af860f04820914ac9907e873f06841cf43e7802a08ac09784cf2aea028407743c78e261cd438842f796463d720c5c2fd06d105a63ba8fa882c3194c2d5858300620e84029823b061e20ac3f787ed267a21243d3880f0aaa0f1cafb806b02c60bdc30e83e7088e02e40b48161031621821dac6c30d9e1d9a1d9c1cf010a53521d7c5a70af6171a1d6cc5708aa29921d5c03b1f390ea61d491a1247e0ff491743a9a476491c202922a873f091c122870106d1039610a850508a20264072439389ce138437a8522870742a4914842124810ae62298445143d09362c183b683b71df48a940e98d32076a00ac0150baa03a20f4c2dd28f901d63b79474804b1b9c37285548043116c00dc49d03be51e200ac9b1133e006c01081e9004a005449289cf09e60ae4396839e804b07a4010899f003603642b6855d0d0a562c03a89d2802b13a40f48021133e006c06c83a9075e1cbc8c983ab002a0dc428b838313362744126833726fd0056012801507250eae08c80d90ee6006c1d7885f1cfe1eb44e8893f030607bc0fd844f26c2024c04c80ed120907a601081e907560ebc1d687cd133e15b42ae83a90d0a14848c981cf0df10eae1d783ad0f9a267c2b6855d03d21a14504839f87520ebc92c924f090a48ba1c9c51b097a04ca1c1c99f07520eb41d781cf134a116c916923d081242b215cc3a9075a0a8692b886b247d01d633a85ff24b900864cf80d90ada15741d483ad004201d4342958b139619d42ff92e90c164b1203ac0d90042006c34a869700ea255c00d80750f9509361d583af139a32844dd4021803600844aa807585ca0b6c15c899b06da25fa010c02101b21dcc4cf856d0aba0eb41d786852b1601d43e68a090a320934508844f0a72225446682a10c6e548435d42a187520ebc676424d8cea306a03ac56d0aba1a1406c8773133e006c1d483ad13a2274c28186750bfe4ba4962930500ea146437184de80430934ac586f90042266c17482df0ada1574342899f01b20ea41d682a10cea17fc97492c507fa4bf2150c98f27b22462010c99f003603640108015073a0ccc150931513a50a862ff88ca849b006c0f4824d057225fc16d8958849b006c17482df120a4f644bf41e98aba15a41d483ad06de183c4f44189831213e4268401b8036267a0d7d5852882475a03ac50307fa101c3b1962880370e4c2b6855d00ea1a141aa80d9004a006c0108569073e0ea42b283ab075a0ebc33a850907060c2c0d7824d05720a8413881e90765093626c890d0ed6136421787df138907a60d780750a460e4c06c86750ada157434283a9075a074cac58eff286a4aac20790d4835f036403a81af07260e0c49d8ceb06aa00942b6830b0a1219d42ae8685003600842b4839f075215941d583ad075e09340f482b9054209c433483b3a5ce4c0495f92d324ce48248f1865902060ecc1da85ab0bc63fca126c5090cea1dac37583a907560eb41d786950d2e20244e0818f0dde4a7c12689be83d3142433a876b072210bc47088cd0c2a0cdc49189c3096a07a44e043838e1a1bb41d583af19420e4c28480d90ed61bac0d783830e7e33ac4a3852b0c42228429f894c8e7f1bb41d583af19420e4c28480d90cea1dac03a802509be13040a589e31336136421789ff11c22334aa8833326c91c3637683ab075e32841c980d9035e00941d6893d19d6373448684d91336278c26046ef875a182ca59888711b64b74209870a8c1715742b4840707fa182c97e46ed8726142406c86750ada157403a86850ad20ea41d686ed25ce4afc203861326091bb603a85210cd3074c37c46218cea1dac38641e98a121bac1d483ad075e116c0f492bb25c2221c20388db0e15136637582211de50f060ed81e503d106be0d781a30042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35846988d7a924f1abc614467f9c7a18e41e1852f0a6614c426085190d5e1b5c381867f1cd1248631c8cbb0785247e71e85792746395470c8f131cd2175c71947f1a7463e2470c8f131f36175c77b47618c72401c1e142fb8cb20bea231ce551c7e376a028cf671e8a161c35b4009801204646a8800b1c6e118c783805112423c642a8c49115b1014608c8dcb00a20c42231c63907860f7c1ec90071b963c247878da1056f03748e24009801638dc6a8802f0a5e14cc6f782b70982056c2a88f0708c63c6400483dd1e1257dc3d187dd06b11ade01786b68013372c004893d1ae5154631c83c307be401c04f8da088c718e41e18e3f1e221944017852f0a6212141268183127220fc38185510f52147402a81cf126601a215bcdef1c7e3c4401786af056e1b4c1ef8f191e0e19449ce42b7805e372c0268c2884c3160c79340738ca60c3c76c87f11d2d002e0058761041208143a781f70eba09846898275065e4ebc16982b708c608242978535097e515c039446384c2344c00581f707ba0f7c13a82090ec20b4c3a793af1c7e01646a88f191e123c4475d8f0700aa160c2428a7d2c2d0ade13082b71a250fce2ea84c084c3002c10281f70302098415bc5d52841098602c800b062101ce51491af1d9e575449340598c723e4c1e1405183ee08140c0804d1c3214bc299803b0af201446b4848712761302028c03b03ee08140c0804d0a5e14cc02884c10d5e502c45587a7107a01b44758167090e3c42005c0591c3209e44b68273001624b44a18dcb04121d84169853100e635a424394db18aa2fc415e8d431faa0f946b040738c720f0c70c8579007601342988535126e121c36b8a8d2b6e159c7d383f3080e3dba02cc27912da09cc005892d1286372c2bc803b07620134104876105a624c402c8051126e124448f9431056e507c7188fe50ace38347c282611d6901661998d81092201646c0857900e6194c88d84632661016632880ff0af200ec0268937076e01648ec9331106e20fc43687bd05124d8c1078aca9287372c2bc803b009a352402889431dce1244126883f10721ea43c9806d08c6171a4a1ce190dae3b4ca1080ff090e584a496d061125909861d2823b00fa0982496cec104121d8413982d304f2002c6e589432b7a24b45fa82bd1d422516706855927dd250e7608d57041209e40fb85310a6a03b46d3894301b631ec5348a6307ca3c924a1cd571b4e372c10481f701da3b044969610927f18e45ce83c28baf160c88d43fb8ac61a2a1f5d06107c101ce29985311a9a37f46b4405980b208ec07f804d074614c429a8e8719be20dc6b785d710da1e34236807307d60fec6b0418d831a16d249cc02f2ace4f3c49c493da70a24e2494c591125124ee3579501076d24e6017805300d924de6b788ea926b036c51b42b781b644f420482b69267368406e8f0e926309e4689492d9e7e18dc76049298bd61cb430649278a5e14d4ad149258b0a402a491c6510ca639547898e3288d711ac6664921840a07dc36981812841247e299853101f203fc23b8fac91ff13fc2758bdc81cf225c3d780e690632a5c27f8aa88eef159c2ad860e8c831cb430846398c7219041ff84051e561ddc31c8641081a0ffca7d8db88c7334c431c4641906219047b5841929f636ca470c5930c1d0146029805500a120c679284111ed5209e0068c7c8f9f19443298f311e263bb23bbc6390c83190420b840b1ed519067bf83ff1f2d18e62988535279a18e420b84231b7118e66e884191f2d166e10c85690c7209642de827e89e31444ac0402191c6209c47088810041136e7428443110e2244b14446b8896113467b442f8a6e27221cfc59b18650d5e67f95a8851303fc243846a8307161c01e84851c5103ae30d8640803f23fc217801f048a004c26d8951136e03ac4cb836d06e20a2449c80a5012e425a075c0eb0eee1df406c84bb134d03ae1c88951048e09141ca88310f9e03ac49c8373012e0e7ca7989a3030607bc2788357134e13a43c0854681d7254416080b7050e269c22880ea89b70b0417089ac885f23fc38184db2b260904122842f08a6482c4a84919884648c248ac7931b3e0c3448a484f909e0d4a217c42f12dd039e10f80e68c8f1de4323480d8a0a203248bc899297924562e38fc500d9244e60a87fe8d1b162c346491191de07522fac08f0bea0a7245ec61905ca22f2487c0cf004d243619b8c9a9217021402180a92a7e39da000c001000e04a2484c03d2b060d62236c0ff08d92416646863919c1240e3a7874d04b2019c105931302961dc46f8827092031db42ff952a8b971d6c3a686e087cf04b41f345c9808e566a2a4c5cb0a9217222d9c5b3296907960f280e8802b005462f48fd802a309a47bc01516d523d600a951c8b6f00542db4457802a115a0cdc015033523be00a93d691bf0054a654193802a064a46dc0152b8d024600a80908f3300543cc48cb802a29ba45cc015191522de00a9574899f00542674869802a502242fc01511bd217600a93dc909300549c847f7802a4efa3cbc01526551dc600a932882a300540a84027802a009a2b8c0150ae10a9615282a30fed0a968be82a5211107fe0ff932489b34cfc55591c72a0d0abe16391ec83ff0abc158910083fb07f40ff41af8ee206ba176c41709b1033606682ec8c172cfc305418b8332) (ReplayFast.packedGroup 6 0x23e1f0838f05a22344a2293532a2a023c1b686db2a463852468c3e1073212a425388d082ff09fc133826504d20a140bf838f0d961b743b08cad2c42049a0bfc17f06a527d61b2808b287905fe1c7885b13ea05fc0bb80d12a2a27fe1b2809e8b370b8c172859b14e927be4f980c527260bbc602827f04ca0a141c7860f0c22018438d89ee93e727cc2c989b7133927e66608b1293e70a144f9834d020227e4948861093f7261c1738c4093f33aa4a5249f384fe099c1328269050a27cc4fa49f78e361c9c09349f3858e27ca4fad47f139a216c1a949f39be209941c787fd287a0b144f8c36513df19e44f6c35313d71b2c36e812693d30ce458749e783ea081c07a49e398020cd457549e19dd204aa309c6130de215c24efc8df0dc127760ba817b013d276e84c90c085f31ae42bb82f8895312a41f049d993b2045a4e9c3e1094213024d4d33f276918ae020938e85b326a416d82d88bcb18ac2f249d18b2a38524e7c9a50c1927361f084b70ab9272e4e582e52915272e50e82e71621272649782e714350e4e1c9851a938f0964033809f0f2e14ca4e2c06127dd270e2ca899e9383302c0b38e5e937f1d4c3a486e0937702a47a680ac937312fc35649b7980a23824d8c63d01c62a0a1d6c3ad18b126b625094448bcb1d6c3a680610202179418b88f70dc126a616c82e71df115a62b48a7492c316444b049a78932001c99d49a591be07da495c60d125615c43c189f693471c7c29a499f980a183a4cec99b0f9237c24cdc04301511f9e0218f148b8b14d42b842d980a6169c01885790fce171416c93da932f0c6caef4993923622e24c8c5891c1d263e1048270931b198c054498991de027a29ec109004d126e29e94c90935261e5328a19023e28aa482c905194d26168cb932324b9260e5c58b8f066e03624c0d18d23221034840497f9a9e47fc925419b8336138a497cbd7160a24ba4beccab066a32424bccfbd247125d68c891f10556495a4b7c81b12dd25c62c28e8a92df5574912496d8e120c624b3d5771abd258e00e88f48aab3c142aa42a5a9ae024c152918f055247ba1e4c3c9060d13766358c69089231220fec4dd03f9256622b84e492af1014208848b25b925562c4959e92a314bcaa4494da14a48ac201922892974edc4a4d1eb24820ff491840ef916e03ba02cc225018a0164076494783e6539a4a1c38d0296027a49fc7bf068209ec709874b27de4fca49ed49f27364e5a49dc225062124e62449054926f017c02d809e926707ec9e5931b0c4a10fa498c651051124b62bb9332924f160ca3049238b4e35ba447c491111e4fa41264921803a04da48fc1b7013d242e485891f22d2122c8a1491f88fe12048a5490ba2ca45ba47ec77526ba4d6464c48d18db6217e045809e90bb1a848c147f187ee0fd42f884e28b67162442f9466801300242d943b580120ed23e7c0092a5d1d9e00488d0811b002404647618012328a3aec00919a51d3e0048cd88e33002438c46db80122fda360c00911f91ade004894a8cff00249a44679801237a208dc0090235072600481c88ccb00248fe41938012064a331c00916b118e600486628a6b0024a7e453380124c42298c0091ca114be0048d6288c7002471543c9801219921e1c0092a810c46004954682270024089420b80124dc2104c0092839081600486da83ef002442e418380121b02082c0090209049e0048766813f002410540598012028c050877104460e3c062820b19b223bc133944a80a302144858df6801710bcaa24009925a016400483330c720f0c29785310a36002c1ef81d10621002e02c8009001600bc199809f06b21f8c3d381270306056cafb805083071d3c3ae8182824f00240058ad90a6214bc31c83c30a321c0c02c83330e9e1d740268491024e056c0c1d5992841049e1ac87e30f4e161c01786b72bee377c71f81271bf5027e298852f0c720f0c28c870300b20024005802f0a663d143e7858504a21f8c3f087a7116619e435786b90982372c0ad83dd2bee3c7a026c6510305002e0058d3b00120ccc31c83c3041208140fb8535009a027c08c816703020f241ec90071f02390c6c680ef1c923ebc72743c98d5e38f448f8dcb0da639a44919330813f0134357800b1a76376c231809f1b961b4c1ef8e691c7a248c2429056809b002c33f8dcb0792376c1ef8e3d1c9e105402643c980120ccc1e4467f80120ccc102852f0a6607dc04f81810981027e00585bd0232027c026c9211b190026005804d001238f41ef8dcb07b2390c3b08d8d1a7624fc73183cf1c5d00263b0800b009a363469d80090cfe1abc36f86d7013e39a4491849120ad19fe3b0800b009a3634004863907864df433f8dcb0fe2160ca7c8e688cff4df46ed83b1123e056c33f404d8c720f0c0268927084210545ce8f968fe350840ad84150fe2381a493c761001224b402689271b0e38c456c49279c7e37ac0be94211b7e375c35784850ca2415a026c92d005e002449889331b962f9c026817d124e5082499c6df07be4df46fa49318ec20024496893f0c720f0c29785310a32146c38181a318fe0dc449889331b4e0ad479f4933805e0f7c7fb8dcb0af635cc3f187bb12660ad46eb8ec31b7d24ce7d393631f9924c631c852f171e4fb45cc492d925a355c7c08d61127e35ec2008d66925b1d8469784090842)) (q (ReplayFast.packedGroup 6 0x1049ef823104820e243e383e101ea198c45b80ad06d607349f785570ab631949d649e98a6a1a2c2ab86ac93a301644e2c27f2bbe0f824e0c9c12641270e3a98363066126f6104853289b71cc426d49ab8fe223b24b1c9bd05623ff2455c55728dd20c638e89d08f8b576c0f987c490330164aaa48158e6e11d23e2d3450ac214ca0bfc8c502fd18ae35281268bfb237406c45e5891a242a298c90b092250ca26dc1f303f63d0224dcaf706723092072c1e101c911962b3829e86af32144f48cbe854f5454a224255906213ac2778a9c834f086c50e40618a06136a02cc0590bca095403081a706ae54344e189d5044e0dc4141810104ce0b440fd82a708ca07549f5810105a2251c7f1808f290d119608082d101920aec1608e91099e023c7f18464854f040416880c900823ccc9f781cd14423f8c04791f9054e4a521abc05904aa01840d3959685b3010405441a7818a52944e28ee280c309542f2805905760b0416c950d13860a0c13481a72aca07bc0f982d100c2172c434835727ee0dea0d3c37902020b440fd81f301924ebc0d387490f060dec1b4849b128e0114759449b9c6a20621bcd4a50e9a4f4216cc25506fa0b64141826906ae5294acb435785760b040808627060323dc2e542d980b2418412a85e504e63d74166862b0192297a159c6b906ad0abe180836905271bfc2b8425580b228dc12a89d506d60abca06950d0bca4e4c149828304d2099c8308a7d1fc629fa149ca3700b209541b582af272641844ea83710bca09cc4b1800f053e3774047881505260acc55593068527435487f82d91fc109565378283058e016451b8a6f2a1a17941c78a7304ba09547488599266a003ca9883b51032538c3c1868884ab016451b82c714e641842f28255056614c4149834f13f6452420a916085270acc02c8a6f20c228dca8685e50526538c3c1808f20c6036caad429385663f8c9388415250d095602c8a37058e29cc12e8a6f20c2179412a86af069e1e1cada89fb0dc204d483e907920f63f3c837869b0afa18dc0188549115620f41db89ab083a27b4afd87c484ab14c402c8a37058e29cc12e82c504d229bc1ce90612a1a179415d82c11032056ca71822d0f0612e41bd808f06aa0d8414a829321aa440487f90bb20fa09541d085250c6e03f42b88c59169e318c63880d918f24e8c325848d042a126c2fe85a506f120667f189fb103114c602c8a37058a0e3c02285309553538c11682930f060dea298c135045a14c2539d39300822c32537ca37069a040402c827311860d2c2f28aa905660974830813513f629bc5398ff905b24522555d1e7258a0b648314aa9946e0d2c02c8273069a040446185e520c2097409a89fb155128262b08a08955329bc83c8fcf05b241ba46ec8dd169d2a5e5448449153129f6a8a885a94eb1694a84466d88ae19b2539d079056645c252fcbbd2769258e15d82c1266a15640308963053d28deacb8059018a28dc52f836f1dc60abe15793ee94bf016452f804101e129be83382b32231297e02c933501e20184586474392163fac0b38742946f3d341be4a2b890e124487a4a1f8226505226ec9cb0c7e272417184dd136d27b6837907d090a41d24e8c729024d26ae837907b080e41c240cd06d056644ea40ad1e7056642523e2d077056645b231cc6390d591376aaf88190f8a09bc26e8c988d531bac10d89aa8bcb1aa402c859505760b0499a800f102a184439389c30bca2d849d749c384e60d3408082ce902b27441b6943c8d5301644e195968d4b1aa4352857085270aec160838f05260d943b8809e80b30164142444ba81a4ed202ece2325a9016640a834d00b2017422589ed06e2286e344808f03fd27b602e844b102a0d2c02c84ab93f604d44f6444b84fe09a440a834d02020e641cd950d00b201746f88a1b037a0dac1b881d3095651fc344808f0a8e3c14736844b18e10f061e082e718b231e428494328783297452f8a6914e2299c1e08a6489570e641c782c50db62c9404f85670955286e02c80aa8fa32b4c3e849cd8a6a2732362c77f05760b0436281c911ed056678d80a902b2198a508c5f1024d26c627e9622902b0164acb44ddaabe20544648bff04de3ea44d88b1284df09bc17284dc941b49dc158919a9413159c3564059a77a01624e6c6890d160db4157c5591649016613f805d00b20184157930f04fe016408082c704d2273202cc05901e127c637b89ea93db2b6c83282b322211b4636286d1024d0166a5287fd04fe099414280c505760b041c789ed00b227c41b949eda94a1ff41c789ec940f33ec5b48cf70eae33ca372cb330dca3452502ca07140a242a503d2c525d210149824a058922123c95e4a018d5a049a4f9cafb059d27be2f58570939f00740ac49b794e60b9c643492b8e620df226ec2e71501112e26e8c4d089629b226ec2e715a1017602e89f3050a26dc26e834d2b2d15a615d82c1071e17ac16389ce89bb26dc08086110e361c9c398856928fe0b440fd81f32a2e1394152854709ba24ac6389573189924ae17388d1889e29aa2b4c5931c1d0b8e17182e50ad105feaf7808f211d0176142817f069a27bc4f9827f04ca09a402e408f91a229941738c5880bb04041cd82bb05820e3c1f0808f058a017415284b1094e1d84093892b0e36164484783ad11a3547c63c82e714e1) (q (ReplayFast.packedGroup 6 0x2724132827a828f01ac080836900b209d4047c2d301920f7c52f406b80ba067c03590432a2501ae02e810106d2067c00f805900d609dc16982cf0402174c1a9829506e60a1c1ba406b833e272c31f805906d2040403585bd04f6096413282e3139226dc17288f3164e038c559406b84ea010416d405d833e01ac047805907be01640cf836900d609dca8c827900ba040416782d3040206c46a78aad028e112c1b58134836301640cf836900d609dca8c827900ba173c08082d3019208041678f61071e007c02588f51a9e2ab40a3950d07361b6c0d8829f0f9e159c4ec41b180d601640cf827900ba0dac255414780b2067c1b495190ba6007c13789cb276a2ffca068295028d0176035805d033e023e1a5959680bb0da4080805900d609dc16980c901260b3ca988f6106660e3c2de85cf0bfa54341cd86db0d2227341938b25281a159c06c86ad0946139c02e83710e6606c4274901b078101760cf836900b201ac13b810105a617f41cd838f2a1a0c9c06482cf0db6173c59285670d5a125ca0689cd07be0f7413c82bb06f6023c0e9805d05623e821e0c19f1592237214ac29506c20de63528330828f067c02c85bd0b3626dc9ae88fd11a62264a4f80e314f21124541406b86f2051c2fe819f00d6538c3c18a1a828f17f403594e30f061d24116819f02020da46f888c52a1a0de41c7801f00b209ec4a39429030216c448182d10c86051c0218689011e0c9c592940d06f6159c0e9941529720f02193c19f0c7617f216dcf15059d01ae0cf83690bfa54341bc80591fc60b941ee83df164e283416d80e300aa00c403587a30fba104c1ac919e8363067c19382e7036118ee1b580aa8bfb067cacb44dd833e096413284dc86f301641b4810104ea0b4c064837920c2297a1bcc05904ea0d921b4c19f06850d9613d8e1327dd0c9e5118a150eae2892172d001056240c216dd27105624662151c99f04f5089e045829e836b4e541ad419f81e2067c1728059007e073437281b50696256c13d8227069603145548378844f08c41c4945706ba22dc4cf8109141d06d66f3819e83632ccc6418775166d067e07882e5033e0d2c4dd419f85ca06c41cd819f2ac206d40cf82e52ada040402c81b104ee230c1a082790546089c3e842a387360e243fe80830db63834231856709621ab2113cc4105b62fc4b128adc833f0b9411395c1044e0b94118956d020201640d894bf2bfe173c2c482771186024c1ae8611193a0db43988959033d089e172956d020201640d88277118608c42de82a306e20dac40194bf044e0b6c19342a385ca55b40808059036209dc461834104f208c415187d106ca52fc782836910f514762c18587254a47220cfc19f0bf90da6af2819f85b6067a1b2c2e52ada06c402c82790682040413b88c305460e6c1c485cf0ba60d741bb8c9d07920a4e1b486fb05250a8e1cd809302020e2402c87fd01061b6c70695b10bea0d9423185590ace0db434386ad07be128c273851d140e505c1588a04836306c49de82e483630b941ce8cdd046201644ad890504f616c40d880a1037a0dac05186112b62271c31d80c710f63c120d8c90505ca4f443b4839d19ba024c15195b10362184431d42a385ca337430882e5120a09ec9e8874b073a08c41c4805906ba1f1c68f899f065a0d8415189630fa23c140b3887a836306c451b82db15ce2bb457082152ac529463e386a8946f06c416d8ab693ff163c61942e581e201644ff827705ca0d4408088c32aa927fe172805913fe1b9413d825900ce073401f822b144305d435449ff85ca26ee4a39456933f16c429942e585ca01642c4899f2aa910a60b3945885cb03c402c85d52aaa4f6402c83df2aaa0404461826504ee09d412c8df1294a16f47a689bb16ae00fc1ee9543267e10a443d8b27125e0b9430183571616186498c442980b216f44ff8b27141a2e8c21482e5085e1df44798c8e93ff24bc1728ba3208e180c4fdc16722c1273e7068554920b0164372c58f27dd0b1e163827a8c77258c15181670fa110a637289050c7610a493f46ff8df61bfc2db49c1963207da4abc9ff023524fe93586b9256522ae1fe90de90bb1cb440cc5910ec218323a1d44d0dc21a8413841b195822c245748b3303622ce21ccc5f307310d6e380958e85470d6c8fb82a3233d0d6e158835a82b3071c0ac46a98cc602b22f1c017139d067e06c8bf30eea067a1ccc3670535089e6188af918f231343548c7080b30164113834285330a6414d800f0ab24cd20cfcbf317d6067c5a04227844e03c21a1ca51180d0c9e5fc8bf317de18042f1422790320e241cc8327068212a41ce80411e661d0c05580a9044e0734331834302ae13023a1c78710b90c9e1cc88190712016411888ab048201047998e7327de56f49ef83410f7e24fc13685590e961d243c1826b1c1a0c9c1b580a103a607344658797138e501458b938912ae2be43a18c5892af016416d89c1165a2b944ab8530864f4f7c056837b0cc60c9c1b448ab90320e64254c34105090e6640c838900b212a402189fb28aa39cc13f8285073222aa4fdc4a91ce6016402193df103208c41c489d184fe22ae45585328953274402089fb28aa016440c8389015602a411380170cc64fbc2ab853305060d2c254815893f720644fd89d0940f281c16d8c11168a304c3ab8c0e93f7) (ReplayFast.packedGroup 6 0x2a400b815880ef01dc50b40758ede1d8c03a407780ee28fa5a2cad924552cfe59f89b489bb39c426e8b248c4318845aa8abd06722d725a0c08907f12cde59b8b41083e10849474b41a18e10748614b398ab64cd24cfcb41167210744cf4b41a4e24a3c202927e944b08445124a15843e085450a48c991921aea59fd61f11592ce6937840b24d1029e33180a6966f49c493784232179242e485921a966751bc008875c938f271c93891f324d52cae207927a945f027404d8a2e964f1634a374861880a4902161c0b70c360b0a352c61910c1044e089809e865f1a941974afb824e00243564069806201a245ec8bd19c12b0e3cc851694bf03149a2410d821a0c22468c45311a123c63cc84388d4f159c52f443391e210cc35392bd08364342400d1a5202d0ffe1ff880115f62b0a544c44508a62a22588c13f192515b62b68b669613113c2228c4a960b1614983450d9e8e1432581c62d18312bee20f941087e34d4ca2242af839a0fc20ccc199055d2bb622b84e295d718d48954ae9887a378c772888f1d6d2b9e0e381bd013d2b96290951292173cb48c341118076517a086c10d022117969158ad9231d041608281368a6314c4485848f0bc92b865cc94d1158d2b762c887610e2a183256dc0591e5929fe890847f224907f673585671529044e0fe81128bdb17b41fc491994fe429448c922e94ff29fc20e841f216529fe92b8421215d0e0e53f83828a1b468c28690888dc31dfc3704a11923614d22f6c5ed14212b4e5b48a2f08aa2d9a565cacb29552a465be8a9095a3315c9bf8c369597134c8c94ac989a611da561d0cd081a4a82536ca6d08a611145314a6d94da111c6264ac1ab4657544684719817a1c621d7cd77075d2aee638844318992ade6228c570892316255ad22b231e49349b7912295670cec06c47878d0607da1a2c7870d420d122f9c5f30bde1b4240cc81914852aaeaa183f6955329f42fa440395522aac20190b29557106c20090a8955342ac91d840f2495100e2019240953b42ac91d840d248d277e3bf89de8c570e343154a7f94fe31dc8594a919136049a53fc40714fd135e5be84d7024d29fe20790a494ab295483f47d789824da43eb8ca094fb550c99f4a73824e230c6544a6fa246123c9264819979611545e646cf8d861b3c40c4a5f8ab6183252cc86905a526169159213249a223c8914979911e46122b9c5570ae50d161a28cca83ff07fc4c2497580b225d2480c05912f122f622288bc804313d401043ab890e0eaa00ac94d0029064e11181928bb7180c2ed47c5858a1f12447c03b111d13de27b8900946f0164906418980b2062247ad58711e9288e24894ba85d7016417544f18f0213c250dc775286d283e01e9566941b1134a4b40cd829203324a6d633003d154e269855907f200742ad847a85cf0d842ad855917860a7a104c25904110b5617382d488bf154c22f40bd80b202f2158c2b1129a48ec20490aa81a7034c04f4a07a31248c415a90a4940b0164882912b056a41aa4e3c9c708262efa4e3d27f07fa4a1a4b1c9c712c5280e935913309224a224ecc41d248d273665c876f198d23ee19688fb0f2d20061ff92d721d2102495643ff87fe20022f2c4830bca4aea4e5c9cb2166523485549cb939648ac210924a9397106c20a923091cf239c90f49c7938e104420b927093934674796926a86f309cc1bc49c7a50e49ac20e928291cf4894209921a86af239c1ab49b795ee0cd4612499f880e49f24b1d28f24de104c94141118222027a4adcedf12b310846cb419d803a067460b48ababbe09fa298d4330a624ad4485411382261d72400c80127fe22aa49dd60101b12496827816722b92416a278bd892070284051802691fb1f1c46948f3880240d246ec81b17951c3e3878b9891a70df449d8374872f2a441cb48c58a6a56ea44ccba702dd137e26f837c8413019c104481b89fa4cb2401c4f517b1200695693ff21a10a2e145825e8e031c043b44419803a37da05fc0bf10010ffe20c83ff0822432a3fed4fb04bd1f46a69885a8c930cec3244769a82a139a3abd21b243a101491146fba15648ac20f92468db71004870469185560ad484e4687817e0b0a31dc57b0c75195e90082ab237118ee01794728bfb155c2b186848b37074ca4742e380b20b8a14dc5f3053513762f981268957159c1a1444ba17e2b0a1e0d08b055a45fa171c2e324610da602c8ffe868716bc3564327a6d24ff2172c71b28cd0b8e02c918a85b7016462742b1929a10541fe90a884df350403741b180b247a491282ad2145067e2c2849882ff16049c3406b8632249490a405d842e28ca02cc05900ba16240cf81b106d217f4a71834f06961d343c1806b1c2a0b44064817f128d07d633188c48363016402e85890baa04040fa8369036209dc16789f306da38520d8c1f506d201642ea810103620b440f993af0f06184402e41f580b2175408081f5033e16f452c89cb0c7e06c416882cf03e6096413b84dd04ca0b8c4e489b71406410c47987690a8d07d60cf805904ea06c42ea8101059e0d0a0d8c05d132201620a3c13f17f6557a047c20303ea097c13c81808117022c32b405d80b2175402e406b8b1e09d4619894705a5017602e84bd033e01ac0a3808f14360dc4255408f80d604041b48059036209dc04741b180d6051c1b4819f1036)))) (q (q (ReplayFast.packedGroup 6 0x1c43bb8008872f57e41df801f096212f45c1903d0c220a1c3c0873106e6151c0f781f30c2e0f841de833308c2222c1cb46178b9e174c25ace0f0c1e2ac41494461817a2a3c8d743d784ca54621dfc6110666007c23087270e361cc41df8347097205f41eb85bd07ba173c2e984b5295624f441744b5817a29ec8d78c150a620e3c31c43d7877e12e41a383e1096a2f9413f8a072bc227d41eb44b58c220d1c5f143bf88c2184400f8353071a130435589f7096a0f7413b83bf117112d630887270e3611841a984c10d5630541c6876113ee17dc19983e109420f347e484b517ea34dc8c944618c220d2c1b88731175a4e3423083e104f2129c44583ad0bc9129e3988389017a2a642354461871217dc25384a1079a1c644fb8af508c211ac30b8bb4975b18441b6834107120a9c5db8bad04fd0a9e139827707c20a9c4e24b87970e293260ac0bd235e0e3c0934c09877e13041a98321095d2f8e2ca807117412ede2e98ba0976b31645328c57042e417a5d6c595174315cc3bb87c90d5a27da5c3c059170e2f8a478c3cd11e12a6629884a313ed24f63bb93a111e112d623084b507de069c65744b5aa6e241c8f2893d096a2a620f2cbb517422edc0f28bac834f087c0d34bffa2ba4984956888f25ed2c4e9f78bea949352ac61b81db18ad0f2660a83c8942b28ec5268a49142d0f5e13f806309820f5c50a8bfe934f46244d391209037206c2848be095a3464c568497992f246248908d5d242125e656c8979232d29265898a4880131d840044719a3261c642984c05971e4dfc5cc4bc78eee3ee2098c1b902612efe2458ad8977b2f1c92c4b0b976647945e5497995b225e48824abd9a322af2580cb011615281e5f28a0707c10396072886691bf415487780db2499072647b88df03912e261ec843a962b12fc344470b8ed61c2a55cc8910ff607a22f7c5790bdd17f66188c3c88af17f4ae184568a1f140c2878b4c952f2ae406c4a59980a31346124a078aba27124f7c9ef18ae142463a49ef89fa140c62e497d8f4e001c03646cf8d9e57ba275c4eb09fe2ef2277c4ef177e31d427a8c6892a34b2482791b7051a4bca491c059140d209e4a888268f8b2e244be45ef8062248a1e8c94d14b106660118198819f033c1e8453d83f61f12164c5ef0591091e123853c93d309144f7499d8e9627a2360c38d0d810a5612282948ff3164c4ce470180b21fe20d0c1a10e01280635394670f162802277c4ef18ad11ae02c8b9288c311842358a96927b2c54666893d19a1241e6528cb1120e32ba5f2c5cf07c216ec13f4bc7a45e449c447921697130cec5e349e393c63022527c0591712293c1708be4989f41dc87d848921e111ae22a846a8a0f2e7c59d85071731313607180df1fb52f0e1ee8284809b01348c74a438132290a19fc02d067e12449e7824c942b034433c49b1958e2e4c5cc8b8b2bb226c210dc21b14292e7602c901883132d2c5c98c59186e31543bd818896472c8c2fa42c985924d12276cb9d09da315a5cbcb97089e11445254b979492114c5ef4b95971a2e545c98b9717862e2a624cac7173224f45c749c993922d9e5b392889863087c5304c1d8a0a307260cc03506312ae65a4833b1571015e7ec805720992a6e21c843b0e9a2a6a558c38d063e1d822a7c54f24892a8e60c848f0902456a537ca6f248d0ade8579255232240a415b923695272a4c229844719c92a4e558844515252a2e5458453088e335a545caa3088a2a2a614d10b236a12248de4c2798324bac244915c984b40a406e90ae9837493c893848924b130668b192f109064bda455d04d236a4b1c14692ec84ab095445546bfa04e463c91a86bf2491305e926924709024912089c4a50946044a1b1c31f06c6049a21fc90f087d30561c5830298271e04ac04c1187361e2a607c2df17e1296e7448a5a953707cc2a3404da49a48ac026924495132a2454d8447199d0efe26083bf06a506d60da8456980f1b54af74aaf87120d04299827e915722ac54c47b189fe1ec2455caaf09ea2a9229cc3411155039e0738538980b491c87480db209d1af63ba86bc9247248c47543f187e20f82600d481090652a25b9c27f0692577a5b2c31b1ddd1a2e508868a8adb2d945b9856c97ff09fc1a395de97f70c8c1a94bf7894211e2069c9370642034a427c84f09812fd6132827e97d72faca48924697d7500c852841121551e6e3cd8d9e97cf3f9c8129021111e40b25eec27f069214ca5ebc6ed05a11e5e49081370f2e0424198490f8196243a5eac02b0631106623a941508321cda0e2c24d0b0651420ddc1c50376027a1cbc0d915ea31646298c37145a1dcc1cb957e9243003c4904bc389e60792277cc5d09de3152276c4ed18a92efe27584ff18dd15b65b2856c96e713cc2858b72977b115468844e1832e13825d3c00d1ebd2e7627e84f318d11f3e182891b0f9d2dae01b9088801300242b84b5f88aa33f2468c8d116bd17c62f893b896d3133ca0d4a2b81b22e645c58a45158d139e66192b722ce12148a3445788ae139a4f6c9ed1456433c86a4b67a4d612149404b6181b230f419b8c248d771dd47bc87750d752d7606c8c37066e308a5acc08713b92d56303867c969f1dc4a0d485f810e217a4abd34512ad28fe33194d4936f1054977848722c11dbe80f89b68ec71c5c1da41598156) (ReplayFast.packedGroup 6 0x1f1c1ae861104620dec64e86a90526010c1b385f529c2147c1b140adab9208c42e785d30baa4f642a3835d0f8e4e6425881d30cc61f440cc837b193a06d457240a180e2173c2e985d504ee09e406b818906ba02b40d1822501420dbc0e98f4d297e05249c487f107be14c40d083a8829345ec45c83df130902b63e3835d031201a41a98c9d06e602b417f857102920dcc1b083dd0e823d7403480d9117245ec2aa8c48815b0dcc64e80ad0526010c70782950bea45ec4a54189850e13c4609837707be12c423b892b0a3a062206bc0710baa01a41a9827706ea035c1be822501460284a5f83990f8e534c9dd89c31cfa009c0c5917b299a13bc45c924687330df411280d706ea1f1cac094d313861d2c73e833106ea0df417e890286c7143c45c895c833f52ac4bc419989564ee20a8c60f0bd22b0a038c0f100e20664051822502a209fc1ae87c71e9a03d41218d1f116e03e41b882870346074c8bd88b9249a29bc891819f231d066603882251e9a054413f8611014606641a483d328de27120ccc0711e9a05441b18199068227120ccc15100e218441b1859d014609fc121822501ea22dc1ae87c71a3e24dc7a6806906a60dd498b832304da06641cc878b0b3e0f821b1c07103a6028c0a8827f044a0d747a687c70c220d8c1a083d328dd0d8e68f82590c2201a41a98375262e0c8c3058c1107320d6c277897506c5182e2a3946f0e9215644ab8e7a80e3182c38e81510d2609fc1bb8d7d0ab64c3c038471d8c161a4cab683730dee0d74a79808302a209fc4c589ea815b4f7c056418981aa1a1c0c440ad815a020ca79460b8d260544305835d04fe01a4393871b04121c741b98353262e53cc132953c8e3b0d7411893bd155d182e0a8827f06ba182c1a0831b04ca137c04185f5015a45ec021894a8c170544034860b06a51a4e349834106f91a4e0a8837d0c1708c49de87c70c151a1e88a8feb00a6200499d8fea8c171aa402189c487330e6430581268a5f2a8c61344e58ace4ea225ad1bd25fa0ad4877447d979a11145e043f7a492463c81391c524690fbe62480d887cf01a4aa643d38aae1674ac4853286c745ec1b142df85be2ee21b1cb8f16f22e6c5cc8687172106765a6811f15ed054607895bd033901960a883d300c906763e3835d06c6067407893ef0ab639cc020824100d20f9c11895650682544c07a88b70d520dac18289d3022d0f9e3e393ef0ab239cc1be88d31e9a2c5c8bd83a886c70674078804103a6035c1188a50833b067407893ef0ab239cc02082730f8e0d8c11883710d510d8e3e3835d1632230c8bd94ab06c6071c0508d1f07ee0ea21b1c373015a1bdc04284e50311067607893ef0ab639cc02081d3291e1ca438e80ad27be01fc04180f504620dcc26f819d06c602f44a540e180b201a407042e58f9218443bb860f05ca27dc2f484a308f908ae2d382628407181c63c41a180b202f45d98bcd11860b7c5bf41498e4e15cc25a40efa7b6171a034c1a101de01a40e693c681df01a40d080ef0126028c11580690406081c1c481a1029227d2115c2572672097a0a4c0932b7a1ff2077d3c700d303c403481a1039a26ea034c17d01de0ccc11585d304f209dc1a3834b297e03bc11593bb097212fc25e83dd01e23a341f7806914022c52034c1a103a60d74050851d00d24e543f88531146e01641d4406984564eec0d081a302b603548bd8be72956473403489a681df068411587e90d26216c097812d07ce03bc0a491810a5d216e46581a08fd30d1c0d0822b01e24eec1ae94d3297e028c3f4906113a11fa642d960f13891f46060829d059215842b386ad14e5146e1cf861e8017002ca9d44ab89562a4226bcc37181e3162151c2a30509068625f80f10456068407a87e9128d0fae01f8a20834303c41f58e8d012608ac0be834b04f2097c07a93bb018e12f40d084d7018e1c3c80a8ab483430fac0788e8d066605f41a3834b04f208ac07a80c7277612e425e835d0126097c0d084d7ab761a243918a1083430ddc063809304be135c9a2933f2b62159c0d0851b0fa1135e06387d10a46137c23c84d706051f4645c87d0946f4f0c58547d180b229221f5c22b0fa20a1414184b9297e51141f547d181e208ac51b906127de155ca5f87d0946f08ac9dd827f045605dc078825900ce198c1a389c52ab203c2504c303060a1f360088b3889af031c060851b0e521f3458b8a0909ad289638a871f15f5147628e93d48d0f186c343499da59a414c8dd91c525f1246e4ce8126860f246c18348dd84b2019c3dc94290a65206e40d88dc87f7155c1fd4a079796407c5d94a018e461a2a4fac1d315ce234c3a887590e6527c67a8812691e72fa45ba45258a4a23cc961857d258123ce2ba85772589143e28788f292030b8c1b490131201242e16d890a80d301a401896189237246c1e447958b061e5249ec7530e922b72479cb530a0a31d245ccb0915751a4661f8b3518e10f0687e83c10d2243f21f7cba107dd20be30d8a368e3309449978b0487df0c5ca538a00834f0fbc0d3461787de185c10b8a808dbb48c492e9219111e44aa31cc20f1449185e1f781a7161d0efe2089230872f23cc81f42a7883a101c8aa4009872e184400480718baa12dc1f0834904fe2dccaf082a700c62c0c4f840098c220e5c2ea83e10dba1b2c00f85950e36)) (q (ReplayFast.packedGroup 6 0x1d0499887070e0a20dc027883886ab00ec248830a857f0104aab423fa0c23faa0f6c0550b5639e203ccac9003a2192027c88f0bae083c4058ef1030e3b6432980fd047e124401d83a103da0d7c2ef889f009e0d542d086e6809f013c03c878c83db1a5c1c2813f01fa08fc01d83a1104620944108817119a07b44588d2526ba02ec2d086310bb20afc311440b830e5614472879f11c60f5402781ec873300b41cc43cb8c6e49621e0c14116210d563ea88d526b90c8e96e92fd081e43ba185c7950499098e0ef88932782412a003c2f5000e098a03ec07d20c2422a03ec07d21d6105c87b830b21e607f62a9946f001e00440fe430b861641e4875841721ee0c8c87f8fdd0b020f6486c80552be231fc8624323861641e401c90eb082e43dc2c0824900fa17dc35184890986352c1e088cf0fc61f843dd88b326c636ec884430ba1d6105c87b807d008e51b4a3b90ff0aae15642a990f3061642e408181d107b2436464b8fdd218a00bc02a957d05ea19dc0ad830d21260eec5d38aab04e10c6e2c0887710da1f9445f8607049d0c2e87584171a2e43da053c7db0fc21e3c45983cb0a9a4d5203ec56f0c2e101c479840b117a185c20095c500863e3c97d936707b201f48af81cf014e04d203ec65720a24b2c02a802f0b0208e41d295f1250a24143ed87f30f1e2404900807d06461e341aa80f901fa1a4c931849706164e2c18d91dc8caf092432b4905919e016492446578cae2406041937891ff00e44b895a512fa1f8a303c6072211102e30b840108164bca45ec8bd0c2e101c479c401255d22f630b840120c246e236dc16700dd185e96c86170add1a8e2be865109120a3c43b886d0fca22fc5aa88ce87cf0f9c034954e8c2f100458d86172b8a41847ba87708c2f100420b904325c515be2b7841b0db515be35190ea87d728c41f54173946205ca149c4130525158e2b785628a6f1e0445e431f8eb60c7a0d3c6170a6e069a31cc2150c7123861d8894a91a700fc05281c11462247a465cbdd0509034e1c680d28a7314e4142466d884226da0a3c339028d07d651881f48ac7158c33648bd8dea32da221c8f3089e110c5b143fd882610441fe92e48427083c10882131439228e62788a302d6120c87a48a38902123c83a4889a21e2224889848323812226240848f221921865fa8352871f21841c789290bd603c4ade804d10ff50fc1424861aa7a03c242dc77f0392277a420c5930dc22b0a349c0f901fe5054976428d89121a4a0b5d163051a45d40b5841322950a368b1828d02d6216c8a5428d90820a3414248419c3e01340b58008851b16540b5914b2b7a41f4204860f0bd245620b5c3df1ff644b44309173051a41f4021805907b245440b58841222521860719162851b45cc04980db00b2458c078863d149501de25f8076836b015401781b5049e4d5c1468687042e1f6c3b996032c35216e1fe93a122b11a8e20792d88cdb1a8c3364835a49e42bc92c902917aa4642401c41d10c1200641b883f10724cdc3d489148f2f0d4c13987968e971d2c3a9875b0cf51ff647f880317c11fa61438904859303646158337188508162f48960810f021c1648ca904091f4621c82c908751f3e8a68489259d1f2695c92c509124522098c57f2c2d041e08381308f0f279c3b8c04d05091d9e518825e8e9f160c33e442f974654ec21788bc8dc317a4470461388964a1c59590c087931cbc370431f8e960c7c1e445e78bce184a053c06902f605d405347418922249a39cc65f16411cce02c93568d4320d40b386a08e3b161401782508d434e140374693805a0c62216cd93136a36a4ad4842d2bed1a2e02c80e326ad0fae0bd83ea8d0f15ec59f41798d421b820b9cb81039a05e40b98a3e8cf7049c1da94ed109118be57a80d9067630da305c90f0e71171633282230981006600f801100323c6c48845b787f616642e2453f964a14fa153d157054e4514205913e8b3b1ccc28786f30de216da29fc08b03a9147e5c98a6517e2315462c853f1859143e4df8732899700d40178fd289571b5ca9c44a7a0c209fa232c38900d20d9c3b343e5aa6253121e9c25900ce090c3c34381a446428c20f921a831f01641c082e9142e290451d8a4700ee28f409f82190a5a063c64f439b87ca28321ccc65301fa27821bec6890e2e246a0f1c6950dd2116cab4887f1102222445181e328f10d9e01f80f08047004c011813684a7094c09a436386060c1400e84648647177c14842aba0d241ec1559064860f2eec03484cb17510b963f088b30cf65654328925e853f0ea4aff8bea853b273c4bf4295a5624a8420592ac852710744a042458c5e1a2a0dac02f1ad50666122877103310686097812d048a009c4778b5883330a7c14e86ed0e9d06268308008815b02b45ef4149864627c206bc043161902b68f28bba809b013407840a1824e0c8c4c7404d809a01c60348de6809b03c4038827704f20ccc2ea85d3014208c41a0839b2b9202b41b8836d06ee0d743e393bd0d5256c402180d711720dc4381806902921cc45d082e5094e01320a4c5551361035e1b6823101aa151cae783dd09621cc423b851d172a1a1c48040ad814257241cd834100e2173c2e9827704f202b49de80d70f9e0dac1bb830681af4ef430880d70346074c1b595b1117215541ef8b9f1732140c5ff40d7a77a) (q (ReplayFast.packedGroup 6 0x24416681d507b224ca166c09128ee15645a0931b0cfd024625e8519044601a400f82cd03aa04b40978091013e243ca36906107b205f483f85190ffa1c3c20a42cd837207ec25e851920c212e425f85c517121a2429787630e1d081e04380f48263009c239819a820b04141608bf1040e11ac166813104e609dc1c880690dae2bfa166c131059a09fc2c586d527b20e4403482efaa72213a166c0c5059a0e3ca8c93d90b320f44799933520c2197c77182ef001e0bdc1c989aa82630cd406280d520461aa4166879523960e3c8308053244a04c490d46a9866a1dbc13a85d507be162c34494ed2b76212439186a90a6a0b1c485476f850a3ccc07843358ede0cd49f1476f86661dbc1328f330f291dbe034876e866b0ccc03496370edd081e078810517e23d3403493d904a61e5c12c8265040e016405e8bcd159e2f2c19a8ba5294a27e41c78bcf0baa4c82103cf4d00d22cbc03493d904a63d343cb82650cca081c55b947f06c25452103c06927b2094c7a6879704ca19943f68ab728fe4d4c1c78e770ede483c913911f2046486c07e82068ccb199490f479784a6031416682bf0f291dbe3cb8af4866b2e9419a8ace8ccb1e5c3b78059159d0c0618086648f2f0cd46114795818a230c16382cc848b33743c182530dce572412241058f2a2fc2076c069020a00fc0764795a77a30da300c0590c0241623b8cda900aa36723b0cc1b0ec24494240816a855b0aac15682b522051c6646387188a7b09a429e47639112228c15482b50ec51d9e6b9802f15411d8e88e9207090648123b0cc1b0906123c929474b94ca316461b888d1889001e003874a820b001c082475f800e217a2dbc0070b6d0df6003837c8cf7001c33d45c5800e17123aec0071665091600382448143001c05041a1800e06823acc00714491d4600389c08547001c151472b800e2e820acc00702b1044e00381128377001c0dd4707800e232a382c0070ec51b9e00388c4821b001c08645ed800e17b2368c007127917ce00385f28d9f001c50f46cd800e2b9a35bc00714211aa6003885c8d47001c4fb4693800e20c233fc00713b919e600389bc8cef001c368466b800e268a332c0071349198e00389368caf001c41343b5800e0ed2321c0070ec1188e003875c8c2f001c35b4607800e19e208dc0070235176600386648b43001c3314535800e14d2299c0070a65167e0038d1e8adf001c3214463800e118a1e1c00707851586003940483ef001c0fb4183800e060a093c007024d027e003809e8a7b53fc1e844ad9032281a21ec8692949105694192f712a21ae497943f5800e19fa1c6c00713d50e2e003822313110826003846304120a0a1c4c4b908f10dee003898c86d3197c54642fd82fa566a171c38f0155084e003821285270424adc426d85264b6c20292f48187550c2fa87d08183001c4ab408f84b6151a030ca2f14862cea026c0071e6601340038f330292090402088b7010e030c06380c503e607ec3728e7327de023c2ab85330182045417e826d05c633749e8839d06f61d240e98d950a622f245e88bcb178201845d742e3810e01a41b9893b03a6258a0a4c2e31d220522171c0070426094e003804c842716641294149800e03144a28241008222dc08480c3040207ec61981cd011e155c26f8cbd280903069b493e6810f031402c80870082052413982751e66084c73980c107c109b6ab6817906e9030613680c3018e0304a2293690942091c2cf84b723262adc145d249243e57cc926425fa492169491a4213800e07cc0fd960f0a65081e248804f04c248920a4c0870082095c047c6e5000e01341414087800e05240478a5f018a081c13d808729da0132103c149011e031413b85f500b2187c4a541658b0215ec92d4149811e09fc0038a5f0ac203140608ca9018e07cc0fd853d050a1dc446581490e463772077c3d92471023e1b4855500b2031c06080d505e6023c07782e31296104c20883f5232a44ac4ba858709a6494424384292c2e0b6c029827723a103be1ef808f800e1dc404780a303a625d42aa933908220b8a047c007018a08040f981fb0d52023c02183e0811f0a1413f8539132e137a03dd09b07c1019e003872b0d9d00ee3e28b01163d001e003806704b200ec13f4073842628b455e4007a0c2001a01dc3df000f019c21e803b011e03bc75c816500f6365c0038eb71462378c0398f331dc9059621e808f051503be0478d4501de00ec033843d0b7a096413f81650012256a0b2c08f012628c40558f3300f6068c57440ef8076019c21e838d0712035403495ab01dd00ee01d808f8eb21d443af838913ce305201dc20702ca10f46f1803b0716365c03d825f1ce23adc79982791d2a3b940478eb90b0612444088b071a890e2e21e828b882a3b2a103c1651462081c6cb828b1dbe10f420f84091daa3b143988954851710f41038a3112b1081e518820682cb05940498edb040f1d641c582070ea21d7c1c483731dc630520b2cedb00b2019c6e38e711d5a0af4256400780ce169c21e807b0516059412f803d118e28c43ed8dd31b364cdc187800680e7124403940ef80a600c42bc85a701dd0a2e3b3828a8aa7197cace454d8942092a1afc66b0d99037685980dd2495094e022824102fa1b5c129874b0f2d0c2e06d80e321d901e62508078809f15f4329802d0616) (ReplayFast.packedGroup 6 0xa7616791af1231046e10281d123c20dbc0e680a306e2046c8308c3304e6156c7dc817d06a60cc410084611231046e10281c306de07340518371050e05f413f835315fe0c848d7811b20fe2e5c1f74293825e0e2a102cfed03d7028c00441cf844604bc30b41c181460a1c468897e836f16844cd4125850e2e642748451293104468c791230a9e4932086c14b071503ce6008a7f2901028e07880f301464c3c830858d0f0d028e07980a3267103ce079953f1e96028c08688b7024a06dc0e680f90222095c8c74111a24648ac0d185870222074c77e41b7a45603e40d181b7039a448a0dbd24d0b061244088412586e23d2c02c80c520290436143856b0abe09044a693b90c1e074ca27829d12ca25a4ab9895e81e70894a5f8287044a03c438780f500b2021c143822506de068c3968731024a1ddc03488b909a2031c42080f3021a41046f3819e824b0894ade84db01e5044e09a828706e20c9c260410f81b212fc2e440a7817a27f48bd405180d22b1a024c779196616fa019d0eb0c6e43b2001c03307ba000c377403380061bbc3e580a70066070439f87b30f220f643ef810f00a21c340db847f009207ac034817502f607d2028c3d90fbe01442a9854d009203e424695dc821f1ecc3e583d90fbe029c39f857b03821e440198051021e1c342a9854d009203e40b386a1024a03540e7410f836e0124089835910ea043a0e0c1c107b21f7a0e0c7cb014e014439f87b30dae070402481b70e1a197c56c848d0f5a01e4afe8711080e1c4a0e0c7cb0f66029c39f803300a205f42a981eb07d21c3423f87ac836f121cb1388ea82ab042c01f806919120abc0db81c1120622dc0aa809e83d715e401883b7106e21b401985290a562b6c768846901f238720e7c1a31709029e0288f330065000e21d8003006601443ef870d014e15642c88713080e1c4420e95cb0f59029e02880030e1a197c21d87df077a00cc3e583e107a21b4c42295c310a2073c38984070e22107404287ad09a6029cafd41cf80a21c7c38a8463274227a438883ed0e8d000e21d87df000611fc24381eb039e043a0f5c049022700cc3ce82930f59000e00188370f1e044a001c5290a56073c23484670006152c1db41cf90de210c089409ba08a3acc76e836f162900ce39a803300a21084389809b08120814388409b80660ec4171403383d61f7c39a8049006614b43e5906107b21cfc1ef86ef0f66073c42587710fca026c70141eb80a251b43ef41cfab9a0f446ba410f8cb2040c23740a789461c842f6405183d61be439a80a700a2043c38681cf0fbe1244024803f2c11073e0f58735261e41842c6873f0f6614b41ec87cb115e1bba087c48509121f7c0248043039e16a2028c0a703d61cd437c80510fbe010c087870d1e8621c4428890103a61d1c1f68e770e21043e05381eb0e6a01443ef80430a5a14a4295852703fa51bc2af810f199a33c467484730c15043e02887df014e07ac39a852d0a56043c2588cc8821f4d9c2588199282a0cd426a810f0466167a028c0a70df2014438981eb0e6a10fc39f831b0e1a13cc0e984070e22572c2b38b85152913ce203871109a64f3403c8668863700f418d8f42887f07ac39a80a700a21c4c02084070b361c42053c0510e261eb4053841d0fbd029e3d680510e261be40f587350a5a14ac021843f00924184a37873f0b1a1ecc1ec87cb0dde35cc02a80a6887f1eb421f86f907be1ecc27984310e1913ce2958f4310de210c3e583d92b521bba21fc6f90902122c247870d0fbe0124218d4770ab6506425c85c883d701440f58712883f042c72d41eb88421f7c1ef90610f661f2c39f83d903ba168c37741dd856a380a028c6f900a210ec3ef8735006e10c438684090e2217a4a1f87b303ba01240f5848b0f5a1ddc1bf41dd806e10c438684090e221d0424888370f1e07ac3d983dd03b907ae01b81eb0dde01e420f87ac88770f7c1ec87b30f961bbcae6884b0fca35cc830873e85c71cd43d6841f0fbd07ae12693752b990776377811387a21f2a028c7ed05c617a40288b172bae57fc37c81eb0c2253ec293805928fe1f7c2788bcb16f608c43bb861101da124424281dd1bca382c39280bd02261b3a171d4fb0e221f7c02880690df20b8c245848509221eb438691ad00910b8e0f5874707da213441b885310e61be402880691e861c3420287ad235a1d04024405183d6014430882e32bfe51fc055841586e246ba171c059015614a429387e883bb122c2488e1080a31844055828703ba513c28a8051264e3b5c75f803f0082500456c8e2c83d71fb40f5953d00b214b42958527178a53045e941eb9ec60b8a0eec7450a5207740f5873b0a4e2f6455282d51a190f46296852b2c190e4e02c824e866b11d4a0a85131709080e2ed820317350bde1ef93c4859b01543454199915211d203dc3df00f5024627e84f317b101ee04884bd0446066402381d5097207ec25f83d90b8a24cc21d82cd00f61c8c29a80bd153a12f40348ac0859b14bc38780590ec106660cc8227844601a409680188333024499c946f0b262c642ad906108f60f6425e8069003e10fc560852f032b05f4142409187be18440488195025a04bca3b85590332005c0d041958122352c25e8519044601a40ea84b903f6065411384bf0b8a2e246ee8ac10a5d024625e85190446))))) (q (q (q (ReplayFast.packedGroup 6 0x46bca5580ad27de01042ad80b12436488c9938405243902c605894d90c5d02c6184814f283618ba056d4ab024a18bc9fa408d815a02340e680a300320dc48d782871582492c9238423215502b604681c303720734051805f00320dc48d780ad05c6032c1518943124102b6046836f039a4784051801906e246bc02f80ad008e2462056c1c3037202c461980c9015a0a8a058c5570ab6384c7dc88fb0a6502b612388fa811b006402f80ad0e4e06e40e681c30e3634dc058827d0cf205e404686630146007c14386ab0652027c06584cf098103260e181b902a60a8a058c1cd0032028c1b891af27423fb43da40ad86de0a1c051801906e246bc5609247103e47bc9268fed2456122c69b918f0e960aa45c9406b9a6e0a1200cc36f003201ac02f80a3003e034458c80ad01920b3a056c06b06de0064111940d289e044429f8567015a089c23d40ad8146017c00c801f00d60dbc0688091281a044409282230a7e0a5c056811b06e214c4058411b803e010c5a74111837204b409786ed0cfd0346088811b00be189c068806b017a0444a3f801900be028c1b8812501261fe4a55874a824b088ca1481d48237006402f80a3003e27cc064c2d104ce08040648b6882230064111806b00be17ac441808b03aa034669b887e816329ec5ae8756815b0064111806b00be052ca8183b90ebe47841b7943c803301ac02f80190eb62c64313836f015a540cb1b82650a7e2f1c19540ad8032017c05e862d01460dc414380ad27fa2b0490f40ad8baa172a00cc01900d6017ca82826523c20dbc4f940918efe167200cc06b00be024400c877f0baa143a00cc09100be01ac0518371050e4ff400c81cd166e41844b78b97145500661b893fd01220dbc02f806b01460a1c00c80ad0ba654545608b9d051500661818305003a00642b38c6c815b017c03580a306e20a1c0d180b111a22e741f780ad05b61f9c4b740b180d6017c83093ef166d02461b783710d4627cc134809127fa1ddc356805f01460a1ca6095171582513c93d921f00b2235a048c6a30e361c9c2fb836f00be01ac0518371050e1754ada869b2a2a545c5608419012214bc0e68fed07fd02460d38a7b0cca241a035c73103a60dbc28a951509b201ac83093b480d7028c1438ac10e62074c1b8897f173a049202fc05f06de54540518371050e2b045ce809080bf028c1b891af01a20dbc02f806b050e046c048c0d106de017c035809101460dc438181a312fe04449c480b1024b28e40928b8e82372e5c52a8ac081a3017c0518371050e2e7400487310dc2234454e408d8d461c6c05183710e4e305439891bf17d5017e04880a306e20a1c1b781d300be02349c4811b00b246bc0688d210a5e29ea08dc36f011a074c035809101460a1c38181a327121d841d68110811b017c03f80a313360232058d18f2426448c537817f1ab9023603580910162074c04681a3015902c605183711739017e04681d300d6017c04880a306e2068c366817706a60c7423080ad07be39ba056c51d033d0236393805f01460dc438d81c7011a049c0048593133616841928353029a1caa046d1bf03d501ae83080ad01460dc453d827300d609e41f080ad0162149402f809106e2023425c84a106a6139c11f9115061a169c029822b266e229c9fd8d59165a397c24892fc811b0a1c1b880a300be09cc056806b023613041118177235e06249da829d011a2df20c4c04106f5046ea8c91ae816301640518287172d02b603582790a4a09cc04880a306e20a1c056925d2466104c92640ad91a2492491591cf204e00c40568741224502b602985a7100101ae051818880bf1dfc02f86cb0c86028c30785930011017e36f80a30d9602b4830805f00d6046c05880ad01461b2c830805f00d6046c199818e8237007c102827e80d70ccc03580bd031e2c62035c34906de156c182855900be02b483086cb0122028c1b8838d0dea1a4c5ce806b02360b42035c77f0e062c94a0683e5261600743118761106a260438c87e1116601ac85a840d2485046e0fd81f3040206dc0ea405f815a41841b7834901460dc414391af03ae0e3408d829b0aae418413f825904e2017c02d86cd20fe2de45cd8b8f17320b0c51c41d79632072c0df8baa82370dc405690610122028c3bf838d0dea1b2c8d782870e061a4ca37875d09da010c3b08834815b1b2c1b780a3003e0dc405681d7023646bc05e838d03ee1bc4379853c823702b40eb86cb0666028c00f81e5031e046c102c2690ea1063e0518371050e13a460288d116b6063a0f2c0ad06de07945b2827e83cb02b429280910666028c1b882870346067c36e84e9180a180c0c7c8d10d2102b61b783490122028c1b88703034609cc0568a09023646bca558525177a2f9c36e841d224248cc1cc921082372c6416782d301920f92056c6cb015a02c605e8692815b145405884b7015902c6274809106660dc41438ad0815b11dc3e684748123028c00f820502360abc1a48351039a0dc40e181d103722c64a628091235e0c6c2ab94771231024637986f503a20dbc19980a306e20a1ca8a84331582199c1cf8efb12fe0f0c0568b0b016212dc54e818f0122079218dd1af0e0e0b8e8308918855f17442e686c903a21d4214ec2cf2a3226a208dc11b07be046c13b820503a22c641b781cd01460dc414e940d11d9) (ReplayFast.packedGroup 6 0x1fc303815907be005c040807f0c0e08240f882050952007200bc3df040a266c040807f0c0e005c73784a90b4200763668236802f0214041801d002e125c1ef827f003e010c1ec930f29f6182c2ab8ac104e2155435f80bd1be108262d08e6f0bc5081605583df20c2010c0e384bd09620564737837a83ef316461f8af90c92318a051c885014506260c484370c4224bc417835681431c9c05041eb8b2651bc008831f09bd079600c8610834b164c30786430d3e4dcc308801901561ddc70786e104b2090c47884b115820a940d28e6514b2491c87492f3236e413c50a857b02b63a920d2c4a30349078e2c489d683af0f6486b41d585722c742238a26839729e42228a8283931bfc1fa41c3a66e202c3b295328383092425a92fd25f618dc46f80f1149506fe8399141084245820dbd133037e44bc1ef911f037e06dc89741bf837e104c89d41bf88224dcc89b41bd897226e20dbcfe900b244e4899863d07b244c43439061220d06a6987858d20c20a120d3c13502d5067e02c8b9a8093047c2808048806f00dc018803d1fa106463299330831f0504a41418993c62b7c5714183a46221ac914417f88f2201c9ca4177871e52920abc57711fd054e240860882730114a7b80190271053e129827a81db01a409a822501d9053620e8413236d037618580dc829741543849052824b09b414a411b82ea05ec2d0801f07d6234c02d84ce82231cbc21940f38352448a069c5d52b75013e97791bb250e4584958842920a5012e15d82c110d1006600c872d0095000e001804e81a3000c20540cb8006078a064c0031169028e00188a48137000c450407b8e461c5c093404b80f6012c00c83710146032406587230dce026c09340cb8e2e0062064c0c90031028e03d80190146007c2cc87230e2e19ea064c07b0e0902c690f912304be409c91a962d2b4d026e142827f0cee2fea03dc0c900f60f7c05e808c80f7012c00c80d1013602c4a36807a8163248405e874d0eb6006428a85ed28da0e0a04dc0d10032026c058872f0032028c00f865f0f32165c03d40b18146007c00c809b11b6012c1b880b10cc21e642cc80cb262e0a12065c0190146007c04d80b10cc21e642cc827e8163006406881110146007c04d86290c4a236c31680bd0eb6012c1b8828706de23e4069879901e6032c99a800d0162158478141118e5e3642058c0d10161032e05e907f1276032c9fa40f3a0c2032c14240d38b2e166483f872f01e612b2068c09b003203442ad85970222073406941118096071c0de80a3003e006479988db0c5a0dc408886cd0d9e055c1a982a2822300640518435289e3c6c5b740d39cfe028c316836f017a074c079851e81a3028c00f80190c5a0dbc05e87990cbe39fc0e981cd0a3e571407940cb8cbe1d6c7fa8c08813700640658f3301360a12065c09b050a026c058c0c90032166474880bd0eaa1d343ad804b0146007c1b8836f1b22095c8308209050600340088fc3065a1584313885b27fa4fd204dc0c9013602f448c828701462b04064809b017a006499c800f16fa2a7204dc755009600641b88f330136189c3628afe8137071c0de80191e66028c13f82d704fe39bc2d080d28097032c058875b0032026c02581bd0e2e1c8c799822301a209fc0bb820a81a30d1c5d540cb816202f406483df011902c600c87170e4602c402580191e66026c25c80190e4614d438b8127068e0d4435685b904fd026e02581bd039a006479982230136251c4a1856f0e2e1c8c09385350e0a0d0c142409b809607344a380bd009606f400c836f1e66088c051801f06e20a1c4a1809b289609a431686271d8e2b0447b921f0aaa260a04dc9430545012e06480190146012c7489061024a1c8c1a8801f29da16dc03dc0bd1231012e06482230032026c092835106de53b4025853f20fd012e064809b00321c5c3918cd50146007c1b882870196012c2cb867b017a01ec25640cb8136032400c812506a21c8c1a380cb09720df2065c0a30192026c111801919aa07540c88b6f06e20a1c05e84ad267203ca04dc17d00320dbc3918717013641fc14280b1058e23e204dc0190e2e1c8c04d875b01620a1204dc1b900321c5c391812f0136088c051801f06e2536409382850546162c31381c913060bda064c72f003102c60c186e6811b023492583bf24ad0236046922b082e48ba046c41313b1017eadf957a803302340e8808d0e6202340e581bf03a60dbc051801906e246bc28a805f050e147c06485bd0162070483089ca81931ca406483c902f256d434e869b0a6611d413e906123250326468828a81632e645bc8a39105a2e6a056cb9916f228e44238b9a811b02b402f861f011a028c00c8371235e0dbca5580b1271239fc28f40b1811a028c00c8371235e02b482081a3033d02b6046801900be028c00f83710e06068c05680b1012241841b78a09235e03249fe812527de071c0de85570a66384a064d21b244e447c511920e8163418400c808d015a017c1b880b10e4e1c6cade94eb024a0034104838104e2079c9fe40b18032028c20a40ad8032028c1b8906106de46bc04694ab015a165400c805f0146007c1b895bd29d604946c8800d00221c9c06483090ace0cbc13a87430c5e02c2064d4ab096618bc1c040b180be0e02056c08d0032017c051801f06e24784048906106de)) (q (ReplayFast.packedGroup 6 0xf7456482850f0e00244a5408f800603cc0ec813920c2028c1ee812b011d028e830922b01e6000c09c924d03b2487c8138ec9246a028c13a91cf02c205fc90940a3a46a03cc000800302724934830922b0b06409c01881d9243e042c92486b90566504c24b815b159246b41584003814603cc8918003243e070c23c84a1246a125c8138167005a04543d080b10f1e09d49c591ce8147409c07991230006487c0e18479094248d402a8167231e028c484922a8147187c001d12301e6000406881fd0006493432f86d72bfa571420140038006463c813802d01e61164764858512e21f6c3ee878f0f260f7c92483d9246a0324051876681a3448c001918f24560d643f1883d01a21d0492640d198fe0002001c27902b90006001906100060004924858f1625000e00181910509000e00180d124563bf408940d181a2493436b80f3021f165cb1740d181a2000c891918f12e21f743c987db0f1e1614923848f204e00b407984591d92043c91a83df249203240ab80a3aaf256a46d489b50c9e193435a95690c32028a087c3d901a3000c891918f248e123c5a24003a48e03cc001810f032a0a1413f80d106be4934909865301920f64915848b011d043e001924901e6000409c924d03b2487c35c810e83b3011417e4139821604e2001c0f30216491c0c882750006493409cc65f0271000e8e783df245616f4813848b000506461ef922b231e491c56c808d0752122c722924c831b1b4c397946a82671ae4abc40c9a04e49248c78d730fba1e4c3f187a70fb61e3c2bd802f047203cc22c8ec9246a097c1fb83a31b2636a44da889f085a1ac435a861d0bba1784064412ba49a0114120924901e60f64915848b0266491a047d24900021792001c08f000503ce922902701e64934328818d231e00bc2c28191224603fc24481d90fb61f8c3f0886d0f7622cc236812b2212130c0d184fb0e06148492341d98322448c0c6918f01e625c49264191a04e06348c7802f01e64934ad68191249203cc9269245204e1f8c41e81d9270248aa0ecc1d9248a03cc0c69027231e00bc9268c97248e305c18c87091fda492a0ecc18d050a064692280f3249a06341ef922b090a58548c7418d83220004924818d0bee1b944e5418d831a448c69b924a832306341cf9122831b03cc0ae83df04ad05769249061000103ce92280f302ba0634891848720c248aa0c6d46d031a0004924415d82ba03cc9228285031b0f7c369922b08fe4fac923415d81e64914094912309060982079c0f3224651b49158ad91d22463a094c17d01a103ce92280ff204e00b4079921f02ce04a43db87a302ba492475895f704fa48aa0aec3dd022b0a5481340f3a48a044c91580f307be4922079c113245641848c7857b2bea5714079411387622b648c7800104f24922068c13500323762001c053249209e490f803101a2493498e9213061e000c3f787a700da056c36981130d110346029924904f2487c018824d106e20fc99b87a900da0344187833924264e94325868e81a3000c924408fa39e48ac8138031061a093441b9337000720ac1ee9234800348ac813803107423b2408a88eb000220dc405886d03b2448c047866f042613a40c69213130a03f432981910bae3bc41aa80030d6a057410780d0831b23ac41f87a9106e21b499b833300620e84178827303e2473c922823b052e014c6e080ff051e24c4431878d00da02dc10b818c84270454000922b204e23ac41b886d03b2448c047883f0f524cdc1998031248e084c178827303e2473c922829700a63704147893110c601b405b84c7042e16d2109d247224648ac90986fb0ca6010411f835483e34e54139830d1b3e473a047d22b249a0da49228579151a192c144849718fe0da4922808f02b60eac79980f2811f1b5ca768599095609042609513011e0d4c0f8837883b3045400081d9042649320ecd22b204e0454000857911d620ec459804505fa49143288c97248e08fc33e41158b7a0f84120922b022a448c0228e91249a122c2429247248a0bf4099c4a1021611dc26a8ac917ee484c92685bd243e0be48e789ad121e19fc9a181330b96144c26041158b7a0f84813922b0922121c926924506d2153490f8115048d000691590270062487c475883f0f7a1ea40ec912302ce000403641d9a43e409c91588eb10721e4c41d88b303b23a4492641d9808a15e435c93412b2a08fc90981d9248d0a5e3cd88ea81e70464079826198fe491a12bd24d248a48ac12b8279231e121c56c4257a456491424380ff204e098490f41c38666409c016816703860a148c7825724560d643f187a707ba0a56afb923484af0ccc30f81c38386473c13a906104ad09f61ec923484af49248138247a42603f49158eb102323bf40b385d7048e49320e1d21301fa0c3c813802d02ce014c0e187a100d9091e2438739248908fe38494eb249508de2b5855f0c1d02060be8080845717540bc422787c20fc4aef415182a20f3462d420b826a33d40db4209ac62081609a81b6835304d40d4415f83be057c4d041a9ac6224ec0db416b8d12547c0b54159930e33d41748c4081e703cc855410985ba0e52054c2ad05564444154911c8103042477d407d883601f203fc6e1237e10e2021c7490a8d005e00b81a8803b013407a401780864ce41298e73008602a400b80430102) (q (ReplayFast.packedGroup 6 0x7c19b806b121e046c0848a648237046c5f881931889046e1108109aa3e0482035c175025e12f41118069003e19fc1c58311032e09ac60f84ef035d016e25e8019005632e40318175019a066c12c812d025e01a400f8c75188604244878191071609ac164402b808a01ac031802503360064344811b008a04b409784bd044601a400f815b0c2e243c55692fd25f243b482992cd0aee1eaa012c05b004a066c03180190d12011408d802b034a069e25e8c568057066c08d805b004a018c00c8689008a056c0d38c3700561c249f6402ba4f240cc94990c900aa00ac1e7806d03b61ea44568d52834f046c02281a5aa3e49e4819929321920f3c913405b8032310c00c84bd18ea00942fb819b039e046c034801f00b6133c044844b23c906460318175019a0064096812f097a01a400f890f0cfe065c52d819103b62d7c532419194b64dfc0ed84eb04a900960cd8259003204b409784bd00d2007c0d2826504d604344878025032231d20c9cab9123906460c8810994b631445388bf9122651f2012c069003e066c0d2826b099e04bc0868089025a243c0d0811b04ca096403180190d1212f40128109032201a400f812d025e09ac086890f04ca064c0d3951f186d069e034801f04d6133c097810d0112046c2fb841b0645064e034819314c62fbc62282dd28c9064e110811900d2064c532951f09fe108424a41938236096448e88910ff607a40c98bf0821301a400f812d025e06940cd826b021a243c1328259003212f453580d9189630f45f98cb903d21fec4148108804b1a2425e802518ae547c872840121dd00963448045023212f4034815b032206b4532951f034e436c87f8fe12142088496f83a30b4a15d4037823d150a294c13787a30d6618dc01280be835b1a2408c821f034e2fc40d6870928ea22744198109186d06b628181d121f5069ea8f84ff21ca101c24a41a58336006434484bd00d228a45ae8b610592046c0c9c1d12a3e1ec2031c4b9033605d4096812f00d2007c03181932889066e02282828327243c149404580320f7c2e981d1039a0112066c069003e03340c941918efa27320bfc02704ce23d2062c0e1018905de1a4822a823701a408d416f87fa09b20b4c94d08790586017839282930524a2d40e1800e03820aec55b0ac5055e35b857081970794598406589ea032a006c00d00c904fe335875882731bf422b412b8efe143a082c5310209049e4b990a2822b140c6064113912a224c3e193c102de077c0d6410b8a0216fc131853a81ef081c07840f38e5e304a076d0e7236a22ac15a92ee81a30dd4064c01906e502b62c2858125f9026e3988c1280bf30fc5598af8808b10ccacf83fe80270d9c5ce803f008e004c0978c7329c61e0c308805e80270164022803f01360e74142827b0b7a004c13280f10159017e29184328027011404d828504f616c405e8013001e0034138805f2aca07cc06482d080bf011404d827b04b20e7402f409b813601443c48235288e151a04dc3672bcd00f602c8b86806f00dc01e8035219900de5b591a2805336545d3819a800b00a401b9339006e00a45938005005e00ac01b930b01363fb4846409b800a00bc015908b21121abc31a809b114e152204dc005005e00ac8458037084e1e3c6d483d9210d00169858037013600d435790112012109c1ef83d9201a40142bb85a5000a1e3c45385c30c6a3fb4807409b806e109c98586af1fa23f647f0858507be0f647ee8fd70b4a00143c788a70b8618d47f68fde806f00dc5fe90030056421201dc3570076112449740918b2a1b44afc872d062e0ed2047d631034d0146047834b06820d34199805900a203445cd80910136036206bc94d001e37c4488409b80b22e2c02c800717321a5c02c8a39150e50e435e409180b22e7c15d80d90eda01643398b8b1732254c570894f00be2b1c1c28697293e02446e085a7112218cc99e80250135034602c8007172d031602c940f15ad0246a4f8895119a05a45c54051800e01445ce408f800e2e72028c34d06820d2c028825900bf01645638b8b01b22e644fc8b9a80a302f4028836d0032001c167940d00be02ac1ef93b480bf0db4a068019094e4ed412e827e80a302f464a8007001241842c9878306820d344a680bd04d209dc3fb812700a2069435640518012164c2b3860e800f0aec05e805901aa01a40bb89fd11860314a5280510032001c047827704e6094c1a9839104624e4c232836d05d61cbca06880501ae1f741538b6d00bd023e003806900b2014466e80190351001e05e94a5118609a44a6805102ee27f404785d5000e0064ab6809100b201a410494472c62397c18340078d06001c1e9408f84a617cc47b4051a77a023c05e89fd00d20d4c0788f4d017a27f4047805900a225aca52817701ae0afc4e38bc31551023e047805180b20142064c1c92a5a0fd2051c6d903921b1c26e408f818a03b415d8105011e04fc05e89fd02ee3d349ec805910362cec08f956d0a4645b407b85d5101245aca348637060d023e02c80bd13fa2e2a033cf3304a5000e02c800181e6000400180c907be48ac047924d1416019c470408f800603241ef80a3011e409c91a8055231e03cc000957d02b646b44e582b112aa17a47358019077503260478003000202c60ca94468147023c079800302160004250855307b2) (ReplayFast.packedGroup 6 0x4be0b0871d0b024acc09792b082ab000405e82d1040207cc8fd811b020a40dc1ee929900aa0e8caa18007057609d48d1802f04ee49ac02c87db0fe623640aa810d00262f5c07c83d503ea43320aac0591736031450b8acd073a04b456a411b82b6041481b83dd2532015413a91a3001a55f49594105800201648ea811b020a468c0aa82bb04f6002400693d3206e014c01781f90b560f7494c41558002046c08295e7029f00340a7411b82124ac40048282820b163c08d81051c1e4ac208dd0370b1e475400080bd23f60b3c15e93ef0002016486680f11269041608482750bee1b94082410980020334957410596464ed207dca0d2a4a4f82079c4472925017e084805e81d701642e040e5800e45ea069c593284a034a071d2fb25da12248af40d38012187a067c9b528e6229c2238a9e816f1f3c9634075a7fa0e74515402b94fa00aa021d5a123ea115403a403b83f607cc02184e2801b046c067800d07be00ec0979291086500ee00680b7235e00ea05bc00d07be04bc21980b707ba550c56080e3024902de1ee83df0da6162c097811b086602dc07180d32b861a146ee865d2752138c0f781fb2b66151a069c0b7025e0f7c08d8433096200341438781170a151c12581ef01a604ec27240e3a772159c06940b7801a046c1ee8a9b0da60f7c0978125152612c45458695097a075405b80e50b7a00ec07180fb03950396a8994f90739003600680f3019f1b4c344403f8cd24f32006c0f107ba1b4c006812100750036369858b01d6162c36983df017e033c2e780e500d205a40828155024a4cfc44d93b9279a15ac01f800d255a2bd4034850b09fa377400c8abe801b02fc098800d22ba10748b04131a63e414a006c3df017e0494042806901aa01bc3d087a90f464cdc41f87dd02d615fc745814d04ea0104260800d026105ae1ee92cd25ea480c2468a0f237609d401d81ed23bd0556075812511364ee49e6856b007e2494086841d13f6414a086d03702ce450201fc069098200fc0aa802881d703ac397810c82d321ec5d1800b0676041607589c681cb033c082803a819f4ef436982450d1102de8238699072d028646d807a80bb27545a5834f0976275457a805d14ca12dc62b8c590142314ca5e88951122205c3fd834d016e2d1c06781672ade09640f340cf8976299462b8c590ef2039205bd50d068a2fc412c861b05c223a2050cc5908aa2bd40508bf12a1a0f04a5e889511261f0c9e0816d0002016406d8b430356061c616836d17a1028622a877915ea1abc1c3861b05c202dc48b87ff117623a49f286450c8e177c2ba85a718a63a6c3c28185030e0a442e387930fe901fe28280e6801305a405f800900a20002004c009017e41843708593003e05a456086110ae646fc2f3807f019e4d4c1ed80a104fd05a60b48593001105a6308860f1c1e1e0439886432a26151c0f78611050e07ac00441518e0605aa02ec639043601720a5c135130e06da0a1c6d704a504e60a5904e80a30144af3408fa61a023a097c5d52bf1047e15088030305044e08f8112825b18643bc8e8e824304041e2410d9bc204e428c410587ba17540788253020a300c08693d904b6389c373410d8baa09dc12980690ba60bba082c101078a03aea7693b8807700ec08283df01d60434a6383dd078a1d6c3e3800126e625244e5866909a612bc1f9411b8da64faa086c3df01d64dcc82189ca8213114c53b403b87be00ec14f808c80770424078800107be02fc4a493b9028617c41fa856707ba06340788001017e252412988e702361c3c01d8087273100ee034810d0075046e000894901e24f3426980690a86151411480f7165e464c23e410d84a601a43eb4109a6e600041ef894913964ee41d993cd0ace2b04288868d15962a22082c001097a01a446840eb811a4e841d44009817e002206fd1bd03820002066c637033d032e2c0928a817f190405f80cd046e037c4df87770c221cc43bf95b501d617a440a855902f215cc1c78cdd02d20a1469b90610a62135c3da80cb050503ae3088573046e037c05f80cd13ae0c0206fc0cd0c2233743bb8731182601a426080bf02a203ac55b887b0032037a075c0cd0c22337403480bf03ca06a402c828a81bf2e8c10c870f088626bc21740cd8caa094a064cad90e0102fe05f80c90e5a301a064c253017f03c430880c906da01a43988c1306de2d5c39680bf0b7a0e3c2fb93a129f652b41ae94f31ae214c408282bb09ae31640758c36819318440648cdd0c2102fe03880f0816b02d406d80e329de06ca05ac11f099a05b406f87c0816746ec8448423236d01ae0358610811302ac1ff406b80fe01aa03ac49b01b101ae3988439017a0ea2031c2e90001016e05980b5045d011600b83e08057259c6a5402582fa04b40978223004a1bb430b4025805604b4012836b008a0654619855b142500ae11181b9008a016c61985570055016e0228194805714cc1414025897e04b409784bd00d2007c00c8063033609640128175019a00ac65c805b00d6069c5358c3d17e6547c25c82dd18c21a544098b6104d6043447784cf0342243c0448c4b017e1b8c37486eb18d230bc1ad82ff0ed101ae25e806900d630dc2fe810880d712f4034822100d601d45f88a6505ba27bc9bf4075aa3e13fc264873d00e901ae11084bd19720964096812f00d2)))) (q (q (ReplayFast.packedGroup 6 0x441d8802b00020f840788059005212fc25b8a17173603141708033069a2b142ca828304d215a42ae402b84f20034877802b20e643040088fd9067e01b2015c02b00220034877848b21d20ec420f8440805709d40088fd9006200a484880531b5e004400690ef1fb200c4126402982b600aca23802b007200a2015d0730052004407c80bb00560da424390e681f300a400890ef092200ac05dd0c102ce3f62015c01104f209cc7ec90eb000217bc8484029805200ac0068284805300a401590c121de00448448587076200dc12887e11166056c7ec816720e602ec8768ad90ce24dcc09140bb80220ec42fb9447086501b61ee90d6805700ac0048011076231fc219402b80da43bc0049089002241cc4bf936e8053056c7ec80292182059c839944700220ec409a81e5086500a60159089002201b483980290aa243ba036c00900220ec464b8432805700447ec8031076200ac877806d001243b405d90eb01f241cc0ec90e7088219440e28709192e43a207cc0110e8220e43c9892d04e6424205dc06d0dbe0362036c15b1fb243040b39073288e059c839803980220ec469b843280573f6401490c102ce3a4483940298dae0362008d0cd00520044a3690cc8023433483980390b2e00348758fd900da42242bd802b21ae0154af890c1095642dc07e801080db41848664039a19a00a60149061211100a686683df21d600a400290728053047446387dd0f2615ec2de82490056435c08a89b5001200a2015c3d921990046866811d118e1f8c3d380110072430436b806d0056120c9f590e8807315ecaf840119fb2433408e8597001a43ac2bd88c72bba56943ed90c110da12ac85b80110986395c015c13321cd00468668597001a43acaee90c1095642dc00490ed023a231c2bd87e5047200ac86e83a50bba4ce40088b6f21ce19643ec85a503ad00ae866811d21d60f8c05d88c70fb61e3c01590cd21d63f64ad481d68057125c01c802b1fb102ee2bd83df21d500e607c80ff0496439a015c03904a21f743c98497219a165c11c880b0f1e36d424c95a5041e05040b390c1001a12ac98190eb216e439c1ec802b074e435c0c38da9136a02ec352413382ce430436b810e82470ec4874848b0e9e10cc3818610823b00b47ec40f3813203ca02dc123023a016a097c099152d045686090d721d6422409990ee82130164084410d882646cc208850d23860ecc8884109ac6227545ce40cb8b0a032a083c28300ce09fa082c6eb0229040e0a7827e81bf03548db8bdb2591013e03b80bf009e15fc06a89c901be059c1ee910b17b6453206fc0d500de3a0c3d4910b237a20fc3a040b380ee035493a8a03202502b609a81b70103067462b4047801a094a01dc695062900d694692230c6e4a3a015c10305f500a60198000800b01dc0028035025205f477d80f9271a07341ec8c97010210c4139800906660f7c08c802920aa4b3c8de92fb019600aa014c3d904e600240598029209a04e48278fd909023062014c009015a096401787190fb61f8c3f0880b0f4e22cc0148055007657dc99d926325e64bb410b82f5028e054a01dc02f04b21d9c8e295790076085c0a38163216d00a696692c900524b1a01dc105238900d628d807680473d54000400580ee001401183df073e0a02015c0030369008e1cf83df271a0734004812901bd001603b810d073e00241ef80470102325c0be938d026e041c0e683c30166011c0be813701f24e340e68023086200241998119000a477c97c92ef25ea49948768481006a042457a82f50d5e1ad4186831306a6339ca898c56800b10c400290e708464baa002c921086204bc002909123b600d4014c48112d90016023946f07b21fc42ac802b086a0fe4905803b00521d4c0b886af000a25441d7842321d504be270812f081e43a4262848118a904be17692d6821b01dc1ef8282821316141728250820b036c00040e58b5e16b435194a681130d749dd82a280ef022408492b1017e000404480e5206e04249588595025e00040448155020a0424958800924d6016408691af04ca01da086c155000203940448109256200249358059069e043450b41558002022408492b100124abc02c80bf02aa2934afc893e82ab022408492b10002039481b8595025f036c9f790cc821b34dc086411b80b201d2072c08902124ac40048284814703945ce4089800201645cd80a301124ac42ff811b025e00649af8a4e825f0004051812f01e2579a097c12f01124ac4082827724d602ac3e38cdd07ce08c408685a105e504be0518105000209dc93591af01c201a40788b2f0219046e00080890146041413b8059255a10cc08d8019167602ac2828cdd18262dea08dc089000210cc0928085256201645cd85ff0146041413b926b149e0f9c179810c81134dcc956811b23f600040828275234609dc81b812f0fb61fcc02c8b9b0c224e8400c92a11676022446c850519ba304c16f411b9322028c2fa81050b62000413b93b50106049408d8069235e3f2c11688dc8237028c2fa93b501064a84958840f02360fa406a8001020a09d48d1827724d640dc09787e30f4e1b6c8a0411b89d2028c000810504ee49ac02c8b9b235e3f2c1ce810d14ae2b144f28a16814700040828275234609dc9359037025e090c05e805904ca0f74aa1811b02aa26444d480a300e9) (q (ReplayFast.packedGroup 6 0x31e9b080c583c2039a00ac059173611ac00a80c50c22006459d8b9908aa1404b1880c6816b14040af80b4818f0064398813522b9031602c8032802b0024062917b018e00542e782690505005600c877722f600240f189e9002a07ec4a380131d66137a063c00903c612fca5386a70c1a38543c586432a0606f2062d4e30f061842059ce5f016644a205fc13500da054205ed3b52bf610ca05dc4d306fe38242b384a5165239ac5a081bb0cfe0eea059caeb000102b65bb8cf881432e644f28b7880a3014405180a080a3028400581d32a260142050c0170016074c004808c800b0014050400380060432055c0030211017e001805e814f0014576405180060142052c00302950176001805c813f00140ab409b800655aa049c00302b10186001806080e7000c03940918006516a047c00302e5022600195e6810f000c2fe408580062e5a041c00311a101e60018ad280eb000c5364071800a18aa037c003264d01b6001898680d300144c94067800629ea027c00314ed01360019042808f000c5324043800629c2020c00314c100fe0018a5c807b000c533403b800629aa01bc003143100ce0018a388057000c51a4027800628ca00fc00314d1002e00180aa800b007c001c0050016000c14380268017000c1128036800b050c0024003800a011c12980f10056000c03495c507c21b5c26083cd001600cc5d1400b8056000c034800504a6011c07895c507c21b5c26083cd08862adc01d89af001500ee01d802b00d22bda01dc005008e094c078809300560ccc00180692b8a0f8436b84c1079a110c43d800b156e083c50d8501022500de0028009007500ae0158c13000a31fc129402b8976009a014c63500f9009e002868904a5001600280f11786011401f8041001a00f42e983c50f3219a4aa18029024200dc0138069098205742388145285e0624274802a808300fc0148037004e000c0348ba310f6110c00589af156d00fe11280bf004e00ee01d8002807b009c268800280771f1c1ae80f70b3e1c3a01bc0270067000c9cc80c7117100ae105937f015900a62ea80050509009e002828507be03c403c823301ea021c25d808e804719d401d401d800a02aa003d0612b7a0014020800720864c9c4cf4007800a02ac12080050082516cade9061000e074c00e8085023d007600282d8800f0d94a2a8007038e074c331801d169e2e7402c89d5073a008c021807480470994af3401d817a035caf34007817a02946f895e6800b001c01180f1003201040338005007a418400e8364800b03c4003801900d22cbc078800700ce337400c837306ca4fbc830803d017e01341ae87c7013e08cc02080230482009c4a280330106262c0bf8005022d009e37b855b00324d6c0784023800e008c3c187be80470d7405f80f1009a1f1c04f823300ce010479980070006090401e93ef1ce60d9406881790ab2099413586f71c1a062c01380850046145c0808948804722e4001401da91e089a003c0f1017e013447e80bf04620074078400580d212dc4e94003800a000c0048037008e008c001806701e100160148581000a09240018009006e03540158001000e302c066873300aa4b2caef8539014d00ae12481028053000c00480f1005201c48b0402980060024829802f000a4be42bd82510fc620f406a8249133a0f6403b8ad90e82123497e8c7f25e90016023800381e2000c014806d02ce00ac002803f017e01a41f48bb0807f01bc0008bc3050a0034036805900560014042803f09a60bcc027402b80de001403b8001050a016405f806d005646dc2c38bc301bd00ae03b808909161074015408980ee3cb40a691ba80df03c4020803d048200a40028003006e01a41ae87c70002041c32b8059000e02fc1f095df00da059c72f814927321b040488e35096500a6014800080a706fc248865a8053000c06a80e101e202fc1c88231273201b4037804d0f4a022440e830d067900161ef8285000a000c01b80f1000202fc6058e5f02ce03840269398800b0ec4002400381e2000c05f92870afa15d4944800d2509000e001902f006e00a4000809b029200341ee83df016500a60498003205e00dc06a80bb250a09d400080f523a601640038225046208cc0298b3b01c22dec0249617005102ee01b85bd0175000e8ce80030af6161c0149284800740bc8ce80d500064d5c02a927507ba00dc05dc001013702fc990409180d224ea047c39d00d224ec11993bb073a2e6c078807912c6271c07a94c711ce2c5c07593cd2642135c2b3844509e2134ca358b6680f3026c308406d817e01b401b800107be302a036c00300ee02fc01b8069000203c460580470baa40bc49d813119ba4fac0e9808e807b163c3f5403996e2549a01bc003173500ce1739334806332d4242849122b500ae00692fc80530f7c03b40118002004401590890b0e0ec401b802900b200c486b824f0fc61e9cafb8fd880630044015908900b20ec45e18f2d00124ecc219807918fe1102015c031000200ac07890eb019a43b40048033007a02444ed4033805643ac00080cd21da002414190c1006202f400883b107c203c402c8265006618fc21b89db097204fc3084033805643ac00080cd21da0024141826500220ec41f085bb0b2a00cc25c94e30aba1c9c70a4033805643ac00080cd21da0024860811b0063) (ReplayFast.packedGroup 6 0x7602c807100e5006600b800300b2002c0268019162a52aa001c003032a001e00e809100b601a4003802d02fa05d40bd81b118661564141808b010219fa034c9ff0039016e69b801d803a00b603780590c2201a200ed061003a001c0388f33005a016463f806a805b01649fa401da0c2007402c802e803b0164038802d02b6001c0db9227243615f42eb920f071248841d581a3003a016a038c4bd0029001e0038015097a01ea003c333000e01640384081858a030203eca050922248a03dc06f0c2101ce016860318b101be037801900b2002c038c027139501be320806f00b2034c00a8009073a00649b9888b00120214317820480df0054004839d004a0164069801900e617dc0368c410ef60214495888b169618bc04b80c92435016e02d81b080d7009c48c4069840600b2009c01318f10196620815118f100be0138009005a0004209841b00a24292013c02701a600b2013c065004d00ae15a82390b4a15d40ee86870bf21f6a013c3df002e009c2ba906107b2420400090a71fa6132c01480ce804f0f7c03e800080270ba4021400393fe00bc01583df000610cc0139446800700bc009802b07be000c780806f0249000e780802f07be00ac006851d07ba01a4001806b00f601c456d407b859a10449684071a0c6122c82d406ba07e0b3494e400387be00ac08c8003235501a6017802b07be01a41ef800d0a3a104c1ee83df082e40ec166929a80d3104c20b91a6805f0244015802d00020f7c0178413231100ae1ef8009002a12f41ee8d371bce039413d85b30056099403580690c22162400a87810e620ffc2f4807080d70f749d0806a805700ac308954300322e9c138402f805e00b40328249216a00340948284805f00bc1ef8249005a000420b83d901620ada017c02d005e0244852806588360002017c091005e0194242802d08420e0c05d90ac80cb00b462c86031e5900be0488918805b40ac032802d002e00b48ca802f00f6496c1ec800101ba48e43b884450c7500b64e5807b005a023c142407b805a01948ca807b246200344e5925d1e022efc92b407b805a1634a3b4065805a0e7c032402d80ca41848ca83df02ca496c895902b005a231c3ed87e30fba00043c787a70f2635b4077406593960134046404f825e013a02ec2870015016e1b083630532543406840418ed61a540c78065004253a443e8631119100ee02d80c6804b00945a48c3700ba30f42808c3f00761864020844d042202e43bc8ded077a03ec04c8011008a16f47468f59080e01da02ec4bb01b230fc3b98041004a2d24108803b187e186405c805c80971a24a8f88de804b30dc020802515e2085c01d8c3f0c3202e4025828718861db402e404b809630ec0128af10082085c61f803b0c32113461e812d07c6513c62184ff0c022e3a025c03b084e130c03d403b987e0104229803b0976012a02ec2d5171d012e02e8b49009601045c78c3f187a140c5a8405d814630fc61e87790082141404c80c510cd00ee02e8c3500764ff41eb8086807700ec0408087a2f60002040c041187e12f461e94bd112a224c4408855004a2d2461f804107ae3084a6f83bd19b60f8c04c8505084a180c5c7405d986a01742588001187245ec1eb95192a86308412c83bd2b21017661a80d9187a02040128b49010e546461b8259004a2d2461e8a1b112a205c132805d1841021e61f8041101a2fb2040cc3501b230fc0208af1010230841eb8bed0f0a2e3a040c30d06a62912012c4bd004901ee0208c3f187630d41cd8859118201ec27b8c4280f7010461d8c3f186a0e6c42b8891154e30f442c93c1050e2d24108809909f2526a02ed56f007712e461c4025987a00ec04384bf0972036461c8c370eea1a542a08895119a00941998615009700646214025987a12fc06c8775010e00ec2a088931182225444084b918721a5461b8025044626544cc84fd03021ee409e8c21093a127c074845908ba30ec73f8c432a3e427ca1d85ff0c0a17ec53a403b8082115461f4005800a036201cc09b19010016041803900ba0dc425f84b7002a00143bf81770baa0d3409584e9275e083401d853b112a224c3e193c1000201640558ac70066226405a8b3a807704d40408b4d00762e6402c8097001641aa01cc083000a05dc00c85d5097e005401c81350002024c0594005801a001436b8284800b41843418f330e5a1cbc34086c300f6001402586d7167a02bc476409d842203ca044d5e90029021625d801480f3085408540658ed60192013c0270696028a013c4bf00f2009c051407980b22e6c0518033173e0e745cc821f08aa01e41b58105171901e606c80590112028ca868b8b0d2e2e6c019839d1732115410f8b9f1676141c4d9889311824c3435d8637078d00ae308802b001222e414395e9097612c425e80a301b207dc03c844d15e630d46238649188901e602780a48057002400a8001073a028a00ac0150c21009e3c193b0802b021400c801500161cc4013802b00f2140404e90ae80f3002c00a8061216100ae01387310032002c00a802b00f20002015c4fd215e552c015844f0001009e00c8015015a009c5ba8453000102b6398801900161ddc042801500120274857856d0dea033425f84b90e6e39149d081270159033639880190016005439680d3111604d4040806120d5021604280150001))) (q (ReplayFast.packedGroup 5 0x17fc97a401d800600ca003c017042a007c00785012bd622744198007004a326c00386af004a2acc00b8215003e003c28095eb112e1ebc00180331306028c04e801d07ae2e4200ec0170a02007c3bc800f101a026460e801d12ee25ec01d4007800e00a400b85010346009c1998783003e000c9d7803301362e2cb1b80a0804f001c01487830346000ca71802706820822013c01f001e005c577803f01320122003c1a30a46005c3578501003e005401385ff000d00a600b86af003e14040d18015005200b43448523005e1ae41e59304805f068c0168523005216f400f8017042a003c28095eb113a20cc00a9535008602644078079004a2bf41a58034805b005c10a801f001e1404af5889d106600b44868024805b005c0178783059600b2017c339066e00943c1802d800610aa014c01f002e085400785012bd6225446686970346000c35d85650cea0094013836d00722e32013c003173d007e0018b9a803b026403f401b826a019200cc00f0001005e0018b98801f003c06c84bb0105003e229800f007a020c00586110016010c2ff86af097a011c01b85092a3e001c0208543003e08a405f400f8962020a006c87d110e006a005c019050e12f4006800b20c2005c1ec83df001e04d4985844508a600a40368ff9229e1dc48b8400f826a31045cd80a9018601d2005c2870032009c25e8135001e14dc00584b10039003e397800d097a12ec00c95130866017c0288962801b0a1c25e8135004e12ec00c8781001e01dc00680310cda53b4008872f0a8e05bc0f7813b275100360078019005a0444006828706ee1534022402d801e0a1c25e8135004e006429b802b06ee12c423b402b80a601da007c4bb003200b400784b10331003e00b8011050e12f409a906126160f7c1ec802700321c0c00785971852038c05b804d005624e47f8402b8746015401781dd00560ad43ed845f012a1f4a026c3a3002203b4977904d25e219c4015400f802e004414384bd026a418498583df07b2009c00c870328de003c61480e3016e015c06583a300aa00bc20781dd00560ad43ed87e30fba1f4c3c787a70f26025422f842c805f458497e828d25dd003ea37800f003212ec016801700220f7c1ec9061097a53b41fd83f90e5e00643c082872a262a6c027809f10c2184a016c7810a2214dc2a383fb0b2e043c0f780a6804f0174143802700c20042013cc5908a6011a00ec433276a151400e80bd0bb2159c5a0401d93da19b403b841b0f9100660048089097a0a1c25d80030351001e344951f2609000e01680190006001c02c801d00e200bc0ff802700f900be003800d00b200bc14240198032) (q (ReplayFast.packedGroup 3 0x544c344800d00020e740048c9700a2004406d800300560f7c0258c0b18f100360028007004a12ec005800f18f23164a8f951309d203643c484b1097a318c00d8695045231ac374845b00421c2c006841310f2124a003c01d000a12f40038af9001e018a003c007000a12ec06c84b1003a08741c88ab300260ba4033802318c5004e00284bb01b212c425e8391003207da003c0050976036425884bd0016004c57e8c670c923172002c0050007000c5c94005800600cc0028b3b000e007c00b8e81004a0dc44ea836b173e4c349fc8b8c800f13f400b4005802a001c00240158346005c00f800f0a02000c2918b9f002a) (ReplayFast.packedGroup 0 0x5000e009425d801d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35333 : (runProg 6 (evenMask 217) (s35333,get4 s35333 0) p35333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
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
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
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
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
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
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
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
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h84 h86 h88 h90 h94 h100 h102 h104 h106 h108 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3543,(R Z6752 u68 68),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R Z4684 u120 120),(R Z7471 u104 104),(R u79 Z751 79)⟩,⟨(R u38 Z1927 38),Z5441,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2768,Z6140,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z225 65),Z3719,(R Z6903 u88 88),(R u65 Z225 65)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z4855,(R Z7667 u104 104),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z2142,Z5600,Z2142,Z2142⟩,⟨Z2992,(R Z6268 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z3996 u26 26) u90 90),Z7036,(R u1 Z423 1)⟩,⟨Z1280,Z4983,Z7839,Z1280⟩,⟨Z2361,(R Z5854 u120 120),Z2361,Z2361⟩,⟨(R u127 Z3166 127),Z6444,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z612 u68 68),Z4340,Z7200,(R Z612 u68 68)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5322 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6028 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3293 127),Z6626,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R (R Z6793 u68 68) u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z768 15),(R Z4744 u106 106),(R Z7506 u88 88),(R u15 Z768 15)⟩,⟨(R u38 Z1943 38),(R (R Z5510 u26 26) u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2826 63),Z6167,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z275,Z3767,Z6945,Z275⟩,⟨Z1075,Z4890,(R Z7741 u104 104),Z1075⟩,⟨(R u108 Z2217 108),(R Z5688 u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3051 127),Z6312,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z474,(R (R Z4066 u26 26) u90 90),(R Z7085 u88 88),Z474⟩,⟨Z1375,(R Z5036 u106 106),Z1375,Z1375⟩,⟨(R (R Z2399 u102 102) u106 106),Z5890,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3215,Z6538,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4401 u26 26) u90 90),Z7249,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5341 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2595 49),Z6056,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3351,Z6660,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R Z6847 u68 68),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4791 u86 86),(R Z7544 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2029,(R (R Z5540 u26 26) u90 90),Z2029,Z2029⟩,⟨Z2881,Z6199,Z2881,Z2881⟩⟩,⟨⟨(R u79 Z328 79),Z3847,(R Z6975 u104 104),(R u79 Z328 79)⟩,⟨Z1153,(R Z4918 u120 120),Z7766,Z1153⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5749,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3099,(R Z6364 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z519 15),Z4148,(R Z7130 u104 104),(R u15 Z519 15)⟩,⟨(R u84 Z1425 84),(R (R Z5088 u26 26) u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2479 u44 44),(R Z5970 u68 68),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3239 63),Z6566,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z708,Z4448,Z7282,Z708⟩,⟨Z1783,(R (R Z5390 u86 86) u106 106),Z1783,Z1783⟩,⟨Z2658,Z6086,Z2658,Z2658⟩,⟨Z3433,Z6703,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,(R Z6882 u68 68),(R u65 Z129 65)⟩,⟨(R Z940 u20 20),(R (R Z4815 u26 26) u90 90),(R Z7614 u104 104),(R Z940 u20 20)⟩,⟨Z2089,(R (R Z5573 u26 26) u90 90),Z2089,Z2089⟩,⟨(R u113 Z2947 113),Z6227,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z370,Z3876,Z7013,Z370⟩,⟨Z1192,Z4954,Z7807,Z1192⟩,⟨Z2343,Z5833,Z2343,Z2343⟩,⟨Z3119,(R Z6395 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z573,(R Z4284 u86 86),(R Z7156 u104 104),Z573⟩,⟨(R u94 Z1478 94),Z5168,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2530 113),(R Z6000 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),Z6596,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4548,Z7387,(R u15 Z732 15)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),(R Z5414 u86 86),(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨(R u49 Z2717 49),Z6110,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3493,(R Z6730 u68 68),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3550,(R (R Z6757 u68 68) u104 104),(R u1 Z10 1)⟩,⟨(R u79 Z755 79),Z4708,Z7485,(R u79 Z755 79)⟩,⟨(R u38 Z1931 38),Z5462,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2775,Z6146,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R Z6910 u104 104),(R u65 Z233 65)⟩,⟨Z1025,(R Z4876 u106 106),(R Z7672 u104 104),Z1025⟩,⟨Z2146,Z5606,Z2146,Z2146⟩,⟨(R (R Z3014 u90 90) u106 106),Z6282,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4018,Z7043,(R u65 Z440 65)⟩,⟨(R Z1286 u90 90),(R Z4999 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2365 38),Z5859,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3194,Z6460,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),Z4356,(R Z7205 u88 88),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5326 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2568 113),Z6034,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3300 127),(R Z6632 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R (R Z6802 u68 68) u88 88),Z35⟩,⟨(R u79 Z788 79),Z4749,(R Z7523 u88 88),(R u79 Z788 79)⟩,⟨Z1978,(R (R Z5519 u26 26) u90 90),Z1978,Z1978⟩,⟨(R u127 Z2849 127),Z6174,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3794,(R Z6951 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1082,Z4897,Z7746,Z1082⟩,⟨(R u108 Z2224 108),(R Z5729 u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3062 127),Z6334,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4098,(R Z7092 u88 88),(R Z483 u26 26)⟩,⟨Z1387,Z5043,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5947,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3219 94),(R Z6543 u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z689,(R (R Z4408 u26 26) u90 90),Z7254,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5349 u86 86) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2607 49),Z6066,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3359,Z6670,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R Z6861 u68 68),(R u65 Z71 65)⟩,⟨Z864,(R Z4795 u86 86),(R (R Z7549 u88 88) u104 104),Z864⟩,⟨Z2038,(R (R Z5561 u26 26) u90 90),Z2038,Z2038⟩,⟨Z2885,Z6204,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z340 79),Z3858,Z6981,(R u79 Z340 79)⟩,⟨Z1171,(R Z4939 u86 86),(R Z7778 u104 104),Z1171⟩,⟨Z2312,(R Z5817 u106 106),Z2312,Z2312⟩,⟨Z3106,(R (R Z6373 u88 88) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z543 79),Z4172,Z7135,(R u79 Z543 79)⟩,⟨(R u84 Z1429 84),(R (R Z5104 u26 26) u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2509 49),(R (R Z5976 u68 68) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),Z6571,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z712,Z4464,Z7292,Z712⟩,⟨(R Z1789 u36 36),(R (R Z5398 u86 86) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6091,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3451,Z6710,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3694,Z6886,(R Z163 u36 36)⟩,⟨(R u84 Z950 84),(R (R Z4821 u26 26) u90 90),Z7644,(R u84 Z950 84)⟩,⟨Z2105,(R (R Z5577 u26 26) u90 90),Z2105,Z2105⟩,⟨(R u113 Z2956 113),Z6232,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z378,Z3881,(R Z7018 u104 104),Z378⟩,⟨Z1202,(R Z4963 u120 120),Z7817,Z1202⟩,⟨Z2348,(R Z5839 u106 106),Z2348,Z2348⟩,⟨(R u63 Z3127 63),Z6410,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z582,(R Z4298 u86 86),Z7162,Z582⟩,⟨Z1499,(R (R Z5175 u106 106) u120 120),Z1499,Z1499⟩,⟨(R u113 Z2535 113),(R Z6008 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,(R Z6603 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z737 15),Z4628,(R Z7399 u88 88),(R u15 Z737 15)⟩,⟨Z1887,(R (R Z5418 u26 26) u90 90),Z1887,Z1887⟩,⟨(R u113 Z2732 113),Z6118,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3500,(R Z6736 u68 68),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R Z6763 u68 68),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),Z4720,(R Z7491 u88 88),(R u15 Z760 15)⟩,⟨(R u38 Z1935 38),(R Z5490 u106 106),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6155,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z244,Z3758,(R Z6925 u104 104),Z244⟩,⟨Z1048,(R Z4880 u120 120),Z7685,Z1048⟩,⟨Z2156,Z5630,Z2156,Z2156⟩,⟨Z3018,Z6290,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),Z4034,Z7051,(R u65 Z449 65)⟩,⟨Z1344,(R Z5009 u120 120),Z1344,Z1344⟩,⟨Z2377,(R Z5867 u120 120),Z2377,Z2377⟩,⟨(R Z3202 u30 30),Z6472,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4370 u26 26) u90 90),(R Z7211 u88 88),(R u79 Z645 79)⟩,⟨Z1606,(R (R (R Z5332 u26 26) u86 86) u90 90),Z1606,Z1606⟩,⟨(R u113 Z2572 113),Z6040,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3319,(R Z6643 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R Z6827 u68 68),(R u1 Z39 1)⟩,⟨(R u79 Z792 79),Z4762,(R Z7529 u88 88),(R u79 Z792 79)⟩,⟨Z2015,(R (R (R Z5529 u26 26) u90 90) u120 120),Z2015,Z2015⟩,⟨Z2860,Z6182,Z2860,Z2860⟩⟩,⟨⟨Z300,Z3820,(R Z6956 u88 88),Z300⟩,⟨Z1089,(R Z4901 u120 120),(R Z7752 u104 104),Z1089⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z5735 u106 106) u120 120),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3073,Z6344,Z3073,Z3073⟩⟩,⟨⟨(R Z506 u90 90),Z4108,Z7109,(R Z506 u90 90)⟩,⟨Z1393,(R Z5048 u120 120),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5957 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3223 94),Z6548,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4412 u26 26) u90 90) u120 120),Z7268,(R Z695 u30 30)⟩,⟨Z1712,(R Z5365 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2624 113),Z6071,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3397,Z6691,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,(R (R Z6866 u68 68) u104 104),(R u1 Z90 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4799 u26 26) u90 90),(R Z7555 u88 88),(R (R Z888 u20 20) u26 26)⟩,⟨(R u38 Z2045 38),(R (R Z5565 u26 26) u90 90),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2920 49),Z6210,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3862,Z6997,(R u79 Z346 79)⟩,⟨(R Z1179 u88 88),(R Z4946 u86 86),Z7792,(R Z1179 u88 88)⟩,⟨Z2319,(R Z5821 u106 106),Z2319,Z2319⟩,⟨Z3110,(R Z6379 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4258 u26 26) u86 86) u90 90),Z7144,(R u79 Z551 79)⟩,⟨(R u84 Z1440 84),(R (R Z5113 u26 26) u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2517 49),(R Z5984 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3252 127),(R Z6576 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4500,(R Z7318 u88 88),(R u94 Z716 94)⟩,⟨(R u100 Z1798 100),(R (R Z5402 u86 86) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u84 Z2688 84),Z6096,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3458,(R Z6714 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3701,Z6893,(R (R Z167 u20 20) u36 36)⟩,⟨Z969,(R (R Z4825 u26 26) u90 90),Z7650,Z969⟩,⟨Z2121,(R (R (R Z5581 u26 26) u90 90) u120 120),Z2121,Z2121⟩,⟨Z2968,Z6242,Z2968,Z2968⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3885,Z7023,(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1235,(R (R Z4968 u26 26) u90 90),(R Z7822 u104 104),Z1235⟩,⟨Z2352,(R Z5843 u106 106),Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z6416,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4306 u86 86),Z7170,(R Z590 u44 44)⟩,⟨(R u94 Z1542 94),Z5181,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2540 113),(R Z6016 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),Z6615,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4638 u120 120),(R Z7407 u88 88),(R u79 Z743 79)⟩,⟨Z1912,(R (R (R Z5424 u26 26) u90 90) u106 106),Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z6130,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3506,(R (R Z6741 u68 68) u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R Z6785 u68 68),(R u65 Z25 65)⟩,⟨(R u15 Z764 15),(R (R Z4737 u26 26) u90 90),(R Z7499 u88 88),(R u15 Z764 15)⟩,⟨(R u38 Z1939 38),(R Z5503 u120 120),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2814 63),Z6162,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z262 38),Z3762,Z6934,(R u38 Z262 38)⟩,⟨(R Z1070 u86 86),(R Z4885 u106 106),(R Z7734 u104 104),(R Z1070 u86 86)⟩,⟨Z2203,Z5638,Z2203,Z2203⟩,⟨(R u63 Z3037 63),Z6298,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z4048,Z7066,Z459⟩,⟨Z1366,Z5031,Z1366,Z1366⟩,⟨(R (R Z2395 u102 102) u106 106),Z5871,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3211,Z6492,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4379 u26 26) u90 90),Z7228,(R u79 Z656 79)⟩,⟨(R u94 Z1644 94),(R (R (R Z5336 u26 26) u86 86) u90 90),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2576 113),(R Z6048 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3327,(R Z6651 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R Z6842 u68 68),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4785 u26 26) u86 86) u90 90),(R Z7537 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2024 u104 104),(R (R Z5536 u26 26) u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2874,Z6194,Z2874,Z2874⟩⟩,⟨⟨(R u15 Z309 15),Z3830,Z6968,(R u15 Z309 15)⟩,⟨(R Z1102 u30 30),(R (R Z4907 u26 26) u90 90),Z7757,(R Z1102 u30 30)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5743,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3086,(R Z6354 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4134 u26 26) u90 90),Z7115,(R (R Z510 u90 90) u106 106)⟩,⟨Z1404,(R Z5055 u120 120),Z1404,Z1404⟩,⟨(R Z2475 u44 44),(R Z5963 u68 68),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3234 63),Z6559,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4420 u26 26) u90 90),(R Z7275 u104 104),(R u94 Z703 94)⟩,⟨(R u100 Z1754 100),(R Z5369 u86 86),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2635 113),(R Z6076 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,Z6698,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,(R Z6878 u68 68),(R u1 Z104 1)⟩,⟨Z917,(R Z4810 u120 120),(R Z7563 u88 88),Z917⟩,⟨Z2083,(R (R (R (R Z5569 u26 26) u90 90) u106 106) u120 120),Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z6219,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z360,Z3868,Z7006,Z360⟩,⟨Z1185,(R Z4950 u86 86),(R Z7800 u104 104),Z1185⟩,⟨Z2330,Z5826,Z2330,Z2330⟩,⟨(R u108 Z3114 108),(R Z6388 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z562,(R Z4268 u86 86),Z7151,Z562⟩,⟨Z1465,Z5140,Z1465,Z1465⟩,⟨(R u113 Z2526 113),(R Z5994 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),Z6588,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4532,Z7361,(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5408 u86 86),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2701 49),Z6102,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3467,(R (R Z6724 u68 68) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3707,Z6898,(R u1 Z206 1)⟩,⟨(R u84 Z1011 84),Z4851,Z7659,(R u84 Z1011 84)⟩,⟨(R Z2133 u106 106),(R (R (R Z5585 u26 26) u90 90) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2987 u26 26),Z6254,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z406,(R Z3987 u86 86),Z7032,Z406⟩,⟨(R Z1259 u26 26),(R (R (R Z4976 u26 26) u90 90) u120 120),(R Z7830 u104 104),(R Z1259 u26 26)⟩,⟨(R u38 Z2357 38),(R Z5848 u106 106),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3162 127),Z6426,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z603,(R (R Z4314 u26 26) u90 90),Z7190,Z603⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R (R Z5313 u26 26) u86 86) u90 90),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2544 49),(R Z6023 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),Z6620,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4660 u106 106),Z7433,(R u79 Z747 79)⟩,⟨(R Z1922 u102 102),(R (R Z5430 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2756 38),Z6135,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3531,(R Z6746 u68 68),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R Z6754 u68 68),(R u1 Z5 1)⟩,⟨(R u79 Z752 79),Z4692,(R Z7472 u104 104),(R u79 Z752 79)⟩,⟨(R u38 Z1928 38),(R Z5457 u106 106),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u38 Z2769 38),(R Z6142 u104 104),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3721,Z6905,(R u65 Z226 65)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u88 88),(R Z4856 u120 120),(R Z7669 u104 104),(R (R u84 (R Z1021 u68 68) 84) u88 88)⟩,⟨Z2143,(R Z5601 u106 106),Z2143,Z2143⟩,⟨Z3002,Z6270,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z426 1),Z4000,Z7038,(R u1 Z426 1)⟩,⟨(R Z1282 u90 90),Z4987,Z7841,(R Z1282 u90 90)⟩,⟨(R u38 Z2362 38),Z5855,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3177,Z6446,Z3177,Z3177⟩⟩,⟨⟨Z618,(R Z4344 u106 106),Z7201,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5323 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6030,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3294 127),Z6627,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R (R Z6794 u68 68) u88 88),(R u65 Z31 65)⟩,⟨(R u79 Z785 79),Z4746,(R Z7508 u88 88),(R u79 Z785 79)⟩,⟨(R u38 Z1944 38),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2829,Z6168,Z2829,Z2829⟩⟩,⟨⟨Z284,Z3773,(R Z6947 u88 88),Z284⟩,⟨Z1077,(R Z4891 u120 120),Z7742,Z1077⟩,⟨(R u108 Z2218 108),Z5694,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3056 127),Z6316,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z477,Z4072,(R (R Z7088 u88 88) u104 104),Z477⟩,⟨Z1376,(R Z5038 u106 106),Z1376,Z1376⟩,⟨(R (R Z2400 u102 102) u106 106),Z5915,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u94 Z3216 94),Z6539,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z671,(R (R Z4402 u26 26) u90 90),(R Z7250 u104 104),Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5344 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2596 49),Z6062,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,Z6663,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R Z6852 u68 68),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4792 u86 86) u106 106),(R Z7545 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z2032 38),(R (R Z5541 u26 26) u90 90),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2882,Z6200,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z331 79),Z3848,Z6978,(R u79 Z331 79)⟩,⟨Z1154,Z4919,Z7767,Z1154⟩,⟨Z2295,(R Z5750 u120 120),Z2295,Z2295⟩,⟨(R u108 Z3100 108),(R Z6368 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z530 15),Z4160,Z7131,(R u15 Z530 15)⟩,⟨Z1426,Z5091,Z1426,Z1426⟩,⟨(R u108 Z2492 108),(R Z5972 u68 68),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3242 63),Z6567,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4452,Z7288,(R u94 Z709 94)⟩,⟨(R Z1786 u36 36),(R Z5391 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2668 u36 36),Z6087,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3434,Z6704,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R Z6883 u68 68),(R u65 Z130 65)⟩,⟨(R Z941 u20 20),(R (R Z4818 u26 26) u90 90),(R Z7615 u104 104),(R Z941 u20 20)⟩,⟨Z2095,(R (R (R Z5574 u26 26) u90 90) u120 120),Z2095,Z2095⟩,⟨(R u113 Z2952 113),Z6228,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z372,Z3878,Z7014,Z372⟩,⟨Z1196,Z4955,Z7812,Z1196⟩,⟨Z2344,Z5834,Z2344,Z2344⟩,⟨Z3124,(R Z6396 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z576,(R Z4292 u86 86),(R Z7157 u104 104),Z576⟩,⟨(R u94 Z1480 94),(R Z5169 u120 120),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2531 113),(R (R Z6002 u68 68) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),Z6598,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4552,Z7394,(R u15 Z733 15)⟩,⟨Z1871,(R (R Z5415 u86 86) u120 120),Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R Z6114 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3495,(R Z6731 u68 68),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,(R Z6760 u68 68),(R u1 Z18 1)⟩,⟨(R u79 Z757 79),(R Z4710 u120 120),Z7486,(R u79 Z757 79)⟩,⟨(R u38 Z1932 38),Z5463,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6147,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3738,Z6914,(R u65 Z237 65)⟩,⟨Z1037,Z4877,Z7677,Z1037⟩,⟨Z2153,(R Z5625 u106 106),Z2153,Z2153⟩,⟨(R (R Z3015 u90 90) u106 106),Z6284,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4024 u106 106),(R Z7046 u104 104),(R u65 Z441 65)⟩,⟨Z1287,Z5004,Z1287,Z1287⟩,⟨(R u38 Z2366 38),Z5862,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3198,(R Z6466 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z630 15),(R Z4358 u120 120),(R Z7206 u88 88),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5327 u26 26) u86 86) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),Z6035,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R Z3316 u120 120),(R Z6639 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R (R Z6804 u68 68) u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z789 79),(R (R Z4754 u26 26) u90 90),(R (R Z7524 u88 88) u104 104),(R u79 Z789 79)⟩,⟨Z1998,(R (R Z5520 u26 26) u90 90),Z1998,Z1998⟩,⟨(R u127 Z2850 127),(R Z6178 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3799,(R (R Z6952 u88 88) u104 104),(R (R Z297 u86 86) u102 102)⟩,⟨Z1083,(R Z4898 u120 120),Z7747,Z1083⟩,⟨(R u108 Z2225 108),Z5730,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3063 127),Z6335,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4100,(R Z7093 u88 88),(R Z484 u26 26)⟩,⟨Z1389,(R Z5044 u120 120),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5954 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3220,(R Z6544 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z4409 u26 26) u90 90) u120 120),Z7255,(R Z692 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5350 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6067,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,Z6671,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3651,(R Z6862 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4796 u86 86) u120 120),(R (R Z7550 u88 88) u104 104),(R (R Z885 u20 20) u26 26)⟩,⟨Z2039,(R (R Z5562 u26 26) u90 90),Z2039,Z2039⟩,⟨Z2912,(R Z6206 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z3859,Z6993,(R u79 Z341 79)⟩,⟨Z1174,(R Z4941 u86 86),(R Z7779 u104 104),Z1174⟩,⟨Z2314,(R Z5818 u106 106),Z2314,Z2314⟩,⟨(R u108 Z3107 108),(R (R Z6374 u88 88) u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z544 79),Z4174,Z7136,(R u79 Z544 79)⟩,⟨(R u84 Z1437 84),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2511 49),(R Z5978 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),Z6572,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4468,(R Z7308 u88 88),(R u94 Z713 94)⟩,⟨Z1791,(R (R Z5399 u86 86) u106 106),Z1791,Z1791⟩,⟨(R (R Z2673 u20 20) u36 36),Z6092,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3452,Z6711,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3696,(R Z6887 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z951 84),(R (R Z4822 u26 26) u90 90),(R Z7645 u104 104),(R u84 Z951 84)⟩,⟨Z2107,(R (R (R Z5578 u26 26) u90 90) u120 120),Z2107,Z2107⟩,⟨(R u113 Z2958 113),Z6236,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z379,Z3882,(R Z7019 u104 104),Z379⟩,⟨(R Z1203 u20 20),Z4964,(R Z7819 u104 104),(R Z1203 u20 20)⟩,⟨Z2349,(R (R Z5840 u106 106) u120 120),Z2349,Z2349⟩,⟨(R u63 Z3128 63),Z6411,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z586,(R Z4300 u86 86),Z7167,Z586⟩,⟨(R u94 Z1529 94),Z5178,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2536 113),(R Z6013 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),(R Z6604 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4632,(R Z7401 u88 88),(R u15 Z739 15)⟩,⟨Z1891,(R (R Z5419 u26 26) u90 90),Z1891,Z1891⟩,⟨(R u113 Z2733 113),Z6120,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3501,(R Z6738 u68 68),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R Z6776 u68 68),(R u65 Z22 65)⟩,⟨(R u15 Z761 15),(R Z4724 u120 120),(R (R Z7494 u88 88) u104 104),(R u15 Z761 15)⟩,⟨(R u38 Z1936 38),(R Z5492 u106 106),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6156,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z247,Z3759,Z6929,Z247⟩,⟨Z1063,Z4881,Z7686,Z1063⟩,⟨(R Z2157 u44 44),(R Z5632 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3023 63),Z6292,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4036,Z7052,(R u65 Z450 65)⟩,⟨Z1355,Z5010,Z1355,Z1355⟩,⟨Z2378,Z5868,Z2378,Z2378⟩,⟨(R Z3203 u30 30),Z6478,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4374 u26 26) u90 90),(R Z7212 u88 88),(R u79 Z646 79)⟩,⟨(R Z1629 u30 30),(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2573 113),Z6042,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,(R Z6644 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R Z6828 u68 68),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),Z4764,(R Z7530 u88 88),(R u79 Z793 79)⟩,⟨Z2016,(R (R Z5530 u26 26) u90 90),Z2016,Z2016⟩,⟨Z2866,Z6184,Z2866,Z2866⟩⟩,⟨⟨(R u15 Z302 15),Z3823,(R Z6957 u88 88),(R u15 Z302 15)⟩,⟨Z1092,(R Z4902 u120 120),(R Z7753 u104 104),Z1092⟩,⟨(R u108 Z2274 108),(R Z5736 u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3080,Z6346,Z3080,Z3080⟩⟩,⟨⟨(R Z507 u106 106),(R Z4112 u120 120),(R Z7111 u104 104),(R Z507 u106 106)⟩,⟨Z1394,(R Z5051 u120 120),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5958 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3224,Z6554,Z3224,Z3224⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4413 u26 26) u90 90),Z7270,(R Z696 u30 30)⟩,⟨(R u38 Z1729 38),(R (R Z5366 u86 86) u106 106),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2632 113),Z6072,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3399,Z6692,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R (R Z6867 u68 68) u104 104),(R u1 Z91 1)⟩,⟨(R Z889 u26 26),Z4802,(R Z7556 u88 88),(R Z889 u26 26)⟩,⟨(R u38 Z2046 38),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2921 49),Z6211,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,Z3863,Z6999,Z349⟩,⟨(R Z1180 u88 88),(R Z4947 u86 86),Z7793,(R Z1180 u88 88)⟩,⟨Z2326,Z5823,Z2326,Z2326⟩,⟨(R u108 Z3111 108),(R Z6380 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4259 u26 26) u86 86) u90 90),(R Z7145 u104 104),(R u79 Z555 79)⟩,⟨(R Z1443 u90 90),(R (R Z5114 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2522 49),(R Z5990 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3253 127),Z6579,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4512,(R Z7336 u104 104),(R u94 Z717 94)⟩,⟨(R u100 Z1800 100),(R Z5404 u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6098,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3460,(R (R Z6717 u68 68) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z194,Z3703,(R Z6894 u104 104),Z194⟩,⟨(R u84 Z998 84),Z4827,Z7651,(R u84 Z998 84)⟩,⟨Z2122,(R (R Z5582 u26 26) u90 90),Z2122,Z2122⟩,⟨Z2976,Z6244,Z2976,Z2976⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3886,Z7024,(R (R Z403 u88 88) u104 104)⟩,⟨Z1247,(R (R Z4971 u26 26) u90 90),(R Z7827 u104 104),Z1247⟩,⟨(R u38 Z2353 38),(R (R Z5844 u106 106) u120 120),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3152 127),Z6418,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z594,(R Z4308 u86 86),Z7171,Z594⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5183,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨Z2541,(R Z6018 u68 68),Z2541,Z2541⟩,⟨(R u63 Z3269 63),Z6616,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4640 u120 120),(R Z7409 u88 88),(R u79 Z744 79)⟩,⟨(R Z1918 u102 102),(R (R Z5427 u26 26) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2744 113),Z6131,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3517,(R Z6742 u68 68),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,(R Z6789 u68 68),(R u65 Z27 65)⟩,⟨(R u15 Z765 15),Z4738,(R Z7502 u88 88),(R u15 Z765 15)⟩,⟨(R u38 Z1940 38),(R Z5506 u120 120),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2815 63),Z6163,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u38 Z263 38),Z3763,(R Z6939 u104 104),(R u38 Z263 38)⟩,⟨(R Z1071 u86 86),(R (R Z4886 u106 106) u120 120),Z7737,(R Z1071 u86 86)⟩,⟨(R Z2210 u44 44),(R Z5647 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3045 127),Z6302,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z460,(R Z4058 u86 86),Z7067,Z460⟩,⟨Z1369,Z5032,Z1369,Z1369⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5872 u120 120),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u94 Z3212 94),Z6534,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4380 u26 26) u90 90),Z7229,(R u79 Z657 79)⟩,⟨(R u94 Z1645 94),(R (R (R (R Z5337 u26 26) u86 86) u90 90) u120 120),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2577 113),Z6050,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3328,(R Z6652 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R Z6844 u68 68),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4786 u86 86),(R (R Z7539 u88 88) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2025 u104 104),(R (R Z5537 u26 26) u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2875,Z6195,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z315 15),Z3831,Z6970,(R u15 Z315 15)⟩,⟨Z1129,Z4908,Z7758,Z1129⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5744 u120 120),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3092 u44 44),(R Z6356 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4136 u26 26) u90 90),Z7116,(R (R Z511 u90 90) u106 106)⟩,⟨Z1413,(R (R (R Z5074 u26 26) u86 86) u90 90),Z1413,Z1413⟩,⟨(R Z2476 u44 44),(R Z5964 u68 68),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3235 63),Z6562,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z704,Z4424,(R Z7276 u104 104),Z704⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5370 u86 86) u120 120),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2636 113),Z6078,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,Z6699,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R Z6879 u68 68),(R u65 Z126 65)⟩,⟨Z934,Z4812,(R Z7564 u88 88),Z934⟩,⟨Z2084,(R (R (R Z5570 u26 26) u90 90) u106 106),Z2084,Z2084⟩,⟨(R u113 Z2940 113),Z6220,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z365,Z3873,Z7008,Z365⟩,⟨Z1186,(R Z4951 u86 86),(R Z7801 u104 104),Z1186⟩,⟨Z2338,Z5827,Z2338,Z2338⟩,⟨Z3115,(R Z6390 u88 88),Z3115,Z3115⟩⟩,⟨⟨Z565,(R Z4270 u86 86),(R Z7152 u104 104),Z565⟩,⟨Z1466,Z5144,Z1466,Z1466⟩,⟨(R u113 Z2527 113),(R Z5995 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),Z6591,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4536,(R Z7379 u104 104),(R u15 Z728 15)⟩,⟨(R u100 Z1847 100),(R Z5410 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2705 49),Z6104,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3488,(R Z6727 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3708,Z6899,(R u1 Z207 1)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u88 88),(R Z4852 u106 106),(R Z7660 u104 104),(R (R u84 (R Z1017 u68 68) 84) u88 88)⟩,⟨(R Z2134 u106 106),(R (R Z5586 u26 26) u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2989 u26 26),Z6256,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3988 u86 86),Z7033,(R u1 Z411 1)⟩,⟨(R Z1260 u26 26),(R (R Z4977 u26 26) u90 90),(R Z7831 u104 104),(R Z1260 u26 26)⟩,⟨Z2358,(R (R Z5850 u106 106) u120 120),Z2358,Z2358⟩,⟨(R u127 Z3163 127),Z6434,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4315 u26 26) u90 90),Z7194,(R u108 Z604 108)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5316 u86 86),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2545 49),(R Z6024 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3273 63),Z6622,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4664 u106 106) u120 120),(R Z7446 u104 104),(R u79 Z748 79)⟩,⟨Z1923,Z5432,Z1923,Z1923⟩,⟨(R u38 Z2761 38),Z6136,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3536,(R Z6747 u68 68),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R Z6755 u68 68),(R u1 Z7 1)⟩,⟨(R u79 Z753 79),Z4696,Z7477,(R u79 Z753 79)⟩,⟨(R u38 Z1929 38),Z5458,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2770 38),(R Z6143 u104 104),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3722,Z6907,(R u65 Z227 65)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u88 88),Z4857,(R Z7670 u104 104),(R (R u84 (R Z1022 u68 68) 84) u88 88)⟩,⟨Z2144,Z5604,Z2144,Z2144⟩,⟨(R Z3012 u106 106),Z6272,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4004,(R Z7039 u88 88),(R u65 Z434 65)⟩,⟨(R Z1283 u90 90),(R Z4988 u120 120),Z7851,(R Z1283 u90 90)⟩,⟨(R u38 Z2363 38),Z5856,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3182,Z6454,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z620 15),Z4348,(R Z7202 u88 88),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5324 u86 86) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z6031,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3296 127),Z6628,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R (R Z6796 u68 68) u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z4747,(R Z7510 u88 88),(R u79 Z786 79)⟩,⟨(R u38 Z1948 38),(R (R Z5517 u26 26) u90 90),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z2846 127),Z6170,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3774,(R Z6949 u88 88),(R Z294 u86 86)⟩,⟨Z1079,Z4894,Z7744,Z1079⟩,⟨(R u108 Z2219 108),(R Z5725 u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3057 127),Z6318,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4080,(R Z7089 u88 88),(R Z480 u26 26)⟩,⟨Z1377,(R (R Z5039 u106 106) u120 120),Z1377,Z1377⟩,⟨Z2401,Z5918,Z2401,Z2401⟩,⟨Z3217,Z6540,Z3217,Z3217⟩⟩,⟨⟨Z676,(R (R Z4404 u26 26) u90 90),Z7251,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5345 u86 86) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z6063,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3355,Z6667,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R Z6855 u68 68),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4793 u86 86),(R (R Z7546 u88 88) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z2033 38),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2883,Z6202,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z334 79),Z3849,Z6979,(R u79 Z334 79)⟩,⟨Z1167,(R Z4937 u86 86),Z7768,Z1167⟩,⟨Z2300,(R Z5751 u120 120),Z2300,Z2300⟩,⟨Z3101,(R Z6370 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),(R Z4164 u106 106),Z7133,(R u15 Z531 15)⟩,⟨Z1427,(R Z5095 u106 106),Z1427,Z1427⟩,⟨(R u108 Z2493 108),(R (R Z5974 u68 68) u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3244 63),Z6568,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z710,Z4456,Z7289,Z710⟩,⟨(R Z1787 u36 36),(R Z5393 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6088,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3437,Z6706,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3690,Z6884,(R Z139 u68 68)⟩,⟨(R u84 Z948 84),(R (R (R Z4819 u26 26) u90 90) u106 106),(R Z7616 u104 104),(R u84 Z948 84)⟩,⟨Z2099,(R (R Z5575 u26 26) u90 90),Z2099,Z2099⟩,⟨(R u113 Z2953 113),Z6230,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z375,Z3879,Z7015,Z375⟩,⟨Z1197,(R Z4959 u106 106),Z7813,Z1197⟩,⟨Z2345,(R Z5835 u120 120),Z2345,Z2345⟩,⟨(R u63 Z3125 63),(R Z6398 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z577,(R Z4294 u86 86),Z7159,Z577⟩,⟨(R u94 Z1481 94),(R Z5173 u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2532 113),(R (R Z6003 u68 68) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3262 127),Z6599,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4621 u106 106),Z7395,(R u15 Z734 15)⟩,⟨(R u38 Z1873 38),(R (R Z5416 u86 86) u120 120),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2727 113),(R Z6115 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3496,(R Z6733 u68 68),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,(R Z6761 u68 68),(R u65 Z19 65)⟩,⟨Z758,(R Z4712 u120 120),Z7488,Z758⟩,⟨(R u38 Z1933 38),(R Z5485 u120 120),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6148,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3739,Z6915,(R u65 Z238 65)⟩,⟨Z1038,Z4878,Z7682,Z1038⟩,⟨Z2154,Z5628,Z2154,Z2154⟩,⟨(R (R Z3016 u90 90) u106 106),Z6286,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4028,Z7047,(R u65 Z446 65)⟩,⟨Z1341,(R Z5005 u106 106),Z1341,Z1341⟩,⟨Z2367,(R Z5863 u120 120),Z2367,Z2367⟩,⟨(R Z3200 u30 30),(R Z6467 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4360 u120 120),(R Z7207 u88 88),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5328 u26 26) u86 86) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),Z6036,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,(R Z6640 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R (R Z6805 u68 68) u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z790 79),Z4757,(R Z7525 u88 88),(R u79 Z790 79)⟩,⟨Z2001,(R (R (R Z5525 u26 26) u90 90) u106 106),Z2001,Z2001⟩,⟨(R u127 Z2852 127),(R Z6179 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3800,(R Z6953 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1086,Z4899,(R Z7750 u104 104),Z1086⟩,⟨Z2229,(R Z5732 u106 106),Z2229,Z2229⟩,⟨Z3068,Z6338,Z3068,Z3068⟩⟩,⟨⟨Z486,Z4104,(R Z7094 u88 88),Z486⟩,⟨Z1390,Z5045,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5955 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3221 94),Z6546,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z693,(R (R (R Z4410 u26 26) u90 90) u120 120),Z7256,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5352 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),Z6068,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,Z6672,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3661,(R (R Z6863 u68 68) u104 104),Z88⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4797 u86 86),(R (R Z7551 u88 88) u104 104),(R (R Z886 u20 20) u26 26)⟩,⟨Z2040,(R (R (R Z5563 u26 26) u90 90) u120 120),Z2040,Z2040⟩,⟨(R u49 Z2914 49),(R Z6207 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3860,(R Z6994 u104 104),(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),(R Z4944 u86 86),(R Z7780 u104 104),(R Z1176 u88 88)⟩,⟨Z2315,(R Z5819 u106 106),Z2315,Z2315⟩,⟨Z3108,(R (R Z6375 u88 88) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z545 79),(R Z4180 u120 120),(R Z7138 u104 104),(R u79 Z545 79)⟩,⟨(R u84 Z1438 84),(R (R Z5111 u26 26) u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2515 49),(R Z5980 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R Z6574 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4492,(R Z7311 u88 88),(R u94 Z714 94)⟩,⟨(R u100 Z1796 100),(R (R (R Z5400 u86 86) u106 106) u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u84 Z2682 84),Z6094,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3454,Z6712,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3697,Z6889,(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z952 84),(R (R (R Z4823 u26 26) u90 90) u120 120),Z7646,(R u84 Z952 84)⟩,⟨Z2108,(R (R Z5579 u26 26) u90 90),Z2108,Z2108⟩,⟨Z2961,(R Z6238 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3883,(R Z7020 u104 104),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1204 u20 20),Z4965,(R Z7820 u104 104),(R Z1204 u20 20)⟩,⟨(R u38 Z2350 38),(R Z5841 u106 106),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3137 63),Z6412,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4301 u86 86) u120 120),Z7168,(R Z587 u44 44)⟩,⟨(R u94 Z1530 94),Z5179,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2537 113),(R Z6014 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),Z6607,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4634,(R Z7402 u88 88),(R u15 Z741 15)⟩,⟨Z1897,(R (R Z5420 u26 26) u90 90),Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6122,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3503,(R Z6739 u68 68),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z6777 u68 68),(R u65 Z23 65)⟩,⟨(R u15 Z762 15),Z4733,(R Z7495 u88 88),(R u15 Z762 15)⟩,⟨(R u38 Z1937 38),(R Z5496 u120 120),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6158,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u38 Z251 38),Z3760,Z6931,(R u38 Z251 38)⟩,⟨Z1064,(R Z4883 u106 106),Z7687,Z1064⟩,⟨(R Z2162 u44 44),(R Z5634 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6294 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4038 u120 120),Z7058,(R u65 Z452 65)⟩,⟨Z1356,(R Z5029 u106 106),Z1356,Z1356⟩,⟨Z2384,(R Z5869 u120 120),Z2384,Z2384⟩,⟨Z3208,Z6480,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4377 u26 26) u90 90),(R Z7213 u88 88),(R u79 Z647 79)⟩,⟨(R Z1630 u30 30),(R (R (R Z5334 u26 26) u86 86) u90 90),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2574 113),Z6044,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3324,(R Z6647 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R Z6840 u68 68),(R u1 Z41 1)⟩,⟨(R u79 Z794 79),(R Z4765 u120 120),(R (R Z7532 u88 88) u104 104),(R u79 Z794 79)⟩,⟨Z2019,(R (R Z5534 u26 26) u90 90),Z2019,Z2019⟩,⟨Z2871,Z6186,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z305 15),Z3826,(R Z6958 u88 88),(R u15 Z305 15)⟩,⟨Z1095,(R Z4905 u86 86),Z7755,Z1095⟩,⟨(R u108 Z2275 108),Z5738,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3082,Z6348,Z3082,Z3082⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4116,Z7112,(R (R Z508 u90 90) u106 106)⟩,⟨Z1400,Z5052,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5959 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),Z6555,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4415 u26 26) u90 90),(R Z7272 u104 104),(R Z697 u30 30)⟩,⟨(R u38 Z1730 38),(R Z5367 u86 86),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2633 113),(R Z6073 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,Z6695,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R (R Z6868 u68 68) u104 104),(R u1 Z92 1)⟩,⟨(R u84 Z906 84),Z4807,(R Z7561 u88 88),(R u84 Z906 84)⟩,⟨Z2050,(R (R (R Z5567 u26 26) u90 90) u106 106),Z2050,Z2050⟩,⟨(R u49 Z2929 49),Z6212,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z353,Z3864,Z7000,Z353⟩,⟨Z1181,(R Z4948 u86 86),Z7796,Z1181⟩,⟨Z2328,Z5824,Z2328,Z2328⟩,⟨Z3112,(R Z6386 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4260 u26 26) u86 86) u90 90),Z7148,(R u79 Z556 79)⟩,⟨Z1447,Z5116,Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R Z5991 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),Z6580,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,Z4524,(R Z7355 u104 104),Z719⟩,⟨Z1808,(R (R Z5405 u86 86) u120 120),Z1808,Z1808⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6099,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3463,(R Z6721 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3704,Z6895,(R u1 Z200 1)⟩,⟨(R u84 Z1000 84),(R Z4835 u120 120),(R Z7653 u104 104),(R u84 Z1000 84)⟩,⟨(R Z2130 u106 106),(R (R Z5583 u26 26) u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2977,Z6246,Z2977,Z2977⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3980,Z7026,(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1248,(R (R (R Z4972 u26 26) u90 90) u106 106),(R Z7828 u104 104),Z1248⟩,⟨Z2354,(R Z5846 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3153 127),(R Z6423 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4310 u86 86),Z7172,(R u108 Z595 108)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5187 u120 120),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u49 Z2542 49),(R Z6019 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),Z6618,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4656 u106 106),(R Z7427 u104 104),(R u79 Z745 79)⟩,⟨(R Z1919 u102 102),(R (R (R Z5428 u26 26) u90 90) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2745 113),Z6132,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3519,(R Z6744 u68 68),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R Z6790 u68 68),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),Z4740,(R Z7504 u88 88),(R u15 Z766 15)⟩,⟨(R u38 Z1941 38),(R Z5507 u120 120),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2820 63),Z6164,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u38 Z267 38),Z3764,Z6943,(R u38 Z267 38)⟩,⟨(R Z1072 u86 86),(R Z4888 u106 106),Z7739,(R Z1072 u86 86)⟩,⟨(R Z2212 u44 44),Z5648,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3049 127),Z6310,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z466,(R Z4060 u86 86),Z7080,Z466⟩,⟨Z1370,(R Z5033 u120 120),Z1370,Z1370⟩,⟨(R Z2397 u106 106),Z5879,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u94 Z3213 94),Z6535,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4392 u26 26) u90 90),(R Z7231 u104 104),(R u79 Z658 79)⟩,⟨(R Z1657 u88 88),(R (R (R Z5338 u26 26) u86 86) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2593,Z6052,Z2593,Z2593⟩,⟨Z3335,Z6658,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R Z6845 u68 68),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4787 u86 86),(R Z7540 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2027 u104 104),(R (R Z5538 u26 26) u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2878,Z6196,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z318 15),Z3832,Z6972,(R u15 Z318 15)⟩,⟨Z1130,Z4910,Z7764,Z1130⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5747 u120 120),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3094 u44 44),(R Z6362 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z512,Z4140,Z7117,Z512⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5080 u86 86),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R Z2477 u44 44),(R Z5966 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3237 63),Z6563,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4428,(R Z7277 u104 104),(R u94 Z705 94)⟩,⟨Z1765,(R Z5371 u86 86),Z1765,Z1765⟩,⟨Z2647,Z6079,Z2647,Z2647⟩,⟨Z3420,Z6700,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R Z6880 u68 68),(R u65 Z127 65)⟩,⟨Z935,(R (R Z4813 u26 26) u90 90),(R Z7566 u88 88),Z935⟩,⟨Z2086,(R (R (R Z5571 u26 26) u90 90) u106 106),Z2086,Z2086⟩,⟨(R u113 Z2943 113),Z6223,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z366,Z3874,(R Z7009 u104 104),Z366⟩,⟨Z1190,(R (R Z4952 u26 26) u90 90),(R Z7802 u104 104),Z1190⟩,⟨Z2340,Z5828,Z2340,Z2340⟩,⟨(R u108 Z3116 108),(R Z6391 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z567,(R Z4272 u86 86),(R Z7154 u104 104),Z567⟩,⟨(R Z1470 u30 30),Z5146,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2528 113),(R Z5996 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),Z6594,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4540,(R Z7380 u104 104),(R u15 Z730 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5411 u86 86),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u49 Z2706 49),Z6106,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3489,(R Z6728 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3716,Z6900,(R u1 Z213 1)⟩,⟨(R (R u84 Z1018 84) u88 88),Z4853,Z7663,(R (R u84 Z1018 84) u88 88)⟩,⟨Z2135,Z5587,Z2135,Z2135⟩,⟨(R Z2990 u26 26),Z6260,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z3992,Z7034,(R u1 Z414 1)⟩,⟨Z1273,(R (R Z4978 u26 26) u90 90),(R Z7832 u104 104),Z1273⟩,⟨(R u38 Z2359 38),(R (R Z5851 u106 106) u120 120),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3164 127),Z6438,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4320,(R Z7195 u104 104),(R u108 Z607 108)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z5319 u86 86),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u49 Z2546 49),(R Z6026 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),Z6623,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4676,Z7459,(R u79 Z749 79)⟩,⟨(R u38 Z1925 38),(R Z5436 u106 106),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2762,Z6138,Z2762,Z2762⟩,⟨Z3538,(R Z6749 u68 68),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R Z6756 u68 68),(R u1 Z9 1)⟩,⟨(R u79 Z754 79),(R Z4700 u120 120),Z7484,(R u79 Z754 79)⟩,⟨(R u38 Z1930 38),(R Z5461 u120 120),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2773 38),(R Z6144 u104 104),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,Z6908,(R u65 Z232 65)⟩,⟨Z1023,Z4858,(R Z7671 u104 104),Z1023⟩,⟨Z2145,(R Z5605 u120 120),Z2145,Z2145⟩,⟨(R Z3013 u90 90),Z6280,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4008,Z7041,(R u65 Z437 65)⟩,⟨(R Z1285 u90 90),Z4991,Z7852,(R Z1285 u90 90)⟩,⟨Z2364,(R Z5857 u120 120),Z2364,Z2364⟩,⟨Z3188,Z6456,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z621 15),Z4352,(R Z7203 u88 88),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5325 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z6032,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3297 127),(R Z6631 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R (R (R Z6799 u68 68) u88 88) u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),(R Z4748 u120 120),(R Z7511 u88 88),(R u79 Z787 79)⟩,⟨Z1977,(R (R (R Z5518 u26 26) u90 90) u120 120),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6172,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3793,(R Z6950 u88 88),(R Z295 u102 102)⟩,⟨Z1080,(R Z4895 u120 120),Z7745,Z1080⟩,⟨(R u108 Z2223 108),Z5728,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3061 127),(R Z6323 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z481,Z4092,(R Z7091 u88 88),Z481⟩,⟨Z1381,Z5042,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5923,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3218 94),(R Z6542 u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z682,(R (R Z4406 u26 26) u90 90),Z7253,Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5346 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z6064,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,Z6668,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,(R (R Z6856 u68 68) u104 104),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4794 u86 86),(R (R Z7548 u88 88) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2034 38),(R (R Z5560 u26 26) u90 90),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2884,Z6203,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z335 79),Z3854,Z6980,(R u79 Z335 79)⟩,⟨Z1168,(R (R (R Z4938 u26 26) u86 86) u90 90),(R Z7776 u104 104),Z1168⟩,⟨Z2302,Z5752,Z2302,Z2302⟩,⟨(R u108 Z3105 108),(R Z6372 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z539 79),Z4168,Z7134,(R u79 Z539 79)⟩,⟨(R u84 Z1428 84),(R (R Z5102 u26 26) u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2504 u104 104),(R (R Z5975 u68 68) u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3247 63),Z6570,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4460 u120 120),Z7290,(R u94 Z711 94)⟩,⟨(R Z1788 u36 36),(R Z5395 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6090,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3439,Z6707,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3691,Z6885,(R Z162 u20 20)⟩,⟨(R u84 Z949 84),(R (R Z4820 u26 26) u90 90),Z7629,(R u84 Z949 84)⟩,⟨Z2104,(R (R Z5576 u26 26) u90 90),Z2104,Z2104⟩,⟨(R u113 Z2955 113),Z6231,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z377,Z3880,(R Z7016 u104 104),Z377⟩,⟨Z1198,Z4962,Z7814,Z1198⟩,⟨Z2347,(R Z5838 u106 106),Z2347,Z2347⟩,⟨(R u63 Z3126 63),(R Z6400 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z579,(R Z4296 u86 86),Z7160,Z579⟩,⟨(R u94 Z1482 94),(R Z5174 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2534 113),(R (R Z6004 u68 68) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),Z6600,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4624 u106 106),Z7397,(R u15 Z735 15)⟩,⟨(R u38 Z1874 38),(R Z5417 u86 86),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2731 113),(R Z6116 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3498,(R (R Z6734 u68 68) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R Z6762 u68 68),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),Z4716,(R Z7489 u88 88),(R u15 Z759 15)⟩,⟨(R u38 Z1934 38),(R Z5489 u106 106),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6154,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,Z6916,(R u65 Z239 65)⟩,⟨Z1046,Z4879,Z7683,Z1046⟩,⟨Z2155,(R Z5629 u120 120),Z2155,Z2155⟩,⟨(R (R Z3017 u90 90) u106 106),Z6288,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4032,Z7049,(R u65 Z447 65)⟩,⟨Z1343,Z5008,Z1343,Z1343⟩,⟨(R u38 Z2368 38),Z5864,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3201 u30 30),(R Z6468 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z634 15),Z4368,(R (R Z7208 u88 88) u104 104),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5329 u26 26) u86 86) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2571 113),Z6038,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3318,(R Z6642 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R (R Z6822 u68 68) u104 104),(R u1 Z38 1)⟩,⟨(R u79 Z791 79),(R Z4761 u106 106),(R Z7527 u88 88),(R u79 Z791 79)⟩,⟨Z2002,(R (R Z5528 u26 26) u90 90),Z2002,Z2002⟩,⟨(R Z2855 u120 120),(R Z6180 u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3813,(R Z6955 u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1088,Z4900,(R Z7751 u104 104),Z1088⟩,⟨Z2241,(R Z5734 u106 106),Z2241,Z2241⟩,⟨Z3071,Z6342,Z3071,Z3071⟩⟩,⟨⟨Z496,Z4106,Z7108,Z496⟩,⟨Z1392,Z5047,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5956 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3222 94),Z6547,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z4411 u26 26) u90 90) u120 120),Z7263,(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5356 u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),Z6070,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,Z6690,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3663,(R (R Z6865 u68 68) u104 104),(R u1 Z89 1)⟩,⟨(R Z887 u20 20),(R Z4798 u86 86),(R Z7553 u88 88),(R Z887 u20 20)⟩,⟨(R u38 Z2044 38),(R (R Z5564 u26 26) u90 90),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2917 49),(R Z6208 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,Z6995,(R u79 Z344 79)⟩,⟨(R Z1177 u88 88),(R (R Z4945 u86 86) u106 106),(R Z7781 u104 104),(R Z1177 u88 88)⟩,⟨Z2318,(R (R Z5820 u106 106) u120 120),Z2318,Z2318⟩,⟨(R u108 Z3109 108),(R (R Z6376 u88 88) u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4257 u26 26) u86 86) u90 90),Z7143,(R u79 Z550 79)⟩,⟨Z1439,(R (R (R Z5112 u26 26) u90 90) u120 120),Z1439,Z1439⟩,⟨(R u49 Z2516 49),(R Z5982 u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3251 127),(R Z6575 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z715,Z4496,(R (R Z7313 u88 88) u104 104),Z715⟩,⟨(R u100 Z1797 100),(R (R Z5401 u86 86) u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6095,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3456,(R Z6713 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3699,Z6891,(R (R Z166 u20 20) u36 36)⟩,⟨Z960,(R (R Z4824 u26 26) u90 90),Z7648,Z960⟩,⟨Z2109,(R (R Z5580 u26 26) u90 90),Z2109,Z2109⟩,⟨Z2965,(R Z6240 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3884,(R Z7021 u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1208 u20 20),(R (R Z4966 u26 26) u90 90),(R Z7821 u104 104),(R Z1208 u20 20)⟩,⟨Z2351,(R Z5842 u106 106),Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6414,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4302 u86 86) u120 120),Z7169,(R Z588 u44 44)⟩,⟨(R u94 Z1536 94),(R Z5180 u120 120),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2538 113),(R Z6015 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),Z6608,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4636,(R (R Z7404 u88 88) u104 104),(R u79 Z742 79)⟩,⟨Z1911,(R (R Z5423 u26 26) u90 90),Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6124,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3505,(R Z6740 u68 68),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R (R Z6779 u68 68) u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z763 15),(R Z4735 u86 86),(R Z7497 u88 88),(R u15 Z763 15)⟩,⟨(R u38 Z1938 38),Z5502,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2806,Z6159,Z2806,Z2806⟩⟩,⟨⟨Z261,Z3761,(R Z6932 u88 88),Z261⟩,⟨Z1065,(R Z4884 u106 106),Z7733,Z1065⟩,⟨Z2189,(R Z5636 u106 106),Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R Z6296 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,(R Z4040 u120 120),Z7062,Z455⟩,⟨Z1364,Z5030,Z1364,Z1364⟩,⟨Z2390,(R Z5870 u120 120),Z2390,Z2390⟩,⟨(R u94 Z3210 94),Z6488,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4378 u26 26) u90 90),(R Z7214 u88 88),(R u79 Z648 79)⟩,⟨Z1631,(R (R (R Z5335 u26 26) u86 86) u90 90),Z1631,Z1631⟩,⟨(R u113 Z2575 113),(R Z6046 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,(R Z6648 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R (R Z6841 u68 68) u104 104),(R u1 Z42 1)⟩,⟨Z810,(R Z4784 u86 86),(R Z7535 u88 88),Z810⟩,⟨Z2022,(R (R (R Z5535 u26 26) u90 90) u106 106),Z2022,Z2022⟩,⟨Z2872,Z6188,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z308 15),Z3829,(R Z6964 u104 104),(R u15 Z308 15)⟩,⟨(R Z1100 u30 30),Z4906,Z7756,(R Z1100 u30 30)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5740 u120 120),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3084,(R Z6350 u88 88),Z3084,Z3084⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4126 u86 86),Z7114,(R (R Z509 u90 90) u106 106)⟩,⟨Z1401,(R Z5054 u120 120),Z1401,Z1401⟩,⟨Z2454,(R Z5962 u68 68),Z2454,Z2454⟩,⟨(R u63 Z3233 63),Z6556,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z702,(R (R Z4418 u26 26) u90 90),(R Z7274 u104 104),Z702⟩,⟨(R Z1736 u36 36),(R Z5368 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2634 113),(R Z6075 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3413,Z6696,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3680,(R Z6873 u68 68),(R u1 Z101 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4809,(R Z7562 u88 88),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2055 u36 36),(R (R (R Z5568 u26 26) u90 90) u106 106),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2930 49),Z6218,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z359,Z3866,(R Z7002 u104 104),Z359⟩,⟨Z1184,(R (R Z4949 u86 86) u120 120),(R Z7799 u104 104),Z1184⟩,⟨Z2329,(R Z5825 u120 120),Z2329,Z2329⟩,⟨(R u108 Z3113 108),(R Z6387 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4264 u86 86),Z7150,(R u79 Z557 79)⟩,⟨Z1464,Z5125,Z1464,Z1464⟩,⟨(R u113 Z2525 113),(R Z5992 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),Z6587,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4530,Z7356,(R u15 Z726 15)⟩,⟨Z1817,(R Z5406 u86 86),Z1817,Z1817⟩,⟨Z2700,Z6100,Z2700,Z2700⟩,⟨Z3465,(R Z6722 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3706,Z6897,(R u1 Z201 1)⟩,⟨(R u84 Z1005 84),Z4836,Z7658,(R u84 Z1005 84)⟩,⟨(R Z2131 u106 106),(R (R (R Z5584 u26 26) u90 90) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2986,Z6248,Z2986,Z2986⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z3986 u86 86),Z7031,(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R Z1257 u26 26),(R (R Z4975 u26 26) u90 90),(R Z7829 u104 104),(R Z1257 u26 26)⟩,⟨(R u38 Z2356 38),(R (R Z5847 u106 106) u120 120),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3154 127),(R Z6424 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4313 u26 26) u90 90),(R Z7188 u88 88),(R u108 Z601 108)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5188,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2543 49),(R Z6022 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),Z6619,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4658 u106 106),Z7432,(R u79 Z746 79)⟩,⟨(R Z1920 u102 102),(R (R Z5429 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2753,Z6134,Z2753,Z2753⟩,⟨Z3528,(R Z6745 u68 68),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,(R Z6791 u68 68),(R u65 Z29 65)⟩,⟨(R u15 Z767 15),Z4743,(R (R Z7505 u88 88) u104 104),(R u15 Z767 15)⟩,⟨(R u38 Z1942 38),(R (R Z5509 u26 26) u90 90),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2824 63),Z6166,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z268,Z3765,Z6944,Z268⟩,⟨(R Z1074 u86 86),Z4889,Z7740,(R Z1074 u86 86)⟩,⟨(R Z2214 u44 44),(R Z5650 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3050 127),Z6311,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z472,Z4064,(R Z7083 u88 88),Z472⟩,⟨Z1371,Z5034,Z1371,Z1371⟩,⟨(R Z2398 u102 102),Z5886,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3214,Z6536,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4396 u26 26) u90 90) u106 106),Z7236,(R u79 Z659 79)⟩,⟨Z1659,(R (R (R Z5339 u26 26) u86 86) u90 90),Z1659,Z1659⟩,⟨Z2594,Z6054,Z2594,Z2594⟩,⟨Z3341,Z6659,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R Z6846 u68 68),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4788 u86 86),(R Z7542 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2028 u104 104),(R (R (R Z5539 u26 26) u90 90) u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2880,Z6198,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z320 15),Z3842,Z6974,(R u15 Z320 15)⟩,⟨Z1148,Z4917,Z7765,Z1148⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5748,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3096 u44 44),(R Z6363 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4144,Z7129,(R u15 Z518 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5084 u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2478,(R Z5968 u68 68),Z2478,Z2478⟩,⟨(R u63 Z3238 63),Z6564,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4440,Z7279,(R u94 Z707 94)⟩,⟨Z1782,(R Z5372 u86 86),Z1782,Z1782⟩,⟨Z2652,Z6080,Z2652,Z2652⟩,⟨Z3432,Z6702,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,(R Z6881 u68 68),(R u65 Z128 65)⟩,⟨(R Z939 u20 20),(R (R Z4814 u26 26) u90 90),(R Z7612 u104 104),(R Z939 u20 20)⟩,⟨Z2087,(R (R Z5572 u26 26) u90 90),Z2087,Z2087⟩,⟨(R u113 Z2946 113),Z6226,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z369,Z3875,Z7012,Z369⟩,⟨Z1191,Z4953,Z7804,Z1191⟩,⟨Z2342,(R Z5832 u120 120),Z2342,Z2342⟩,⟨(R u108 Z3117 108),(R Z6394 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z568,(R Z4282 u86 86),(R Z7155 u104 104),Z568⟩,⟨(R Z1471 u30 30),Z5166,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2529 113),(R Z5998 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),Z6595,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4544 u120 120),(R Z7381 u104 104),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5412 u86 86) u120 120),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u49 Z2707 49),Z6108,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,(R Z6729 u68 68),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3718,Z6902,(R u65 Z221 65)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u88 88),Z4854,Z7665,(R (R u84 (R Z1019 u68 68) 84) u88 88)⟩,⟨Z2141,(R Z5591 u106 106),Z2141,Z2141⟩,⟨(R Z2991 u26 26),Z6264,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3994 u26 26) u90 90),Z7035,(R u1 Z415 1)⟩,⟨Z1274,Z4980,Z7838,Z1274⟩,⟨Z2360,Z5853,Z2360,Z2360⟩,⟨(R u127 Z3165 127),Z6442,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4324,Z7199,(R u108 Z610 108)⟩,⟨Z1553,(R (R Z5320 u86 86) u106 106),Z1553,Z1553⟩,⟨(R u49 Z2547 49),(R Z6027 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),Z6624,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4680,Z7466,(R u79 Z750 79)⟩,⟨(R u38 Z1926 38),(R Z5440 u120 120),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u38 Z2767 38),Z6139,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3542,(R (R Z6750 u68 68) u88 88),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35333 ok35333)
