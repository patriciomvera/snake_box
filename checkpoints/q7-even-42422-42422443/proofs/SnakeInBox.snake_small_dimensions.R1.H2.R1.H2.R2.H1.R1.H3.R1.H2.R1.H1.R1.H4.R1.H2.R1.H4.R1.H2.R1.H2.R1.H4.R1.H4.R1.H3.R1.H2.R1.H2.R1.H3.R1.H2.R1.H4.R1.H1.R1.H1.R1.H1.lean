import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s9388 : Store4 := (node (node (node (node (node (lf 2617319431) (lf 3326247) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416811) (lf 1080969473349779520) (lf 59926672416811) (lf 59926672416811)) (node (lf 105565801365660) (lf 7247921160) (lf 105565801365660) (lf 105565801365660)) (node (lf 62129722499121) (lf 846767994779959334) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282175639) (lf 3318163) (lf 12282175639) (lf 12282175639)) (node (lf 35737416622121) (lf 138546786959400) (lf 35737416622121) (lf 35737416622121)) (node (lf 21743837250) (lf 7785480200) (lf 21743837250) (lf 21743837250)) (node (lf 16577650871) (lf 97864319909936) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269903) (lf 3391869) (lf 1269903) (lf 1269903)) (node (lf 101717107957927) (lf 8855301942174068244526) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040033) (lf 103359462211596) (lf 2040033) (lf 2040033)) (node (lf 14020102025499227619388) (lf 97864320352306) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 319523) (lf 123154966773800) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 12818350128) (lf 1548349) (lf 1548349)) (node (lf 1585337444088922144) (lf 7248150548) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034801) (lf 7785513028) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13892722831) (lf 3506487) (lf 13892722831) (lf 13892722831)) (node (lf 59926672416781) (lf 85764860084252) (lf 59926672416781) (lf 59926672416781)) (node (lf 516151) (lf 91267250044936) (lf 516151) (lf 516151)) (node (lf 1974510) (lf 91267250389030) (lf 1974510) (lf 1974510))) (node (node (lf 3959660571) (lf 3490145) (lf 3959660571) (lf 3959660571)) (node (lf 62125695672361) (lf 1135012667535654952) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 91266713174028) (lf 1695823) (lf 1695823)) (node (lf 1693423836756623464) (lf 5369266224) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 8191210140627507527822) (lf 83572547715096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 136902151184567) (lf 8265123247394833252438) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843419) (lf 7248314380) (lf 1843419) (lf 1843419)) (node (lf 1056887) (lf 103366441992252) (lf 1056887) (lf 1056887))) (node (node (lf 1491111) (lf 95667175669804) (lf 1491111) (lf 1491111)) (node (lf 4094124061) (lf 105015977771068) (lf 4094124061) (lf 4094124061)) (node (lf 7047274535) (lf 7785185300) (lf 7047274535) (lf 7047274535)) (lf 17249018049))) (node (node (node (lf 1187982) (lf 3506497) (lf 1187982) (lf 1187982)) (node (lf 131403384938639) (lf 95660598984744) (lf 131403384938639) (lf 131403384938639)) (node (lf 1564847) (lf 7785021448) (lf 1564847) (lf 1564847)) (node (lf 8389599349) (lf 101166479147050) (lf 8389599349) (lf 8389599349))) (node (node (lf 10478020867438799962132) (lf 3309929) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 3959873587) (lf 864786790262095916) (lf 3959873587) (lf 3959873587)) (node (lf 7852417093) (lf 846770192460890124) (lf 7852417093) (lf 7852417093)) (node (lf 2056315) (lf 7785185328) (lf 2056315) (lf 2056315))) (node (node (lf 6509830169) (lf 85771571003420) (lf 6509830169) (lf 6509830169)) (node (lf 136351858475160) (lf 12818186248) (lf 136351858475160) (lf 136351858475160)) (node (lf 2072733) (lf 7785480204) (lf 2072733) (lf 2072733)) (node (lf 2105535) (lf 12348981352) (lf 2105535) (lf 2105535))) (node (node (lf 57727112241161) (lf 117657408553004) (lf 57727112241161) (lf 57727112241161)) (node (lf 8389140541) (lf 7785406544) (lf 8389140541) (lf 8389140541)) (node (lf 1639371844329750572) (lf 7785480212) (lf 1639371844329750572) (lf 1639371844329750572)) (lf 3350935))) (node (node (node (lf 204821) (lf 3342661) (lf 204821) (lf 204821)) (node (lf 1071961176664227982) (lf 117653515894824) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1153027620231151800) (lf 103359462211592) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121147447) (lf 93465736773674) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319067) (lf 3424633) (lf 1319067) (lf 1319067)) (node (lf 7852154901) (lf 1080969471201902636) (lf 7852154901) (lf 7852154901)) (node (lf 1540295950055694358) (lf 103366441533452) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 16980598971) (lf 7785513008) (lf 16980598971) (lf 16980598971))) (node (node (lf 12953329817) (lf 100065222246440) (lf 12953329817) (lf 12953329817)) (node (lf 103916399648939) (lf 105014501474342) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 4563795988) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 103361341423676) (lf 2023615) (lf 2023615))) (node (node (lf 1523883) (lf 136349106503724) (lf 1523883) (lf 1523883)) (node (lf 8389107741) (lf 7784726536) (lf 8389107741) (lf 8389107741)) (node (lf 1974385) (lf 91266713255974) (lf 1974385) (lf 1974385)) (lf 3408153)))) (node (node (node (node (lf 145138219294726) (lf 3375413) (lf 145138219294726) (lf 145138219294726)) (node (lf 59927477723179) (lf 1117024658647875696) (lf 59927477723179) (lf 59927477723179)) (node (lf 138551150198940) (lf 7784792072) (lf 138551150198940) (lf 138551150198940)) (node (lf 70926084153393) (lf 846767996659007526) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1253401) (lf 3375457) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 864786790262095912) (lf 62125695688745) (lf 62125695688745)) (node (lf 1753294) (lf 7785512968) (lf 1753294) (lf 1753294)) (node (lf 2039929) (lf 12348588080) (lf 2039929) (lf 2039929))) (node (node (lf 1564827) (lf 3416479) (lf 1564827) (lf 1564827)) (node (lf 135802102669479) (lf 9298239982621621616704) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843353) (lf 103361072824332) (lf 1843353) (lf 1843353)) (node (lf 14020102025499227553852) (lf 97864320385074) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1368103) (lf 131951059927080) (lf 1368103) (lf 1368103)) (node (lf 35738222026781) (lf 12818645040) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450596896) (lf 7785021460) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658034785) (lf 7785480272) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13892968591) (lf 3359035) (lf 13892968591) (lf 13892968591)) (node (lf 59927477723149) (lf 837755296490520604) (lf 59927477723149) (lf 59927477723149)) (node (lf 1581247) (lf 4563795976) (lf 1581247) (lf 1581247)) (node (lf 17181843694) (lf 91266713714726) (lf 17181843694) (lf 17181843694))) (node (node (lf 6107144219) (lf 3514795) (lf 6107144219) (lf 6107144219)) (node (lf 62126769446957) (lf 1135039055815114792) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192783) (lf 91267250044940) (lf 62128917192783) (lf 62128917192783)) (node (lf 1693423836756607080) (lf 115454224400432) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 1318945) (lf 83572547747864) (lf 1318945) (lf 1318945)) (node (lf 136902151184537) (lf 9150566962934502342742) (lf 136902151184537) (lf 136902151184537)) (node (lf 2072795) (lf 7785185292) (lf 2072795) (lf 2072795)) (node (lf 115457138689183988937637950) (lf 12348883024) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12215238823) (lf 100065222246444) (lf 12215238823) (lf 12215238823)) (node (lf 8389107771) (lf 6375997508) (lf 8389107771) (lf 8389107771)) (node (lf 66528037642281) (lf 6979977236) (lf 66528037642281) (lf 66528037642281)) (lf 17248952513))) (node (node (node (lf 1310865) (lf 3547567) (lf 1310865) (lf 1310865)) (node (lf 855780147877691534) (lf 100059182366760) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 11806492703664705601568) (lf 97863514603528) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 991349) (lf 101166479212586) (lf 991349) (lf 991349))) (node (node (lf 103364831715482) (lf 3244397) (lf 103364831715482) (lf 103364831715482)) (node (lf 12483739827) (lf 1080959575597105196) (lf 12483739827) (lf 12483739827)) (node (lf 5570600981) (lf 93465736462348) (lf 5570600981) (lf 5570600981)) (node (lf 8389615675) (lf 7785283632) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805813393) (lf 1080949682140479516) (lf 10805813393) (lf 10805813393)) (node (lf 136352328261784) (lf 105014500835348) (lf 136352328261784) (lf 136352328261784)) (node (lf 794719) (lf 91262686642196) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 12348981356) (lf 2056431) (lf 2056431))) (node (node (lf 57727649128457) (lf 119856431841324) (lf 57727649128457) (lf 57727649128457)) (node (lf 68723839311917) (lf 7785480287) (lf 68723839311917) (lf 68723839311917)) (node (lf 16175194287) (lf 7785512980) (lf 16175194287) (lf 16175194287)) (lf 3211529))) (node (node (node (lf 3691192343) (lf 3211601) (lf 3691192343) (lf 3691192343)) (node (lf 26941189365801) (lf 119852807585832) (lf 26941189365801) (lf 26941189365801)) (node (lf 1153027620231151776) (lf 103361341259784) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986667575) (lf 97861098684464) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319063) (lf 3449251) (lf 1319063) (lf 1319063)) (node (lf 7852236821) (lf 1135012667535654956) (lf 7852236821) (lf 7852236821)) (node (lf 1843415) (lf 12348915724) (lf 1843415) (lf 1843415)) (node (lf 16846119099) (lf 97864320057394) (lf 16846119099) (lf 16846119099))) (node (node (lf 12953329809) (lf 105562780467240) (lf 12953329809) (lf 12953329809)) (node (lf 9224227824150620029098) (lf 105014769516586) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 5369102356) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 103361341620284) (lf 1958079) (lf 1958079))) (node (node (lf 12483674283) (lf 138548129792044) (lf 12483674283) (lf 12483674283)) (node (lf 68723570745373) (lf 91262015406088) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129856946225) (lf 91267250126886) (lf 62129856946225) (lf 62129856946225)) (lf 3424537)))) (node (node (node (node (lf 1188972293469052934) (lf 3359031) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 33538393350157) (lf 1135039057157390448) (lf 33538393350157) (lf 33538393350157)) (node (lf 532543) (lf 91264028819464) (lf 532543) (lf 532543)) (node (lf 62129454063665) (lf 91266444984358) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1261025489527685140) (lf 3408225) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 62126769446959) (lf 1080959575597105192) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794255) (lf 7784792076) (lf 1794255) (lf 1794255)) (node (lf 1693423836756623476) (lf 12348915760) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1237135) (lf 3359103) (lf 1237135) (lf 1237135)) (node (lf 9076653868811560468630) (lf 8265105228598277226574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2039961) (lf 103361341259788) (lf 2039961) (lf 2039961)) (node (lf 16980598973) (lf 103366441893948) (lf 16980598973) (lf 16980598973))) (node (node (lf 88859811084653856798556166) (lf 136349106503720) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723839311931) (lf 7785406512) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450596896) (lf 103361072824340) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8657969249) (lf 7785513040) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10738606222) (lf 3522875) (lf 10738606222) (lf 10738606222)) (node (lf 26941189349415) (lf 1080949679992438812) (lf 26941189349415) (lf 26941189349415)) (node (lf 1564859) (lf 6979715080) (lf 1564859) (lf 1564859)) (node (lf 2097393) (lf 91267250585638) (lf 2097393) (lf 2097393))) (node (node (lf 6107389979) (lf 3539297) (lf 6107389979) (lf 6107389979)) (node (lf 62126769446953) (lf 819750793317302316) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271053890756686) (lf 93461709930508) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712130745) (lf 6979878960) (lf 16712130745) (lf 16712130745))) (node (node (lf 2214830105) (lf 1080947483117223960) (lf 2214830105) (lf 2214830105)) (node (lf 105565532897432) (lf 9298140915524447191126) (lf 105565532897432) (lf 105565532897432)) (node (lf 1794205) (lf 7248412684) (lf 1794205) (lf 1794205)) (node (lf 2105595) (lf 12348915792) (lf 2105595) (lf 2105595))) (node (node (lf 26940786663433) (lf 102264245534764) (lf 26940786663433) (lf 26940786663433)) (node (lf 68723570860061) (lf 12818677828) (lf 68723570860061) (lf 68723570860061)) (node (lf 1621357445551800360) (lf 7248412692) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 17248821441))) (node (node (node (lf 1946361877) (lf 3195205) (lf 1946361877) (lf 1946361877)) (node (lf 1071961176664260774) (lf 102258474057768) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 106115557171361) (lf 97863783038984) (lf 106115557171361) (lf 106115557171361)) (node (lf 1024117) (lf 846770193803214890) (lf 1024117) (lf 1024117))) (node (node (lf 270359) (lf 3252619) (lf 270359) (lf 270359)) (node (lf 1491123) (lf 864793387331960876) (lf 1491123) (lf 1491123)) (node (lf 7852417045) (lf 103358119936012) (lf 7852417045) (lf 7852417045)) (node (lf 8255135803) (lf 115456506216496) (lf 8255135803) (lf 8255135803))) (node (node (lf 12953329821) (lf 9664036904) (lf 12953329821) (lf 12953329821)) (node (lf 33539064487979) (lf 6375997460) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 91266444738580) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 103361072889916) (lf 2056383) (lf 2056383))) (node (node (lf 12483674283) (lf 123154966773804) (lf 12483674283) (lf 12483674283)) (node (lf 4094009373) (lf 103358119641096) (lf 4094009373) (lf 4094009373)) (node (lf 16040714415) (lf 91264028901414) (lf 16040714415) (lf 16040714415)) (lf 3293449))) (node (node (node (lf 5838675991) (lf 3244369) (lf 5838675991) (lf 5838675991)) (node (lf 35737416622125) (lf 123151745122344) (lf 35737416622125) (lf 35737416622125)) (node (lf 1153027620231119008) (lf 6979878920) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16712130775) (lf 97863514603568) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319055) (lf 3506553) (lf 1319055) (lf 1319055)) (node (lf 169332575797298) (lf 1117024657037197356) (lf 169332575797298) (lf 169332575797298)) (node (lf 2040023) (lf 12348981260) (lf 2040023) (lf 2040023)) (node (lf 138555311210682) (lf 97863783284786) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 15100813457) (lf 113259361976360) (lf 15100813457) (lf 15100813457)) (node (lf 9224227824150620029082) (lf 105014769811498) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 115454224236564) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 103361878491196) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33538393350187) (lf 864786795630952494) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115557187741) (lf 3221389320) (lf 106115557187741) (lf 106115557187741)) (node (lf 62129722695761) (lf 801732000116785190) (lf 62129722695761) (lf 62129722695761)) (lf 3490073)))) (node (node (node (node (lf 11745239183) (lf 3424567) (lf 11745239183) (lf 11745239183)) (node (lf 59927477755949) (lf 83565836828696) (lf 59927477755949) (lf 59927477755949)) (node (lf 516155) (lf 91266713174024) (lf 516155) (lf 516155)) (node (lf 17181843694) (lf 91266713518118) (lf 17181843694) (lf 17181843694))) (node (node (lf 101165808427158) (lf 3440993) (lf 101165808427158) (lf 101165808427158)) (node (lf 35737416605737) (lf 1080969471201902632) (lf 35737416605737) (lf 35737416605737)) (node (lf 1786062) (lf 846767993437601804) (lf 1786062) (lf 1786062)) (node (lf 1693419988264583272) (lf 12348981296) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1564815) (lf 3383707) (lf 1564815) (lf 1564815)) (node (lf 106115288719513) (lf 9298167932724164952142) (lf 106115288719513) (lf 106115288719513)) (node (lf 1794259) (lf 103361878130700) (lf 1794259) (lf 1794259)) (node (lf 140754468946108) (lf 103366441926716) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1425575) (lf 138548129792040) (lf 1425575) (lf 1425575)) (node (lf 4094124077) (lf 105015306387506) (lf 4094124077) (lf 4094124077)) (node (lf 876647) (lf 103361341259796) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 7785513064) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10738606222) (lf 3350935) (lf 10738606222) (lf 10738606222)) (node (lf 131403384971431) (lf 9298239962830412316700) (lf 131403384971431) (lf 131403384971431)) (node (lf 1564855) (lf 7248150536) (lf 1564855) (lf 1564855)) (node (lf 8389599349) (lf 91267250618406) (lf 8389599349) (lf 8389599349))) (node (node (lf 12550643867) (lf 3211625) (lf 12550643867) (lf 12550643867)) (node (lf 1466419) (lf 837765192095219756) (lf 1466419) (lf 1466419)) (node (lf 184725470322766) (lf 101166478606348) (lf 184725470322766) (lf 184725470322766)) (node (lf 140754200477880) (lf 7248314416) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 6509830173) (lf 85771570970652) (lf 6509830173) (lf 6509830173)) (node (lf 1116998273120780440) (lf 9150593986731289870426) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2072801) (lf 7248609292) (lf 2072801) (lf 2072801)) (node (lf 2105583) (lf 12348915816) (lf 2105583) (lf 2105583))) (node (node (lf 57727649128487) (lf 105562780467244) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362575917) (lf 7785406532) (lf 4362575917) (lf 4362575917)) (node (lf 1621361843598311464) (lf 7248609300) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3219847))) (node (node (node (lf 1946361877) (lf 3227973) (lf 1946361877) (lf 1946361877)) (node (lf 1071961176664260750) (lf 105557411594280) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 141300197728441) (lf 97864319909896) (lf 141300197728441) (lf 141300197728441)) (node (lf 8121147479) (lf 846770195682263082) (lf 8121147479) (lf 8121147479))) (node (node (lf 221207) (lf 3375481) (lf 221207) (lf 221207)) (node (lf 1523891) (lf 1080966172666970156) (lf 1523891) (lf 1523891)) (node (lf 7852302357) (lf 7248150540) (lf 7852302357) (lf 7852302357)) (node (lf 16980599003) (lf 7785480240) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805780625) (lf 95667175669800) (lf 10805780625) (lf 10805780625)) (node (lf 94905178124558541550665754) (lf 860285396503117862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 12348424212) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 103361341325372) (lf 2023663) (lf 2023663))) (node (node (lf 1425579) (lf 131951059927084) (lf 1425579) (lf 1425579)) (node (lf 8389107757) (lf 7247855624) (lf 8389107757) (lf 8389107757)) (node (lf 131957436039342) (lf 91266444820518) (lf 131957436039342) (lf 131957436039342)) (lf 3326217))) (node (node (node (lf 5838921751) (lf 3490135) (lf 5838921751) (lf 5838921751)) (node (lf 62125695688749) (lf 131948911886376) (lf 62125695688749) (lf 62125695688749)) (node (lf 565315) (lf 7248609288) (lf 565315) (lf 565315)) (node (lf 16712130743) (lf 97863783039024) (lf 16712130743) (lf 16712130743))) (node (node (lf 1564833) (lf 3219847) (lf 1564833) (lf 1564833)) (node (lf 11437512784544503578646) (lf 1135039055815114796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761433) (lf 103358656905228) (lf 1761433) (lf 1761433)) (node (lf 68727329366077) (lf 97863783481394) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15101075617) (lf 117657408553000) (lf 15101075617) (lf 15101075617)) (node (lf 9224227823600260169882) (lf 12819300400) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585337444088922192) (lf 6979715092) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 8658067553) (lf 103361878523964) (lf 8658067553) (lf 8658067553))) (node (node (lf 26941055131661) (lf 1080959577745129518) (lf 26941055131661) (lf 26941055131661)) (node (lf 139101174472891) (lf 6979485704) (lf 139101174472891) (lf 139101174472891)) (node (lf 62129722695729) (lf 101166210711590) (lf 62129722695729) (lf 62129722695729)) (lf 3391773)))))
set_option maxRecDepth 524288 in
private def p9388 : Prog := (q (q (ReplayFast.packedGroup 6 0x12c007404f822a002413c80c9016a00ec189832101720bfa01dc069016a095403680f306aa02e41be400f83ae02ec066800f001200ec0298101009e031406c809300fb01f405280ad052101f614b80a30561015e006817f01dd012e02b8008801b00341e783e706de0c7c008804a809f074c03a80c101bd012e12a806d01720e2c06083be801b012c00681d7039e06bc15e819307a50036025804e80130024022800c809f013c14f404b809603da03bc05b0451017613480a504dd012e00980e10096045403e806700ba01da03ec07d01c2012c100825502d609e203ec0e100960454064806900ba01dc100825480ef05dc084825480bb01cc1f7404b8306061405d8077014a02b41488007001a012c02e8105053a083c1084077852e013e039832306020fbc05c80c10629004e027807d00ee004c04383c48027013c03e8077039e074c0eb81c7035e004c15f82bd01aa036a009c1cf00260f1406ac1bf07a100260ed800f001a0024003817680270a8413d80ad00260aea05dc26f015a095203bc1d3039e071c03b408f83e6047a03bc0770112021c1a1407780ee035405d808f015a03c203bc1cf0236016c05d808f01da01dc07981bf04f503ce1c6806d0641035615c82bb030202ec0df83e281770f741ea813706c9024e003809280fb013c1ed83e701760dba027c07d009e03540438089067103c607882be81ab05fc0e781d303ae071c0d782bf057a035406dc191079101f60ae804f078e01f40e981cf038e046406d80f301f601d41c840db839e074c0e38119015602a406d415d809e0f1c07b80d481f701bc1bf40f7830a0f3206dc0f70551023e0e782a101e203e414b832d0511013e02780db030a074c0e781c702ba021c14f808f057e01bc039807701f505760b1808902da0574037832682bb02240ae416d80ea020a0b1c18501df004413b40db830a074c0e781c701b603bc0b140f3855603cc153416383a6073c0e3829f011e01bc039830700ef030403b415d867e0c9c00182f481df03dc07a80ef051e0cb4161411382da047a06ac1d3039e071c06a4061823e07c403040fb837e0c22072c0530019036e1eb83df026e0d9a06ac2bf011e03c407c82b903160a32047c2bf056e03ec072832d0571000e08f80010005013e027808f010e02141a6408f868202241ec404f809e074c0e7808f00de0e1c1c0817f038e058a047c29f02fe0f641f280bb06d9013e02780750225013e0e981cf018201dc0e3804e80ef074c06d8075811e01da027c1cf0182013c0d180ed01aa023c03a40ed82360cb402d825104da03b413d40d581aa05fc15f82b701ca0ae206ac3bd073203540ae82b6834701cc18c404f853e0a8414a804f02fe0cb41ec80e5052d058e15f81bf071103ee14680fb057d05760bf80ad03460ef2089c113010e01f41cc411387b202041ca404f85120a7c150829502fe03b41ec404981d6058a018c153022500b60cc80be801305740048048805300a407481e3009e0cc41138223044a08841058233035600b405c8030819707a406541f7809e00c20f7c1e3042505be0f7816e80c305a4000807100c1000e10c81f70005056e0ad815d024d032e02c80cb045105b60f7816c801f00e400740c1818202d20f8c1f104310266001809902d901ee03d82dc80d701ac11a41a381aa0ad20c6c18d0049033e01180ce80f70434088807a80d7043c088806a819f068c067423584560b5c16c80b905a508ae086810f016503ee07d80ed056d0486090833082cb08ac0b24213832e069200fc01f042508b600a804d0061087613280a904f1086e058802c8427066c05f41ef83de0852107c1b502c9083603c8092801f010400741c3800e025a0b0c3310386086c112411d82160472098c13106b10486106822c81230444048411383c60582032c0a7047101860308064820b0414089411f823e0482106c213041907de10781f68437090c12041c1848e0702105c24704150816123820483ff08d410e41cb847e086a0e0c2450395058e027815302c6089412181ff005200c412081b30382088c123820b0172035e08380d68273055c09c433182a605820afc15302bd047602f811c81bb043406e402d820e00b204ac1110129031608780c481bf043406f40db821a036a0c5c10d07d50466085811882e705cc0c5423b804a08ae11381fb847607ea10fc22b043d081e11d8206865b015408d409183ba0244024423981520a020b2c15302c908c61138221847608e20fac153009e0582099c3b106c604cc1da40dd8372037204cc231044207d2045c1110131020e041808b066202041a2408b811601f41994083865a0cd4041833683db02141cb411d83da04721f7c307061e01bc18f437586ea01c41d643ed83da017c08d401380b6046a008c013007a0042084c009001d02fe08480be83e707cc10a400b8016048a119c24303fd08be08581e901920472114c10b023906d61158228805b06d401680d68377056c08681bb03b90806003805b001907ce11f81f283fb085c11a823281b3036405b418d83fa08ac11e41898312073c0c640978222025a0f8c1f1040107be0f7822e81270444049411b8216046a1f5c0fd00aa046a1cbc08900fe0e5a1f4c18503020f3a0e6c1d1039a00bc06e439d873a0e7c0c283be873b06040be839c8117022c04380830659) (ReplayFast.packedGroup 6 0x64c05140198032012a01fc03f002607ac05e404387da053c081403f801603ba01dc00500ca01a2003c007038100c612580510076089c018403b83c6014401d403382d60102003c08f015a04dc06940018002035a002c007000a00fc039806d00660d5201fc007000a00fc01982fe807f001c002806f05f600ce09b8060800f0014003807300da0e12003c005063a01bc1824005800e0dd403381370009001e188830b026e019a002c311010a0dea000c00705be001c035803302d2029c087810b05a2000403880bb019e0012003c06b00c604440858006806701ec03582e3011a002c023810d007e010c088810b00660ac4157808101c60ba2023c2e303aa04340ed804703a20764085810101ca061c029404b86060dcc1b1837100960da202bc3c107760f0c18b83a1009705fc005804b02ce015a003c00700e9018603080f281030044128407f831e01fc02e406786be019c17e4079810201e4144408580e20eda029c00900a6044406b408181ea039c145403d821600f203cc0e90529019e038835280c301bc039830880af05c40fe811e80ab0ec41ac80b90735013e02a822e800f06240278009000d01260be8360807b079c01e4045874e0d5c09b83a28083078c0c9807f03e900f60db80d6805f077c0b0400b8312002c00880568017004c062800900c2004c024802f03ce002c04a8097008200f402282290186071404840498026018405b801300c20194009800b005e00240e180a101460644024811700cd012600580090386025c01e8061012a028c0098111005e08a406180d7009203f40a681bc80c3002c00480690129002e009800b016e004c00580cb001202d410080a3005e0204050819100d20182005c013001202d4009800b00f201960f4806480f3004c100802f0146020403c80498142012404380a9010a0932043c04901420924042c191002a024a03cc0fd00f1020607f80788017004c100818900d2020409e80090016022a040c0690012022c01e80810142028c0688191015502060f380a480270624008801280cf0e4c04083d280c3019c0308089010a0f9a030c34b06a2018417c4085871e0f8403083228107051c0934067871e0224195404b80e6044a017c02f00ce0214025808301120f6c03083d6810b0c6c04482f481070d0c030833e80cf021c04282f7069e0ca41a4806180c2027c04c404b864e02241c1402f80ce00440418079005e012a033c0670022036c062804901b2020c06480a1018200e403c40c981ea01a406480a303220d1c04483de81b70044025c1890095036606c8087010a0cea06cc33901120f1a03bc077023d0266000816900e60262032c19f00c900be02a802f01fa00ca048c15b0121035e0ad81dc805700ac11640d581d6086a064c1e9019102de06380b6815b02b416a40d3815a0baa047c0ad05e100160478004819b03f4066403983ce03fc01c80dc819b073419640c98192046202dc05b045d01de03b812e813b03e404e40c583d605ca003c007011502f60048186817705bc08f40b780b20082016c0eb0059029e086807905da0b8416d80a70102043c08882ad021a0abc11580b105cd029e035808d05b500b605881b3032200b405340b583d6061a016c205041600b2056c0ad02aa055c0a980b5016e0b240a782cd031e050416540b782b2055c0a98149024a0b1205ac0b5015a05540a9813b027a064c16740b5815a05640a98149029604940ca82c6815b0bbc08f815902a608540e5812d05e60614172407783fe085a013c1e900ed00860108026806f02b401b8132815b04cc09a8137075500de098835c805b00b401b80d6803f02c400f40a7840602f200ec197003a06340d4408383da020a01dc01b033200ea052c0d10451012602482528147087414140a1850a02a4133409d83be005a01cc039023501fe118807c802f005c0fa8225046607dc01b807e8137050c125407f80a2005c11d81f480fb06ac0e481a680eb01d403e80a7013609f203ec26f014209a203ac25504ae027412d400983120022032c0c9035d01760ef833080a7014c02e8276809f0194027807d057202841594065809e01f414f4049849e02a41284013809602ec13b400d83be0122004c009001a004c051807f00ea075c0e78077045206bc0558057007a019410680ff05060644142407f814a0cec03f839081570cf404483d2814b0224040832e81470044025405380a602ac04f827c80cb0fa41e6817f0795015e02b809f0152095a025c04b00ca02ac12d404f809e02ac04f80a90545013e02782a7013a0a92004c0110012003402b8175024604f409f8283049a00640c9809386e60224192405784c6026c13f40538502027413f404f814e026c160404b80ca098a004c0130012003201dc1fb040e0884016802501720692007c00f030a06041b7400f86da05fc1b540098152027c055800f00760454004825704ca05d412e804b03c2050c09f826104be04ac0c981ef047a06d40af404b84ca092400c819306e205fc1b9403b84b6012c069400f8282051400781150192002412c825704c2092400d817503ca014400c825d004a04ac0b2400f8022096a006c0ef001e003402b81810795003e0098057001e04540278009012600ec063805281270c8417f8191017209ec18980ff016d014e004824b032600641b8400f8176)) (q (ReplayFast.packedGroup 4 0x2c000829d00be08bc1498295016602c400381510542065402b40078016004c00c803b0002010c14e40018026006401d800b00020a4c02d82548003002c00980190076032c14381e90012003414c819d0002001c0c581b90039001e00980190196002c01d8287000e014401f81e5052a007c0a8808100f2005a00fc29b0542048406a400d8016004c00c803b01960a1c00d819b001a08240f4801f017e0a54057818b00720076040809d0541003610f8138800f002c00980190076001c0d6802704a9001e0058013003200ec00e829903d2002400081bb007a06c414a82a101d6041c0058013003200ec065828700a200fc0f28331005e088c0bd8181000e00340cd8081009e0a4a00ec13d00330044005825500220064005803f04ea05e4051816b002600741258059004609ec0c88029010201f411e8237036a0814016826b018e0082016c00b033200b413680cd015e02fc01a805c8053002c01f801102f2028c00c803304e9008e005803f002205e4051801904ea05ac0a880410101007601f81790022028c00c800b04ea05ac0f080130012008c028803104d6011c13d815103ce020400a801d04e20684000803d037209cc014826c808f004400c800b007e09d40288179014605ac03f401980220064005809a8033006401f81790022) (ReplayFast.packedGroup 3 0x140008002800b000402240038012000c003800501820152004c3ad00070034003800300160022003c007001e05f40044003861a000c1bb400d800a0034005c0c1000e0e74007817d0022002a006c00700ee04a4006400983120022008c0b9076d003e1d2800f01820e7c1b080b90771003e1d7830f06f20014001400d810600da005c00f06be012400340098022098a003c35b075204dc1d94001801600240098019019607a401d828700020a7402f811d07da08bc07082930036001c0c58081009a005401281f9046600ac14d81ad0375001e00980190076)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9388 : (runProg 5 (evenMask 217) (s9388,get4 s9388 0) p9388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h26 h28 h42 h82 h84 h86 h88 h90 h100 h102 h104 h106
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u66 := (R (R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86) u90 90)
  have u114 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u90 90)
  have u98 := (R u114 (R u102 (R u100 Z1750 100) 102) 114)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u99 := (R (R (R u100 (R (R Z1867 u68 68) u98 98) 100) u104 104) u116 116)
  have u108 := (R (R (R u100 (R (R Z1870 u68 68) u98 98) 100) u104 104) u116 116)
  have u101 := (R (R (R u102 (R (R Z1973 u70 70) u98 98) 102) u104 104) u118 118)
  have u110 := (R (R (R u102 (R (R Z1976 u70 70) u98 98) 102) u104 104) u118 118)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u35 := (R u99 Z1765 99)
  have good : Claims4 f s9388 := ⟨⟨⟨⟨⟨(R u1 Z91 1),Z3506,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1080,(R Z4856 u8 8),Z1080,Z1080⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z6746 u68 68) u74 74) u118 118),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2875,(R Z7346 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z544 79),Z3756,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1187,(R (R Z5207 u84 84) u86 86),Z1187,Z1187⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R (R (R Z6882 u68 68) u116 116) u122 122),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50)⟩,⟨(R u127 Z3063 127),(R (R Z7500 u88 88) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z748 79),Z3874,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1369,Z5461,Z1369,Z1369⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z6985 u70 70) u104 104),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3200 u46 46),(R (R Z7631 u116 116) u122 122),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4780 u8 8) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1500,(R (R Z6362 u88 88) u98 98),Z1500,Z1500⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R (R Z7093 u74 74) u88 88) u118 118),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3269 63),(R (R (R Z7768 u98 98) u118 118) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u79 Z335 79),Z3578,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1092,(R (R Z5057 u84 84) u86 86),Z1092,Z1092⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6778 u68 68) u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R (R (R Z2908 u88 88) u104 104) u116 116) u118 118),(R (R Z7382 u104 104) u122 122),(R (R (R (R Z2908 u88 88) u104 104) u116 116) u118 118),(R (R (R (R Z2908 u88 88) u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),Z3762,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1195,(R Z5267 u84 84),Z1195,Z1195⟩,⟨Z1977,(R (R Z6930 u70 70) u118 118),Z1977,Z1977⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R (R Z7524 u88 88) u98 98) u104 104),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4734 u8 8) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1427,Z5853,Z1427,Z1427⟩,⟨(R u110 (R u102 Z2376 102) 110),(R (R (R Z6999 u70 70) u98 98) u118 118),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u63 Z3233 63),(R (R Z7642 u28 28) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R (R Z4784 u8 8) u86 86),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115)⟩,⟨(R u26 Z1506 26),(R Z6522 u116 116),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2598 49),(R (R (R Z7136 u74 74) u98 98) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104),Z3618,(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104),(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104)⟩,⟨Z1174,(R (R Z5193 u84 84) u86 86),Z1174,Z1174⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z6805 u68 68) u88 88) u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u26 Z2978 26),(R (R Z7432 u28 28) u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z694 u46 46),Z3799,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u26 Z1236 26),(R Z5316 u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u42 Z2144 42),(R Z6935 u70 70),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3124,(R (R (R Z7530 u88 88) u98 98) u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4752 u8 8) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5974 u68 68) u88 88),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u110 (R u102 Z2394 102) 110),(R (R (R Z7035 u70 70) u116 116) u122 122),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u127 Z3252 127),(R (R (R Z7686 u28 28) u116 116) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z980,(R (R Z4793 u8 8) u86 86),Z980,Z980⟩,⟨(R u26 Z1513 26),(R (R Z6651 u104 104) u122 122),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R (R Z2776 u38 38) u50 50),(R (R (R Z7171 u74 74) u116 116) u122 122),(R (R Z2776 u38 38) u50 50),(R (R Z2776 u38 38) u50 50)⟩,Z3328⟩⟩,⟨⟨⟨(R u42 (R u26 Z475 26) 42),Z3641,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨(R Z1180 u88 88),(R (R Z5202 u84 84) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z1654 u88 88),(R (R Z6832 u68 68) u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 Z3025 63),(R (R Z7472 u104 104) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z742 79),Z3860,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u26 Z1298 26),(R Z5370 u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R Z2214 u35 35) u44 44),(R (R Z6971 u28 28) u70 70),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨(R u127 Z3154 127),(R (R (R Z7566 u88 88) u118 118) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z4771 u8 8) u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1478,(R Z6290 u122 122),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7085 u74 74) u88 88) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z7716 u104 104) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),(R (R Z4797 u8 8) u86 86),(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117)⟩,⟨(R u26 Z1519 26),(R (R (R Z6730 u68 68) u70 70) u122 122),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2859,(R (R Z7318 u88 88) u118 118),Z2859,Z2859⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3563,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1085,(R Z4901 u8 8),Z1085,Z1085⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R (R Z6747 u68 68) u74 74) u122 122),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2877,(R Z7351 u118 118),Z2877,Z2877⟩⟩,⟨⟨Z565,Z3758,Z565,Z565⟩,⟨Z1189,(R Z5211 u84 84),Z1189,Z1189⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R (R Z6883 u68 68) u118 118) u122 122),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨Z3071,(R (R (R Z7502 u28 28) u88 88) u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z749 79),Z3875,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1376,Z5751,Z1376,Z1376⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z6989 u70 70) u116 116),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3201 u46 46),(R (R Z7632 u118 118) u122 122),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z917,(R (R Z4781 u8 8) u84 84),Z917,Z917⟩,⟨Z1503,(R (R Z6390 u88 88) u116 116),Z1503,Z1503⟩,⟨(R Z2478 u46 46),(R (R (R Z7094 u74 74) u88 88) u122 122),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3270 63),(R (R (R Z7831 u104 104) u116 116) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),Z3589,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1096,(R Z5061 u84 84),Z1096,Z1096⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z7395 u116 116) u118 118),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z622 15),Z3763,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1197,(R Z5311 u84 84),Z1197,Z1197⟩,⟨Z2038,(R (R Z6931 u70 70) u122 122),Z2038,Z2038⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z7525 u88 88) u98 98),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z758,(R (R Z4735 u8 8) u86 86),Z758,Z758⟩,⟨Z1439,Z5855,Z1439,Z1439⟩,⟨(R u110 (R u102 Z2382 102) 110),(R (R (R Z7000 u70 70) u98 98) u122 122),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u63 Z3247 63),(R (R (R Z7670 u28 28) u104 104) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u115 115),(R (R Z4786 u8 8) u86 86),(R (R (R Z969 u67 67) u81 81) u115 115),(R (R (R Z969 u67 67) u81 81) u115 115)⟩,⟨(R u26 Z1507 26),(R (R Z6543 u98 98) u104 104),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2665,(R (R (R Z7155 u74 74) u104 104) u116 116),Z2665,Z2665⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104),Z3620,(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104),(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104)⟩,⟨(R Z1176 u88 88),(R (R Z5195 u84 84) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z1629 u28 28),(R (R Z6815 u68 68) u116 116),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u42 (R u26 Z2981 26) 42),(R (R Z7433 u28 28) u122 122),(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z3813,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R Z5324 u86 86),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,⟨(R u42 Z2145 42),(R (R Z6944 u70 70) u118 118),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3128 63),(R (R (R Z7551 u88 88) u104 104) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4765 u8 8),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6106 u74 74),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7054 u74 74) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),(R (R (R Z7687 u28 28) u118 118) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z989,(R (R Z4794 u8 8) u86 86),Z989,Z989⟩,⟨Z1515,(R (R Z6707 u116 116) u122 122),Z1515,Z1515⟩,⟨(R u127 Z2841 127),(R (R (R Z7172 u74 74) u118 118) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3352⟩⟩,⟨⟨⟨(R u15 Z518 15),Z3690,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1183,(R (R Z5203 u84 84) u86 86),Z1183,Z1183⟩,⟨(R Z1656 u88 88),(R (R Z6837 u68 68) u118 118),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z3037 63),(R (R Z7491 u88 88) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z743 79),Z3861,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u26 Z1307 26),(R Z5372 u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R (R Z6980 u28 28) u70 70) u118 118),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3166 127),(R (R Z7596 u98 98) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4773 u8 8) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1495,(R Z6310 u98 98),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7088 u74 74) u88 88) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z7730 u116 116) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R (R Z1075 u69 69) u81 81) u117 117),(R (R Z4798 u8 8) u86 86),(R (R (R Z1075 u69 69) u81 81) u117 117),(R (R (R Z1075 u69 69) u81 81) u117 117)⟩,⟨Z1520,(R (R Z6732 u68 68) u74 74),Z1520,Z1520⟩,⟨Z2863,(R (R Z7319 u88 88) u122 122),Z2863,Z2863⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3572,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨Z1090,(R Z4902 u8 8),Z1090,Z1090⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6769 u68 68) u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2878,(R (R Z7359 u98 98) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3759,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1191,(R Z5219 u84 84),Z1191,Z1191⟩,⟨(R u102 (R u101 Z1899 101) 102),(R (R (R Z6900 u70 70) u74 74) u122 122),(R u102 (R u101 Z1899 101) 102),(R u102 (R u101 Z1899 101) 102)⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R (R Z7510 u28 28) u88 88) u118 118),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z751 79),Z3880,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1393,Z5824,Z1393,Z1393⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z6990 u70 70) u118 118),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u110 Z3213 110),(R (R Z7640 u28 28) u116 116),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z940,(R (R Z4782 u8 8) u84 84),Z940,Z940⟩,⟨Z1504,(R (R Z6399 u88 88) u122 122),Z1504,Z1504⟩,⟨(R Z2479 u44 44),(R (R Z7125 u74 74) u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3272 63),(R (R (R Z7832 u104 104) u118 118) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),Z3596,(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨Z1130,(R Z5085 u86 86),Z1130,Z1130⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R (R (R Z2911 u88 88) u104 104) u116 116) u118 118),(R (R Z7396 u116 116) u122 122),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u118 118),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z3764,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1200,(R Z5314 u86 86),Z1200,Z1200⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z6932 u70 70) u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u108 Z3107 108),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4748 u8 8),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5856,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u110 (R u102 Z2383 102) 110),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u127 Z3248 127),(R (R (R Z7671 u28 28) u104 104) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z976,(R (R Z4787 u8 8) u86 86),Z976,Z976⟩,⟨Z1510,(R (R Z6562 u98 98) u118 118),Z1510,Z1510⟩,⟨(R (R Z2670 u36 36) u50 50),(R (R (R Z7156 u74 74) u104 104) u118 118),(R (R Z2670 u36 36) u50 50),(R (R Z2670 u36 36) u50 50)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u26 Z471 26),Z3633,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1177 u88 88),(R (R Z5196 u84 84) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z1644,(R (R Z6816 u68 68) u118 118),Z1644,Z1644⟩,⟨(R u42 (R u26 Z2984 26) 42),(R Z7437 u104 104),(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩⟩,⟨⟨(R u15 Z727 15),Z3854,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121),(R Z5352 u86 86),(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121),(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121)⟩,⟨(R u42 Z2146 42),(R (R Z6948 u70 70) u88 88),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3140 63),(R (R Z7556 u88 88) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4768 u8 8) u84 84) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1452,(R (R Z6143 u74 74) u104 104),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7065 u74 74) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z7694 u98 98) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R Z4795 u8 8) u86 86),(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,⟨(R u26 Z1517 26),(R (R Z6720 u68 68) u70 70),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u127 Z2852 127),(R (R Z7310 u88 88) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3357⟩⟩,⟨⟨⟨(R u15 Z519 15),Z3691,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1184,(R (R Z5204 u84 84) u86 86),Z1184,Z1184⟩,⟨(R Z1657 u88 88),(R (R (R Z6845 u68 68) u98 98) u116 116),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z3050 127),(R (R Z7498 u88 88) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z744 79),Z3863,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u28 28),(R Z5415 u86 86),(R (R u26 (R Z1310 u18 18) 26) u28 28),(R (R u26 (R Z1310 u18 18) 26) u28 28)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R (R Z6981 u28 28) u70 70) u122 122),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R (R Z3175 u117 117) u121 121),(R (R Z7616 u104 104) u118 118),(R (R Z3175 u117 117) u121 121),(R (R Z3175 u117 117) u121 121)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4776 u8 8) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1496,(R Z6338 u116 116),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7089 u74 74) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z7731 u116 116) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z1078,(R Z4802 u8 8),Z1078,Z1078⟩,⟨Z1529,(R (R (R Z6734 u68 68) u74 74) u88 88),Z1529,Z1529⟩,⟨Z2871,(R Z7329 u116 116),Z2871,Z2871⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u79 Z334 79),Z3575,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1091,(R (R Z4921 u84 84) u86 86),Z1091,Z1091⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6777 u68 68) u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z7381 u104 104) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z3760,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨Z1193,(R Z5265 u84 84),Z1193,Z1193⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R Z6921 u70 70),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R (R Z7511 u28 28) u88 88) u122 122),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z754 79),Z3881,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1426,Z5834,Z1426,Z1426⟩,⟨(R u110 (R u101 Z2326 101) 110),(R (R Z6991 u70 70) u122 122),(R u110 (R u101 Z2326 101) 110),(R u110 (R u101 Z2326 101) 110)⟩,⟨(R (R Z3225 u118 118) u122 122),(R (R Z7641 u28 28) u118 118),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R (R Z4783 u8 8) u84 84),(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115)⟩,⟨(R u26 Z1505 26),(R Z6410 u98 98),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2514 49),(R (R Z7126 u74 74) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z7852 u116 116) u118 118) u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z3613,(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1168,Z5191,Z1168,Z1168⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z6804 u68 68) u88 88) u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u42 Z2977 42),(R (R Z7397 u118 118) u122 122),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u79 Z647 79),Z3794,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1235,(R Z5315 u86 86),Z1235,Z1235⟩,⟨(R (R (R Z2053 u8 8) u36 36) u38 38),(R (R Z6934 u28 28) u70 70),(R (R (R Z2053 u8 8) u36 36) u38 38),(R (R (R Z2053 u8 8) u36 36) u38 38)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R (R Z7529 u88 88) u98 98) u118 118),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4751 u8 8) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1443 u90 90),Z5864,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u110 (R u102 Z2388 102) 110),(R (R (R Z7034 u70 70) u116 116) u118 118),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u127 Z3250 127),(R (R (R Z7685 u28 28) u116 116) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z977,(R (R Z4788 u8 8) u86 86),Z977,Z977⟩,⟨(R u26 Z1511 26),(R (R Z6567 u98 98) u122 122),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R (R Z2671 u36 36) u50 50),(R (R (R Z7170 u74 74) u116 116) u118 118),(R (R Z2671 u36 36) u50 50),(R (R Z2671 u36 36) u50 50)⟩,Z3320⟩⟩,⟨⟨⟨(R u42 Z472 42),Z3635,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1179 u88 88),(R (R Z5197 u84 84) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z1645,(R (R Z6817 u68 68) u122 122),Z1645,Z1645⟩,⟨(R u63 Z3024 63),(R Z7442 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z731 15),Z3858,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121),(R Z5360 u86 86),(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121),(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121)⟩,⟨(R u42 Z2156 42),(R (R (R Z6957 u70 70) u88 88) u118 118),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3153 127),(R (R (R Z7565 u88 88) u116 116) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z4769 u8 8) u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1470,Z6242,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7083 u28 28) u74 74) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z7695 u98 98) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),(R (R Z4796 u8 8) u86 86),(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117)⟩,⟨(R u26 Z1518 26),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R Z2855 u115 115) u117 117),(R (R Z7317 u88 88) u116 116),(R (R Z2855 u115 115) u117 117),(R (R Z2855 u115 115) u117 117)⟩,Z3359⟩⟩,⟨⟨⟨(R u15 Z531 15),Z3722,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1186,(R (R Z5205 u84 84) u86 86),Z1186,Z1186⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6881 u68 68) u116 116) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z3051 127),(R (R Z7499 u88 88) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z745 79),Z3868,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1364 u28 28),(R Z5416 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z6982 u70 70) u98 98),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3195,(R (R Z7630 u116 116) u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4778 u8 8) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1499,(R (R Z6354 u28 28) u88 88),Z1499,Z1499⟩,⟨(R (R Z2475 u44 44) u46 46),(R (R (R Z7092 u74 74) u88 88) u116 116),(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u63 Z3267 63),(R (R Z7732 u118 118) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z1079,(R Z4810 u8 8),Z1079,Z1079⟩,⟨Z1530,(R (R (R Z6745 u68 68) u74 74) u116 116),Z1530,Z1530⟩,⟨Z2872,(R (R Z7341 u28 28) u118 118),Z2872,Z2872⟩,Z3452⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9388 ok9388)
