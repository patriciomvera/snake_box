import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s21865 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131954281152576) (lf 155655) (lf 155655)) (node (lf 3959808043) (lf 8117477200926966628372) (lf 3959808043) (lf 3959808043)) (lf 6510321693) (lf 8657969249)) (node (node (lf 86321394720901) (lf 1004423673115541524) (lf 86321394720901) (lf 86321394720901)) (node (lf 135801968418983) (lf 8707908139066776682552) (lf 135801968418983) (lf 135801968418983)) (lf 197920146923622) (lf 3473729)) (node (node (lf 3691175955) (lf 1044957723190165586) (lf 3691175955) (lf 3691175955)) (lf 1581217) (lf 2105585) (lf 85771570872336)) (node (node (lf 14832345243) (lf 7453286323483111211020) (lf 14832345243) (lf 14832345243)) (lf 1695889) (lf 9187586568371679461560) (lf 123155772080156))) (node (node (node (lf 1105927) (lf 136354072559706) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 8707745999584586399782) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 778319) (lf 3285391)) (node (node (lf 11745222795) (lf 1099000915765919782) (lf 11745222795) (lf 11745222795)) (node (lf 8120705081) (lf 8707908148962381332554) (lf 8120705081) (lf 8120705081)) (lf 16040943819) (lf 3490127)) (node (node (lf 48932092846089) (lf 7231754255613330292744) (lf 48932092846089) (lf 48932092846089)) (lf 1777863) (lf 2007157) (lf 113259361976336)) (node (node (lf 188431) (lf 8560172032700990390284) (lf 188431) (lf 188431)) (lf 48934106587207) (lf 9298289549712696230074) (lf 138550679928886))) (node (node (node (lf 7305658333200028598407) (lf 1004400582565707784) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16107552912) (lf 9003074050948594499626) (lf 16107552912) (lf 16107552912)) (lf 1892581) (lf 3391773)) (node (node (lf 10805715085) (lf 1099000916571226162) (lf 10805715085) (lf 10805715085)) (lf 11585104751532957843482) (lf 138554573168868) (lf 3195235)) (node (node (lf 119309428072601) (lf 8707691939896383438856) (lf 119309428072601) (lf 119309428072601)) (lf 1663051) (lf 16712130743) (lf 131951596797976)) (node (node (lf 1826959) (lf 8560280119092047478796) (lf 1826959) (lf 1826959)) (lf 66526426882073) (lf 17249050861) (lf 123159127523406))) (node (node (node (lf 9597722763) (lf 1004418175020449804) (lf 9597722763) (lf 9597722763)) (node (lf 958515) (lf 7969876246530466807864) (lf 958515) (lf 958515)) (lf 7047274567) (lf 3375413)) (node (node (lf 14161436819) (lf 1062972120760156228) (lf 14161436819) (lf 14161436819)) (lf 16912957596) (lf 62129856946281) (lf 3187075)) (node (node (lf 14698111123) (lf 8707529812508821061644) (lf 14698111123) (lf 14698111123)) (lf 7315628101) (lf 136905775554745) (lf 8043744270026546003992)) (node (node (lf 12953329817) (lf 7969795161945964691476) (lf 12953329817) (lf 12953329817)) (lf 138003542139091) (lf 2105535) (lf 136354475212896)))) (node (node (node (node (lf 1204357) (lf 117661569302606) (lf 1204357) (lf 1204357)) (node (lf 129204361715851) (lf 8707836061681529323540) (lf 129204361715851) (lf 129204361715851)) (lf 123709890977949) (lf 17249050865)) (node (node (lf 85771571798154) (lf 1099000914557960212) (lf 85771571798154) (lf 85771571798154)) (node (lf 9076653869361651925158) (lf 8560199085085080240196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 136905372803301) (lf 3178821)) (node (node (lf 12282175639) (lf 1044957723592818776) (lf 12282175639) (lf 12282175639)) (lf 15302434948) (lf 8255332435) (lf 9150287701274697891856)) (node (node (lf 10805813389) (lf 8707664920497642422284) (lf 10805813389) (lf 10805813389)) (lf 1974417) (lf 8389615707) (lf 8265105201110486532124))) (node (node (node (lf 4764803079) (lf 136355548954736) (lf 4764803079) (lf 4764803079)) (node (lf 11745419407) (lf 7231952432688632627242) (lf 11745419407) (lf 11745419407)) (lf 1827023) (lf 3211529)) (node (node (lf 13892968591) (lf 1004421475568648234) (lf 13892968591) (lf 13892968591)) (node (lf 136902151184567) (lf 8707908156658962727000) (lf 136902151184567) (lf 136902151184567)) (lf 15772246187) (lf 3424599)) (node (node (lf 119307280507029) (lf 8707493781512778776584) (lf 119307280507029) (lf 119307280507029)) (lf 14564253833) (lf 1135043461982863588) (lf 85772107743256)) (node (node (lf 1319063) (lf 8707754992490189996044) (lf 1319063) (lf 1319063)) (lf 135804250415255) (lf 14020102025499227619420) (lf 123157785346106))) (node (node (node (lf 145137145552902) (lf 1004423672310235144) (lf 145137145552902) (lf 145137145552902)) (node (lf 1466419) (lf 8707691962986127622194) (lf 1466419) (lf 1466419)) (lf 1990887) (lf 3359007)) (node (node (lf 1204243) (lf 972882535221231672) (lf 1204243) (lf 1204243)) (lf 12550758555) (lf 7449731119) (lf 3309929)) (node (node (lf 7969822190145161576596) (lf 8707773004689676255240) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 50033081278475) (lf 16577781943) (lf 100065759117336)) (node (node (lf 6509830173) (lf 9003056020057410568204) (lf 6509830173) (lf 6509830173)) (lf 123709622509721) (lf 16980549853) (lf 1785946))) (node (node (node (lf 11476787339) (lf 1044957718492545036) (lf 11476787339) (lf 11476787339)) (node (lf 7852204053) (lf 8117459206319666413624) (lf 7852204053) (lf 7852204053)) (lf 16577798375) (lf 3506487)) (node (node (lf 1243008891927830546) (lf 1004421477447696454) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 516151) (lf 1657395039200723048) (lf 3416479)) (node (node (lf 8043618171440365453450) (lf 7231871351402665394188) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1695823) (lf 141303956283625) (lf 1277980)) (node (node (lf 15101075617) (lf 7231952420594004721684) (lf 15101075617) (lf 15101075617)) (lf 9224371956933029675210) (lf 2023663) (lf 138555109113976)))) (node (node (node (node (lf 80273610948740) (lf 138552290541646) (lf 80273610948740) (lf 80273610948740)) (node (lf 128655344099466) (lf 9003056024455457079316) (lf 128655344099466) (lf 128655344099466)) (lf 123160135155868) (lf 17249018081)) (node (node (lf 3154255887) (lf 1004410480183771174) (lf 3154255887) (lf 3154255887)) (node (lf 1515577) (lf 8560280149878373056580) (lf 1515577) (lf 1515577)) (lf 1925227) (lf 3342661)) (node (node (lf 12282159239) (lf 1062972122370768988) (lf 12282159239) (lf 12282159239)) (lf 1468220762757849094) (lf 16443662547) (lf 123154966773776)) (node (node (lf 14832345237) (lf 7969822179145682452492) (lf 14832345237) (lf 14832345237)) (lf 1522279351986053138) (lf 16980599019) (lf 138550143057966))) (node (node (node (lf 10134560903) (lf 9150593984532266614870) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 9002839863767970807850) (lf 131403384971431) (lf 131403384971431)) (lf 106390194929471084095537184) (lf 3408145)) (node (node (lf 1224996691971784716) (lf 1099000916034355242) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 136352328261814) (lf 8389533805) (lf 3375457)) (node (node (lf 88520954912905) (lf 8707529810309797806088) (lf 88520954912905) (lf 88520954912905)) (lf 1613961) (lf 138554908754148) (lf 8264843990133075312664)) (node (node (lf 1269911) (lf 8560199054298754662412) (lf 1269911) (lf 1269911)) (lf 9076798002144061571270) (lf 16980599029) (lf 113262583201856))) (node (node (node (lf 10268778629) (lf 1004384090159480844) (lf 10268778629) (lf 10268778629)) (node (lf 133053390700723) (lf 9002902918560800620594) (lf 133053390700723) (lf 133053390700723)) (lf 16443580645) (lf 3490079)) (node (node (lf 10134659219) (lf 1062972119954849848) (lf 10134659219) (lf 10134659219)) (lf 12953542813) (lf 16175194287) (lf 3457393)) (node (node (lf 3959660571) (lf 6272559594774731063308) (lf 3959660571) (lf 3959660571)) (lf 128657491845258) (lf 66528306077785) (lf 8265006119719660945432)) (node (node (lf 4362346513) (lf 6567806583544469602324) (lf 4362346513) (lf 4362346513)) (lf 16711950553) (lf 1056879) (lf 2064508))) (node (node (node (lf 13624500363) (lf 1004396185324437524) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 8117513249515194957880) (lf 31339772796967) (lf 31339772796967)) (lf 16040911015) (lf 3440955)) (node (node (lf 702645114753925252) (lf 1099000917913403462) (lf 702645114753925252) (lf 702645114753925252)) (lf 1564855) (lf 16175194345) (lf 3359103)) (node (node (lf 10478164982626875818004) (lf 7231889365801174908940) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 100949364644899552838074382) (lf 136905641107641) (lf 136349911810076)) (node (node (lf 100617059360903) (lf 8707691946493453205524) (lf 100617059360903) (lf 100617059360903)) (lf 9224371956382669815962) (lf 9445859000902036996286) (lf 8265006136212335362102)))) (node (node (node (node (lf 10000375941) (lf 123159664394326) (lf 10000375941) (lf 10000375941)) (node (lf 892941) (lf 7969822193439333613606) (lf 892941) (lf 892941)) (lf 1826911) (lf 17248821441)) (node (node (lf 5301985295) (lf 1004421475300212774) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558553) (lf 8707836091368343273546) (lf 35737953558553) (lf 35737953558553)) (lf 16040960235) (lf 3342663)) (node (node (lf 31337759301641) (lf 1099008066416705644) (lf 31337759301641) (lf 31337759301641)) (lf 15503909063) (lf 16846315731) (lf 102264245534736)) (node (node (lf 270359) (lf 9002839847275296391180) (lf 270359) (lf 270359)) (lf 133055269986450) (lf 16846315707) (lf 117659958689846))) (node (node (node (lf 13355835527) (lf 1004379691844468744) (lf 13355835527) (lf 13355835527)) (node (lf 16174817455) (lf 8560280135584721895466) (lf 16174817455) (lf 16174817455)) (lf 15101304993) (lf 3326229)) (node (node (lf 9731956873) (lf 1004423675128807474) (lf 9731956873) (lf 9731956873)) (lf 1531963) (lf 1135039063399416036) (lf 3490145)) (node (node (lf 119307280490633) (lf 9002812823478508863496) (lf 119307280490633) (lf 119307280490633)) (lf 1777801) (lf 7986667575) (lf 105563317338136)) (node (node (lf 1237135) (lf 8117540246923703418892) (lf 1237135) (lf 1237135)) (lf 9076798001593970114710) (lf 141304224719085) (lf 136352327729216))) (node (node (node (lf 2885787659) (lf 1004403881369075724) (lf 2885787659) (lf 2885787659)) (node (lf 466995) (lf 9003001997752602951730) (lf 466995) (lf 466995)) (lf 16443547845) (lf 3309867)) (node (node (lf 12013723795) (lf 1004418178778546244) (lf 12013723795) (lf 12013723795)) (lf 12886425756) (lf 16040911023) (lf 3375481)) (node (node (lf 10537361547) (lf 7453151215494289850380) (lf 10537361547) (lf 10537361547)) (lf 5033730061) (lf 113643749955258445950943288) (lf 117657945423896)) (node (node (lf 10805813393) (lf 9002776801278559600660) (lf 10805813393) (lf 10805813393)) (lf 1117015867454570648) (lf 2105595) (lf 123159932829786))) (node (node (node (lf 1946296333) (lf 1004411578487455764) (lf 1946296333) (lf 1946296333)) (node (lf 101717107957911) (lf 9002983986652628320312) (lf 101717107957911) (lf 101717107957911)) (lf 9076870068535266164902) (lf 3350935)) (node (node (lf 85772108734596) (lf 1044957722653294666) (lf 85772108734596) (lf 85772108734596)) (lf 1441222253865320504) (lf 17248952557) (lf 7084234350616960499728)) (node (node (lf 86322065875085) (lf 8560054939110678544396) (lf 86322065875085) (lf 86322065875085)) (lf 16040714439) (lf 136904835801273) (lf 105563585773596)) (node (node (lf 126455515504774) (lf 8707745989688981749780) (lf 126455515504774) (lf 126455515504774)) (lf 53332555816989) (lf 8658067521) (lf 113262583201856))))) (node (node (node (node (node (lf 141838208024582) (lf 136352327729216) (lf 141838208024582) (lf 141838208024582)) (node (lf 10994736881380318601226) (lf 8560199058696801173524) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 68725987057693) (lf 8657969217)) (node (node (lf 702640716170477700) (lf 1044957719029415956) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135801968418967) (lf 9003074058645175894072) (lf 135801968418967) (lf 135801968418967)) (lf 197920146980969) (lf 3506497)) (node (node (lf 5838921751) (lf 1062972121699680338) (lf 5838921751) (lf 5838921751)) (lf 2105537) (lf 1990771) (lf 7084252365015470014480)) (node (node (lf 88521223348365) (lf 7969795157547918180364) (lf 88521223348365) (lf 88521223348365)) (lf 16174932113) (lf 9445854497302006923448) (lf 136349911810076))) (node (node (node (lf 1006706695) (lf 138553095848026) (lf 1006706695) (lf 1006706695)) (node (lf 11745452199) (lf 8707836071577133973542) (lf 11745452199) (lf 11745452199)) (lf 1843423) (lf 3318163)) (node (node (lf 13892706443) (lf 1004403883382341674) (lf 13892706443) (lf 13892706443)) (node (lf 8120639513) (lf 9003056054142271029322) (lf 8120639513) (lf 8120639513)) (lf 16040943787) (lf 3539279)) (node (node (lf 84628054252200188107210772) (lf 7453115184498247565320) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1908935) (lf 8389599349) (lf 123154966773776)) (node (node (lf 778263) (lf 8707745985290935238668) (lf 778263) (lf 778263)) (lf 65426780905495) (lf 2072701) (lf 1523770))) (node (node (node (lf 1122313) (lf 1004411577682149384) (lf 1122313) (lf 1122313)) (node (lf 131954281660560) (lf 7969822200036403380274) (lf 131954281660560) (lf 131954281660560)) (lf 1925349) (lf 3473693)) (node (node (lf 1187981) (lf 1004410481391730744) (lf 1187981) (lf 1187981)) (lf 12550824107) (lf 1957999) (lf 3309923)) (node (node (lf 119309428007049) (lf 7453367386077380771848) (lf 119309428007049) (lf 119309428007049)) (lf 6107553867) (lf 16577880279) (lf 136349643374616)) (node (node (lf 8191210140627507527822) (lf 8707854071681992327180) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 66526963769369) (lf 17249050845) (lf 136353267253326))) (node (node (node (lf 10403029131) (lf 1004421473555382284) (lf 10403029131) (lf 10403029131)) (node (lf 7852154901) (lf 8117450199120411656248) (lf 7852154901) (lf 7852154901)) (lf 7047274535) (lf 3359031)) (node (node (lf 7748434236364146507923) (lf 1099000917779185732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16913006748) (lf 13577380161132323242088) (lf 3219847)) (node (node (lf 12550627467) (lf 9002677717688710758412) (lf 12550627467) (lf 12550627467)) (lf 6241689613) (lf 136905775456473) (lf 100066027552796)) (node (node (lf 15100813465) (lf 8560090972305744085012) (lf 15100813465) (lf 15100813465)) (lf 138003542139083) (lf 2056439) (lf 138553498501216)))) (node (node (node (node (lf 1138823) (lf 119860592590926) (lf 1138823) (lf 1138823)) (node (lf 102266259726474) (lf 9002983966861419020308) (lf 102266259726474) (lf 102266259726474)) (lf 139103053766813) (lf 17249050849)) (node (node (lf 85771370446980) (lf 1004396186532397094) (lf 85771370446980) (lf 85771370446980)) (node (lf 9076653869361651925142) (lf 8707773037675025088580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16712016101) (lf 3195205)) (node (node (lf 14429659287) (lf 1062972122102333528) (lf 14429659287) (lf 14429659287)) (lf 1630279) (lf 7718199347) (lf 100065222246416)) (node (node (lf 14832378013) (lf 9002812825677532119052) (lf 14832378013) (lf 14832378013)) (lf 131956429406352) (lf 8389615675) (lf 113261375242286))) (node (node (node (lf 4764917767) (lf 138555109113976) (lf 4764917767) (lf 4764917767)) (node (lf 16040452263) (lf 7969822195638356869162) (lf 16040452263) (lf 16040452263)) (lf 1843297) (lf 3293449)) (node (node (lf 7600842263877932630150) (lf 1004423674591936554) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 136901614297241) (lf 9003074076237361938520) (lf 136901614297241) (lf 136901614297241)) (lf 9224444023324234301610) (lf 3293529)) (node (node (lf 101715094462601) (lf 9002641686692668473352) (lf 101715094462601) (lf 101715094462601)) (lf 15637995657) (lf 1135043461982863588) (lf 85772107743256)) (node (node (lf 1319055) (lf 9002902897670079692812) (lf 1319055) (lf 1319055)) (lf 135804116164807) (lf 14020102025499227553884) (lf 131953878499386))) (node (node (node (lf 145137145610249) (lf 1044957718224109576) (lf 145137145610249) (lf 145137145610249)) (node (lf 3959873587) (lf 9002839868166017318962) (lf 3959873587) (lf 3959873587)) (lf 1990891) (lf 3408159)) (node (node (lf 3422724115) (lf 1004421476508172344) (lf 3422724115) (lf 3422724115)) (lf 16845856939) (lf 16175194347) (lf 3342697)) (node (node (lf 7969822186296669536392) (lf 8707836055084459556872) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 128657491869899) (lf 16577650871) (lf 8264961083723387158552)) (node (node (lf 2214797329) (lf 9003074034455920082956) (lf 2214797329) (lf 2214797329)) (lf 16711885015) (lf 16980484317) (lf 1835104))) (node (node (node (lf 13624270987) (lf 1062972117002059788) (lf 13624270987) (lf 13624270987)) (node (lf 958485) (lf 7969903268128231079992) (lf 958485) (lf 958485)) (lf 15638257863) (lf 3522871)) (node (node (lf 86321931657363) (lf 1004423676470984774) (lf 86321931657363) (lf 86321931657363)) (lf 516143) (lf 1657395039200706664) (lf 3441021)) (node (node (lf 1286173) (lf 8560036924712169029644) (lf 1286173) (lf 1286173)) (lf 43435743043599) (lf 141303956283609) (lf 117658213859356)) (node (node (lf 1368103) (lf 7969822183543728963604) (lf 1368103) (lf 1368103)) (lf 8191345281055680184474) (lf 2023647) (lf 105564793733166)))) (node (node (node (node (lf 9463472261) (lf 8265105228598277226574) (lf 9463472261) (lf 9463472261)) (node (lf 352269) (lf 9003074038853966594068) (lf 352269) (lf 352269)) (lf 1135030266232520860) (lf 17249018049)) (node (node (lf 5301739535) (lf 1004411579695415334) (lf 5301739535) (lf 5301739535)) (node (lf 4362543159) (lf 8707854102468317904964) (lf 4362543159) (lf 4362543159)) (lf 7315742795) (lf 3162439)) (node (node (lf 14429905047) (lf 1099000919389798492) (lf 14429905047) (lf 14429905047)) (lf 1468229558850871302) (lf 16443662515) (lf 136349106503696)) (node (node (lf 14832345229) (lf 8117396131735627300876) (lf 14832345229) (lf 14832345229)) (lf 1522279352254488594) (lf 16980599003) (lf 105565330604086))) (node (node (node (lf 11208302727) (lf 122606687084582) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 8707746001783609655338) (lf 131403384971407) (lf 131403384971407)) (lf 12987084341976450695200) (lf 3457297)) (node (node (lf 1224996691971784712) (lf 1004403883919212594) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 1116998273120780440) (lf 925805) (lf 3408225)) (node (node (lf 101715631349909) (lf 9002677715489687502856) (lf 101715631349909) (lf 101715631349909)) (lf 15638143173) (lf 138555110105316) (lf 95667712540696)) (node (node (lf 1269903) (lf 8707773006888699510796) (lf 1269903) (lf 1269903)) (lf 8191327264458147414166) (lf 139105067180253) (lf 1572928))) (node (node (node (lf 10268844169) (lf 1004393985764278284) (lf 10268844169) (lf 10268844169)) (node (lf 133053122240658) (lf 8707836078174203740210) (lf 133053122240658) (lf 133053122240658)) (lf 15638241477) (lf 3522847)) (node (node (lf 10403094675) (lf 1099000916973879352) (lf 10403094675) (lf 10403094675)) (lf 16980123835) (lf 16040943823) (lf 3482023)) (node (node (lf 6107144219) (lf 6567707499954620760076) (lf 6107144219) (lf 6107144219)) (lf 1053962173398212746) (lf 66528306077753) (lf 9150449835259330035736)) (node (node (lf 6509830161) (lf 6789167512429386874900) (lf 6509830161) (lf 6509830161)) (lf 15101272217) (lf 1007735) (lf 123159664394326))) (node (node (node (lf 7453250302387237781643) (lf 1004400583371014164) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855654) (lf 8117540271112959230008) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16577781959) (lf 3473723)) (node (node (lf 85772108734610) (lf 1004418179181199434) (lf 85772108734610) (lf 85772108734610)) (lf 1564847) (lf 16175194345) (lf 3383707)) (node (node (lf 10478164982626875817996) (lf 7305676342096147333132) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 13893198023) (lf 141303956185305) (lf 138548935098396)) (node (node (lf 127005875364007) (lf 9002839851673342902292) (lf 127005875364007) (lf 127005875364007)) (lf 1810525) (lf 8658067577) (lf 9150449851752004452406)))) (node (node (node (node (lf 13221601413) (lf 136353804124246) (lf 13221601413) (lf 13221601413)) (node (lf 164933992267788) (lf 8117396146029278461990) (lf 164933992267788) (lf 164933992267788)) (lf 794719) (lf 3162371)) (node (node (lf 9731956871) (lf 1004423674323501094) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023607) (lf 9002983996548232970314) (lf 66524816023607) (lf 66524816023607)) (lf 16846266603) (lf 3359055)) (node (node (lf 31337759285257) (lf 5460866824533992112136) (lf 31337759285257) (lf 31337759285257)) (lf 1035945575865442438) (lf 16846315699) (lf 105562780467216)) (node (node (lf 270351) (lf 7453367388276404027404) (lf 270351) (lf 270351)) (lf 133055538421906) (lf 16846250203) (lf 123157516910646))) (node (node (node (lf 11208417415) (lf 1004384089891045384) (lf 11208417415) (lf 11208417415)) (node (lf 16174817425) (lf 8707854088174666743850) (lf 16174817425) (lf 16174817425)) (lf 9445746397716005191840) (lf 3424537)) (node (node (lf 1187983) (lf 1044957721042681906) (lf 1187983) (lf 1187983)) (lf 11584834533905444192282) (lf 131957302051044) (lf 3514795)) (node (node (lf 119309428007061) (lf 7231952413996934955016) (lf 119309428007061) (lf 119309428007061)) (lf 1908873) (lf 16712130803) (lf 113259898847256)) (node (node (lf 1564823) (lf 8560262104693537964044) (lf 1564823) (lf 1564823)) (lf 1777753) (lf 141304224719069) (lf 138551351017536))) (node (node (node (lf 2885902347) (lf 1004410478438940684) (lf 2885902347) (lf 2885902347)) (node (lf 3825623061) (lf 9003056040948131495986) (lf 3825623061) (lf 3825623061)) (lf 1099008067021611204) (lf 3457325)) (node (node (lf 14161207443) (lf 1004421477313478724) (lf 14161207443) (lf 14161207443)) (lf 16913006778) (lf 16040714415) (lf 3424633)) (node (node (lf 12550643867) (lf 7969660049559096819724) (lf 12550643867) (lf 12550643867)) (lf 7315628107) (lf 113643749955258445950812216) (lf 119856968712216)) (node (node (lf 12953329821) (lf 6789203541226405904404) (lf 12953329821) (lf 12953329821)) (lf 51133398278219) (lf 2105591) (lf 131956025983066))) (node (node (node (lf 139277) (lf 1004413777510744084) (lf 139277) (lf 139277)) (node (lf 135802102669491) (lf 8560280143281303289912) (lf 135802102669491) (lf 135802102669491)) (lf 1908841) (lf 3375425)) (node (node (lf 1237015) (lf 1062972121162809418) (lf 1237015) (lf 1237015)) (lf 11806492703664705568800) (lf 1974509) (lf 83572547584016)) (node (node (lf 10537361557) (lf 9002776796880513089548) (lf 10537361557) (lf 10537361557)) (lf 8781650092016033906830) (lf 9445854497302812360920) (lf 113260167282716)) (node (node (lf 126456052375686) (lf 9002893894868871446548) (lf 126456052375686) (lf 126456052375686)) (lf 6241869853) (lf 8658034801) (lf 117660629778496))))) (node (node (node (node (node (lf 1106053) (lf 138551351017536) (lf 1106053) (lf 1106053)) (node (lf 102816082649227) (lf 8707773011286746021908) (lf 102816082649227) (lf 102816082649227)) (lf 8389369885) (lf 8657838145)) (node (node (lf 702640716170477700) (lf 1062972117538930708) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135801968320663) (lf 7969903274725300846660) (lf 135801968320663) (lf 135801968320663)) (lf 136905372803303) (lf 3522881)) (node (node (lf 10268893331) (lf 1099000918718709842) (lf 10268893331) (lf 10268893331)) (lf 2654277) (lf 7852679251) (lf 85771570872336)) (node (node (lf 10805813397) (lf 8117369110137863028748) (lf 10805813397) (lf 10805813397)) (lf 1974497) (lf 9445854496202495295672) (lf 138548935098396))) (node (node (node (lf 1543577607) (lf 136354475212896) (lf 1543577607) (lf 1543577607)) (node (lf 11745452175) (lf 8117369126630537445418) (lf 11745452175) (lf 11745452175)) (lf 1827035) (lf 3350935)) (node (node (lf 11745222791) (lf 1004410480452206634) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023577) (lf 9003074068540780544074) (lf 66524816023577) (lf 66524816023577)) (lf 16846250187) (lf 3162451)) (node (node (lf 84122774184073) (lf 7969624018563054534664) (lf 84122774184073) (lf 84122774184073)) (lf 1630345) (lf 139104933028083) (lf 136349106503696)) (node (node (lf 86441664369572614215221262) (lf 9002893890470824935436) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 103367511432038939215052822) (lf 68727329366109) (lf 117660227125306))) (node (node (node (lf 1188963496839159814) (lf 1004413776705437704) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 131954281660560) (lf 8117396152626348228658) (lf 131954281660560) (lf 131954281660560)) (lf 1990885) (lf 3490077)) (node (node (lf 1187977) (lf 1004411580903374904) (lf 1187977) (lf 1187977)) (lf 12550824091) (lf 7584211023) (lf 3178857)) (node (node (lf 6789122479188201341064) (lf 8707745983091911983112) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7181295691) (lf 16577880247) (lf 138548666662936)) (node (node (lf 2214830105) (lf 9003001976861882023948) (lf 2214830105) (lf 2214830105)) (lf 1549304248486510616) (lf 139104664527069) (lf 138552290541646))) (node (node (node (lf 11476770955) (lf 1004423672578670604) (lf 11476770955) (lf 11476770955)) (node (lf 466965) (lf 8560172056890246201400) (lf 466965) (lf 466965)) (lf 6912794663) (lf 3408183)) (node (node (lf 1220629) (lf 1004413780866187334) (lf 1220629) (lf 1220629)) (lf 532543) (lf 1657386792662171752) (lf 3375485)) (node (node (lf 14698111115) (lf 6272640659568023879692) (lf 14698111115) (lf 14698111115)) (lf 7315431437) (lf 136905775456441) (lf 105563585773596)) (node (node (lf 12953329809) (lf 8707664924895688933396) (lf 12953329809) (lf 12953329809)) (lf 121510733373595) (lf 2056431) (lf 136355548954736)))) (node (node (node (node (lf 1204359) (lf 123159127523406) (lf 1204359) (lf 1204359)) (node (lf 128655344124075) (lf 8707854076080038838292) (lf 128655344124075) (lf 128655344124075)) (lf 139103322218653) (lf 17249050817)) (node (node (lf 85771571798148) (lf 1004400584578973734) (lf 85771571798148) (lf 85771571798148)) (node (lf 9076653869361651826838) (lf 9002920942854914785348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16712081641) (lf 3260741)) (node (node (lf 12282159251) (lf 1099000919121363032) (lf 12282159251) (lf 12282159251)) (lf 56630687948871) (lf 16577896691) (lf 105562780467216)) (node (node (lf 10537312397) (lf 7231952416195958210572) (lf 10537312397) (lf 10537312397)) (lf 63228026216531) (lf 8255135803) (lf 1425454))) (node (node (node (lf 4765048839) (lf 8265123247394833252438) (lf 4765048839) (lf 4765048839)) (node (lf 16040452239) (lf 8117396148228301717546) (lf 16040452239) (lf 16040452239)) (lf 12987084341976450695256) (lf 3326217)) (node (node (lf 1187857) (lf 1044957720505810986) (lf 1187857) (lf 1187857)) (node (lf 136902151184537) (lf 8707908158857985982556) (lf 136902151184537) (lf 136902151184537)) (lf 1941613) (lf 3391835)) (node (node (lf 119307280507017) (lf 6567707497755597504520) (lf 119307280507017) (lf 119307280507017)) (lf 1777861) (lf 138555110105330) (lf 7895909108658213191704)) (node (node (lf 1564833) (lf 7969903243938975268876) (lf 1564833) (lf 1564833)) (lf 135804116164759) (lf 14020102025498824900700) (lf 136351925076026))) (node (node (node (lf 84122371432583) (lf 1062972116733624328) (lf 84122371432583) (lf 84122371432583)) (node (lf 102816619585683) (lf 7453367409167124955186) (lf 102816619585683) (lf 102816619585683)) (lf 133056612319460) (lf 3440927)) (node (node (lf 5570207763) (lf 1004423675531460664) (lf 5570207763) (lf 5570207763)) (lf 16845856923) (lf 16175194343) (lf 3375473)) (node (node (lf 7969822190145161576584) (lf 8707908112678497615880) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 119860593516682) (lf 9150697582724241866934) (lf 9150404799263056248856)) (node (node (lf 4362346521) (lf 8707610881700160389140) (lf 4362346521) (lf 4362346521)) (lf 14564384921) (lf 9445872513900345131228) (lf 1966192))) (node (node (node (lf 11476885643) (lf 1099000914021089292) (lf 11476885643) (lf 11476885643)) (node (lf 1387172460663029780) (lf 8117477220718175928376) (lf 1387172460663029780) (lf 1387172460663029780)) (lf 15638257831) (lf 3359035)) (node (node (lf 86321931657349) (lf 1044957722384859206) (lf 86321931657349) (lf 86321931657349)) (lf 1581247) (lf 16175194349) (lf 3506557)) (node (node (lf 51129237020685) (lf 8707610877302113878028) (lf 51129237020685) (lf 51129237020685)) (lf 12322920488879339945998) (lf 141303956283577) (lf 123155772080156)) (node (node (lf 1324114368627269638) (lf 8117396136133673811988) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 9224371956933029675162) (lf 2023615) (lf 123156980039726)))) (node (node (node (node (lf 10000343173) (lf 8855401038958056620110) (lf 10000343173) (lf 10000343173)) (node (lf 892971) (lf 6789167522324991524902) (lf 892971) (lf 892971)) (lf 138553297944732) (lf 17248952545)) (node (node (lf 5301723147) (lf 1004413778718703654) (lf 5301723147) (lf 5301723147)) (node (lf 3825655833) (lf 8707908145663846449220) (lf 3825655833) (lf 3825655833)) (lf 7315742763) (lf 3260743)) (node (node (lf 7896026202252887867526) (lf 1062977070374420584) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1468229559387742214) (lf 16577880275) (lf 138548129792016)) (node (node (lf 8117288054694580748428) (lf 8560117989505461846028) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 133055538446547) (lf 16980598971) (lf 113261912113206))) (node (node (node (lf 13355786375) (lf 122608834625599) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 8707755008982864412714) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12987084341976450662432) (lf 3490065)) (node (node (lf 1224996691971768328) (lf 1004410480989077554) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 136351858475160) (lf 1024109) (lf 3440993)) (node (node (lf 119307817394325) (lf 6789167505832317108232) (lf 119307817394325) (lf 119307817394325)) (lf 14564237449) (lf 8121147479) (lf 100065759117336)) (node (node (lf 1564827) (lf 9002920912068589207564) (lf 1564827) (lf 1564827)) (lf 9076798002144061571222) (lf 16980599021) (lf 123158187999296))) (node (node (node (lf 684626317392527492) (lf 1004396184787566604) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 133053390676114) (lf 9002983983354093436978) (lf 133053390676114) (lf 133053390676114)) (lf 16443613413) (lf 3162407)) (node (node (lf 12013707411) (lf 1004411581708681284) (lf 12013707411) (lf 12013707411)) (lf 16980074653) (lf 16040943791) (lf 3506545)) (node (node (lf 6107389979) (lf 6789068428839538032652) (lf 6107389979) (lf 6107389979)) (lf 6241738821) (lf 66528305946681) (lf 113259898847256)) (node (node (lf 6510092321) (lf 7969759133148945661972) (lf 6510092321) (lf 6510092321)) (lf 136904298930329) (lf 1007727) (lf 136353804124246))) (node (node (node (lf 1155085) (lf 1004403881905946644) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 8560262128882793775160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16577781927) (lf 3506491)) (node (node (lf 83572884127876) (lf 1004421477716131914) (lf 83572884127876) (lf 83572884127876)) (lf 1581121) (lf 1974511) (lf 3539327)) (node (node (lf 10478164980977407000588) (lf 7969759128750899150860) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16040714443) (lf 141303956185273) (lf 100066027552796)) (node (node (lf 100067236438150) (lf 7453367392674450538516) (lf 100067236438150) (lf 100067236438150)) (lf 6510321755) (lf 8658067569) (lf 123157516910646)))) (node (node (node (node (lf 13221666949) (lf 138552827412566) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 8707691956389057855526) (lf 1433647) (lf 1433647)) (lf 778331) (lf 3187075)) (node (node (lf 11745239183) (lf 1044957720237375526) (lf 11745239183) (lf 11745239183)) (node (lf 66524279136281) (lf 8560280153176907939914) (lf 66524279136281) (lf 66524279136281)) (lf 15906726091) (lf 3408207)) (node (node (lf 48929945329673) (lf 6272523563778688778248) (lf 48929945329673) (lf 48929945329673)) (lf 1630405) (lf 16309182643) (lf 8265006115321614434320)) (node (node (lf 221207) (lf 7969876222341210996748) (lf 221207) (lf 221207)) (lf 1089990970954113170) (lf 16846250171) (lf 131953610063926))) (node (node (node (lf 13355901063) (lf 1004393985495842824) (lf 13355901063) (lf 13355901063)) (node (lf 12886327440) (lf 9003001993354556440618) (lf 12886327440) (lf 12886327440)) (lf 942183) (lf 3490073)) (node (node (lf 9731940489) (lf 1062972119552196658) (lf 9731940489) (lf 9731940489)) (lf 11585104751532957909034) (lf 138554573168874) (lf 3539297)) (node (node (lf 101715631349897) (lf 7969822176946659196936) (lf 101715631349897) (lf 101715631349897)) (lf 15638143113) (lf 16712130791) (lf 1245208)) (node (node (lf 1826967) (lf 8707836057283482812428) (lf 1826967) (lf 1826967)) (lf 66526963769431) (lf 17249050869) (lf 1687630))) (node (node (node (lf 5033385995) (lf 1004411577950584844) (lf 5033385995) (lf 5033385995)) (node (lf 7852204083) (lf 9003074055346641010738) (lf 7852204083) (lf 7852204083)) (lf 1892455) (lf 3359023)) (node (node (lf 12013756563) (lf 1004423676336767044) (lf 12013756563) (lf 12013756563)) (lf 138551351525532) (lf 8855513644349823500462) (lf 3449251)) (node (node (lf 14698127515) (lf 8117234002149041668108) (lf 14698127515) (lf 14698127515)) (lf 6241738765) (lf 136905775554793) (lf 123155503644696)) (node (node (lf 15100813469) (lf 7231925398996240449556) (lf 15100813469) (lf 15100813469)) (lf 50033349713947) (lf 2105583) (lf 136354072559706))) (node (node (node (lf 237581) (lf 1004418175557320724) (lf 237581) (lf 237581)) (node (lf 135802102669479) (lf 8707854095871248138296) (lf 135802102669479) (lf 135802102669479)) (lf 1621361844068098150) (lf 3408193)) (node (node (lf 3691192343) (lf 1099000918181838922) (lf 3691192343) (lf 3691192343)) (lf 1441222253865320480) (lf 17248952553) (lf 8264825971336519286800)) (node (node (lf 121506572230805) (lf 6789203536828359393292) (lf 121506572230805) (lf 121506572230805)) (lf 1843407) (lf 9445854497302812360888) (lf 117658213859356)) (node (node (lf 1035927981531652230) (lf 9002902902068126203924) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 68725718605853) (lf 8658034785) (lf 119859653066816))))) (node (node (node (node (node (lf 1138821) (lf 9298276011418640646208) (lf 1138821) (lf 1138821)) (node (lf 129205167055019) (lf 8117540251321749930004) (lf 129205167055019) (lf 129205167055019)) (lf 139103322218715) (lf 17249050873)) (node (node (lf 79174300680324) (lf 1098983322371915796) (lf 79174300680324) (lf 79174300680324)) (node (lf 7010591510958326464662) (lf 8117477227315245695044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16712016103) (lf 3547567)) (node (node (lf 10268893319) (lf 1004423677678944344) (lf 10268893319) (lf 10268893319)) (lf 15369543813) (lf 7852679219) (lf 8264843985735028801552)) (node (node (lf 121506840682645) (lf 8560090967907697573900) (lf 121506840682645) (lf 121506840682645)) (lf 1843345) (lf 2056315) (lf 8043744272225569259548))) (node (node (node (lf 2617319431) (lf 138553498501216) (lf 2617319431) (lf 2617319431)) (node (lf 16040452267) (lf 9002812842170206535722) (lf 16040452267) (lf 16040452267)) (lf 1827031) (lf 3178761)) (node (node (lf 13892706439) (lf 1004411579963850794) (lf 13892706439) (lf 13892706439)) (node (lf 106115288719513) (lf 8707854113463434182744) (lf 106115288719513) (lf 106115288719513)) (lf 16846250155) (lf 3277139)) (node (node (lf 101715094462613) (lf 8559919828922833928200) (lf 101715094462613) (lf 101715094462613)) (lf 15638143175) (lf 139104933028069) (lf 138548129792016)) (node (node (lf 1319067) (lf 8560181039900245147660) (lf 1319067) (lf 1319067)) (lf 135804250415315) (lf 14020102025499227619436) (lf 119859250413626))) (node (node (node (lf 145136608681990) (lf 1004418174752014344) (lf 145136608681990) (lf 145136608681990)) (node (lf 16107700368) (lf 8560118010396182773810) (lf 16107700368) (lf 16107700368)) (lf 1925351) (lf 3522845)) (node (node (lf 1319057) (lf 1004413779926663224) (lf 1319057) (lf 1319057)) (lf 16845856947) (lf 7584210991) (lf 3211625)) (node (node (lf 7969714099905612644488) (lf 8560199052099731406856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 5302214667) (lf 16577781975) (lf 7084369463003828371480)) (node (node (lf 2214830097) (lf 8707908114877520871436) (lf 2214830097) (lf 2214830097)) (lf 15101272279) (lf 16980549869) (lf 1753174))) (node (node (node (lf 13624254603) (lf 1044940126306500620) (lf 13624254603) (lf 13624254603)) (node (lf 958521) (lf 8707746009480191049784) (lf 958521) (lf 958521)) (lf 16040927463) (lf 3424567)) (node (node (lf 1946361877) (lf 1004418178912763974) (lf 1946361877) (lf 1946361877)) (lf 516155) (lf 1657395039200723052) (lf 3391869)) (node (node (lf 14698373275) (lf 6789149493632830849036) (lf 14698373275) (lf 14698373275)) (lf 7315628045) (lf 136905775325369) (lf 113260167282716)) (node (node (lf 15100813457) (lf 9002812830075578630164) (lf 15100813457) (lf 15100813457)) (lf 138003407855819) (lf 2056415) (lf 138554572243056)))) (node (node (node (node (lf 1204363) (lf 136353267253326) (lf 1204363) (lf 1204363)) (node (lf 128654538793098) (lf 9003001981259928535060) (lf 128654538793098) (lf 128654538793098)) (lf 138553499295962) (lf 17249018097)) (node (node (lf 1171471) (lf 1004403883113906214) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 8707836088069808390212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1117024664621465828) (lf 3293509)) (node (node (lf 14429642899) (lf 1044957723861254236) (lf 14429642899) (lf 14429642899)) (lf 47834057990151) (lf 16846332147) (lf 1179664)) (node (node (lf 121506572181645) (lf 7453313345080875483148) (lf 121506572181645) (lf 121506572181645)) (lf 50033618214931) (lf 16980599027) (lf 123156980039726))) (node (node (node (lf 9597689991) (lf 8855419057754612645974) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 8707691958588081111082) (lf 96218744414351) (lf 96218744414351)) (lf 12986944728738600517664) (lf 3375377)) (node (node (lf 1224988445433233416) (lf 1062972119015325738) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105565532897432) (lf 9003074085033454960744) (lf 105565532897432) (lf 105565532897432)) (lf 893035) (lf 3318163)) (node (node (lf 119309428007063) (lf 7969660047360073564168) (lf 119309428007063) (lf 119309428007063)) (lf 1908933) (lf 136355885498596) (lf 8043483061248158040088)) (node (node (lf 1826977) (lf 8117477196528920117260) (lf 1826977) (lf 1826977)) (lf 135804116066455) (lf 139105067245789) (lf 138550948364346))) (node (node (node (lf 10268778631) (lf 1099000913752653832) (lf 10268778631) (lf 10268778631)) (node (lf 102266796662930) (lf 9002893911361545863218) (lf 102266796662930) (lf 102266796662930)) (lf 15906709733) (lf 3473695)) (node (node (lf 5570453523) (lf 1044957721445335096) (lf 5570453523) (lf 5570453523)) (lf 9224227823600260169882) (lf 16175194319) (lf 3408241)) (node (node (lf 7969822190145161560200) (lf 6124985642184786214924) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 128656686538890) (lf 2039929) (lf 105563317338136)) (node (node (lf 6509830169) (lf 9002758786880050085908) (lf 6509830169) (lf 6509830169)) (lf 136903762043033) (lf 1056891) (lf 2031736))) (node (node (node (lf 13624369291) (lf 1004393986301149204) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 8707773031077955321912) (lf 1499191) (lf 1499191)) (lf 16040911047) (lf 3391803)) (node (node (lf 702645114753925252) (lf 1062972120894373958) (lf 702645114753925252) (lf 702645114753925252)) (lf 1564859) (lf 16175194349) (lf 3539325)) (node (node (lf 10477894764999764770828) (lf 6789167508031340363788) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 12322920488879339913230) (lf 136905641238713) (lf 131951865233436)) (node (node (lf 1324114369164140550) (lf 8560117993903508357140) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 9224371956933029609626) (lf 1958111) (lf 105565330604086)))) (node (node (node (node (lf 13221568645) (lf 119861129461846) (lf 13221568645) (lf 13221568645)) (node (lf 7315218445) (lf 8707628905994274553894) (lf 7315218445) (lf 7315218445)) (lf 138553499295900) (lf 17248952513)) (node (node (lf 5301723143) (lf 1004418176765280294) (lf 5301723143) (lf 5301723143)) (node (lf 8120639543) (lf 9003074065242245660740) (lf 8120639543) (lf 8120639543)) (lf 7181262891) (lf 3293511)) (node (node (lf 1253401) (lf 1099005867393450088) (lf 1253401) (lf 1253401)) (lf 14430101703) (lf 16577880243) (lf 100065222246416)) (node (node (lf 270363) (lf 8707691942095406694412) (lf 270363) (lf 270363)) (lf 119861130453138) (lf 16846315739) (lf 1490998))) (node (node (node (lf 11208351879) (lf 127558314950719) (lf 11208351879) (lf 11208351879)) (node (lf 12953444497) (lf 8707836073776157229098) (lf 12953444497) (lf 12953444497)) (lf 15101305049) (lf 3522833)) (node (node (lf 9731956877) (lf 1004411580500721714) (lf 9731956877) (lf 9731956877)) (lf 136352328261784) (lf 1135039063399416036) (lf 3473761)) (node (node (lf 101715094446217) (lf 8707628889501600137224) (lf 101715094446217) (lf 101715094446217)) (lf 1908953) (lf 8121147447) (lf 102264782405656)) (node (node (lf 1826971) (lf 8560235083095773691916) (lf 1826971) (lf 1826971)) (lf 9076798002144061472918) (lf 16980599005) (lf 131954281152576))) (node (node (node (lf 1138699) (lf 1004400582834143244) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322962) (lf 8707854092572713254962) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 15906676933) (lf 3326247)) (node (node (lf 14161191059) (lf 1004413780731969604) (lf 14161191059) (lf 14161191059)) (lf 16980123805) (lf 16040911055) (lf 3539313)) (node (node (lf 10537361555) (lf 7231790286609372577804) (lf 10537361555) (lf 10537361555)) (lf 7315480645) (lf 66527500640313) (lf 7896134288639582126104)) (node (node (lf 10805813401) (lf 8707628896098669903892) (lf 10805813401) (lf 10805813401)) (lf 16711884953) (lf 115457138689183988937637950) (lf 138552827412566))) (node (node (node (lf 1946296333) (lf 1004410478975811604) (lf 1946296333) (lf 1946296333)) (node (lf 101717107957927) (lf 8707836081472738623544) (lf 101717107957927) (lf 101717107957927)) (lf 15503777959) (lf 3522875)) (node (node (lf 85771907383428) (lf 1004423676739420234) (lf 85771907383428) (lf 85771907383428)) (lf 1441187619047669792) (lf 16175177961) (lf 83572547584016)) (node (node (lf 10478164982626875768844) (lf 8117333081340843999244) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 13893197967) (lf 141303956054201) (lf 102265050841116)) (node (node (lf 126456052433063) (lf 8117450179329202356244) (lf 126456052433063) (lf 126456052433063)) (lf 68725987057755) (lf 8658067553) (lf 138550679928886)))) (node (node (node (node (lf 882786900221427845) (lf 123159932829786) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11142328850567594852366) (lf 7453367402570055188518) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 778327) (lf 3219847)) (node (node (lf 13892722831) (lf 1062972118746890278) (lf 13892722831) (lf 13892722831)) (node (lf 4362543129) (lf 8707854105766852788298) (lf 4362543129) (lf 4362543129)) (lf 15906726059) (lf 3457359)) (node (node (lf 48932092846101) (lf 6789032397843495747592) (lf 48932092846101) (lf 48932092846101)) (lf 14564253893) (lf 9224480056519836713138) (lf 9150449830861283524624)) (node (node (lf 221199) (lf 8117450174931155845132) (lf 221199) (lf 221199)) (lf 1761367) (lf 16846119099) (lf 136351656640566))) (node (node (node (lf 13356032135) (lf 1004396184519131144) (lf 13356032135) (lf 13356032135)) (node (lf 16107700398) (lf 8707908131370195288106) (lf 16107700398) (lf 16107700398)) (lf 194621209395302) (lf 3375389)) (node (node (lf 9731940489) (lf 1098983324385181746) (lf 9731940489) (lf 9731940489)) (lf 11585104751532957909018) (lf 138554371817700) (lf 3162467)) (node (node (lf 119307817394313) (lf 8117396129536604045320) (lf 119307817394313) (lf 119307817394313)) (lf 1044953874094915720) (lf 16712130775) (lf 123155503644696)) (node (node (lf 1564815) (lf 9002983962463372509196) (lf 1564815) (lf 1564815)) (lf 53332287348761) (lf 141304224653533) (lf 117661569302606))) (node (node (node (lf 5033517067) (lf 1004413776973873164) (lf 5033517067) (lf 5033517067)) (node (lf 417813) (lf 7453367412465659838520) (lf 417813) (lf 417813)) (lf 7986815079) (lf 3506479)) (node (node (lf 14161240211) (lf 1044957722250641476) (lf 14161240211) (lf 14161240211)) (lf 138551351525532) (lf 1974385) (lf 3506553)) (node (node (lf 12550627475) (lf 8559955859918876213260) (lf 12550627475) (lf 12550627475)) (lf 7315480589) (lf 136905775554777) (lf 136349643374616)) (node (node (lf 10805780625) (lf 7305712375291212873748) (lf 10805780625) (lf 10805780625)) (lf 104576584825608357357895706) (lf 2105567) (lf 131956428636256))) (node (node (node (lf 86321394720907) (lf 1004421474092253204) (lf 86321394720907) (lf 86321394720907)) (node (lf 100617327796375) (lf 9003002001051137835064) (lf 100617327796375) (lf 100617327796375)) (lf 197919610052710) (lf 3440961)) (node (node (lf 5838675991) (lf 1004423677276291154) (lf 5838675991) (lf 5838675991)) (lf 1581241) (lf 1974505) (lf 9150269686876188377104)) (node (node (lf 10537361549) (lf 7231925394598193938444) (lf 10537361549) (lf 10537361549)) (lf 1974479) (lf 9445854497302812229816) (lf 119857237147676)) (node (node (lf 1400875) (lf 7969903248337021779988) (lf 1400875) (lf 1400875)) (lf 8389402717) (lf 8658034753) (lf 123158187999296))))))
set_option maxRecDepth 524288 in
private def p21865 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cb2558c60515612c9e28e8b268fe7102c3f9423585e608d21bdc42906f50fa621283e885130bc4144428d85e20a32147c2f1051d0b3e17782ce845f01a411743b9884e0ee21dbc427076d0ed621383b4850f0bc4143428b85e20a2a1d8c42707610ece21383b28877108c21d43f1884a0fc21f6c42507d90fae21283ea87df10941f74b8f85562e3a577c42715dd2bde1788af6975300745674ba7832203ca31dc6dd0c752e963dc81fb08da0cfa5d1c23d071208fa5d0c17b03852e7e228848f173b112429546678dba199a5cdc03703852e661128b9780d2083a5cac45706112e4e0f183d302992c1e0198b06972300fc23b831a814b02940508010971f0bc42a0810905152e3620d860508612e2e0e486bd02e2191e34386469713077c0a24435883610d25c3c4cd099611325c2c2f102120a1a5c1c6b50db71b7436d4b818066005402a4b7f844608324dac35706ca26d25bec5db0bc617325bdc51d01c20e625bcc33f06e60c6a5bbc4a908992dd600c857296e7108c1e981e30c1610ea5b8c01b06112dbe0d381b102892db61e981e308752dae0d781bd02892da606b839a96cf2d6c5af4b65802a03c45b1c00d00a92d86213842307b12d7e01981fa96bb1094213839496b711d423885f096b3075c0a24b5781ae0e625aac46100522d4e2408b5180922d3e364862b8d5e18aa5a6c1df02992d2e254807104212d262f985230b5126ce26c84d508990f161d083c486f30cfc1bc831a933f267c090811d12a9267e4c8811b12b5266e4cd89b3133e0d5c4e149b3933626cc1aa89a293670d6c4cd49af86ea0d4a4cdc9b3135e0d844cd4b478bc617642c14b4582160ed25a1c2ef0a1e144c1674a9386ba0d645494b41834e06c40a34b3f834e06c40a644fd89fa13cc2f84b3d820e03640fd844904a52cee22a85c70a552ce62e4852c966f1a4431cc6790c712cd622384490b411ee623b87b89667131c1758091043d1b3e37386e90d9d0bf62fb82e503aa0bf2598c4c70962139a597c5f905f52cb620d860108652cae58b86070be12ca621484270635053e2b285750be1052e0a581a9029d2c9e070839c84eb0ba413a46298c521a2a558c2e515612c9601c80a906352c8e11581f89643019c1a64b1f82ba05641a6465d8de6197258ec6b30c831ba43204b1b83c22c66085814c962f1644046c58f08990226044800701192c56033834e962711442b7848e9623019c1a84b0f889e127425d4afd88360754558843315f71a0c35cc6bb0d712bd600c8ad700212b6e08481e1054e053256cc2ef0b3a132c2f848c9884a0bbc2cf85f08dc7147407082528d1f1434226853d0a5d18a637186288cab035430ec019031a03da25ec4bd14ea114453c844f14ee110c10a8af50d1d12f62228afb14f22b6449e84bd1432118c01388c914c22c4430e865503de09bc135826113d614cc52148c988ae29dc57a8afc897b12f422b88c914ed232e06180869193110c10a8af515b628aa25ecad915f629e422284bd04d609844f58a4301aa095412982c3022628ac109899100320634077814d03be023225ec47b15f6116c2208b0f007e0c6c1bc837f15f629e422284431192232c1358261097a27ac52185b50b82035412982810be12c463448304961f2b64584c47b067d2c1e01f833e8b0b16542f845818b0a176c2c04ad9960e29dc22b8a6115b22c244c8836314e62c3627d8b0b8b961302584c00700ce02f4535808d06aa064c5394b07895a2bec23d833108b52b6657d8a7915b209ac13089eb1486005406a80109603004c5804b0583ae0522581c08302f2060c0e14b01817e021a56cc031005e00340028afb14f2111446488cb04d609844f58a4304aa0b0c1628a2b0386084c098818515b2264257ecafb14f2110c22b8a77042a1a3e1308afd1455188e311868f06092bfe0eb81e105b12bee57d845514ee110c46488cb043208544c88a2b041e084411282c31486097c4f58019031a2b640418abf03be02f40a64afd84220b0c5214afb88b2298422a8a7706ae0d94535806713212be6230802906252bde2a5811305152bd610a8219145601944c84af3826204940e14af18a36167c12a4aef8a96044c1da4aed8392069421886490de61ac2325c3df034a1ab4374864a95d715742b485f095d318f435d86de81f3164c1f640f381f20024079457380ca020a2b1c5630ae617c2573c03b03f52b96571813301dd2b8e56b81c3024e03ba570c4a900e20d3a56fc44d09ba143c2f84add80ca2b6e111820e95b303bc0078ad70182020a56bc0d301a2070a56ac48115a72b4c32a46578852136c1bd46258c4a195a34bc6af0d2d1a4e30e869295a71b843624ad1801e03da363c2ff056d1a9e08581c28c431884353461f8c3e1b1a567c45906112b3606a80f695970bfc16c4ac98dc21952563c46309012b1606b80f6958702d4560c6b70c671b4c31944c18982110c25e4abf820e041400847f38b2605741f647b9807e07ea3c9c2e505f914ce06a82528a5b14cc222852c8ea71d3415082930f3d1d363dc82970f251d1e3a6875305460a5c3a347538e9a1fcc14a87528e9b0a84149829f0e9908be117820a957b035455dc51304a52ae655c8a6306b229b255cc35d06c6297a55bc1d70212053255acab514de0d9452f4ab586be0d645334ab3803203da558c1d505f5) (ReplayFast.packedGroup 6 0xbfc16d4cb98b260fa265bc49f097d32d624f84ba983b088c60e4cb389f612ea658c49d069d32be22381f8995b12a41a84cab822e0f620a0c141025e070a654c15d07e1329e1618254994b0b5412a4ca384ee07ea0f7c46303dd2a7e2a58a9e9923006464880f69943003c0434c9f8186022264ec4550a61326e08e80489933115424e84be98ef110c63b46258c4a1a4264bc00b010d32560048c93801e0212346c3050d1a0e42648c00f01860212647c2f305da0912646c047169e11fa645c46108fd32262888398811706340454c878c520c1234bc3050c52011a328c6970ca1321622384be98d70834635820a990711542948c81889612da63fc0ff0a6a2ba6574812298fb127458a4c7b800a03d263cc029009131de225852a98eb001400680f498e700a408d804898e3172429446959756051a310c3910c421a52637c55116a931b6246857a98d7111c00581fc98d312745884c6780160212632c3a1103519a622c8b708c7b19a431e812298c70bbc1798c58847b0bcc17680c30479318617782f317b9317e289825098bb171c2964c5b831e2aca62cc0650415315e2308c5580520c52629c4610901314606b80f4989f0bcc1768ba288a7114c5d54c4d8a222da2625c2f105e6312601981f4988f180c3c9c1d10f252fa628d8be88b57162c2d54c45893e12da5f5c09917d5310e08581469883073c61fc1230c761ad421a4c3d82ce167c1f64c3b8c2207760ee843a97df074c5f74c3983a610d261bc74509621d0261aca930b592bd60328af49867250408e89f098630ff44134aaf98622a042aa8aae986315442ab8a82985f0f0440c4c2d82c20042615c4b10b592a7e08983b88a6b14d42ad4a8793361a1c5438365153d2a6606f80db03852a3e54c89bd06b22a3a614c3ff08021e12613c1cd0bf20a7c17d4c2585de056c0e14539820614e2611c18515ad308600e80f4983f019460ec49f041d2eee0ea8bba97bf144c2974ac18126071c5ef8ac10161193e32780b08de7106c1df80ff0de610d260acc1502c2093a0f7c02703dd30563718c1504a1306e2538210983307245ef45898b1216aa60bc63d0cd12bc612a8af10a3a0fb260ac51b07d9304e2f18af10515304608682868d3f1a7c35b4c0f850e151412a4c0d81aa093a605c113076d302608583b6977f17dc5df4c078a262cea29cc53904e9301600680ee8ceb17d40e384b100ee1b9a323c64d0d4505ce32381728c8b191433a4c03827603ca366c4b10d992e5600d8b9498030054018801097ff00c402a4bfd952610c25fdc63b0cfe0bea5fcc10902912fde09c80f297eb110c225852e97e711442974bf195822f8a5f7c09301612f9e0ab815900211ab60e1827f0469193e319864e8d3b1ab434e4b3388b214ba32ec4c701221ac435b865d0c661b0c5998be701611a6e34d836c97db0d0c5f5c4c906d92fa628b85f0843f132410f4be7842e139a5f2c6830d7210d25f1c09101612f862f4823497bf100c2fb841c97bb127c10646a7884e1a9a5edc6c10cf92f660e8807b0f252f5e07680eb00210f261e48b188deb075437a4baf975e139a5eacac108692f4e32e862e97a306e40a243df8b1a0d0c1ef4bcf8806067a58ec59f07e1067e0e48077165a2c7435b819f0c6602c25e6c10905152ef600c80848f271e4c5de80b08ddf1b5c27346478c8e1bba4bac975043228da5dbc19102962edc0a34bcb835606e40a34bc982120a325e3c46d178b00cc0fc4bbf9586107259ec15d07dd2c760e48b1c8d9b17d45df8b2c8d43162c35084c704021b3432e866d167a087a275c1670b3e0fba272c4eb0ba213925dfc6b30d6e1b043618bbe97870e1c1234bc18c061e4a5dfc5ab0baa139a5dec6350d052eee3028792963b2cb458e81728deb181437a4bb982962ede08482b0976b1b0c2744bb382a205ca5d8c173163a107236bc6850dad2ebe5978434967b067c1604b31883a2cbe35c86d4960711b45af468d8c421a3257ec6cf0b552bb60dc814c958716ac549c6c10d651bd63c986830d721072379c61b0d611bc60e9807b15861072018c02f0062070a374c44f091d1b9e05884e70c6f18dc36b46e18016015236ec317076d1b4e070851d04a91b46002800d01ed1aee00c8b028d5f106c57646a18bea2cc2172c2e515f91a1e1af8a928867042459e42eb85ca2cba10fc2eb043d107620d843284430bac110427385d209ca15ec2e705790bee17282fa85f30b9417c42f785ca0bda1efc41d07bd0db6210836c8c9b1a1c32646858d0e1a1233bc6870ced19ae343866a8c6f1a1c31b41a58d760692322c6bb0c8919e635d86a08c6b1aec31a463d8d7618f2316c6790c591aae35786aa8d871b4c368469f8da61a7a32dc6d30cb51aa636e86a88d831ba437346ad8dd21ab2337c6e90cdd1afe37986be8c371bcc30d469b8de61a6a336c6f30cd9198e37986628ca71b8432940038dc2000a352c6e10d49175e37a85d68d7f1bc42eb443f8d8210fa329c6bf087d1946361843e834b19440d2464f8c9e0692326c6530349192632681a48c3719240d240038c36000a5d6c37306a52eae00e830885770b9c15d42bf85ce0afa160c2e705810e9620f83a486e310841b8436f88420dba218c41b086110b620d842c885f106c2174b8d83aa2e3207cc42501f12db62118b6c968b109c5a24b2d83a6)) (q (ReplayFast.packedGroup 6 0x1094668480b893e0842404c4970ca51fb60ea860505f62bec5c646b1838221ec1af8ccb11090c362e4853083830c340e046a384c221ca30dc4270852118c230886f172221e21c6c821104a0fe43c1430d871a0c3430d835d005623f435886a30aa6154446388f50de704ec5b046b18bbe17ac196857a8d471a8c19688f48d47035c4798427063a3194472461b871a0d8c30d464d884e10a42318461112a2e4447246478c8e0db2325c09303a62f54059461b86ba235a2d2c4270852118c230889117222352284c427085222645c888e887bb109c21488a1172223c21c7c33110910e3647b838f19f20e321c7c35f12210dc6213842908c6118444d8b9111d50c360e08ba9061a0dc41c6c35911b90dc61ae830c86d7171c65b434982862d82187cb2f09cd0c3647b836311ad07f611181fc838321ec1ae88808233187c23e40c981aa095204bc42508522c8202ec423084e1aa2015c9150056237c02e8ba91105017601588df19d6169202dc423084a172420740578f660a643cb402b922a334c48085a5022e00ac06480cd019e220c45d851304aa03d400c886904260b0c456402b812e0c1434481c1064223b42138425085200ac4058817012a0c3c001805700b601741a44057884a109c40b85a501fe10a440581cf106e106432686a30de617441a3836c8057025c1828689064223b448a8cd312020c3401583dd101223e2015c5a50382073c48a8423084e045c1ec8571119e0eec6698901106e106401583db06d610bc19c86b11096046430d402b8b4a073c3528693122a334c48088370832025402b8391087a140c285831511760dc4284802b0c950dc621383f707f220743be82d504aa035466b4057871a015a1a4cca711f10c3621487bc8383108c3e54057884a10a4187830d0006194c02b834909220d4c47c4097860a245466989010b4a108c213890919ba20641d088ed012e220c08e83251095025e2f585df19ba108c21385a5121230bc41285830852203448a8cd312021a24212881f10320e3c04a83a103820dc448785c5012d0dc61ed88128383108c48a85a5022e03cc214842711da2e444068425103e334c48085ef0382209c0c8890f07b623e467882350fda13241b886a30d0a309c17f87fe99bb24242d283bf122f109c3e349158846109448b891511be337447c835506b2243c4348411031e09ac4414915884a10a467a8869164223e467b891506b61a544874cf799ea2e544344cf58b4a33a447c835f122a33e44418ceb8662212c08e8cf6994f33c445646a9878630ba324c6a90c91169640488f919d616941ab88de8f7f144c06a8ca6806b00d459445a5901223e467585a50d2a0d7c4344695884610940c984108b4b1efc4808695122e33ac256880911f2179c2ef8425121e17341ed85a510451efe06b873d037a06bc67a46958f7e1a5467bc32d12111a5634a83a1063a23b2642c441190933ae213842519d6240459380d719a622ec4418263122d33ae48a8cfb19d6202447c869507b633fc67b4ceb922a202447c869519d6243c67f8909074223b418e8cfc99ff202447c832d19fb0d5446f4ceb8b8a33aa67dcccb121d33e622b8baa99ef108c212881f0bbe17ac484857b077a208267ac331065a051a679c2ff05c533c6212842900e212a41a94cef81aa33b6289825499d7108c212840e812f108c2128411122a025c46f8ce911f20d7c0c9886899d31094214834d0696001c2218308812f33741ab88f8812b025404b800299cf0b0c16d4cdf8846109466f4ce5884e10945934ce385860b62670c0d501e9337e3ad875d07f21caa66dc5130a61335e1328882901310942148808843f026410f4413884610940c885c908252cde0c884109027337447c46d5966e03a234ac6950712108c213842508521b54409882d068623e4404c34b069a337422180070612237a36ac6d5084e10a440446d599ae1a5466d86d50662237c66e88f906ae13ec48a4cdb884e109419688df19ba23e41a188168dab06f40d7814719b6243c1fa86d499b7336c46f8cdd11f20d64434818f0111337621284291642333443483651229336e21284290daa2eac1a18443069623e234ac42308520e2c34a86d5884e109440b469599ae06f42118427035e109421486d510260d0c34a88f8905f00a440acc8700891efe66989008dab335c2148815084e1efc30084c509d21b5435c882f07ea1072417c601098a13a436a867903360d0c1b64815837a108c21381af084a10a440a882f068623e41c5869596420d2c666805310d2110c48a836511be0cb434a4bb5976a0bea596c601165a2cbc2744cd985fe091a66bc429084e1d5c212876119b2335c1a18869122a23e410b8ae111592ed65da868099af10a42138757084a1d846668cd699b310a42138757084a1d845908cd7868623e2311c0c500a90e7631186c88197109c21280c9019a032c43088570a3a0e7206bc427084a035a66ac11716c1334e2888b5c81af035c1cb4cd18b96064420942b385fe0aca667c85d1722214a664cccd1992332c4324ccd884a10a424e834a9997108c21285cb081d33261aa836310bd16b62fb85ac998f182c20681dc998b014c123477f8f0a0fdc3bf4cc38c1e160a2c2c6090b0933062ab8480997f2a641cc4cbd88da328a337c66f057d24de1098936925b0984135892c9977) (q (ReplayFast.packedGroup 6 0x9dc02e8cd301d2033444b43938726214c1d2869511350e961c98853066a22545ca835b113d0e4e1dd81bd035e06dc23d8075038203941c9889b032a0cc40b6883d028e047439543938726332c44f4393866a0d7c44a433599e2222c666889f012e085c42942b98e5e0fd439842779142154444c420384ee017a01ac5df0bd611ec135826504be00d447188a111a6230413b83350af6017e17f82b0806b097c1328035066a224446188b504ee15c40a182b4806b097c1328023084a10a401a83311122230c45a803304ee328c672851304a609440fa844711b2002400782b9058608741a98393114a235c08b805f092e0bfc10182b10cb2153c35583c4872700cc13b805503ea08dc15740358662236a012ccab18f1008e23d8023006a0f74130861d004900d6011847b0382202421f8427085221ec01a8b9111de08540c688a701862dd201ac47b004610fc0e088090032227c10a808b1115008e011850904d6099412f83dd111e0094289857105fe2cec01a889f1126086410a880911160194161821104aa111c0068b28806b09dc15840238046210c08e80e5035e06f41dd81470e79008e192833111aa008c182868b0c3e0314010847f04ca137c66c888e80470c9444983390a1200d401184470bbe17ac212847b038210fc40480d70826214424a88c511d6223c2c188e507b6155c3ee439186720522159c5c7097102560c68bbc806b0c941ee826b1126008c224847b087e09841338025111e09dc2994023812a009401a889308f6008c30e4095806a224c01981bd0bd6092404a828b03f5025601a825f112611ec0e0843f10a22022010c47b08ba118c2308021108600d404a81c1087e2024159802504b2223c09b8371831a03ca159c45d08c611840108843006a02541598835111d0ace01a8908812b118c230802110861174449802384be099401288fd111d008623184610042009412c888f08f6097c130843f05660f74358841306e22ea41b085a48043008c1dd804308c2118c0de85df035e17ac23d8021111e05342c180598242237a010c0230776010c2308463037a177c0d785eb08f60254072811d028e00841ee857b0aa21d0a010c51308c6118467288c5012a0334011811d08ba109c214839317222ca445883910042003431388090006095402c82c311150e4e449827704a60034651439188c6118467288c5019a008c08e845d084e10a45c88b2911620084006862700060954161888b00be025c326409588f6118c230861c80471184231847b0a12025401183dd0722070421f880902760064130802501aa22ba1c8c46108c6008c13583dc804b109c21488e6804711842318509012a1bcc30d8571065a1694419845f087a108c213841919a60f644628117019a0c1434486910d4a18e43168391072603a40a9804b0092071c01280230c920e9204ac46108c606f421385eb085211ec447826707ba025421f8259106a2e441468abd111902562308463111e010c0728b6b02361184231826707ba142419685a51066108c212842919a62d84462854f019a0c143ae87550eb61a24348868b012a18e4316861f01d20124241815307f2009430086ae906b1184231847b038210fc40482590caa22da419c427085220d45c888329213224c47ec033194523e606b843e91cf22dc5c8888c91bf155c3af48c5884e10a444b8b9111cd22c659480210091210e213842910862e4441e461d887e03540e0861d1011223e2138429118a2e44447408b80ca022a159c2b310f610fc0e0802b08c611841ee88091162098444648cf803206342b948b191be179c0db82cf031a2b2a404c4270852333a159c1c10056109c21482b308c611846678655087d0ace015843f01aa21ec0e082b310da006446788a101ea109463488fd022e04dc42780270092189c56481ed03de08741378533183e140c40488b0919f109463488fd003203540f5827711f20f7429988b10892140c24b818d16be194c077884f0c4e045c63c42b3887e21ec2ef85eb119e09dc299844916be0acc2bd813b04ee14cc22480d518f607ea159c43f04ee10a42138b9101aa187421f81c1005620e442e82b3022e04ec637886291f309dc299844b15b9233e21f81c1005623e408b813b026e195446749019592189a467c85310c620e42a888ce91f310fc06a81c111da3324610885a91db035400c80f491d313ec12048df893e2b72438c49310e11bce2b886f2919f009c5a948bb817a0152457c18d01dd2216316869890f710fc0e0887b09262ea442d487b8382124c66448719992216a428c137017a2e0221fc1c110a210fc24988848a0b09dc1284493884610a427d88ac887f070442888af092621c444485050056186c21f861f03822144061887b06ae21da43dc02b0c36108c214832d10fe0e2c2a884df08f921c60e088511176110c22c8877092a0d5c43d4495884a10a403383528927124c24a887b19e221c245dc1c110a222ec5b8887691770d5c457c09710f522b6061838a8a0b109c21285050a0e21f459388729107094c1674869853e2fec09146b1884e10a423184610d61212e00780ee906f100c40f41c1838220dc6788219042622ba41bcccd0381046608c868a903b00545b180f49033064409b80f2902f118c01381ec8d6323bc5c8889e83831ac40e088138846109459b480d8846) (ReplayFast.packedGroup 6 0x1840e149478946083a49cc06d038524b61338aaa8c8b0ef43ac42bb8c8a0aea48ac007041d243e1e187fe8ba7148c2fe85d29213128c106477581ce1dd2442c0fd0a6e2212480c4490896137245ec0fd0a6e22f235ac28b051204440fc463b8be607244804431893212e20b8c1c508621ad4359863b0c8205c409149018806148c2e9c5d30861135e24c84ba892f135c24b484181fa073c14a884091fb147422648e782120aac5a648df8a2214ba216c5f70859236e0ae8194885b0ffc216472d8a461f422e9c6b50d661b6c360855b0ba62d22323c3430c8d043e1db810f07611a761cc83f087bf0f7c34e872c91b32ff42d548d58a4617cc1e188c787fe073c2d648c5886e15ea45ecae90ab522ee2fe8434916f003c00680aa916b044c14745ad97fa16b2346c4030d1910765c5841c9163073c0e58710915f0b4c12a48a98c8205d2087c10f0735229e07e869482c30fbc1f4816107312296300842c906b00a441a8c8a91432b5c08a489f956a265c4c68357131d22764a6894706be249a44dc16702be0e6a44cc1130519222e55089c706b22a5242ac0dd111516262bc885482e7054c0b9858882ef24b4499825f127105d60ba819702ed05c60ce81708e63100c60c8a930e61225e3a087b705321e72423c063108d22560b382ce807f00fc0fc48938ae20ada448c52705c5077641f81dd0111223e231881715a611fa446c16702ba0b82445c2c504a9221631d86670db61a5409182630ab521862f985230ab521562b8845a90a70014633484782fe020a077c01901dd0db61af836c907b075441e469780521a5a18ac6890d260c52421c2c9042121060738c3e907f064c044483d8c0a2f945584835969e011a419c00f069d20c62a98aaa81df063464980ee905b2e0c21a423184621372404c065010d1fce54b8aa506b2272a3eec0d904a51f5601388171202011a3dfc013010d1e2625a87e68f0f0dd458a477f8016083a3adccd3197d0f061e08c7e8eab12844d747318bea30aa397cc4b16cd1936233864c85671154159458585de16121fcc3f918611cb604c8bec87bf05541ef43c983c60f22379c4250fe5017602e889c8d630b6c171815b059d1abe56b80f68d57152c60546a588ce11a42f846958a6e09d2346cc35183119660ae83ec8cab06c40d481948c9b1264227844c8c9300e40e1461d8c3a098412f89fc8c3b277c1358a508c37186c52d826b13c5186e130825f142116965ad81fb020e2e6a284cbe904a9027e214809f0385107e23b8b16808b0ef4022441b8836107c41844d38ef2039c3a7426d849609b224bc4d308990b9630282e4892b12c42fa84e686df024c262836e88fb07a430c843a88bf0194108445d8c0e15ea1c7c4c516590d1655f8144811707240b840458bfa14d201ac6930ca60d1457c402381161174011886300b6241c1ae88f519e2333445482171215008e669845f0046016c47f402388be008c22e80350116008423d83a1037a109c0d781b700b62ea421f8195008a0cc40a38849023a1cb2022c86500f20e3c014811d062a2214022445f8046117401a8423084e06bc0db842507e6117c1d08ba9032a11f420083fb105911f62118427084a1e1c1fa878888bf0fcc22e803519a6022c0d781b708f621840e080e5032a0cc407281bd035e051c423811d19bd11763348034887b142c06783a10d1910662f381b7119e0b3a1c9c8d106ae231a185c2a70291035e3e383bd0f9500d601a83050d16187c06b802108fd035e26f80d7084610a4062838a81af022c011830b161100d60458023061611ec19f80350116236c011847b038210fc42d80d711b20e84011805d061611ec19f80bf11b6177c21385eb08f604dc2c188c30aae1f52045c47b01160cb41c988e110f60cb4045839311c211542e3826504be230c45a857107bb144c295439381160cb402e83930432085442d88a500ca088c10582c304be22d21c9c47b038210fc42d80c3042a233c45241438efe1e02045c14301160f7419c839287bb11ec1ee81c1087e21ec4358259042a215c3df885487bb008c6438c72872711ec1c988388287022c010814310b20c14345861f0432084c23f88d11146137c1edc455078b127c15941438116017423d85710de610fc12f83c507b608640a18841180e21321edc20310ad0f1601183050d221a2c316861f00420e96240854f19aa31e20a1c1430d8d0e4e13281c0811711ec0458393087e21ec37988d104b2195445e439381160c14345861f0042120423f854f09be0cd401083050d16187c240854f00ba099412f88d1040622f219ac4551676171c64040bf802602fa045c47b011615c402e8423084e0cd46558023060a1a443168c78866b0cd4379843f0ae2097c1018840866b004c0a180bf806622ea045c02300ba11ec045843f04ca097c10a88b311460b0c03282230415022e00c8021060a1a44345862d0c3e120410a854f16c2045c09c8c79011620fa02ec05d1132008c05f8891060a1a443168335067231e441e4335804602fc44883050d16187c02e8899022e2d8413bc54f18a5033616182e0817f0174196889880bb0e4c4488335112a02fc429805d06aa226a05fc39311220cd41ac889480bb0e4c4488023061611ec1dd833f0042108c2128429017e0e2c20884df02d6063c21f83050d221a2c31c861f08fa)))) (q (q (ReplayFast.packedGroup 6 0x17c255ac5110a612786505826113c128ce30385829227244c3a040e181c22bba50dc6070a612776288839a934701a403584aa92e317a42ee858292731494293844c906320c455446398c2618e2489c2a30fc924460eb865f0291241e17980a100de070a47fc4730a7e0c6a47bc463143523ae089831a876b042c29f83cf0769237623688b8919b12cc20084e69177074c45d48b982122b9a45ac54b116922ae0f08b089143118c6604881824231e2432c22310c301c4254820e909314641cd481f80d60ddc1a6478987c609d23bfc4590a611d862a08b488cdf19bc57b47578c0e13c455a46fd8886112c298425797d2095a1d7c3af0635066e56b80f501ee04a45d040b5844632bc56e40af815e066c05a46ef835a06ec0a346d98126311a332c6650dd11a5622084490a6119c60fb81f5088e1dfa331c4fb098119861378aca8cbb082c03489388c730aa42fcc5410b05175e300865d1675147628e8a9e8b5b17a440f828c8b5312741a845599142070a270c9dd149e097c4fd436b89661e22175c4470886123a15fc6ab007e226215ec9711466084c4d14273886e1a1a0d1c1cd03a21bf20cec3a118ad025e04b88dd033a23dc0d1835910c9068e0ce88f7012e23742498357122106760d18cf1115608540ce8c99122109b606282408477019458040978346116404b88650432084c488836b1155025e0d18cd311fe06f421381af084a025c19688f7120e0cc45d4831d109222040a388eb023a08ec1d083430ec108ee4248cd311fe116413288cd0476241c2b88bdf04be22e211dc0e5037a109c0d78429077604741d081470ead068e11d88ab042a084c0d1423b922609ac136802b0476113c24f84f7097508ee4408911043208ea136c88108f6070411dc86500ca06340618bbc8347219424989108343113c27b84b8833b08542e38910832f17e42588b530ddd04062fb85ac81d30a5c125858b0be6148c15f86e50b4e03a43388215057903a6291858b0be6092c14b82bf0dca169c2d483f30a6e1b642ac866104da21841dd80e5033a065c175862f04de153c3338273053a1a5423181a101f6068c08085d709c203a411d847d05621ce40f1814881d3100c074863908fd08ee39f87df0f6a07840a3823b008602cc3884197852e092c0cb42bf8cc619b415f4c098a7e0ec2603c2f309b217c25fec16518592f060098bc097f7042c5f6c1d7028d196628785110cb11b7629f83cb0db92ad655a85f0963b059c58e45978b2e166c226484b800e212a277c4ef0be12fae22384ba97cb183c29f857a97c308741204bc180ce0042026c04d169908863088b6c8133026411044978a4a149c24b4bb185e215042f84baf80e232b2242c489090a11325cdc53f0af92e360048ca093bb09ac13089dc930b09844c24b8b8596306a5c4cbe904a127e6222854c8a8728344fc83551409146628c85150be10ee62a185f10a320ee25c1c46d03f52e06287850d0be12dd62b78b3896d716541674b678a7a14ec2264b538baa169a5a4c2ab17912cc62468cc2962f121c598410f8b26163c2f183cb08ba149c0878319162d2cee3008c389663122c58b4b2f8c0e1732596c53f055a302419283c89653149422e43b78a7e0eda591c4730be11646221844b0b211cb639687ce94b72d040ca465f81da03ac17980a5038605645eb45918b22296a264cb4b04690a3e5f0828e844313245f5865f04412c26084814495f714441ca4ae9898a1bba33dc47d048d19962208447097105ce0e3807702e509d6252834a8333126c25c41978332065c332419d8cfe19ec333866d033a09d2565c54f05692ad62448485162d2a5610f8beb0cbf19e432f4023804600aa377c6030dde0be251fc44f088e126c0a7848e8463128c11848a789da2a5214ec29d114d22662a58898807f11dc01f478789421e1a356c2f30d591aa632286a9104925c610c821512e126f6250834a92eb28fc4e34317862e1aaa40fc03315150fee1fd8401103d22964ba89bc8f4f054c0a887a6861f180418788a4824703f40918c170a71139e3008b3109cd2a962ab87ce95430e0426e44718e7a1f3c1e187ca846311c41184a37928228743ea8a80945f265c1098a2e923b086448e49bd946e084c4de46d78dae2f0217bc6d705ed2a6e3da879b05361f8254bc1d503921d92416c1c9039e1ca236bc6d710592a5622b84d695272afc5c44a8b88e207e2543c4711645285650e82151429247610a891c947f084c51f4937926e24a24bac21512e91c7e55f814c8a3b147438f4935842a24d234fc69f17d5243e1e68b18917b0a7445e439795320e5a416c60309cd206e3008bae8e9f200c487874e8ebf0754302843515f62eea354c81b077e1d7a271c60309c61b5c5e046458d5219143ae46779952103a022c5fd077a20b40224073836206e40398abe8cd712841ba834a8ccb199434a45d785ce14dc14b824b0bae19ac33b82bf8d2a06760ce82be8d97074c365499b937e0d7c54d468793362a1c343836706c62a2a365c07908022ec2337c6d3153d199633786648c7318e4365471f81c20e6a37fc6ff0e3e0a8c37c46ff853e0a8437f46478842191a46cc40311b12996540899506ca299217dc60305f5296e29785cc94a311bc18d49e386b227e24efc09b0081079e0f3843a86f30de4237833e935f12841a7494d80c6) (q (ReplayFast.packedGroup 6 0x16c2ef8423084e17ac2bd86a8836f06dc0e041bd80b6238c1358876836f0e8448b41af8006025c0de81af036e204c0a341c18006025c211842503822cdc43f404980920c120f5c003174e025a0dbc24903d6016c011830d019610fc19581b710f221bc016846506a621dc18a830486a70cbc21f430d8046000c40c80968493008c0018097103207ac43f805b02da10fc1d0832b10f107ae19d81c100b6177c2f5857b0925070602d826b12190126314804880b7000c02d8096836f00cc65e4049804e0122011c6a30382228c0db88b30046234c135887501aa000c04b880d18b6234410b885883831a8c01188d304d621d40db88b3037a17ac1618c0d01920a342258b7e80471a8c0db88b30006025c0de85eb084a10a428981c1004607ac1468253001e172466d844308b211541a983931185070635181b7116611442898003061a025a0dbc25f04921a8c0018097036e21d421f8b75019506de0e081b68827001460241c184c2000c04b841303221a8c4698249083221b46798003012e104c2e5891908a60d9447141b78006025c20986a3036e098446941b78382000c04b8413049206dc20cc003012e064417f82d901861062351c003012e1a8c37385c904ca096421f887308a2336a373c26504ce2222351c0031026025a313c01501ed11ae235831a8bcf0a543f8450385ae091a27cc447178905b6212842701962c9c0b6887c8927108c21380d781ae1f3a1fdc3fb0ed10d1e04984c509621b9a15cc04f002103fe0e680fe836f21b41308856833b21d421f857910fd01160e782a3008905b613589048197032c3518888819709ac12f88c0806b112c22284ba800700d415c8003036d00d61aa835b06ba000c470849310b5000e19782b902da0d740ce8871033a0ae40b6835d00060c74249885c8007067415c816d06ba000c19884931071000e0ce82b902da0d74015803509f221ec014842308520e2c05680470c4e1a4c57c83470006124c06544f9833a13e467c843e89f3067415c816d06ba13e4196849310c513e60728043037a177c2118427035e17ac1dd857b028e1aa20cec19d0573333427c416d82da06de63688d711f60d8c249885e82db06741f981bd084606bc0db842506620cb442288f50926217c0e0816d01ca04740a381950571067601a8423085222b44354035884a10a426f85e7069600d427f84fb11f631b4196831d066223d44728845005200ac010847f0d8a1b24349862b033a326c47c88f2806b13ec1ad835511c20c744778331109a0cb448584ff09be00ac010803508fe140c3628693033a2d74481403588fe00d43624b218fc6148c3f045e789f6179a2f7c005192d179e2f785e709f212ac4358b2118da23ec1aa88e098db0d841ad88d69643006c1c4880890d72c84435835d11f52c861b3835b10bd13e62128429164233a427c88e106ce216a27cc36106c621aa236c2ab0a821d842c1846d178a07e40a58ab70da113be27c84ee9483272c1098a4098d3004c5ff49db87fe0b922b9c1890ae525f64cc826112f921a613589da81ff03fc43444e98c0213a254ac3411529319e55f814697b311442984649807a19221fec48b090e11320b9c3fd02e51a6e1eb8b308c5f2f9c0ca43438126074403d8bd90686174605885d10d3618ba36bc4c509661b5a2e9c48d0ba5029e05380108ca301fc0408abe8707019c00d808708ae12741c184ba8627194418948cd83922332628c5e90bba15f261dc01d18a12c8e2378b228813102423e4a1f86be0d9450f42dd81f20b724b2c2150432259250bca17042625b25b5c2ff055d2ca6246853f0796330a442c1c91109044630981108437057c10d43af88e60eba455c2a711550136083804c834707540d148d98a762ca2463c065171510760e4841c910b17dc46c475b852e2212376c5f7118d1a362fb868c8dcb14443ad46bf86862a5233ac07b09661b9a2d5cb6b05b110860ea84e6874708544bc42fb83a20bea1b7c0930ce90b9e1e88c3a834b054417381c70842162c2fa85ab0dda1b9433c81a50d7e0e8c1b746738bea12c42d3465b89aa08d22e9c9370b021504157458d8786174a10dc24d059d05560aa858d0582086c32d86728c0707542628602847f088c11f4c658abe15ac2f845ad89a216b262bc5e90bba15ea625c53d08f11b5636a8304890b16642ce8484976b0fc41f58593082d180e3018bb4988f29dc10a8a2a987f0ab412349378c1e31b249ac9351281247648e8936951b184c3078242936b150414649a59572264a3f9c7f3136a2a341af89a497e3074c45d807b17e128f651282611479175e0e985d6987328ac1098990986b06c40a44c318a8215fa518ca3104262662547c21913212a1627d82468513150414449ad98162cea4ceca8f135a2a141af899c985f290c1308a78935b0d5c1b289ac985b178c2ec857e87bf0fd41ef4c2b83a602c2613c27d03f5307e1e8847c958301dc5604985930a271260dc4c51035305e0e9842f18171adc3198bee97a7080410fcbef17a6087a32bc0a90cad2fe667686d301ba03e2088c2a90a820bc41458289037a044454385f097bf12341e58be4977f0aac5fc4b3583ae309246dc1d711b50f9e2f883e7109116fe2df85b30be10b3644682cd16692e86579819496a7100c0e48bbe969301bc1a94add87fe1f42565c4990936) (ReplayFast.packedGroup 6 0x151c18c4a299452084c4c64c7b8b3e0b6a637c2cf05c131b65b3884c98d30bbc02d47638032106214dc7710ec60a6c3b24c65807a042c18d4c5181ae22924bcc215043225e25cec44117392fa65f4871e8a5316c42944c27957e004404b8148984b152c1ec4c239086086408f4c19923e08644a04c07841623ec2494a2f8e8a0a8c3f4496f945e086410a896e951f2a3c53b446988d21532602c1f10021045629f8114980710fc04a49599096025248bc9170515246e48b8bcc867b06e40d587f1067a0522421c91b12b101b6036884298030b0c128844b08bd2ffe255844c97f706b40dd81448dd31ba433245998b3a16641fe485d889e12ea374c85d0dd12fa600c814a97a3019c1bd4bb58c3a138434b817697630b0c371843109550f1624f8c45078a2d9c2e0857e8bbb17a42ee857e81c3038457b4a3f835e28fa5bac5e316e923c6478849297432d9c2bd4b898b8e11545c0c5a509712cde2538b3696eb12ac48b489581b221622cfc59f112924360c4890c8cbf004c423865e95d72bac2114b618e160a5437b48fb801623ea5aec3eb0b412d6e001831a966f0b2c1064acb88520e6231ecacb0edd03f607e863c966b26ec2a989be9657003c0554b27884e14bc220854c96471abc0fa4b0583b2065213ac5b70b2609d43434af588621a1a2e1c5b70b852bce48b805c95d7178c163828a95cb00dc0fd4ae3879a2fea56fc17f0102239256cc1810d0d241e48389f095af181c2114acb80fa10044c24a9995321bda55ac4d105e6183c5b3805c95330a643854a55838607ea524c1e10ead290e3fe83f50ffd179e2f38750947f166422644798e7a1fec1df87fe86330c6423c44bf888a12fa51ac37f17211be60e786f8940b2d0c17049e3927231424f0c59d089924c607981e1083124961088905888e241208fc8d31262047c4a54831955e20c248dc99f1236047c49249a9932e263c1ad899292e710a4186c30d0731170e2e1805c92b3267c48f4957932215444ca494d93c6281248cc95712c20d5c4ac49178a921514226491185e608141648abf00b524365c68087022a10fa485c4a500b9241e12f8a48920b112c2a649038ac215b402e45bf83ae16fa47dc00f022923e62f580e291eb0b2416c48f3859201b440548f18592016a477c5b50b8201722bbc5670aee0172472c2f3157e1cba046c08d097d238e5b3857c91c304a409a805a91af11d461348d38242046c50448d1976a10421c1c38318f9230e2f185d90af923061d48475050a04541eb854c8dab0ccc464840e8003047418286d50d220004459c62d193522b600d88089147075c3534819860a154440c868a91132d9c0de487f86f60e2a43ec457097521ee213844c90f304f4095843e90ef04f4095805a827f009c2318c8c825b04b409f805a90eb10fc04348739986160422a8b6690e32f9c02d486f818202dc02d486d88b22ad237dc6fb01ce1c12435c1b30372038a431cabf1609217e5fe83ec90bb16d41a9485b8bda17842bf48598652094a42bc8571352084c51a4857842a08644b9484f8b2605a2426c2ef090a0172424c2ad0c2615fa422c9e104d6097c52a483b84be0994521483982c6057c00848198c3e120a409c06f06a11a7e34f8c18901b2c9401f47f183562f423abc2f10212016a236c2ab0a820f5c3038a330afe121c2458939037a1354236431f83b20c7a397c1df013a016a373c60b080e10ea35dc0a504691abe01d803700b51ab65c2889916f51a9600780f48d4710640bc805a8a1f01b402d4431869e0d3425283ec8343115464e86fd0a1a143c27784b8833311542e384f70342066421881b705d5192629f83cb0b05000e00186488cc3000c5ff465f800631a232ec003164513be00184ee8c53000c3ab45f1800631922f5c0031711177e00189068b7f000c5d045a580062b2a1f3c00307cd161600188488ac7000c59a4559800616fa28cc0031221142600185588337000c0cd44fd8006158a0a0c0030281124e001865c84af000c12b44818006301a1cbc003072d0ee600183b888a7000c28444518006197a21fc003129910a60018518884f000c5c04425800628fa211c0031761106600186ae874b000c5794393800616921a9c0030d490d2600184fc8667000c2c2432980062fa2193c00318450c7e0018c24862b000c57a430d80062a62124c0031801080e00186ac8063000c01841eb80061aea0e1c00316b50706001872e829f000c0a741bd80062caa0dbc00315d506be0018ad8833b000c572416d80062b7a065c00315c5025e0018ad680bb000c2f8405b8006070a024c1d70caa0522015c73d0f960efc3e34025888a123a011c3370afd0086224852e8007008c001809702da00840c88c028043016c010802302da09ac21f8333037a0cf418686a3077606740658b61022e0124101886e80430084196816c804301740b680230846109c0de80210af20cf418683050d2218b4012402180b606f401583050d2218b4345861f035e213c010816d004612042a78348835f017401083a502d901760b68023084e10a40e08b91064e0ca402e802b061a008418f81bd060a0124344868b022e2b2430f81ef0cc212020b6c1b702da06bc19181c180b621e413588f0835f06bc12481c0836f06bc0f5416d835e016c0018097036e2e9c0b6430d80b6213c135883a8493))) (q (ReplayFast.packedGroup 6 0x333224bcc9d092d169639f829519950bf608e80570b0217845a3897105fa181c56b83290a23091c2e38a770432030c4c8432985ae03cc4f5883b05a617aa17ec5a506d629da0eacb4712e2160c211853d16ce2b9c103865a823b0474594802a832f081c5d1411d80ae16040cb8521023a0754194873f0e821ce43a282fd0cfa1a0436086c30ce5065e3038cb6823b015c2c085210a2204740cb873e823b14443e680570b4a12cc2c08941023a2e8c12389f1043a02b45108a368b4b16042ccc5b91939144602b81d58c2632da02bc1d500ae139639e8329853e1eca02bc1d500ae184c194851105ae03cc39e855d189e121c2468265125e2e2446984e5042a24e425189d48a23015c0ea83290a42123423d8511189e1574245848d0c262e04243849719a21574627848b091a184c5c085e50222144c1fe84a3114a23b41b5811e89cb313c65144978f3a047c12c8abd14a50ca63098c4f091a30b42ee842306520b5c16985eb01e62112194c79d098224b20eac057091a122c0ea86130ad2181c53c8c2f04d60b6c17189eb0586063461c41d5989e07542ae83290b8e2e02194cc4f17b629dc0db8219042a26445158065062f089c4a341d5989e30b42ee832880af125c2d281d500ae1ce4149873505e2139202bc057053e0bc42cc847883ab123423d8c2d0bba180c39c82930e6a2b5c0ea83170055180e02b829f11fa11e22d2c61305da125c669802b0b321cf414a87968a231cfc3a0874509621b3c346858b0e6d13962cc802a892f139424687cb0b4a144401587cd08f61ecc3018b170f7a125c36e81bb036d065e3a08739032e1d122d2c73d05da13942b4855d090e122c28882d701e61da449c81bd01ce16942518cd513a5144627285110055335610a89f089cb13943098cd289cb13943038cd399aa15fa272c48d0f961f343d9848d08f6180c27287c50702091a604c9b3048114465ec851106463022651c4870916334247ec323194516662458899057e2bdc0708aef11fa33b426a8599036d139655886810d861392668c5690aba3342510c23f0702030c5d4896f067e2c1c47f8a208e6f1cdc1688728865329e4617842304d60ca412980d513d50ec657787b907620ecc23a8ae697b7334c53b41ed958e009c23186c50d922b2431581ed0bae011a0cbcab117b6065a66bc53f1985335629f802a99a7086410a8991118e28aa668c1bd084e2f62342c68505f90c7e089831e8ce719cc24a44e589621392398c3890e821cc43af87290e720b4411b87370d421cca667c29515ae1e5a665cccb0f693336359881b0d8219ce2ea86728d9f12c433986cf09c9332e31c879a986f184c665479d89c60a5461b44e38f3a12c43d041d58e8a1d0439f873b0e7212c40ea84c509c5332e3078246999313ec53b4cc1943e095257ac387070a091a1cdc39b05e20aba1cdc2b7018a1b841238b010a0213ec27a838506fe0ce41988a5b1982158421382af08ba0b8c16d815b11920e6c2078af49983031412383390ba516e622585b8990f0b3c10d8c86997f2ff40374ca387961aaa5bac44716be196a13cc279058a016a528c4db14a1062e0c5818100b51ba65fe83f089730bac22786e90b8212e255cc18902fe016a523c5e916e9287e06c8ca2897712ec26045858b0a165c02e40f5812e03d22f0c5ed0bc2160a2fcc6110bf1286e2a0857a93df11042248a1a934b099448c498f9572269450f8355131d25364f7825f148d246648c894d06be0d944fa4c4b83e6312a65ec4a1069531a655d851301bb037406c8c6904a132de324802a995f0a543cf490b8c0e15f2480c901084d1286250890a995b2b5c1574cab8b621762654c42314a9323625384a312052fae21182ae944313043038a330af60abc17884ba943f2ae44c649699442287c4b448c58c222312579c2f115e52d8e4d7834f069a166c4814b2d884a21722a4c549178917662f185d90af51df6482805c804b112401242998e761e5414c87b08e571ecc41e87ca877f1e043be83bf0e551c8e38d87ed0e4516e622284b8897711542dc85a509752b7e2208bea94b700245b1411982320c12460c03b118111b6178846c88a3075c228489583762252406c07f15bd11de23b880c821f2c5c087451b8a363232397c2f30e5d0ebe01e83ae834b024c0d24421898a108224cc1d714b50f3e1e78b2c884b12642124c979852325c3c048fd95ee07cc47e46e1800e1b82555c00b03f10a963e787b3054a1cf24cdc7b50fc20a9439f48078bfa201a3fac99b15551d2e5ab83f08bcf179c3fa82930e951fd614c87f4994f222449c885a94db0d5c5364c819902016a651c0dd00b5328602b873c87bf1e8c3e487bd0f1a0f7c3e54883801e058c4414c9b8c1e15f264cc35f14d9325e202882699271e6c3f187e101d21ea25ffcb8717fd2b0e1ff8ac286b30d64491894986ae24a21acc36506b22522561c5f7158610b2646c2c704a101be037834c963f1abc0fc431f85c60c7c16d45ff87c2103a17cc5ff05f116ae2d582e295b330f45bd859e8c5307dc0e1cc4f0385117617885410c52117446c85b10a4e2e1c56b41af888e112c2a681ae909b2c7c56c44f38c1e13cc2b2884c87c70f8c2074c8780de00422a3c3ff0a8d32065fe881289df13bc1f185a098ff094c3584c7d88021da22a3c4050ed912fe22584be8633) (q (ReplayFast.packedGroup 6 0x52c1d5846b003a0c2422089f888d7227c14dc29b1536100423543ab95c206ec045804502962cfc08583ab067e0ecc25cc01d158911ae37a87b287570c741d5846791a21a1a1e2c3c50376011458d8c50878b08e427a804503c2053430b81ad166e01741d7814b0c06025c045833f003a03da117caa7043226e20ddc045029606340ccc3890111022e0dd808b089e13fc25c8045029606b459f822f11ce01345a68b83021604141e28199161630b42ee84c1161e00d415f88af0e960ff416b83fa87fb26141098a3c845f113c0d68603048e09040f08adb029a06641e281070bba2e0c11a41bb818613fc0228511048d022e04584ff008a06ec1c08603048e09040f084db029a237411a41bb837608bc1978045009a2d34085846b015a022c1c7c91d10ae1a5c15e43158b92105a117c0c30377022c27f84b9008a052c3018b3f048e09040f08adb029a041c5c1865b046a17942ee8467157a24e41fe822f059e0b84076819100e619644de416d800e03da045c08b008a180c02681ad029612e447382fd037613fc59f848709160e04197816d1746089c18a8bd70412081444482da862b12e402281ad090e122c59f814b0c0613fc0dd808b07020cbc0b68ba3044e14aa0b6cae1009a077c18a8613046e2cdc0b6857f0a761d2c1c781910d0d10763c787c10d7e1f621c7cae105831044343408b808a13fc12381e1029a041c25c8241044e088c30981bb03fe11ec0d686030296039459f84870916328c616857f0a762d9c5bb8209040e1d2c5eb82e1165e0c8c1f9837b0f961c3c1c787a70116107431f85cf0c0219b416087aa871f1dbc1c78766837713fc022810b16362d3412341ad835a06ec0a641eb803201946318abf03d512e6022860309fe009425c8ba3048e01345a6810902162e0c31c82350c9a199231cc04509fe12e41238b4d0216077c0268c4f0296180c18a8381065e03fc57080d7133912e627f80450c72313c25c8b1b18a201140a58671831a327a332c0c318a118e627f82eb0c72119c1138aa1048118e60228c4f09fe009456d8b1b08d218e411b863b86062cdc02e463989fe0c8c022860315b6009458d8469189e0c0c02e8b8b00e221fa301c1ab15d9169659f8ab703ae05341c989ef15cd16162c08b2917520f02070c10902960f04070854b15de01742c2845b182631322c6cbab029514ae16c82e3040e329a288c1e1029a052c117c18d020a2aca0b6c55d045e05b2104c2090469138e2d082e103220faa264c4db0cae125e05484c8891f0634044447180fa01ec380442d80f61f5220fcaa91296288c418881715a62b1a1fbc21916690f7626d80a904690f0651a833e823f210c10c811e876308d45d143538e7e1bdc394874515821cea194c6f70e661cfc39d807b043d0c7e19f837f06350bf6111867085f3017432e854c85eb002c0b486ae845f128c25381b681e30c0c1808b3718d62424117805d050a23c2060c18d016f00644ac80f1016e030404b42bf848e2e8c05d8234853b030c41f41738186091a08fc11f1865047625885f502e5011617a811d008a015c3a1873f0bfa08fe1c486f703a60dfc21a823f0e7507b64ab8998823b01141c4805705ea07b4458837f0546047211fc07b1815047615287e10e261f0c03d8bef0c661adc217842d0802047451741ed85ea01141c4837f09f629dc10c8215132228ac41f8ae114e60d6c535412397220cfa07fc2eb10b9011639e8057008a03f615187ce808b0bd4022805701fe03f43a0812303d903f602b82f5008a03fc07e883d0e7103f602b82f5008a03fc07e81238a2212f453c8c2f04d627ac4768991042608645158cb514ed03f60e78ba3048e02743e781230a5a29e418f80fc8247048c396829d14f103fe5d18c4f0fc21cfc3ef87b505fa17ec17c81cd0cfe1b6c3ad879b01fe1f4c2a58899047e08ac51588ef042a29da07fc0ff04d614d2022c2f500ae11c439e80450f9907b63f281cf097a1f9c31d85230b1a1dbc53c83f307ee14ac32c87da808b07b425e8c4f06a61834022854b057e2264355822b083e0172022c2d70f9e0ec4290832901ce01143b543b185ae29e4135832886a712f414e8a79185e09ac4f588ed1322084c10c8a2b188a29da14ec601097a31dc1ee8917107603ec62041ed8f9a24f41e081ed05ae125c271883b065107b630081cf097a0d4c53a81ed091e03f6291826104d61e8407e829c83db1fa40f684b1143229dc1d88c830dc630ba1e0c601039e048c3e784970a420f0441d84e385a6317a1e0c3c1117a1e6224bca79185e09ac1698c0d13d5048e30081cf097a1f3c091848f94f2320c1ee8a77107622f427141238a46098413587a102461f5a1a9c4bd189e123c3328bdb06060d4a238c73f05fa0b5c3b680e7065303cc4f542fd8fbe2c843f18a790962320c53b42f580ae11c208ec2d70ee104060808743052e1cd2080c2a3195d015e02b897105fa2cc42a0811d0b0214845a3832919420bd42d2860307122d840e984970e8a12d41ff8100892f0a543d084b50dd90ca659885410a76137c53a893d06522e8c10e888f1432088c515821519910ca630785e112e2160419484bd0a610bf602b8b4712e20bf424b8603999e1cf224bc2fd09ca0bf408e80570b0214842f0897105ea184c31c84270f3a169424b87410e8a1cc45b08b3b03a6) (ReplayFast.packedGroup 6 0x25c42f085f9067e0ebc59288ff0f72062c02d82350016003415d82c902d20f944d240fb81f6052c0128487009a2e4c45c82210c062cfc245848d070e091c1208191035a196c11a844d0bba149450241ad8916121c0d6837d065e022c06b8ae1044e334413387f281f70134012848d070e091c07d808b183e2e9c611873c81f70cbc1be808b01af03ec4b740598c2a0e240ee4025809a0a6c02c814b01ae0094026860303c605340838b3f0eae0f246278385070e2bd4120847d03220754452896f123a2e9415e823514a207ac42b4025809a009457a42eb92220b6a012c0590c0601340f1814b08fa064462781d500b201341c28603070e090411381e3189e052c04b83c90c3211f4565837d15c22cfc012814d067e31941d78447089219742e18392804b01640a5804d08fa18643018b3f03c61d5c1e48c4f09fe0bac012846916ae0e1c1be824115c2089c2e1805d07270b2c2714059809a016414dc11f09f62c2c12381e70c16130208fcb0d08f9016608f80d7009a016448e896f114a04843a1855712ea12cc25a87410e8a0e2466384710745016602680d7023e01645478385189e0e1c1be824704822b8430c847d043a088c113899d0756107c213845918e1016608f80d7009a0e4c1c382410e1e0874111807b00b20a6c259899680b301641d5c4b3122501664e3805912510e4e1c2804c863f070c58f42bb932e2a0450e842d12810a6e4ca891f111e259a08fc0d7023e22944b7891d02421cf20f5c3050d2218b4440411f809a0cbc1be80d715c2267402680d703d6331c079811e83d7013427f837d15c20e1c1208225044e0bac036824708fa1864180802501ae313c0f5805d17160b2c2d084091096047a0f5c05b0bc6092c1f881eb0829092e1d6830c83d7064408fc11f0e7903ee570889e81af013404580c3048e18540ee408b853a11f2026c08b01ae01342c085c70b02327437e88730b71013602281ad01f601345a6810901ae0a6c2da85c102160e24045814b006a33e412540fb83d603ec12341eb81f60aec16b81ea8577011456d80d70116052c59f82bb07120c7c2c08b470b8e2af41ed8c6e863f01140a581e101ae022c0d68603063e18342da8419003a0e240f0814d020e2c6c56d81ad006a092e1bc824a863f0e240f542bb808a07840a6810716362b6c06b808b035a180c0a580fb053618342da82d314aa090420c8007003a202c1bc8234853703ec0f5c4c101ad075600e841881f713ec06b40e18f360a5c3f040d781c2035c1238045035a022c07080fb156e180c59f88a30296035c0c682bb168e16042d2897101da075c5d182bf1222239410482db1466149c29e8ca681af011407d81d7029a041c0a580ed0c0606b459f88a301160b5c0ea818d046e0b4418180d70b06160429d853d0dfa14c4106845916f201ca0eac0fb05ae01140a58603035a2cfc45180e1011606340c882d101ae16044b88b470c2616942138241046a14c45a584590d0d035e29680d705361f3a0b6c79705261eca07dc08b01f61604022860303d62d340b68ba305b20b8c303852703a905b6022814b011603ec2c08b4d021604144738abd009a2d1c4b88b3f0c2608dc2c1853d02da0b3c17080f7003a24e45bc84aa82db0c7c169816d04150c7e37e891501ed07ae07082470482011404580fb12e2180c0d68b3f15b62d1c30981e1072608d40f585810296025c18f82d30b922d2c07b801d0d0d0c7e022808b01f625c430181ad167e2b6c5a3861303c20e4c11a81eb0b0614f40a681070b022c6c17081d508b22de417cc4170d0d03ee07d804501c2091c5a6810b0cca03ec02280e1048e2d34085810903d60aee06b83aa82df244416c40fb81f6011458d8c51008a052c0f08603035a1d8a07dc04503d607840a680fb16362b6c070808b035a052c0b7823705760b4c484820d120a18ea15dc045029606b404580e115b62c6c0f0814d01f607ac0b78381008a07ac0f0814b035a022c0708adb1636053407d816f046e0aec17c87e10ee21f943e187e903921314258840309cd0be602281eb0116106a15dc30318ee24045ce84dd0a9a18ea125c2f9067d05be0ff830301ca0904113831f078a0b4c5a5865707ee106c3f087710f3e1c4c3d681d300ee054412582bb02dd106e06b829a87ef16c421382f8878b14b406b829b0fc21dc43f28713179e1fa218fc31f0fc21dc43f2879f08361c4c3e181c900ee2f3c17480930fd2193c16981510f590c7e06b829b0a5a16c416fcb2700b90a6e54783f71061083e632833e83d7180c0a581eb00ca077c5f441bb85b20b8c103893881c30dfc070820f0116330c29f853d12e216040228603029616140dd8235000a002c5d181e10e3d083e070808b198614fc29e80450296160410781d7029a041c0dd420f81c2022c661853d12e21604022820f17462244295420f8b0206b4301814b047224c4003820f04160b4c37e41bb97520c7a070c1bb008a06b43018b3f01c2228c06b88a5008a180c0d68b3f1146035c55b81bb075607ce11c861705a22cdc10689090ef903861e28ba305be140426880450c0608d40dd808b035a22944b7829b03e6038418e86ab01ad0eae3a98a8e85bf14041e28ba3044601146718b8509a206ec02281ad02960eac02e82cb05be170c2c9858f16d20fec5a280d7045d0eae57081bb008a))))) (q (q (q (ReplayFast.packedGroup 6 0xac21f3c7b1039e306a1e2c53304a604140a343a380f202ba18cc49d1025037606e825284c712741bb8c80847f07c4084845116b1087e2528b1483e72f5c5ac41af830621d207dc1f70386165407d41818882111c22480c9123503ee62781f703ea2c8c0e1800b001a213a070c17b16dd01362cb83f0808b0134022809187ae0092026c4fb008a03ec048804d01da03ac16b8180809b13fc04880fb05ae01140eb8b6f161206bc0ca83f3081a1d4c022814b07760e2426f80e1009906be02280fb03ae2c2404882d70ea6011407d87f101220b5c0c982d503d62d2c1d3418182f60f9c0528ba2812313ec0d780fb008a0604075809103ae243c1bf81f3047e05ec16d82ef0ea62f2408485db0bd2087a11fc37f01f601140eb80eb121e0bb430b84f5004a05ec094821f87261a1a0f9c18101f60114076838902f2106c04341af81f601140c080ed01220e240f382f503d506060488181008a03ec0eb814b07762c241c2837f035e2a6c3af874c835f011407d81d716de065403a838904720b4410f4181808a03ec0eb809116de06545fd87f10d4e2c241c2837f03020b6c28081af162a07aa0c0c52d008a03ec5ac81d71612185c16884f5112a098c56e8c92812313ec04840e180f61c8a048c0e1004a024402280fb03ae2e8c627818116121d4a0c0c0eb01da05f405288e081c30384048804501f606443f883a3074d03860c980fa8123011407d81d705da0b440c8819303021fc45ac88ab0d4e07cc048801f00e6127425f8c850a9a13ba048c04501f606444558025077608e41f98389047e10b41c2837f01c2074c21786b70c6601ec048423f85da011407d81d703221fc40c086a7115607cc0c9896e81f713ec0228385047e10240cc80fb0ea60b645c286ad0d0e0b0c61e881f074d03ee11f8389004a0eec204804507e61d4c16c8b8505860e9c3f880e501f62a5c217875f078a1acc4548764847f08fc1c2837f05a608e41c483188577009c23182ba88130664204446b8eca01e4386440989f6102211fc4fb047d10b638982970e1508fe1c2823e883b15542ab89c8847f0b8c01283bb0472066420b838908e208fc3f487150f222fc43f1441b80c20f9e01283ad989e23821d3cba309ea08d21cacc8907e10e4e02d8acb00d610c21a9c0690a1d0c663b4821f00ee1c3a138c129087e2ef212ec0d508a501161c2804480af0e9c1f3404580ae13fc022860f0839015e18c8ca109f60c6411c837f07122d8403d805705a6087a02bc31905da08e427a804509fe015c461838916c201ec3078b9b0afa14ec29e845b04e20dfc1a982d10bd60e5425a89cb04ba26221a9c41706a611c411f82950f4109c61bf82ed07120eb441f841b01122e345ff800702fe2b2c218405786320bb411c84f5008a015c1c9841f0abe17c431d85870a3610b41c48b6106fe1bf423582d100f60e5425a8ac3131209c44b6446b882e0b842cf846986961a1a216c2ed00ae107c1c4883f01122e34168817f0c1e109c2f88b2906fe2b2c37e8b1516b9107614489b50a8204342be8ced058e1072214cb1103d5107627a8422863313ec27f8045004a0c64307841d0712313c20f857d08b6238c5be883f113e12a44b7441f8b6217c218cc4ff008a0e4c26f841f17460c6410e84b5143a25044478a80883f08e420f889f10c225ba20fcc4f0c1e0e2441f8089171a07ac0bf84f500ce0dfc2188b291595107626584cd13c508061008a9484e309c43cd421f8f1a1e8c100821e88370224043800b121910261d1896e87ff2a6438643f789422c421dcc06117a10c663f1883d0f75011627d804484c729fc4f682631489011618c804505490c661dc831912dd079e0f383f706c60d9453e43f7932e0d844c943b9808a0c641c983a306fe2b841dc43c580f601f4383875f0e050e8e44f832986fe2b8211fc4b50a8e270a022c319047e25bc02283a3020108fe022823905da0c641c9838903fe218459b889f0d0e0dfc27a863b06520b4416b884d041608341e28a2f001e112c11f869d08390ca643081ff01e611c419489190236248c4a4892087730ee44ce43c5874e19da1dcc747074722641ec41eb874607ac1b08a6c8747299c53e835514dd0c66280802506320f6211fc4b50bee0e8c11f88d50f590c6644c81011132009462784ff0712137c1e28ba3043a1344190831901122e340c683f7046a06e41dc83ff05aa17ac4a68935111e28521ffc2db0a5a31fc22d89e087ef231c112805d07522ae21e2c38904720f1416b8088878b226403a838906fe022441f82d119260e541ff84b514f90eb61c48c5905a202221d5c7b30fda1f2a10fc78d0f961c3c10f87bc874712d42c58ac2872b1e443d787150f8a2f4c3f1439387760092026ca65009a263217ac067010d01060d9804085772d4423f409198562fbc048878a85431da43d987cb08020b920f5ca6306b6297a0f3ca6714c60d9c4c6404d860a1a2c30f847f08c601344b341dd88520e5207dc7e105421ed2045c00d05e901361b28a1c804b022c02680250c2203ec2c0811f09f6091c0f381ad8b8a13020b9c4fb02e503ee026808b09ee047c5e1408b804a013430880fb0b0614f42c0838715ea0c0460f808b06fa0e142e4824106d606b45d48ba7067e31945c941ad8b02307c2e486110b0614343bf821d06fa18442c1853d0c92) (ReplayFast.packedGroup 6 0x2e8a00fcb9f17b215a448040018002014c19b8025065e0e1c0258673003e12640bd81270e5d007e02980250002077c0258191003e0e0433982ff05222edc243848b0aca05143e887b313b61f2a0a2c40b037a26f4113841a809b0b5c5d14001818a0002013c80d0ce500060a281df0702000401383d70b022ea40a6833f088211242398070804f058c000c14507ae012c0ef81470ca2012c0a283d703be051c083814b055a239c1c384990ce6000421988d705fa08ac2e18c7b081d00060a283d703be051c025814b09320e24000831d020a2d04571838111ce0e1c0138007060e01340a582ad1796045c0bb404d96c617246448695009a103a0bbc54f18ae0a8415f82c309c5009e0a283d703be000418e88e706122b3c22283c50a9e045c1504001828a0f5c0ef8147009612640838ae30702239c0b58117071202b419f854d174a0de447f8441088e11242e183c5096e1a54422817709c20004013863e82af0cb4012414582ae00940a280bb009603b40ef819a828b0e1c0ab814b06420cb4061804b16de2c140ef8145020a2c240568b3903aa0b441f241d583be052c584875307761caa0acc2970f2d055e025815902ad058e0258159824e077c05d817b00b5055e06181df02ae0cb40a3810900bd055e00f82ff0176012c0ef8ba3056204243ab814702b2055c008832102c505be14385491799012e627804a80df15bc0108b1280970314037804b004901c62c08a330a6101be037832f018a0bfc05d806f0096077c0ea8147168204240388ba282d311642b68c8d10f501c615882d905c601c465588d90c0e0c1c1e289b30b56240c1038ba080df0314037407185c605bc46c83c480df01c41918381070e030c05d82ff00960e2459681df015a05a4093805b07122cb403741699746007c63382c5022e05a2038c381070e01c405d82ff03be049c02d86d100960cfc1c482c115be00d418d83b511360b62160c1df024e324402d806f85b2059c03782c080e3077c0258381067e0e1c1c48c43028e2f2c5a0852b17220414083844915be11bc18680c3003e004417f82bf00e2119a013c02710290cd61ac84aa8097031402542f98a3a2bda025c0c300950a3e516821514f904be10a8a3880970f4c02580bb189e0a3c09788f311c104be147804b071204bc11b8bdd05a61302097c12f03be012c5848b6f051e0e2424f887d017600d400f80dd02dd0a8630d817716aa1872147cc4f009602ec09782a1051e08dc19a81df028a2dbc085832d07021b945708466851f313c02580bb03be0a3c02588610542313c05d812f03be05145b7810b065a1b9423342a1989e012c05d812f054208dc17c833591ea238217cc237065a007c54982c5840a0b62150cc4f009602ec0ef828f06420cb40258861025e0fa417c428f825223c2025c3d300960e241478335189e15ac2af8b88851f0c841968117015a05a648e82bd105e215a025c38907760e0409782a1189e02ec470833706420f340b480ad022e130402541698176077c6278097022e0e240568419000e012c01a8cb116ae0e2401a8b0b051e05a416982c4809725bc48e865d0096215c41a855309662902053c5c10b6a23bc11580a6854304bc196838106420f5c1c482a109820b8c11b84170d0e0d043de87cb0f1a1da434f87d08543077c58483e9046e1d4c15043e983be05140828b09015a2e8c16983e5849e2ed2010c441004105862c98160858b21541fd898502bf01f43bc875f0f01012e32e891d10ae012c629412f85fe0f5c09d812f17461cbc05d82b102be0cb400f404b969e012a147c3e90b6a22320f8c3e500dd058e0f889de82bf0b64164815f02c60b14602828e89f32e1427c891685bb30f416e416f974605bc2d5467385fe2e8a336c7c115d21f7a332c457196919764bc89748cb304240a341a3941a097c52b40e38346038a178c1a305e2072c38e404187e20104374464f89ea10c2326c21512f51926112891085e3068c071875084fb0bc465e834d069609f4104463f939a0d944a7463b86c20d5c50044ab928a250c1af892081c7074c37c40838022038c0414431895621620d7c089003206ba1f5c43107d518e61c284c08c5b13ec66c46258b3e09ec464461f940e09945394615937e09844c14611978a06046244603809e319a2fcc4d11515120649c8b67090117861eb852c8b9f08d443586ba8b8b0cec0a5458f94e626441b18a6081c72f9c07144898912163a1a3c5f5068d129642984a489471364625420981420822119c4a3046516e61f986868b4b0b145d845a18bb62c9a0d2c4c50349163e3078c6c84eb16d413a458d80321a8a2c3c2911061161645c81448ab71fe44008c1b0ffd155618b805c8a9b1bbc295449789b6125a2a3c38b0cae0902295cb41067e310c5ad451b8642195a119c233172d144611682428a1f11242a286b48573014415c420f89b60e2a0a6c20f029913de198858c89df01cc0a644e3943e093a26ecb25172208d2265c85503290dee18e837b0715131e0c2817b0061037e06f8010897f09ec163805c89570bbc12744a5992a2f021aec97f06ba293223fc5fd0ab510be3688419165603da204c62503dd048e1be812286f7028c1bd40a788120172051c0a3014d106e0398146830f131c262878a82fb061c0be805a881b001c3524409838613721dac3b515de)) (q (ReplayFast.packedGroup 6 0x2d2c22f89a5113d00461eb80110ade1712008c3d70002004461f814a80230044243848b03ae0f5c5df8b03014600041eb885b03ae013c0288c27198a212429d82b30481028e0008051009e2f9c0eb812b191e016a008c001067a0ab400880a9048900460eb81b3037e0f5c5e580310002014400f8bbf067a0ab4051801103720cac1db8575090e122c055822d029e165c0ee40a38142091200fc1d707ae007c051814502920ab4246819a828b028c1eb801f028a052c279801f07ae0514048814a828b0f5c051801f037205140eb8bbf02b600040958b03185a17740cb82cf046a2a3444a419787ae051409582d10bba028c0008247032e12220a2c0a3003e0f5c2b7814b05a2123466240a387ae007c051814b00a2075c00f83d7014605245df8581168e06e410382d505a2051206fc00101bd081e0ad83c481470f5c0ad80a30256158c10382ef0bb20b3c112867285df081c0eb83d7003e2efc051812b0ac60b540ad82ef006215842b68233059e179417785610ada08cc2cf812b0d2a07ec1928673076e2bec02885ce846701a4119420787ae0ab4103844b088a144c5d0860f0335081e051800107ae075c00f8bbf04a60ab416183310c5a0c94007854f0336137c5808857057a19740f9c4610231041e1128ba281470b541eb801f17da04140838bcb055a075c5df815b01462aec0f982cf0bca1a540fd83b083e7028c1eb81d7003e2efc5f68107055a0bbc34a81fb1746089c0b98b8b1205028e1568001048e0f5c62b85d9003e2fb40828bcb055a075c5df815b0c1e10c41678ba3028a081c55a84fb060e116a048c2ad0335007e00f80ed01d6049c2b180a50ce5007e07680eb07ae056c17781d700020924005809103e6007c3b08541178e2a342c1401f85de056c04883a503ae0f5c07580ed04920b4400080a3001607cc1f382d5089e115c6168485003d115e44186b10a26145c546857e889f16045a38b4311050f9e0eb82ef02b60f5c07580ed0492064403280690b7e0092124c2490e3d0f1663482ce836b06c40da88f0870700041c482cb0ebe266c33642cb80020e24165873886f7127443e431981ce1da2165c7b707ce1ed2159c44d13660822154c8fb06a509c62ed827b0861085e30982a9186102d65a38971195100de11180b5174600dc01d830111e102de10b80b6811b126c0464205835606e40a44173801e001c10286ba812b13ec64f84c100360e0c5c688a706320dea041c08304e2293c165898b0186025441f83c514b20d84022808914ba0acc0b943c5818620fc17f8a5906c205cc52e4095818622fc04a83e51601025600988bf1496099442389e701de025403083a4859709c4527821914ba13ec585836314b109c6138898b042608645138a5d09f61992138c0c3115a289c10a8b9514b9037e00988088183030c66c40838596088c513808301be009452582131316113c45f80c1031a085e09a827081bf0b2c1118a2701be262c10a8a5d05fe05ca06fc2cb0446084c51340838596088c5138229117e0f1422b8083042e262a041c033002602fc05e8851025604f41f2808301be016a22bc3c50596088c5138a4b08ae085c4c58a4b059608a445f826508e6279a1e2c2cb0446289c11488bf14ba0f14525846f04ca279c2338473817e02f442383a488df004c233c2131315115e00a844f84ca279a165cba3089e262c45f821308ae289c16482cb06020c0c18f44578432084c52e8bdd144d11462a0890a818322fc060444f8ce6292c22788bf17460094180826513ce063405b8271800209c2227cbc5017e31243398441021213e2223c321004910ce19b802487d3322c5a78c7887cb21e437043c5818a18b21dac05d0be22fd4347403f913200fc3374399867201121bcc2b706f102c60588c2b05e10de615286a907b212f21b6c4cb171a09521acc45f06b10d762a1863b13ee0d6c4fa41dd83ba23e21acc06d03290d564d9824286330cb466342eb85ae2bd2068c0d110dd0afe46185cc84672e2c119805c80970b14316804a84c700540a4404b853613ec16282eb0cc60e2c1aa865706b20b4c24b82eb09f60b14331838b09b60bcc22788ef08ae2c1c22081fb050a0d54355833f0632012c32b85cb057e0c041318051002a191430f8c7d0f950c6632b80a9175e0c642d483dd000e002c0fd86231492091a1acc2c51509012e17584fb058a198c1c582f308aa113c2c080a90b960afc044845706b20dcc19f804b002a2d941d2804f17f9012e3c1804b10490d661c5865706ab0c9401243239326099c4e242f78f0620ac08e882085d713ec162824080a7263c12c8052858b0bac17f8001057e115422782eb056e0abc2ec8c5715ae0b8a15fc4fb09820b1415f800108aa113c2e082f70646286c15b432380020aba17bc2bf05d7031401242c5857e0314160c2ff00490afe27d8a8505670b5c26041f3824a11420efc6e3187a30520eaccc104aa003c0174115884604520cdc001048d05de11083d50b9216020b1c2f70d0618d433c836d016105365c58554825f0bfc1cd40db87b6196c159409b92a208544b0408180ba09ec2f5407f87322d5c06d8148805f00bc055405386ba0d8c1aa8980809701f4200895d04d62712013c12f15590006627802700a6012c000807f0102077c32881f31526026c2c640278096009c000414585d6) (q (ReplayFast.packedGroup 6 0x10866278cc08117313c0454419989e287a1fecc4f15710fe662784a087cf313c65e43e5989e2d8a1edcc4f19510f166278b88877b313c25d43b7989e23ba1d8cc4f184d0ea662785c2874f313c32f412d989e04b21d2cc4f14a90e866278902873f313c2bb439b989e2c8a1cbcc4f0d5d0e3e627886e8343313c0d04003989e000a1c1cc4f0cc10dce62785f086d3313c2f5435f989e14220a0cc4f02810d6e627849284af313c12b4357989e0e5a1a9cc4f08a50d26627843e867b313c213409f989e027a195cc4f08310c9e62786a6862f313c1a44313989e0c9a018cc4f006106f662781bc836f313c0db419d989e067204bcc4f012d0176627805c80b7313c02d4311989e25ca0abc33102ad050e0a183f9106e208a187c267006d0c360038ad085f7000412042f5802a2b3212ec22b174503863b082f50c26097421181c301c208ac5e288ab0da22a2a12ec1e10c2604245c782ab0bca09741eb8bbe81c3313c0f086130ec20aac21181c304562f14070831e85eb0bd400f846d05c50bd623682da85e7007c16d425d989e2bac12e416383a21314049816305f5053e627814e85e3178c51f42ef989e0d4c61342ed989e075c438424b808600920a2cc4f028906d66278223166e2e8c1808303036a0c7a11ecba300a60902107c4d1041d08de0eb81db055d07961d081e4840314dc23f41e58c4231520c7c5af0b76070a0c3c3731629051604c8b008237091c000839a815b12746594099818a0f92029c389013200d426084ad00a60e0405d80c3018a08dc0f2800105da0bfc01282d707762c2c2e382d3198220b40c7863c8133031404c832d0581026617f80c5004a0c841dd80530702030c11b8001071202b404c8741030e12cc1c7830f10c216e204cc2370132218406280250642030c056838e8133031406180010235014e1c083870186031411b800105fe009419b832d00a608043e0878f0132046e3438ba7023502661a08861013225bc48e865d08c60a5415181448237227c19a811b1231080600083870e7d014e176838903ca08dc06280c3070e0e0417f8025065a02ec09f8b0b098200d42e382d319821f043c787a907fa0804029418f830e206a0b4c495096217d457e40cb85fe2262016c31d134e032c4af8ba91392009c25684af0cba05a45708b4b12d60da41618465005a261c28383128197032c19689ba81970c744d38331124e00a406588b30d3105a6432865c8197009c18e89a70662249c01484ad01960c441cf83a1136e2dec12f898681970da4570865c804f12b411e835706be009c12589a10cba032c4af816904ca26520b4c867031e272456785c91672001c34a831702d1063e065826b12bd032e433801d17522eac0c889c908862e640368267132a2e9c09980ca81a3063c0688c5a84970a74013c23d06b60d5c54884ad06be270406188ad004d08f611e8219136108f60618089047a2a241b081931539034606980d1192908f600d830908b22a8c061826b1406063464a80f6846717a412541bf837e08ca0dac1b3036906be11e81ae838306a40e042718bd209c2071c2f10856038a104c4d5041104fe1c4813e859716742d242c5865a13da02bc0571595092e2f685a0847708f460141c18372092a074cc93077a1e643eb80e90f4904fe0628c61027e0004160823b044e009415782b70a8223bc0e0423b827e08c61608ba283830b14622413f870e08c411b813f077612b41c08382827f08ec2608231046e027417981c107b6127c256885d006a0b2c1c084510c0e2e6c1dd8ae1018e0e1c09f830d163904fe1fd813e85970f6c260823b093e21742288607173608c417980011016031c154423b898208c411382f30b6a15da118c4c117ba0b4c5d141c18982070416a8bdc838300042608c6105d6070411885b3044e156456b8c248463000426081d9093e0b54405840d06b10706260809d000231840ec849f00da0b5402d880b05520ea411388ee827f000416587cb0fda225c21082988167075c31740b1816618dc274409583a62f540584037806e27ec04a8a1306ca0d844b1829d141d02560e080c50656221c04a885d066e109401240958656070401a84c10702030c4b180c51266031c05d8887142204fc109809513b2012c4798c1d046223bc02d800f118107060e081ef12c5070611d81c1052210cc11d8933142204fc19584c105de084c04a89d908860b4c5bf42ef8656091a122c4c1006a2e346528088806f0cbc01b40958656084c65a89d8806f0bbc04a80371426258c19586650489025606188ad012a0bd44ec432b89f6284c11d893309fe00de01b8a1085eb085450942ef866224ca01bc13f0432258c4438215006e2762122c21313b1053e27e814f004908ee1778339073a0cec50880c50476284c31689f31416155c6298244847708644b1821504762762177c33113f5091619289fc840f004c17a413f939e081c09f8963018607bc509821513b222b441f89fb06c2283a0f7c4fb03dd04fe03d813e840f137c2598a1303de258c10989d916161994507836313f507be26080c30a06327a0eec2590105070631689f2832f0d7c4ff418b874e091a0a2cad503dd036e0eb8051009e04ac0c5862e81470244008c01103ae0f5c5df801f000205240a589710b022d1c0dc8051157e0cc412382410c26070406d82350412) (ReplayFast.packedGroup 6 0x132412040038226144c42a85c70462090c5f98021001a000c04080ab05ea02ec08d88af0602002406c81490705046e2898855022608c41218bf30042003400182471746044c1c2800d0b8e144c42a823104862fcc010800301020b641268ce3015614bc26884730a960a041bc80510d7502ee055800d05fe09ec5d1811b09a211ca055c51310aa044c118824317e60084006800301560bfc13d843f08e502ae08980248007031419f80c701760e0400188eb00b500362e485bd0b8e090c2c882310226144c42a85b10fba317c16984bd0a26094c0078c5f0586077c5f9800d067e2eb4343400d8a26094c006800f0dc61f7405582df064a0eca055c0c501562a1c0c542438a4e044c2d88513048606dc2ae83170ade26cc13680248487149c1248231022616f4289824304a2317c16983550a2616f408982310492090c12882530b8e149c62f800f05a617242398b67048e0dfc16542518a4e044c2de85b10a26108c22e8c088487215406282c1067e0b641da80c701760e0412984c704f2160a118c1130a2616f42e385b108b2090c118825d04a508c606285130a5e108c4d98230822709441a8851310aa17242e383b50186031c05d805b02260a0c644847301f20cb4335868684a30a9c2e3825104860d44265843f89ea091a153c2a71126094628988af0b920b4c5fc85c7048609441808419103e1a1a153c351087e0b4c0f082a719de0ce4584443f86a2171c12180810a2621542de82d9087e11b4265c47305020e64123446d8bd213d42368bc8887f10fc0a084f50a210d565c38354897b0e3c12843518a26094c1a883b5818e02ec20c43518b8e144c129800f0b92077c12182510b9216f42d8868706a219ac22183b48487144c121825d04a9090e121825d80122b3a121c2d308b2144c12e835504ba144c12982d30586116442a85c90b7a16c4211847315e6237c1408a4701f2207c32d824284bb144c12984590b9216f42d88b8708461644579425181020222116c1c303f1020628982d504aa2e3416b82d519de144c2e484cb03562fe412a800f01021d545a5825108e60a040c540818a260b5412a8251001a003c2de85b105ae0974282827b010205340c580ab845a02ac288425d8a260b541288255021a0b5c25e847304ba0a3225ec2d50a2609540078251021a12f41fe84bf05ae0a045238459048e2c0402244bf844a082a25ec2d50b92144c12a8009159e1a1a055c4cf015512ee140847503f6003412b42498b8e149429384bb097e12f42e485b10742092401283310d0d092625f84bd0b9216c41d0852708e6181c124804905aa108c16b8b4b09c10d7e5678009191109263038423030a05ec1af80eb01da09245b389a30956016a1afc4d70a7e0d7c05d881d00491386650896e89af0014005800d049231d2263c00311fd12fe25e85b105ae1494293804d13660e840fe8247017a009225ec5b10a4a149c1b984bb9366013225bc227121112be0d985c9032912ae093812502520092239c5bd08e512962e48654802f005c5674397872e07ea176c10905d90dc646183da83fb14942938b8706e216c42938525170e0dcc3078b8700ba14f421184fb03fa2ffc1c48207004907f629e8389115a01942f78b0103fa01121cac15d0729128e5d184a3055d12860c88416892f0f44296449595de0c8454f4493830a016a1b8c5b107410d2627d85c70b3104ce1b88085024e04cc1a4448b817a1292244c4ed09ad121e028804f17ae218a0bec3d302f90d0e3de87c90e1e0d0c3d9440197722fb20cdc0050016180a0bec001070a19ec0cd80ed01d610040be80a500020e1412044018336049c09280248337066c200838503ae0b4417f814b0022052419d81b90212113c23cc261108a2a9430d419b870a066a200c38505d6028c29643e7924a053214fc2eb0a59027610e809c84c7042c0eb82ed04c62c620a7c33b029d0a4e5b8833e839b1d740738780813b0274000873d039a0e243e686d707021ef20ecc29f05261d220e7c05d0b260f9a04ec053013905c61cb83a4813b1fac04e80010712200439e81710e9e1ffc0e784b303b105c60b8880300020a941c4880105d614b440285230962130400082b7150505c600082a509a60e1c000873d0ef20e2440088030bf61d3c3ff840102e1027604e877905c60b641c3838910021ffc30085950c0e000439e848700ba2b5c29f87ef08f22102243c3891002130c466409d813a0e1c3ff409d813a0e2440084b300021cf40e7842b08f207661c0855a813b0e24400809d09660314000873d039e10ac0ec83cb070200943fc82af098a044c273805b02ba290a242c4b109cd11fe1be87bc88e716c402e446f867a14ba236c22b0485119e10c809a84c3098401b825f01050986130886888cb28c4135846393a6084c4aa445b8f7a1f343d986d90e1d04b6580806100c604b43704099989e0262068cc4f01a1115e627887681eb313c07a4249989e0922154cc4f0551036e62780da88a7313c26340b7989e02da1dacc4f076902d662780b481e3313c07841d5989e07520a6cc4f02990206627808084f3313c13c40a7989e029a16fcc4f05bd113e62784e2887f313c25f442f989e301a0becc4f02f9109e627842e80af313c02b441f989e107a1fbcc4f07ed0e4e62783928383313c0e0431f989e0c7a212cc4f1595)))) (q (q (ReplayFast.packedGroup 6 0x16aa0fac05107ae013c12381e1076202a41c54173841205cc0fa82e08147029405141c1855a0ce42c0419585de08d20c2c16f189105ee00a824d0c4503a610c864c813b03a43e7405380a602720bcc179082505761428170805b00b44e3413385fe006a076c22b063d020e1308267010502be3928829101e20ac1b78782811f016c0fb408b811608b202dc0ed02c60b5c076816305d61f2c1fa87c905d61f2c04e870f0de605742c987b30c0a091c5d1860909a201ec02e81c10ebe2eec3c983bb0d06023c31a805b07fa02bc0eb81850e7a04cc4cf4163832a03b409c817d02f60fcc3d9870f05ce0a941c287cd02c611fa0cac0ed027205f41f9847d05a21f4439e87a3096a162c1e883bb0f9e1cb415185f30b4e1bac36d8535078e1f1a0bdc387027103b60768769080a1f42076cc7d0f961da41f9838716e61cf423f80ed07a21f3c38781c501260e143e685fb098a19d2076c47d070a0df4387807908b5036e05281d7032a126402481b301b503ae16c826d05c5029607580ed095605ec2b180a505a22e8a0acc1590f9d05ee0c882790956075c07580ed02f6016c052835b031a07dc103817d027107de0fb8215043225da13dcc0f1791081e25580eb01da075c16b8ba3014a081a13cc0eb01da12ac0eb817b00b6029400088e883fb07f4146426f955e161c07a426d96fa0cca12ec4d10d7507966398b4f191502e630381e4805f02e4017425b835612ba12ac5db097503c611180f080d301a425f40c78712031a0e0c5150381094e4de827c84a3181c15f416f821205ba05ec0bd074d04fe2188281027d09362298412810700dc041825b04c1092e17f896e84870bfc04f423785fe08c608a897c81bb03ec06e41af835e014432482ce80fb01ec03e870884272af40dc41c98392100c25884850baa2d4a103c17b00b50326064836c821f14fc5ef860f021e23642938b8700b9078e15b82b103c619620ffc0bd011107f65c28545019107de4e18213147507d630385b103cb149c24041d1826e04ba038c441089214f403841ad89a213342678aab135d027604e8ba281ab035449f836106c625040f7891e81ab0a745868c18818f134426788b6813f055c514809f014e084c1b18a2c814f2c344b7409f92de13ec585896f03ca027c02580ad131d027e4b781e5131a06b427d898f015a2c3c24e8445098226544be846501aa14cc42a88af04de095416a809f12ce07445fb891e813f13ec140824704fe029c063809e835b115405684fb035a263c0f2c4fb025b0cb409641dd867a1dfa0e8c4090609063e0c78b9c837b0e7445041b983c201641028c68835f013c0288838833b03cc269801a830f13042a083bd08a103d60c38a77043203d44c84187849624f419881ef161a163a07ac0c3188e233c00d80f51075060e19d802482f305ec249415583a2024c2e887928137119c04d821313ad04fe02e82c706a504e656e87ca825b0c741bd829b0a8e04b443e849b0982229c0008053026732b415b412d8662009208ac26703b90436032818a8163074c058406392ca285a00dc01b00c62c344f840638036086414e8954806b0cec219401b806a006c4aa89ed004a0cb41b189e8806b018c086401b803627a44f6803506c227c201ac4fb006a13040618c9f171a171c16a825504c1006e00d8b9513e1006e061801b101208544e9406380c607bc231410d866227a44f88365021a2552089cc5d0ad6157c27d83c4821b0d8414e89ec81eb0b0c22f80651802112c25f825510aa1084004810d071e15ca077c2f305c503760fb839b059a18a2043c6050bee201a042c5af0b760172036c1a71869018e27d813f150a2c2c260849f00da04fc1698b4b0b6a0fbc16b81ff095a11c43e481550f4501860f08063029206e402c8b5f089211d42208b0301ba01c401080610882112403880211089018e0198139026e0494031851905a21842031c137024a00cc17a806302de07d2031c033002a04e409b81e100c608a41d84063802a2b42030c3bb00b231245af844904522c0c17f81e10776016406e847880b30784084830a80ab11840f2403986321cf200fc4ff0c1e03d40428389171a02242f78039003e009419f829301de006c4568441143615ec2ec808717ce07ec11b806100b6062c1568114803f0dfc30780f500b202141c48089171a17bc1988013028a081c02a880900c62d1c05a8b29003e1aec1ca83de81eb021401c84f118ae25c40a280ef867e1164149405980b202160428039065a0f5c27a84fb0b12159c2bc860f073e19cc11c84a3037a0bc465d4085865a0e2409685ef008a17e41c4812d008a13fc2f7806303fa021434a81f8810b13fc03181fd04721a5427f84fb0c1e018c2af81fd071204b402285ef03f6038407782db11920fdc1e886d503d609941ae4063871217bc307858106e204b4022403d8afa230c2a0862880730e2401c801906420dfc01e8853192a021447f806100c60674598403d86fe0c8401c8019030605e42638b31007a06e409380f4807b0e240d7403987122e34192819906fe00e419088ff126e07f434a831b15c62cc43078113070a13d402e82ff055e2bbc2ff89dd09d60b6a01cc389007a00e41fe8852823713d402e411387f2061a06cc13105dd02ee00c8132805f0ddc01740ab84ca0c3a040c4b706a6003c25f8418801b) (q (ReplayFast.packedGroup 6 0x13405782d30c1200fc07d8398809b08e402682d30c120e2433982c114b6020c27a8352815f0cb419882c0813304044b7404d8472013407940898332064c1c48089071202bc04c860909f60b5400f804d031a06240bf82d7171a134402f82b706a61d5c08484010152041c114832d116a0e4c1ae805b0346097c10a8a24813302643df40af871202bc0078088815f18241c4848f01122e3401282d5009a06240bf832d09a201141a9822907fa020c2d8815d08e5029e084800f04d902762e38089046101263fb8297105500c61f18372802f2264080400f817a075c00b815b006202bc05284fb00a20cc419c837f040a121c176800f00920b44059889f1746140427a8789086206ba024c4fb0712043200bc049017a005c05382d7015e02941c2833901ea016404e40a78672029c05e804f071201445f380af03ae029427d8205090e1d5c19882fd02760436033883f03d5029e19c80bd0712121c00780af014a0814028833106fe043427d889f15c2097402682da809302f405784fb06fe0f5c198801f113e012457080a6815f02f427d80af0c1e013c246837f07ae02d4198801f014a269457080c4815f02bc0de82d10ea502be05e81d70712058c0578185178a11241bf81d4815f058c01980bd04721d4c02880ae82c7067c0268162833f02f40eb80a50472067c3a94163817a075c1c283890086058c0848b8504f610641bf88b682c7058c3e78389192610b42fe86f0837b02f40eb80a5033f04241c841958106035e1b98c76817b0e2437087bf017a13ec1bf833101ad02f619c84ff09ea14040c38331064a0ce41c4823903b60b4437080bd041613fc27d84df0cba229442b82bd0aae07ca0c3c2a519422d1c2114017879a02940278016827713ec4b7412785862bfc082c2c30101036600a80d881ef005421340c5857a197445281bd00c502be11482ec812300543e78623018a25c461b80b50262049405c82250329015e05288da808303e40078056803b016c03d8c16802f081413140098122005c082832d066202bc00b80090039005e3078017030e0aac327401d8662183c0c3801702a20aac371832f065a2b3c184857b16820dfc1c2844304e220cc4684017865e061c00b80850122183c198819f003a029409d81271756093407b86d10bb20e14208831d06fe110c00783db069e01020cfc187002e02141978331022e153c18e82a0810b15842b68459010a0cf437e8695089902460488186802f0cbc00b83d718ad005e22c81870ae213d42f28bab002e2b3c0518b41000e17244368417082a0fc41be83e4830f0cbc1eb858108b20b12011cb7d004609420bbc0f3039a006a0a6c2a9029905d60378582804f009c4454173831a02da0b5c59710bd05a612b8ce082a3007412b412183ce014c27d84c1150a016c16b84711325030e0618244823f099412c89e4823b02a417783dc81cb12a432d403781e600da005c00b000e188a070c91d114a04844b7406f867610cc27f806e812b024c04a4071848e004600087cb0f9a0004008870f01c20b4c0388c97033d03863b487a30f9a18040a886ca80231c3c000801105ae1f343e881390d9900463e5800180221f4407087cd00021cf40e5807b068e11fa070c0e101ca0b4438c40e58f9a162c1be8c1f0e420fcc262816881c31da4000873d01ce00443e8876900021cf417f80f30036004414a80010e7a071430987cd0e1e1e5c2a082e10482047403b87c9068e232426d87bc80230bfc175800101e61cf43e6808908e2004437d8235052a12cc38b8961023e0cdc0c340118e7a0bac16984710ed2022407980e100221e8a070c3d1133d00460e283a30c6219045d983f3183d0006156801100021da2038c78518521b32000c241000207243e8400187ae0004156802500c20cec46c81c100e2149c15981f4800305ac1ea80010f1a05dc0b94001844220fc1f982ad07aa03840e4816b08e2000407281750c8618cc13e82d30b92303411b427d8e4e071c5f141c982d6168c0e4817317c21e320b9c22107e60ab41ea81e1079e0094028837d017219240b941c98f9a07243e5427980a6140a136c0a516b10986029871a84af0294566424f89d62cf416c424d9876029425c40378e5a00e401b423581e61bec00d4177855a009419d81768427029424c420985ca1db2103c2290eae0e5a0ddc37f084d06ce15180f48357078427740b18126131405841a5814a189a063c0c706d1012605280488023029400840c7849e031c22740af814a2fb2039c0530c59000623e838502fa07840a482050296000402881ab00e612dc05783a905c102be0f08149020a016430c814b040a0e1400081ab00a201cc25b825700da00c423e817d064e178c18886e9082a1724041400188fa0e1430c81e1040a01b40a58059000208f41be833b15c21e245ba80b902e20d2c11a86e7098602ba0b9c36b0f7a1f3438787690fa21f1c0d287a2815f0e140be80010a5a11c4057817303d906ae028823d122201ca0b9c0590156099412c821312a502e61eb802500a202e41eb818281730f5c01280e1186e013c0d58b4712e2160419e86bb046a003c0d98205090e14cc16780b90dfa05cc0bb81f4817302e417041ab960602d20b9c04f07ae0144070848d0d3608e426880b50a7a05cc10381ab037608d2103cabf076205240d98225157a) (ReplayFast.packedGroup 6 0x13fc5d1865d00820ce419281d1025e0dfc198885700a2013c09e812b057a118465f85df0232115c1a7854f017631dc001825b0b5501060448329003e2e8c28084f506fe025402f82b704a6189416c804105b50256194808909fe2e8c28084f506fe02541578253084618942c982da812b0dfc1eb80ef015e012c087853d0012137419f4089847219cc27f80050652007c04f838501120094049c4fb003e247432e84df0642215c0f2805b013612840fb4089865213ec00f84ff0cba027c30b8339066222942ab8089006602d43e7408989f6007c062408784c20b9404c401f803e0274049401f813a007a03ac4370f69007e00f802501120cb428084f5008a04ec0888075047207e40b9813f173a020a03ac025065a01141c2837f0a0206641dd8ba30452035411f807501a62c541fc828507f901d6071808900ea04344cd8087086a025435e87b10d0a1f1206ac13b06fe009419680450a020e9410f875301a7009419684fb053a07aa067c95b032e2822025c007009502ee0598551114902361f080b6801701c4049807103fe01c419280bb01160ce40058487011a0ee205dc0710176002e0058b00817705f464f4093801e07fa03fc22501b101c606a81571275015e02b868680db15443e7405d815a02ec4ce8ba9023e054430a405785fe2ce42e480ee80ab001c2c0404b80962cbc58b8caa8083102c02b4021804218240448339008a13ec1528b6f17ea0c54343834f069606b402040218a5a001401080f30262069404b80d305ea2fd45cc85aa804300941968045065a03cc09a86d10a5a02240108bf509f601540fc820702ce0dfc2e48b490d0d01562968055000a0b6202ac089001e09b405284a48047001c3038022800f17242d88607025a044c211816d0a4e16c409683a106e6181c02e853d0492044c211853f000e000c07a807f00da14945ab86d101ce2d9c24881b7012629ec5228a71019e142c081893f00aa29a447f837f00e1040e07a8131002a0cac0818acf14c5040e2858305087a1a24534865308ee23da073c3ed02d6005459f40938492001c1fd406d849216c409683a1000e000c00d806d04be0fec522406d8492044c2d88607025a108c1d0805d0a7e001c1b980f500fe01b40a5852502c20fb4245835f024101fe079819d02ee0efc00d8ab101ce046c33f87590cce097c29c4007822616c4096837302ca181c02e853f0742108c12480930b92088421d800303b2069c11080f3193e0484567835f06fa013400382dd069a01fa049c5b10c0e04b402e853f0742108c089824904c21de43f787fb038e0ba408181410442101c3fe815306fa0e143fc87cd01261314323414199420672096c5250a4e2e1c038411b8eea1d22089c0050021043e246810e8177063405d402f80d600ba07fc5850089033606680828187029420040b78a02046a006c0b700190306115813e816f02dc05684fb00e610dc1e883d3025a030c09080fd0e7902de05681130cc613ec03980ad010609e405b811f046102b614d800c80a72d7c59f8396809713ec038400d8cc613ec13c84fb0cc600fc169811f0cc613ec05683b7009601cc190808b001a095402940ad89f602360c0823c809713ec260816505ae327c07f84fb009612241a4807315be023406080ad1616047c0a08145071a0c8a0a2ccb909d6093c3698236828307b420e8b3481ff13ec1a480730096122456f808d01fe03060a785808153184c0ba40a1913a0cc4013409d8182051417f8c9f02fe063400f809d0142050420040a1813a0304280867309a204440a282ff193e05fc0c9818d014202a4571842507d6062204ec0c1003e1b1a029c0530139025602980948003014c000407180a601c2008c053002102e602980b880fb014c03e400d80a6003205dc053017506260298342830b014c61b418180a6083a0b7c0530315032602980c881c7014c071416580a62a120b1c05308590576029823a82b7014c235414980a60ffa09dc0530bdd047e02984708223014c5c6410d80a61bfa085c053108d041e0298cd881f7014c38240f780a61c3a074c0530e4d03760298716818f014c39240bd80a61c6204cc0530e21022e029838a80ff26a41b38c98809b047c483403f80a6091a002c239009a01bc17f808909f60e2416980030b6201fc088803f000a05bc370820b017a0e141ec40058472013400182ff00fe143c169803f0b620444180838505ae18240128b33008a022c18f822d02ca00141ec86d1068901fe27d804d00de031c28685e905fe0b5c3048239060203ec2d882d30b920e140448099083e335c012833106fe037466b807e81bb10bc062824280ff00941c4807f009e014442f842707f611c44ae8265132502661bf80c7009a08cc27d808905fe0b5c11c82d30b9218242c8820d0132042c18080fb0a1a14bc22c80450712037407b814881bb0bfc3048239009a031c27d808905a617242c8820d01320f3411940c78c1201342d8811a809b13fc02640b381d22902026c0b305fe031c304804d05fe0b5c0f0823901ba02cc169833911561b440c081f8818f0ce419680448167013417f82d703c208e40598025002a0e240dd40bd84962294552865c8167013417f82d303c2182402c80c7010502be304837f039d013611c80af009a19cc1c280b307b2182401e8398816708e433982d70602))) (q (ReplayFast.packedGroup 6 0x2d41158013017e0cf4085805900a605c42208528806719a4018c021004e19c4114809d06060c04041841901810066148803e800f001c00c8031193e010429640318032001c00688651672023a003c021003201bc0c2800705fe009401980b4800f00840008019000e009c115800d10ca00c403381f70002001c09c40678ae2001c00681110ce200bc676804b805a013200cc01900422194025805f801a0c0c1808027045608a404b8047027e0452025c865001a011c05982690135011e12580208033019c08888cb0f0e006404e8021060604fc041403f806e0b5c008852c806f19c4055832d032619c4017808302fe0b5c0ed81110cc60324578844b085100be1688c9e80470004004852d006d007e5a3806f1859006e0798101056a006a00ec5410152085a005c00b00e1005e08a809e8013005c58680170012034421b82eb008e1724015818300aa09bc03e899704ce272a004c02305fe008c00e8009002e10dc056802f056e0cbc2b2809d0752007c48c402f85d6002401c401d803a008e00b85c900d610dc012401d803a0024363401d802e001c462854116d6002600b840700120df42e4806b087210dc0cd80230752235c017809d06620072017c81f069603940174009802e00fc004843702960bfc0f1403f802e10e421b814700460ea41be83af0212052c19f856500bd008e0118017003e172421b829d003b02b400e4023807e089c00b8439086e0cc40a38c4309b21354084840717960d5c0a5809d0012007c2f485c90b6e106c183844d0a3e113c16981e2802f003400b860b16da04bc36383d1009611f417580170c162db407981e2802f2dcc00b4003970a2f240018b7c802f01b400b832f00460a94196847c8047001c128401780da005c00884e4802f182c17580170b9a327c1be8274802f01b40118003002e0bac3058591193e0df40808c11050e32240d880f908d101b61758c9f02ae0482011c60b16da0bac079802300da040400dc039003501b603a860b00da06a414281b10b6203b4239406d80da0a2c001807586fa182c2e682eb02ae327c13a406d8c162df42a2854116662db41be806d17ea07ac58a812080db0bac15282d301e2327c047406b8156002e005804700d60ce4056804d00420c0c180810512dd01ae0bd8339015a013c098812502ba009c03f896e8017010c005405d8bf602c42ab864a80af25bc132809a80a301144088827135a03a2023c4b30089001600286df0d7222ec07b40058a6a08043cc4001800a0002008c0050021011600287cc8083001413c403f800a0bea01ec005014500b6002836a805700140834029800a3312013c00504790086002803e803f00141ba866b080e022a007c08b000b001417f8005004e0abc00783bb056e183c27f8a1b000e007c01484d103b9007e27f8029070a001401382b70c1e1344020800f07760abc50d80070042007c27d8687005617fc57740298ce60012013c0050ce6009c00282ff001e0eec00f802905c603bc59c80da80531344013802908b21824003846e805313ec01380050042007c02b4027801e13fc010801f09f600f4014802700da1fca014c00505fe00a400783bb007a030c1c2802d003e13fc01084fb113a003c00282910f9e011c2a8892a805b001417f8029001e0eec01e80c3070a045c27f8291003e13ec26f87cf008e00b42a8831d07d226aa01ec029007a007c004800f0776084c00282ff09f6003c1dd84ff18ae03aa01ec00f077613fc5f281170042007c27d84df004e1fcc19a881905760f044b44029800a04dc1988021003e13ec00ec7f304d62462007c00505fe008427d801f001e00144ce85b90d0e10dc14883aa801f0cb427d8021000a007c198805b00520bfc00780c3008a1fd401e8b3903c60072022c4fb0042007c002802905fe003c061803d04d6033a01ec021005201740024029800a0bfc15b800f801e0cb400780050ace0e143078021003e13ec34384f5016e1b5417f85b705b500760af89b8801f13ec0108005003e267427a833100b608bc00482c1010a174a002c021003e13ec002889f065a003c01240058042003c0288157004a0eec022847b070a0dfc00f84fb0a0200143f985530f9e0f5c64d803d0a8208e42f38299003a0522002c021001e055c012801f09f61a1c0228385000a0f5c0c780290629001600f802109f6055c343800f004a0c841c2806b0a9e0f640028747092a152c04682f8800b0014296406b80a20e1400f802109f6055c343800f004a1f3c003840f09ea0dcc2cd85010abe1b54022847b16fe024a028c02102ae007c27d84ff004d003e19c833b0662003c1c280430042007c27d868700a2015420b4051803e13ec44f80a1154a2672017c051009e32fc0178456808f016c043815b00f20822020cbeb056d00a605281d701fd008600f83290112010404f80210c1e13d427f8ba300520ce405c81868053022419484fb003e13fc32e80210a9e01041a084df004a24741dd84830d8a1b24349862b0642215c0148af9008e016c00e807b03ee055403a402180820224194801f013e0a943a9806b004a1d4c15280a705b20b8c2ca821b0c1213ec1bf8385065a011401081ad027e03ac0f885aa80d70ca402080a701120b64171859504360424028804f0b5a0ae40578c8700d60a040b7404181120ca400f84fb09be) (q (ReplayFast.packedGroup 5 0x7c000803d0042009c17081e1037206ba000c0010f96008439e8003000e0f0c002400780221f3a000c0210002001c39e802301fa0a7c3968663005a0bfc541400780420b5c089803901e61cf407e8132800b0bfc0d940038042001c01f8003005e006417f82d30bc20014066809e800b000c18182ff000e00fc017800d000a049c4b7400580060b4c01f85e106060bfc0024007806e10ac00c800305a6105c001803f05220b4c2f083d7006e006419c80071156020c21581df0286011402480090d9a011a003c003060600fc169802f006e10ac00d8019001a001c0938ad90061001e001803f05220b4c2f08303000b0f5c00d8007170a00141d68017037e24145cc40058592005a001c01100820bfc00e83d7001e00dc02286010036003400385c9000614841dd87cf02b20012007c2ff001d011e14b80dc801f00741eb81e10c1a006c19c80471156003a023c019000e0c3409481fd181a0f9c00bc0830ce2005a020c0370856006c1ec401d808a00dc020804701d20eec2eb8077009600743c6404b88560142023c0190ee5010600c83bb008a12c4020877701f61a840e9878d183600743bd404189622f3c44280bc807f00dc215801b00220f6201bc7cb07a60064011401b879a0f2c00c801b000e032a00cc2d1006e12dc18181db01020bfc020803f094e065401b82d100d22d2c00c800d014a06441898c210d0d00fe16880370606076c17f8211007e0294206403f81020104003808306b2178459c83cb0abe0a240a64037806e0064006824b04ce02ca01bc02700de0064020800d000e087419c891d00c6197440b8ac90d8a0c84296827710ad0066020800d005e009c04e8019032600dc01f805b051d00fe1138065118e035c108401d800e0f745a5851a802700344f2821912a5003e04187f1089d002602282f7018d001e00780090c72003c00e8013000e09cc196801d803a00fc012401d807e06d4010801d0a42004c02f806a803b007401fc013052201cc0138223008d00ee00480010a59007601d800f001206d4331800f0026001c059804700de19745d4803f114a155c0258015004200743e7404b801e004c09180e107921cf201dc0130076012c00680b30a2621540078021004e07a41158229040631a2025c00f00120b0c0788ce68077003c0418009034200ea01fc009092d00ee00981b500ad007618182ff003e070c00e82ff03f62d7c572803b035605e2018c14303ed003e00783250056111a007c007001e195c01340138062004c0b98021005e0bfc0f78111193e33b416b804a8067085412c826513a1004e0108033006201bc583867106060c0417f8027004a) (ReplayFast.packedGroup 2 0x600ac012802b0086002c19c8005000e0054000804f024a04c401380290012045401d80610f9e0a5c022811d170a1e540b1805d0f35002600a8168800f010c005826504b20ce405680ab000200a40dc804d0026037c01940058672153c01a80050002013c0488026800b00d419c858100aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21865 : (runProg 6 (evenMask 217) (s21865,get4 s21865 0) p21865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h42 h82 h84 h86 h88 h90 h94 h100 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4225 u20 20) u42 42) u84 84) u106 106)
  have u81 := (R (R (R (R Z4226 u20 20) u42 42) u84 84) u106 106)
  have u33 := (R (R (R (R Z4227 u20 20) u42 42) u84 84) u106 106)
  have u97 := (R (R (R (R Z4228 u20 20) u42 42) u84 84) u106 106)
  have u22 := (R (R (R (R (R Z5201 u20 20) u42 42) u84 84) u86 86) u106 106)
  have u26 := (R (R (R (R (R Z5228 u20 20) u42 42) u84 84) u90 90) u106 106)
  have u38 := (R (R (R (R (R Z5278 u20 20) u42 42) u84 84) u102 102) u106 106)
  have u2 := (R u26 (R u22 (R u18 Z881 18) 22) 26)
  have u50 := (R u26 (R u22 (R u18 Z882 18) 22) 26)
  have good : Claims4 f s21865 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5735 u42 42) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1025 22),Z7148,(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u38 Z2363 38),(R u63 Z3272 63)⟩,⟨⟨Z284,Z6156,Z284,Z284⟩,⟨Z1382,Z7685,Z1382,Z1382⟩,(R (R (R Z2671 u20 20) u36 36) u50 50),Z3617⟩,⟨⟨(R u15 Z524 15),Z6664,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u94 (R u88 Z1646 88) 94),(R u104 (R u88 Z2905 88) 104),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R u94 Z707 94),Z6963,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u104 (R u100 Z2063 100) 104),Z3121,(R (R Z5174 u42 42) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5845 u42 42) u106 106),Z88,Z88⟩,⟨(R Z1154 u24 24),Z7360,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u63 (R u15 Z2421 15) 63),Z3324⟩,⟨⟨(R u79 Z340 79),Z6292,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1407 26),Z7815,(R u26 Z1407 26),(R u26 Z1407 26)⟩,(R u113 Z2738 113),Z3686⟩,⟨⟨Z585,Z6721,Z585,Z585⟩,(R u104 (R u100 Z1849 100) 104),Z2965,(R (R Z4876 u42 42) u106 106)⟩,⟨⟨(R u15 Z735 15),Z6998,(R u15 Z735 15),(R u15 Z735 15)⟩,Z2191,Z3175,(R (R Z5246 u20 20) u84 84)⟩⟩,⟨⟨⟨Z139,Z5980,Z139,Z139⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z7488,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R u113 Z2525 113),Z3452⟩,⟨⟨(R u88 Z393 88),Z6448,(R u88 Z393 88),(R u88 Z393 88)⟩,(R Z1471 u30 30),(R (R Z2805 u86 86) u102 102),Z3767⟩,⟨⟨Z610,Z6827,Z610,Z610⟩,Z1871,(R u127 Z3051 127),(R (R Z4934 u20 20) u84 84)⟩,⟨⟨(R u79 Z755 79),Z7031,(R u79 Z755 79),(R u79 Z755 79)⟩,Z2252,(R u94 Z3218 94),(R (R Z5288 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6080,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z7647,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,(R u49 Z2597 49),Z3563⟩,⟨⟨(R u65 Z452 65),Z6564,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u94 (R (R Z1551 u86 86) u90 90) 94),Z2860,Z3866⟩,⟨⟨(R u79 Z657 79),Z6899,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u38 Z1941 38),Z3101,Z5042⟩,⟨⟨(R u79 Z790 79),Z7102,(R u79 Z790 79),(R u79 Z790 79)⟩,Z2327,(R u127 Z3252 127),(R (R Z5308 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5817 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1065,Z7165,Z1065,Z1065⟩,Z2378,(R u127 Z3292 127)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z6168,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1389,Z7745,Z1389,Z1389⟩,Z2684,Z3632⟩,⟨⟨(R u79 Z544 79),Z6680,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R (R Z1763 u97 97) u102 102) u106 106),(R u49 Z2929 49),Z4766⟩,⟨⟨(R u94 Z711 94),Z6969,(R u94 Z711 94),(R u94 Z711 94)⟩,(R u104 (R u100 Z2075 100) 104),(R u63 Z3127 63),Z5179⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5850 u42 42) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1161 88),Z7424,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u127 (R u79 Z2447 79) 127),Z3352⟩,⟨⟨(R u79 Z346 79),Z6332,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1427,Z7846,Z1427,Z1427⟩,(R u113 Z2745 113),Z3719⟩,⟨⟨Z595,Z6729,Z595,Z595⟩,(R u100 Z1853 100),(R Z3012 u106 106),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u79 Z743 79),Z7007,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2225,(R Z3200 u30 30),(R (R Z5254 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u20 20) u36 36),Z6016,(R (R (R Z165 u2 2) u20 20) u36 36),(R (R (R Z165 u2 2) u20 20) u36 36)⟩,⟨Z1235,Z7576,Z1235,Z1235⟩,(R u113 Z2531 113),Z3460⟩,⟨⟨Z406,Z6474,Z406,Z406⟩,(R u94 Z1481 94),(R u63 Z2826 63),Z3799⟩,⟨⟨Z614,Z6861,Z614,Z614⟩,Z1886,(R u127 Z3062 127),(R (R Z4984 u42 42) u106 106)⟩,⟨⟨(R u15 Z762 15),Z7035,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2275,(R u94 Z3222 94),(R (R (R (R Z5293 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6092,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1304 26),Z7656,(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R u113 Z2622 113),Z3578⟩,⟨⟨(R (R Z481 u2 2) u42 42),Z6584,(R (R Z481 u2 2) u42 42),(R (R Z481 u2 2) u42 42)⟩,(R u63 (R u15 Z1572 15) 63),(R (R Z2884 u24 24) u40 40),Z3875⟩,⟨⟨Z669,Z6922,Z669,Z669⟩,Z1977,Z3108,(R (R (R (R Z5066 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R u79 Z794 79),Z7108,(R u79 Z794 79),(R u79 Z794 79)⟩,Z2342,(R u127 Z3257 127),(R (R Z5312 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5822 u42 42) u106 106),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1074 u81 81) u86 86),Z7171,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R (R Z2396 u102 102) u106 106),(R u127 Z3296 127)⟩,⟨⟨(R u15 Z308 15),Z6256,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1394,Z7763,Z1394,Z1394⟩,Z2700,Z3641⟩,⟨⟨(R u79 Z555 79),Z6696,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1787 u33 33) u36 36),(R u113 Z2946 113),(R (R Z4780 u20 20) u84 84)⟩,⟨⟨(R u94 Z716 94),Z6977,(R u94 Z716 94),(R u94 Z716 94)⟩,(R (R Z2107 u33 33) u42 42),(R u127 Z3152 127),(R (R Z5221 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1168,Z7433,Z1168,Z1168⟩,Z2477,Z3393⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z6348,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R (R Z1442 u84 84) u90 90),(R u22 Z2768 22),Z3758⟩,⟨⟨Z602,Z6746,Z602,Z602⟩,(R u104 (R u100 Z1857 100) 104),(R (R Z3016 u90 90) u106 106),Z4917⟩,⟨⟨(R u79 Z747 79),Z7013,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2236,(R u94 Z3210 94),(R (R Z5260 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z6032,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1283 u81 81) u90 90),Z7604,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u113 Z2569 113),Z3465⟩,⟨⟨(R u65 Z434 65),Z6488,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u94 Z1529 94),(R u127 Z2841 127),Z3829⟩,⟨⟨(R u15 Z621 15),Z6886,(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R Z1922 u97 97) u102 102),Z3085,Z5008⟩,⟨⟨(R u15 Z766 15),Z7069,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u100 Z2285 100),(R u63 Z3234 63),(R (R (R (R Z5297 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6112,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,Z7674,Z1343,Z1343⟩,(R u113 Z2633 113),Z3593⟩,⟨⟨(R Z507 u106 106),Z6600,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u127 (R u79 Z1598 79) 127),(R u104 Z2891 104),Z3880⟩,⟨⟨(R Z694 u30 30),Z6936,(R Z694 u30 30),(R Z694 u30 30)⟩,Z2003,Z3113,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z960,Z7116,Z960,Z960⟩,Z2347,(R u127 Z3263 127),Z5604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z5839 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),Z7338,(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,Z2401,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z320 15),Z6276,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1400,Z7810,Z1400,Z1400⟩,(R u113 Z2727 113),Z3651⟩,⟨⟨Z573,Z6712,Z573,Z573⟩,(R u100 Z1799 100),(R u113 Z2955 113),(R (R Z4842 u42 42) u106 106)⟩,⟨⟨(R u15 Z727 15),Z6981,(R u15 Z727 15),(R u15 Z727 15)⟩,(R (R Z2133 u97 97) u106 106),(R u127 Z3163 127),(R (R Z5241 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5956,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1217 88),Z7483,(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R u104 Z2495 104),Z3420⟩,⟨⟨(R u104 Z386 104),Z6436,(R u104 Z386 104),(R u104 Z386 104)⟩,Z1447,(R Z2801 u86 86),Z3762⟩,⟨⟨Z606,Z6817,Z606,Z606⟩,(R u104 (R u100 Z1862 100) 104),(R u63 Z3037 63),(R (R Z4926 u20 20) u84 84)⟩,⟨⟨(R u79 Z751 79),Z7027,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2241,Z3214,(R (R Z5266 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6056,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z7629,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,(R u113 Z2575 113),Z3524⟩,⟨⟨(R u65 Z446 65),Z6548,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u127 Z2850 127),Z3858⟩,⟨⟨(R u79 Z646 79),Z6893,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u38 Z1931 38),Z3093,(R (R Z5036 u42 42) u106 106)⟩,⟨⟨(R u79 Z786 79),Z7081,(R u79 Z786 79),(R u79 Z786 79)⟩,(R Z2291 u106 106),(R u127 Z3248 127),(R (R Z5303 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u38 Z262 38),Z6136,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1370,Z7681,Z1370,Z1370⟩,Z2645,Z3613⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z6620,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,(R (R Z1628 u24 24) u30 30),(R u88 Z2900 88),Z4740⟩,⟨⟨Z702,Z6943,Z702,Z702⟩,(R u104 Z2009 104),Z3117,(R (R Z5141 u42 42) u106 106)⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z7135,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,Z2352,(R u63 Z3268 63),(R (R Z5725 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z5736 u42 42) u106 106),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z1049 u17 17),Z7149,(R Z1049 u17 17),(R Z1049 u17 17)⟩,Z2364,(R u63 Z3273 63)⟩,⟨⟨(R Z294 u86 86),Z6160,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1383,Z7687,Z1383,Z1383⟩,(R (R (R Z2673 u20 20) u36 36) u50 50),Z3618⟩,⟨⟨(R u15 Z531 15),Z6668,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u94 (R u88 Z1647 88) 94),Z2912,Z4757⟩,⟨⟨Z708,Z6966,Z708,Z708⟩,(R u104 Z2066 104),Z3122,(R (R Z5176 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5846 u42 42) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1156 88),Z7390,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u127 (R u79 Z2437 79) 127),Z3326⟩,⟨⟨(R u79 Z341 79),Z6304,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1410 26),Z7816,(R u26 Z1410 26),(R u26 Z1410 26)⟩,(R u113 Z2739 113),Z3688⟩,⟨⟨Z588,Z6723,Z588,Z588⟩,(R u104 (R u100 Z1850 100) 104),(R u26 Z2978 26),(R (R Z4885 u42 42) u106 106)⟩,⟨⟨(R u15 Z737 15),Z6999,(R u15 Z737 15),(R u15 Z737 15)⟩,Z2209,Z3177,(R (R (R (R Z5251 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨Z141,Z5996,Z141,Z141⟩,⟨(R u88 (R Z1232 u86 86) 88),Z7573,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R u113 Z2526 113),Z3455⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z6456,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,(R u94 Z1478 94),Z2806,Z3773⟩,⟨⟨Z611,Z6840,Z611,Z611⟩,(R u38 Z1873 38),(R u127 Z3056 127),(R (R Z4935 u20 20) u84 84)⟩,⟨⟨(R u79 Z757 79),Z7032,(R u79 Z757 79),(R u79 Z757 79)⟩,Z2261,(R u94 Z3219 94),(R (R Z5290 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6084,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1298 26),Z7648,(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u49 Z2598 49),Z3572⟩,⟨⟨Z455,Z6568,Z455,Z455⟩,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z2881 u24 24),Z3868⟩,⟨⟨(R u79 Z658 79),Z6900,(R u79 Z658 79),(R u79 Z658 79)⟩,(R u38 Z1942 38),Z3105,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R u79 Z791 79),Z7104,(R u79 Z791 79),(R u79 Z791 79)⟩,Z2329,(R u127 Z3253 127),(R (R Z5309 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5818 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z7166,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,Z2384,(R u127 Z3293 127)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z6236,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1390,Z7746,Z1390,Z1390⟩,(R u100 Z2687 100),Z3633⟩,⟨⟨(R u79 Z545 79),Z6684,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1765,(R u49 Z2932 49),(R (R Z4771 u20 20) u84 84)⟩,⟨⟨(R u94 Z713 94),Z6970,(R u94 Z713 94),(R u94 Z713 94)⟩,(R u104 (R Z2080 u102 102) 104),(R u63 Z3128 63),(R (R Z5214 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5852 u42 42) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1162 88),Z7429,(R u88 Z1162 88),(R u88 Z1162 88)⟩,Z2454,Z3357⟩,⟨⟨Z349,Z6336,Z349,Z349⟩,⟨Z1430,Z7848,Z1430,Z1430⟩,Z2750,Z3730⟩,⟨⟨Z599,Z6730,Z599,Z599⟩,(R u100 Z1854 100),(R Z3013 u90 90),(R (R Z4914 u42 42) u106 106)⟩,⟨⟨(R u79 Z744 79),Z7008,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2229,(R Z3201 u30 30),(R (R Z5255 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u20 20) u36 36),Z6020,(R (R (R Z167 u2 2) u20 20) u36 36),(R (R (R Z167 u2 2) u20 20) u36 36)⟩,⟨(R u26 Z1236 26),Z7577,(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u113 Z2534 113),Z3462⟩,⟨⟨(R u1 Z414 1),Z6476,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u94 Z1482 94),(R u127 Z2834 127),Z3800⟩,⟨⟨Z615,Z6876,Z615,Z615⟩,(R (R Z1918 u97 97) u102 102),(R u127 Z3063 127),Z4987⟩,⟨⟨(R u15 Z763 15),Z7036,(R u15 Z763 15),(R u15 Z763 15)⟩,(R u100 Z2276 100),(R u94 Z3223 94),(R (R (R (R Z5294 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6096,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z7662,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,(R u113 Z2623 113),Z3579⟩,⟨⟨Z486,Z6588,Z486,Z486⟩,(R u63 (R u15 Z1573 15) 63),(R (R Z2885 u24 24) u40 40),Z3876⟩,⟨⟨Z671,Z6929,Z671,Z671⟩,Z1990,Z3109,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z917,Z7113,Z917,Z917⟩,Z2343,(R u127 Z3258 127),(R (R Z5457 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),Z7172,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,(R Z2397 u106 106),(R u127 Z3297 127)⟩,⟨⟨(R u15 Z309 15),Z6260,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1395 26),Z7764,(R u26 Z1395 26),(R u26 Z1395 26)⟩,(R u49 Z2706 49),Z3642⟩,⟨⟨(R u79 Z557 79),Z6700,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1788 u33 33) u36 36),(R u113 Z2947 113),(R (R Z4782 u20 20) u84 84)⟩,⟨⟨(R u94 Z717 94),Z6978,(R u94 Z717 94),(R u94 Z717 94)⟩,(R (R Z2108 u33 33) u42 42),(R u127 Z3153 127),(R (R Z5236 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5890,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1171,Z7451,Z1171,Z1171⟩,(R Z2478 u40 40),Z3395⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z6404,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R Z1443 u90 90),(R u38 (R u22 Z2769 22) 38),Z3759⟩,⟨⟨Z603,Z6747,Z603,Z603⟩,(R u100 Z1858 100),(R (R Z3017 u90 90) u106 106),(R (R Z4922 u20 20) u84 84)⟩,⟨⟨(R u79 Z748 79),Z7014,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2237,Z3211,(R (R (R (R Z5261 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z6040,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1285 u81 81) u90 90),Z7625,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u113 Z2570 113),Z3467⟩,⟨⟨(R u65 Z437 65),Z6492,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 Z1530 94),(R u127 Z2846 127),Z3830⟩,⟨⟨(R u15 Z622 15),Z6888,(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z1923 u97 97),Z3086,Z5010⟩,⟨⟨(R u15 Z767 15),Z7070,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u100 Z2286 100),(R u63 Z3237 63),(R (R Z5299 u20 20) u84 84)⟩⟩,⟨⟨⟨Z244,Z6120,Z244,Z244⟩,⟨Z1363,Z7678,Z1363,Z1363⟩,(R u113 Z2634 113),Z3594⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z6608,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,(R u127 (R u79 Z1599 79) 127),(R u88 Z2892 88),Z3881⟩,⟨⟨(R Z695 u30 30),Z6937,(R Z695 u30 30),(R Z695 u30 30)⟩,(R u104 Z2004 104),Z3114,(R (R Z5072 u20 20) u84 84)⟩,⟨⟨Z961,Z7117,Z961,Z961⟩,Z2348,(R u63 Z3265 63),Z5606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z5841 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z7339,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,(R u63 (R u15 Z2411 15) 63),Z3317⟩,⟨⟨(R u79 Z331 79),Z6280,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1401,Z7811,Z1401,Z1401⟩,(R u113 Z2731 113),Z3680⟩,⟨⟨Z579,Z6713,Z579,Z579⟩,(R Z1817 u97 97),(R u113 Z2956 113),(R (R Z4852 u42 42) u106 106)⟩,⟨⟨(R u15 Z728 15),Z6993,(R u15 Z728 15),(R u15 Z728 15)⟩,(R (R Z2134 u97 97) u106 106),(R u127 Z3164 127),(R (R Z5243 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5960,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1228 88),Z7484,(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2503,Z3434⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z6440,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,(R Z1468 u30 30),(R (R Z2802 u86 86) u102 102),Z3763⟩,⟨⟨Z607,Z6819,Z607,Z607⟩,(R u104 (R u100 Z1863 100) 104),(R u127 Z3045 127),(R (R Z4929 u20 20) u84 84)⟩,⟨⟨(R u79 Z752 79),Z7028,(R u79 Z752 79),(R u79 Z752 79)⟩,Z2242,Z3215,(R (R Z5267 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z6064,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1291 26),Z7631,(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R Z2593 u82 82),Z3531⟩,⟨⟨(R u65 Z447 65),Z6552,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u127 Z2852 127),Z3860⟩,⟨⟨(R u79 Z647 79),Z6896,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u38 Z1932 38),Z3094,(R (R Z5037 u42 42) u106 106)⟩,⟨⟨(R u79 Z787 79),Z7095,(R u79 Z787 79),(R u79 Z787 79)⟩,Z2300,(R u127 Z3249 127),(R (R Z5304 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u38 (R u22 Z263 22) 38),Z6140,(R u38 (R u22 Z263 22) 38),(R u38 (R u22 Z263 22) 38)⟩,⟨Z1371,Z7682,Z1371,Z1371⟩,Z2647,Z3614⟩,⟨⟨Z512,Z6624,Z512,Z512⟩,(R Z1629 u30 30),(R u104 (R u88 Z2901 88) 104),(R (R Z4744 u42 42) u106 106)⟩,⟨⟨(R u94 Z703 94),Z6945,(R u94 Z703 94),(R u94 Z703 94)⟩,Z2029,Z3118,(R (R Z5165 u42 42) u106 106)⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z7136,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R u38 Z2357 38),(R u63 Z3269 63),(R (R Z5732 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5737 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1063,Z7150,Z1063,Z1063⟩,(R u38 Z2368 38),(R u63 Z3274 63)⟩,⟨⟨(R Z295 u102 102),Z6164,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1387,Z7743,Z1387,Z1387⟩,Z2678,Z3619⟩,⟨⟨(R u79 Z539 79),Z6672,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R (R (R (R Z1736 u2 2) u33 33) u36 36) u42 42) u50 50),(R u49 Z2920 49),(R (R Z4761 u42 42) u106 106)⟩,⟨⟨(R u94 Z709 94),Z6967,(R u94 Z709 94),(R u94 Z709 94)⟩,(R u104 (R u100 Z2073 100) 104),Z3123,(R (R Z5177 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5848 u42 42) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1158 88),Z7419,(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3328⟩,⟨⟨(R u79 Z343 79),Z6312,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1413,Z7817,Z1413,Z1413⟩,(R u113 Z2743 113),Z3697⟩,⟨⟨Z593,Z6726,Z593,Z593⟩,(R u104 (R u100 Z1851 100) 104),Z2992,(R (R Z4887 u42 42) u106 106)⟩,⟨⟨(R u15 Z741 15),Z7000,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2214,Z3194,(R (R Z5252 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u36 36),Z6000,(R (R Z163 u2 2) u36 36),(R (R Z163 u2 2) u36 36)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z7574,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R u113 Z2527 113),Z3456⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z6460,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,(R u94 Z1479 94),(R u63 Z2814 63),Z3793⟩,⟨⟨Z612,Z6846,Z612,Z612⟩,(R u38 Z1874 38),(R u127 Z3057 127),(R (R Z4936 u20 20) u84 84)⟩,⟨⟨(R u15 Z759 15),Z7033,(R u15 Z759 15),(R u15 Z759 15)⟩,(R (R Z2266 u36 36) u42 42),Z3220,(R (R Z5291 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6088,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z7649,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,(R u49 Z2610 49),Z3574⟩,⟨⟨Z459,Z6572,Z459,Z459⟩,(R u63 (R u15 Z1563 15) 63),(R (R Z2882 u24 24) u40 40),Z3873⟩,⟨⟨(R u79 Z659 79),Z6917,(R u79 Z659 79),(R u79 Z659 79)⟩,(R u38 Z1943 38),Z3106,(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R u79 Z792 79),Z7105,(R u79 Z792 79),(R u79 Z792 79)⟩,Z2330,(R u127 Z3254 127),(R (R Z5310 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5819 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z7168,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,Z2390,(R u127 Z3294 127)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z6244,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1392,Z7747,Z1392,Z1392⟩,(R u100 Z2690 100),Z3637⟩,⟨⟨(R u79 Z550 79),Z6688,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1782,(R u113 Z2940 113),(R (R Z4773 u20 20) u84 84)⟩,⟨⟨(R u94 Z714 94),Z6972,(R u94 Z714 94),(R u94 Z714 94)⟩,Z2095,(R u63 Z3140 63),(R (R (R (R Z5215 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5853,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1165 88),Z7430,(R u88 Z1165 88),(R u88 Z1165 88)⟩,(R Z2475 u40 40),Z3359⟩,⟨⟨Z353,Z6340,Z353,Z353⟩,⟨Z1439,Z7849,Z1439,Z1439⟩,Z2753,Z3735⟩,⟨⟨Z600,Z6735,Z600,Z600⟩,(R u104 (R u100 Z1855 100) 104),(R (R Z3014 u90 90) u106 106),Z4915⟩,⟨⟨(R u79 Z745 79),Z7011,(R u79 Z745 79),(R u79 Z745 79)⟩,Z2231,(R Z3203 u30 30),(R (R Z5256 u20 20) u84 84)⟩⟩,⟨⟨⟨Z172,Z6024,Z172,Z172⟩,⟨Z1273,Z7589,Z1273,Z1273⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3463⟩,⟨⟨(R u1 Z415 1),Z6480,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u94 Z1483 94),(R u127 Z2837 127),Z3826⟩,⟨⟨Z616,Z6881,Z616,Z616⟩,(R (R Z1919 u97 97) u102 102),Z3068,Z4989⟩,⟨⟨(R u15 Z764 15),Z7066,(R u15 Z764 15),(R u15 Z764 15)⟩,(R u100 Z2277 100),Z3224,(R (R (R (R Z5295 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6100,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u26 Z1311 26) u30 30),Z7663,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,(R u113 Z2624 113),Z3589⟩,⟨⟨Z496,Z6592,Z496,Z496⟩,(R u127 (R u79 Z1589 79) 127),(R u104 Z2888 104),Z3878⟩,⟨⟨Z689,Z6930,Z689,Z689⟩,(R Z2001 u40 40),Z3110,(R (R Z5069 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z7114,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,Z2344,(R u127 Z3259 127),(R (R Z5490 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),Z7295,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,(R (R Z2399 u102 102) u106 106),(R u127 Z3298 127)⟩,⟨⟨(R u15 Z315 15),Z6264,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1397 26),Z7766,(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R u49 Z2707 49),Z3647⟩,⟨⟨Z562,Z6704,Z562,Z562⟩,(R (R Z1789 u33 33) u36 36),(R u113 Z2952 113),(R (R Z4783 u20 20) u84 84)⟩,⟨⟨Z719,Z6979,Z719,Z719⟩,(R (R Z2130 u97 97) u106 106),(R u127 Z3154 127),(R (R Z5239 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5918,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,Z7459,Z1181,Z1181⟩,(R Z2479 u40 40),Z3397⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z6412,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,(R (R Z1444 u84 84) u90 90),(R u38 (R u22 Z2773 22) 38),Z3760⟩,⟨⟨Z604,Z6781,Z604,Z604⟩,(R u100 Z1859 100),(R u63 Z3024 63),(R (R Z4924 u20 20) u84 84)⟩,⟨⟨(R u79 Z749 79),Z7015,(R u79 Z749 79),(R u79 Z749 79)⟩,Z2238,(R u94 Z3212 94),(R (R Z5264 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z6044,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1286 u81 81) u90 90),Z7626,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u113 Z2572 113),Z3498⟩,⟨⟨(R u65 Z440 65),Z6536,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u94 Z1536 94),(R u127 Z2847 127),Z3831⟩,⟨⟨(R u15 Z634 15),Z6889,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u38 Z1929 38),Z3087,(R (R Z5029 u42 42) u106 106)⟩,⟨⟨(R u15 Z768 15),Z7077,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2287,(R u63 Z3238 63),(R (R Z5301 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,Z6124,Z247,Z247⟩,⟨Z1364,Z7679,Z1364,Z1364⟩,(R u113 Z2635 113),Z3595⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z6612,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,Z1606,(R u104 (R u88 Z2895 88) 104),Z3886⟩,⟨⟨(R Z696 u30 30),Z6941,(R Z696 u30 30),(R Z696 u30 30)⟩,(R u104 Z2006 104),Z3115,(R (R Z5120 u42 42) u106 106)⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z7129,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,(R u38 Z2350 38),(R u63 Z3266 63),(R (R Z5634 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R (R Z5842 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,Z7341,Z1129,Z1129⟩,(R u63 (R u15 Z2417 15) 63),Z3318⟩,⟨⟨(R u79 Z334 79),Z6284,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1404,Z7812,Z1404,Z1404⟩,(R u113 Z2732 113),Z3682⟩,⟨⟨Z580,Z6716,Z580,Z580⟩,(R u104 (R u100 Z1845 100) 104),(R u113 Z2958 113),Z4855⟩,⟨⟨(R u15 Z731 15),Z6996,(R u15 Z731 15),(R u15 Z731 15)⟩,(R Z2135 u97 97),(R u127 Z3165 127),(R (R Z5244 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5968,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z7485,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R u49 Z2515 49),Z3437⟩,⟨⟨(R u88 Z391 88),Z6444,(R u88 Z391 88),(R u88 Z391 88)⟩,(R Z1469 u30 30),(R (R Z2803 u86 86) u102 102),Z3764⟩,⟨⟨Z608,Z6824,Z608,Z608⟩,(R u100 Z1864 100),(R u127 Z3049 127),(R (R (R (R Z4930 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R u79 Z753 79),Z7029,(R u79 Z753 79),(R u79 Z753 79)⟩,Z2248,(R u94 Z3216 94),(R (R (R (R Z5285 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6068,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1292 26),Z7632,(R u26 Z1292 26),(R u26 Z1292 26)⟩,Z2594,Z3536⟩,⟨⟨(R u65 Z449 65),Z6556,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u94 (R Z1549 u90 90) 94),Z2855,Z3861⟩,⟨⟨(R u79 Z648 79),Z6897,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u38 Z1933 38),Z3099,(R (R Z5038 u42 42) u106 106)⟩,⟨⟨(R u79 Z788 79),Z7097,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2313,(R u127 Z3250 127),(R (R Z5305 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u38 (R u22 Z267 22) 38),Z6148,(R u38 (R u22 Z267 22) 38),(R u38 (R u22 Z267 22) 38)⟩,⟨Z1376,Z7683,Z1376,Z1376⟩,(R (R Z2668 u36 36) u50 50),Z3615⟩,⟨⟨(R u15 Z518 15),Z6628,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1630 u24 24) u30 30),(R u88 Z2903 88),Z4747⟩,⟨⟨Z704,Z6959,Z704,Z704⟩,(R u104 (R u100 Z2061 100) 104),Z3119,(R (R Z5172 u42 42) u106 106)⟩,⟨⟨(R Z969 u81 81),Z7144,(R Z969 u81 81),(R Z969 u81 81)⟩,Z2358,(R u63 Z3270 63),(R (R Z5733 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5752,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1064,Z7163,Z1064,Z1064⟩,Z2377,(R u127 Z3291 127)⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z6166,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1388,Z7744,Z1388,Z1388⟩,(R u100 Z2681 100),Z3620⟩,⟨⟨(R u79 Z543 79),Z6676,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u100 Z1754 100),(R u49 Z2921 49),Z4764⟩,⟨⟨Z710,Z6968,Z710,Z710⟩,(R u104 (R u100 Z2074 100) 104),Z3124,Z5178⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5849 u42 42) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1159 88),Z7422,(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u127 (R u79 Z2446 79) 127),Z3351⟩,⟨⟨(R u79 Z344 79),Z6316,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1426,Z7844,Z1426,Z1426⟩,(R u113 Z2744 113),Z3703⟩,⟨⟨Z594,Z6728,Z594,Z594⟩,(R u100 Z1852 100),Z3002,(R (R Z4888 u42 42) u106 106)⟩,⟨⟨(R u79 Z742 79),Z7006,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2218,(R Z3199 u30 30),(R (R Z5253 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u20 20) u36 36),Z6008,(R (R (R Z164 u2 2) u20 20) u36 36),(R (R (R Z164 u2 2) u20 20) u36 36)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z7575,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,(R u113 Z2530 113),Z3458⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z6464,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,(R u94 Z1480 94),(R u63 Z2815 63),Z3794⟩,⟨⟨Z613,Z6860,Z613,Z613⟩,(R u38 Z1875 38),(R u127 Z3061 127),Z4980⟩,⟨⟨(R u15 Z760 15),Z7034,(R u15 Z760 15),(R u15 Z760 15)⟩,(R u100 Z2273 100),(R u94 Z3221 94),(R (R (R (R Z5292 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6090,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z7650,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,(R u113 Z2621 113),Z3575⟩,⟨⟨(R u26 Z471 26),Z6580,(R u26 Z471 26),(R u26 Z471 26)⟩,(R u63 (R u15 Z1569 15) 63),(R (R Z2883 u24 24) u40 40),Z3874⟩,⟨⟨(R u79 Z660 79),Z6920,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u38 Z1944 38),Z3107,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u79 Z793 79),Z7106,(R u79 Z793 79),(R u79 Z793 79)⟩,Z2338,(R u127 Z3255 127),(R (R Z5311 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5821 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z7169,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R (R Z2395 u102 102) u106 106),(R u127 Z3295 127)⟩,⟨⟨Z300,Z6248,Z300,Z300⟩,⟨Z1393,Z7761,Z1393,Z1393⟩,(R Z2695 u84 84),Z3639⟩,⟨⟨(R u79 Z551 79),Z6692,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1783,(R u113 Z2943 113),(R (R (R (R Z4777 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨Z715,Z6974,Z715,Z715⟩,Z2096,(R u127 Z3151 127),(R (R Z5218 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,Z7432,Z1167,Z1167⟩,(R Z2476 u40 40),Z3392⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z6344,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1441 u84 84) u90 90),Z7852,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u38 (R u22 Z2763 22) 38),Z3756⟩,⟨⟨Z601,Z6743,Z601,Z601⟩,(R u104 (R u100 Z1856 100) 104),(R (R Z3015 u90 90) u106 106),Z4916⟩,⟨⟨(R u79 Z746 79),Z7012,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2235,Z3209,(R (R Z5257 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z6028,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z1282 u81 81) u90 90),Z7596,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u113 Z2568 113),Z3464⟩,⟨⟨(R u1 Z426 1),Z6484,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1499,(R u127 Z2840 127),Z3827⟩,⟨⟨Z617,Z6885,Z617,Z617⟩,(R (R Z1920 u97 97) u102 102),Z3071,(R (R Z5005 u42 42) u106 106)⟩,⟨⟨(R u15 Z765 15),Z7067,(R u15 Z765 15),(R u15 Z765 15)⟩,Z2278,(R u63 Z3232 63),(R (R (R (R Z5296 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6108,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,Z7665,Z1341,Z1341⟩,(R u113 Z2632 113),Z3591⟩,⟨⟨(R Z506 u90 90),Z6596,(R Z506 u90 90),(R Z506 u90 90)⟩,(R u127 (R u79 Z1595 79) 127),(R u88 Z2889 88),Z3879⟩,⟨⟨(R Z692 u30 30),Z6934,(R Z692 u30 30),(R Z692 u30 30)⟩,(R Z2002 u40 40),Z3112,(R (R Z5070 u20 20) u84 84)⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z7115,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,Z2345,(R u127 Z3260 127),(R (R Z5601 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z5838 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1086 22),Z7305,(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R (R Z2400 u102 102) u106 106),(R u127 Z3299 127)⟩,⟨⟨(R u15 Z318 15),Z6272,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1398 26),Z7768,(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u49 Z2719 49),Z3649⟩,⟨⟨Z565,Z6708,Z565,Z565⟩,(R u100 Z1796 100),(R u113 Z2953 113),(R (R Z4831 u42 42) u106 106)⟩,⟨⟨(R u15 Z726 15),Z6980,(R u15 Z726 15),(R u15 Z726 15)⟩,(R (R Z2131 u97 97) u106 106),(R u127 Z3162 127),(R (R (R (R Z5240 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5942,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1216 88),Z7481,(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R u104 Z2491 104),Z3399⟩,⟨⟨(R u88 Z382 88),Z6416,(R u88 Z382 88),(R u88 Z382 88)⟩,(R (R Z1446 u84 84) u90 90),(R Z2800 u102 102),Z3761⟩,⟨⟨Z605,Z6791,Z605,Z605⟩,(R u104 (R u100 Z1861 100) 104),(R u63 Z3025 63),(R (R Z4925 u20 20) u84 84)⟩,⟨⟨(R u79 Z750 79),Z7024,(R u79 Z750 79),(R u79 Z750 79)⟩,Z2240,(R u94 Z3213 94),(R (R Z5265 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,Z6052,Z194,Z194⟩,⟨(R Z1287 u81 81),Z7628,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u113 Z2573 113),Z3506⟩,⟨⟨(R u65 Z441 65),Z6540,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u94 Z1542 94),(R u127 Z2849 127),Z3832⟩,⟨⟨(R u79 Z645 79),Z6891,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u38 Z1930 38),Z3091,Z5030⟩,⟨⟨(R u79 Z785 79),Z7080,(R u79 Z785 79),(R u79 Z785 79)⟩,(R u100 Z2288 100),(R u63 Z3247 63),(R (R Z5302 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u22 Z261 22),Z6132,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1369,Z7680,Z1369,Z1369⟩,(R u113 Z2636 113),Z3596⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z6616,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,(R (R Z1627 u24 24) u30 30),(R u88 Z2898 88),(R (R Z4734 u20 20) u84 84)⟩,⟨⟨(R Z697 u30 30),Z6942,(R Z697 u30 30),(R Z697 u30 30)⟩,(R u104 Z2007 104),Z3116,(R (R Z5131 u42 42) u106 106)⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z7133,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,Z2351,(R u63 Z3267 63),(R (R Z5637 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u82 82),(R (R Z5843 u42 42) u106 106),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1153 u24 24),Z7354,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u63 (R u15 Z2420 15) 63),Z3320⟩,⟨⟨(R u79 Z335 79),Z6288,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1406 26),Z7813,(R u26 Z1406 26),(R u26 Z1406 26)⟩,(R u113 Z2733 113),Z3684⟩,⟨⟨Z581,Z6719,Z581,Z581⟩,(R u100 Z1846 100),Z2961,Z4857⟩,⟨⟨(R u15 Z732 15),Z6997,(R u15 Z732 15),(R u15 Z732 15)⟩,Z2189,(R u127 Z3166 127),(R (R Z5245 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5972,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z7486,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R (R u49 (R (R Z2524 u17 17) u33 33) 49) u50 50),Z3451⟩,⟨⟨(R u104 Z392 104),Z6446,(R u104 Z392 104),(R u104 Z392 104)⟩,(R Z1470 u30 30),(R (R Z2804 u86 86) u102 102),Z3765⟩,⟨⟨Z609,Z6825,Z609,Z609⟩,(R u100 Z1868 100),(R u127 Z3050 127),(R (R Z4933 u20 20) u84 84)⟩,⟨⟨(R u79 Z754 79),Z7030,(R u79 Z754 79),(R u79 Z754 79)⟩,Z2249,Z3217,(R (R Z5286 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6072,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z7644,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,(R u49 Z2596 49),Z3542⟩,⟨⟨(R u65 Z450 65),Z6560,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u94 (R Z1550 u86 86) 94),Z2859,Z3863⟩,⟨⟨(R u79 Z656 79),Z6898,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u38 Z1934 38),Z3100,(R (R Z5040 u42 42) u106 106)⟩,⟨⟨(R u79 Z789 79),Z7098,(R u79 Z789 79),(R u79 Z789 79)⟩,Z2319,(R u127 Z3251 127),(R (R Z5307 u20 20) u84 84)⟩⟩,⟨⟨⟨Z275,Z6152,Z275,Z275⟩,⟨Z1381,Z7684,Z1381,Z1381⟩,(R (R (R Z2670 u20 20) u36 36) u50 50),Z3616⟩,⟨⟨(R u15 Z519 15),Z6660,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u94 (R u88 Z1643 88) 94),(R u104 (R u88 Z2904 88) 104),Z4749⟩,⟨⟨(R u94 Z705 94),Z6961,(R u94 Z705 94),(R u94 Z705 94)⟩,(R u104 (R u100 Z2062 100) 104),Z3120,(R (R Z5173 u42 42) u106 106)⟩,⟨⟨Z1023,Z7147,Z1023,Z1023⟩,(R u38 Z2362 38),(R u63 Z3271 63),(R (R Z5734 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21865 ok21865)
