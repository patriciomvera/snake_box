import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s29250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 1269903) (lf 8043483061248158040088) (lf 1269903) (lf 1269903)) (node (lf 14698602707) (lf 9150666023434607001652) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028069) (lf 107763548586026) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 79791760533807327459983364) (lf 1116999920173121560) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 1116976278525280280) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956382669815962) (lf 516152) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675347548) (lf 8707773021182350671910) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 9346855575561) (lf 878300895061114926) (lf 9346855575561) (lf 9346855575561)) (node (lf 16845856923) (lf 9298275991627431346204) (lf 16845856923) (lf 16845856923)) (node (lf 6912794663) (lf 129751499767816) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 1062970465587003480) (lf 3375385) (lf 3375385))) (node (node (lf 48929945346069) (lf 83565836697616) (lf 48929945346069) (lf 48929945346069)) (node (lf 15638012103) (lf 98961147199532) (lf 15638012103) (lf 15638012103)) (node (lf 131957302051044) (lf 7748515293456293724172) (lf 131957302051044) (lf 131957302051044)) (lf 3195211))) (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 1134990677302902808) (lf 1368227) (lf 1368227)) (node (lf 134155184259268) (lf 9298122893429356281928) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712130775) (lf 129754318340146) (lf 16712130775) (lf 16712130775))) (node (node (lf 2885787659) (lf 981874339434151964) (lf 2885787659) (lf 2885787659)) (node (lf 8929061900174174208146) (lf 810733698323644444) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827035) (lf 122608700391480) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 8560199075189475590194) (lf 1007727) (lf 1007727))) (node (node (lf 12013707411) (lf 963877534721294388) (lf 12013707411) (lf 12013707411)) (node (lf 581699) (lf 1135002771930857512) (lf 581699) (lf 581699)) (node (lf 62129453998121) (lf 882780298319167496) (lf 62129453998121) (lf 62129453998121)) (lf 3211559)) (node (node (lf 10268885128) (lf 85767007469584) (lf 10268885128) (lf 10268885128)) (node (lf 99740291233317385788735498) (lf 981894675969933356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 990868890010189836) (lf 16040943791) (lf 16040943791)) (lf 3293523))) (node (node (node (lf 9463472261) (lf 117653515821072) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 9150368770466037219352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804116066455) (lf 9150666042126304673878) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950943320) (lf 127556503011396) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 15944059559941) (lf 117660831105064) (lf 15944059559941) (lf 15944059559941)) (node (lf 93696104730989123407855638) (lf 927827290380140572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876163) (lf 122609103208522) (lf 1876163) (lf 1876163)) (node (lf 1056889) (lf 127550328864824) (lf 1056889) (lf 1056889))) (node (node (lf 10182836931262867980292) (lf 963877535123947578) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1026930679425286276) (lf 102259682132008) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117024664621449416) (lf 666609714423037964) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3522863)) (node (node (lf 8043618171440365453450) (lf 136347495268368) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 51132458639373) (lf 1117012562409111596) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177961) (lf 111060607123476) (lf 16175177961) (lf 16175177961)) (lf 3408225))) (node (node (node (lf 13355786375) (lf 878297595049787416) (lf 13355786375) (lf 13355786375)) (node (lf 129205167022219) (lf 7379535382582227583000) (lf 129205167022219) (lf 129205167022219)) (node (lf 1794139) (lf 1004413776973873164) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 14764703832) (lf 16980599003) (lf 16980599003))) (node (node (lf 10470137988) (lf 5100822572) (lf 10470137988) (lf 10470137988)) (node (lf 66524279136297) (lf 9297978754052024352796) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852630117) (lf 630578720528236552) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 990899676335767620) (lf 3326217) (lf 3326217))) (node (node (lf 1677910035) (lf 138549404860492) (lf 1677910035) (lf 1677910035)) (node (lf 8486466154191170060422) (lf 138546787221544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 747674507715854348) (lf 1941613) (lf 1941613)) (lf 3350935)) (node (node (lf 14832345243) (lf 136347495530512) (lf 14832345243) (lf 14832345243)) (node (lf 13893165199) (lf 9297996781644673400884) (lf 13893165199) (lf 13893165199)) (node (lf 16846315731) (lf 990873288056438804) (lf 16846315731) (lf 16846315731)) (lf 3244397)))) (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 1826959) (lf 83565836828696) (lf 1826959) (lf 1826959)) (node (lf 14698569875) (lf 9150548930943806783542) (lf 14698569875) (lf 14698569875)) (node (lf 136905641205941) (lf 11409227818) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 79791760605869320014209028) (lf 89620667007004) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1071952929991475342) (lf 8043744270026546003992) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6241869853) (lf 14966931530) (lf 6241869853) (lf 6241869853)) (node (lf 16980599029) (lf 1062947375842525234) (lf 16980599029) (lf 16980599029))) (node (node (lf 1224996691971784716) (lf 107214061273134) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 2072763) (lf 102258474057768) (lf 2072763) (lf 2072763)) (node (lf 15638257831) (lf 6567806576947399835656) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 8707908158857985982556) (lf 3375389) (lf 3375389))) (node (node (lf 48929945329673) (lf 837753097467133968) (lf 48929945329673) (lf 48929945329673)) (node (lf 13490495625) (lf 1116991671687872556) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 8707745985290935238668) (lf 1957999) (lf 1957999)) (lf 3375437))) (node (node (node (lf 1335435) (lf 107214463729699) (lf 1335435) (lf 1335435)) (node (lf 30239724216359) (lf 837753097467297816) (lf 30239724216359) (lf 30239724216359)) (node (lf 134155184144532) (lf 981902372551442508) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577781975) (lf 13556596792) (lf 16577781975) (lf 16577781975))) (node (node (lf 9597722763) (lf 10939105320) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 927827290380107804) (lf 64325255864371) (lf 64325255864371)) (node (lf 193520221224992) (lf 1004411581708681284) (lf 193520221224992) (lf 193520221224992)) (node (lf 14093889000144529899582) (lf 990889780731117618) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12013756563) (lf 1135014320561684532) (lf 12013756563) (lf 12013756563)) (node (lf 1630403) (lf 98961147199528) (lf 1630403) (lf 1630403)) (node (lf 108807751456828358694338600) (lf 1062924286098341896) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506473)) (node (node (lf 6107144219) (lf 100059182333968) (lf 6107144219) (lf 6107144219)) (node (lf 1053962173398212802) (lf 113254932774956) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 8560280119092047478796) (lf 1974385) (lf 1974385)) (lf 3424599))) (node (node (node (lf 13221601413) (lf 119857706909712) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 7600869289869380583448) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108007568553853078) (lf 122609640030271) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554793) (lf 115462009143366) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 42334217674757) (lf 138551552344104) (lf 42334217674757) (lf 42334217674757)) (node (lf 135801968418983) (lf 1116978477548273692) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892547) (lf 122609640079442) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 1098999263142838328) (lf 3219847) (lf 3219847))) (node (node (lf 10268876947) (lf 1135014320964337722) (lf 10268876947) (lf 10268876947)) (node (lf 56630151012359) (lf 1135009369000722472) (lf 56630151012359) (lf 56630151012359)) (node (lf 7315742763) (lf 97865930522636) (lf 7315742763) (lf 7315742763)) (lf 3375413)) (node (node (lf 51129237020685) (lf 900818886352863248) (lf 51129237020685) (lf 51129237020685)) (node (lf 12249124496039062568972) (lf 1135043453861691436) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1990771) (lf 127553281785876) (lf 1990771) (lf 1990771)) (lf 3514795))) (node (node (node (lf 13355901063) (lf 878301993096364056) (lf 13355901063) (lf 13355901063)) (node (lf 1053944578863022218) (lf 9297996766251510611992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12765696388745191374874) (lf 1062972117002059788) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846250203) (lf 127558113624156) (lf 16846250203) (lf 16846250203))) (node (node (lf 3154255887) (lf 117660831105068) (lf 3154255887) (lf 3154255887)) (node (lf 66524279119897) (lf 927827290380402716) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443580645) (lf 81372987424776) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 8707908145663846449220) (lf 3375377) (lf 3375377))) (node (node (lf 5838921751) (lf 1135020368882270286) (lf 5838921751) (lf 5838921751)) (node (lf 57729259987013) (lf 1117010363385823272) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 7305712370893166362636) (lf 68727060930637) (lf 68727060930637)) (lf 3227973)) (node (node (lf 14832345229) (lf 1135024762163740688) (lf 14832345229) (lf 14832345229)) (node (lf 1687752) (lf 9298059832039456702516) (lf 1687752) (lf 1687752)) (node (lf 68727329415221) (lf 93469628776486) (lf 68727329415221) (lf 68727329415221)) (lf 3408241)))) (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 270365) (lf 837753097467265048) (lf 270365) (lf 270365)) (node (lf 14832787605) (lf 9150548933142830039098) (lf 14832787605) (lf 14832787605)) (node (lf 9298276040563618513076) (lf 11945836594) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 900803497552822404) (lf 810737553593761820) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 32439284441139) (lf 8855419023669752184856) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241755165) (lf 15571083368) (lf 6241755165) (lf 6241755165)) (node (lf 16980549869) (lf 7453376416366379712562) (lf 16980549869) (lf 16980549869))) (node (node (lf 1812111379) (lf 1116999921649516590) (lf 1812111379) (lf 1812111379)) (node (lf 2072733) (lf 117653515894824) (lf 2072733) (lf 2072733)) (node (lf 16577781927) (lf 7305712368694143107080) (lf 16577781927) (lf 16577781927)) (lf 3490077)) (node (node (lf 84628054144109948558278664) (lf 963853888912556048) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1663051) (lf 1080963973643681836) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 8707754992490189996044) (lf 7584210991) (lf 7584210991)) (lf 3408207))) (node (node (node (lf 7158066364012550996100) (lf 13086588944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 963853888912719896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48934106587159) (lf 1117012562409111628) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 15570108472) (lf 2039929) (lf 2039929))) (node (node (lf 11476787339) (lf 107214463729704) (lf 11476787339) (lf 11476787339)) (node (lf 11363716797751741530132) (lf 1116978477548240924) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 942181) (lf 1004423676336767044) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 909834881834975288) (lf 2023663) (lf 2023663))) (node (node (lf 15944596496403) (lf 981884785264377910) (lf 15944596496403) (lf 15944596496403)) (node (lf 11953940561512800755778) (lf 1135006070465789992) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 136905372803301) (lf 891787498916200456) (lf 136905372803301) (lf 136905372803301)) (lf 3309867)) (node (node (lf 10537361555) (lf 131948911853584) (lf 10537361555) (lf 10537361555)) (node (lf 8634058124478159274122) (lf 136347495530540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662171752) (lf 9003056020057410568204) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3359067))) (node (node (node (lf 4764803079) (lf 702645107102547992) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 9297969744653746339864) (lf 1400875) (lf 1400875)) (node (lf 5973401625) (lf 1004413776705437704) (lf 5973401625) (lf 5973401625)) (node (lf 16712122600) (lf 134153707094086) (lf 16712122600) (lf 16712122600))) (node (node (lf 81000834017453136398098442) (lf 98966985670700) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 135252212596902) (lf 7896017197248293535772) (lf 135252212596902) (lf 135252212596902)) (node (lf 1925283) (lf 122610311200856) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 891820484265033796) (lf 3318163) (lf 3318163))) (node (node (lf 99516071190661) (lf 1135017070347386952) (lf 99516071190661) (lf 99516071190661)) (node (lf 98531217821732469624815622) (lf 1080973869248479272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 111060070252556) (lf 15906726091) (lf 15906726091)) (lf 3473719)) (node (node (lf 10478164982626875817996) (lf 1080962874132037648) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 43435743043599) (lf 7379517383576880857140) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332403) (lf 7305712375291212873748) (lf 8255332403) (lf 8255332403)) (lf 3228003))) (node (node (node (lf 13745036271621) (lf 900809545872900120) (lf 13745036271621) (lf 13745036271621)) (node (lf 1351139264859291660) (lf 8043681219631762702360) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 138003542139083) (lf 1004413777510744084) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 134155988795496) (lf 2072701) (lf 2072701))) (node (node (lf 5301723143) (lf 131948912074796) (lf 5301723143) (lf 5301723143)) (node (lf 11585104751532957909034) (lf 1116978477548535836) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16443547845) (lf 97865662087176) (lf 16443547845) (lf 16443547845)) (node (lf 3490065) (lf 1062958370959065158) (lf 3490065) (lf 3490065))) (node (node (lf 14429659287) (lf 1135024766928781398) (lf 14429659287) (lf 14429659287)) (node (lf 57729259986953) (lf 1117024657037197352) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 909804095509299212) (lf 68726792233005) (lf 68726792233005)) (lf 3162439)) (node (node (lf 270351) (lf 1135043453861691408) (lf 270351) (lf 270351)) (node (lf 1966280) (lf 1116991671688069172) (lf 1966280) (lf 1966280)) (node (lf 13724936103172250681396) (lf 108862791794726) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3506545)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 963853888912687128) (lf 1335331) (lf 1335331)) (node (lf 16443482309) (lf 1135017065582264392) (lf 16443482309) (lf 16443482309)) (node (lf 7986798647) (lf 115460666966066) (lf 7986798647) (lf 7986798647))) (node (node (lf 109961364447364) (lf 837759151358033948) (lf 109961364447364) (lf 109961364447364)) (node (lf 133602945179827) (lf 9298239960631389061144) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832853149) (lf 122606955724842) (lf 14832853149) (lf 14832853149)) (node (lf 1056891) (lf 8560181060790966075442) (lf 1056891) (lf 1056891))) (node (node (lf 5570256915) (lf 900827139937992756) (lf 5570256915) (lf 5570256915)) (node (lf 516151) (lf 138546786959400) (lf 516151) (lf 516151)) (node (lf 66528037642341) (lf 8117369107938839773192) (lf 66528037642341) (lf 66528037642341)) (lf 3473695)) (node (node (lf 84122774184073) (lf 1134990677302771728) (lf 84122774184073) (lf 84122774184073)) (node (lf 58829979639883) (lf 1080966172666970156) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 8707773006888699510796) (lf 16175194343) (lf 16175194343)) (lf 3162451))) (node (node (node (lf 4630585349) (lf 100066497314832) (lf 4630585349) (lf 4630585349)) (node (lf 127005338427527) (lf 1134990677302935576) (lf 127005338427527) (lf 127005338427527)) (node (lf 12618104419557713788950) (lf 9150548944137946316878) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528306077753) (lf 111063828348996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624500363) (lf 10939367464) (lf 13624500363) (lf 13624500363)) (node (lf 16443154581) (lf 819740897712635932) (lf 16443154581) (lf 16443154581)) (node (lf 106994141370981130044981282) (lf 122608834773062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 1062960569982206008) (lf 8658067577) (lf 8658067577))) (node (node (lf 29139004465157) (lf 1135014320695902262) (lf 29139004465157) (lf 29139004465157)) (node (lf 11953940561512599404548) (lf 963870381587218472) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117024664621465828) (lf 1062924286098604040) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359023)) (node (node (lf 14698111123) (lf 109955994976272) (lf 14698111123) (lf 14698111123)) (node (lf 59929625469003) (lf 1080981565829988396) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194349) (lf 97866467393556) (lf 16175194349) (lf 16175194349)) (lf 3490139))) (node (node (node (lf 79187223900077411688054791) (lf 83565836787736) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 90068884532267569981440010) (lf 8043600154838469885976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5973286937) (lf 14966423564) (lf 5973286937) (lf 5973286937)) (node (lf 8389615675) (lf 129755928952906) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771370446980) (lf 102265520603180) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339772813353) (lf 9297969746852769595420) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876069) (lf 76974940848136) (lf 1876069) (lf 1876069)) (node (lf 3490055) (lf 8117477227315245695044) (lf 3490055) (lf 3490055))) (node (node (lf 12147990677) (lf 119859854393420) (lf 12147990677) (lf 12147990677)) (node (lf 118210990497927) (lf 117653516156968) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250187) (lf 127552744914956) (lf 16846250187) (lf 16846250187)) (lf 3440955)) (node (node (lf 10537361557) (lf 1116992771199516688) (lf 10537361557) (lf 10537361557)) (node (lf 13893198023) (lf 9297978767246163886132) (lf 13893198023) (lf 13893198023)) (node (lf 16443662547) (lf 8117369114535909539860) (lf 16443662547) (lf 16443662547)) (lf 3211625))) (node (node (node (lf 22541666230281) (lf 963859940656201752) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328850567594852366) (lf 927825091357147160) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029675210) (lf 1099000914557960212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 891803990382542886) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11745222791) (lf 136347495456812) (lf 11745222791) (lf 11745222791)) (node (lf 12550824091) (lf 9150548916650155622428) (lf 12550824091) (lf 12550824091)) (node (lf 7986815079) (lf 111059801817096) (lf 7986815079) (lf 7986815079)) (node (lf 3227925) (lf 8707854105766852788298) (lf 3227925) (lf 3227925))) (node (node (lf 14429642887) (lf 1135039060579942512) (lf 14429642887) (lf 14429642887)) (node (lf 57730333745161) (lf 95662612267052) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091627) (lf 1062926485121597452) (lf 139104396091627) (lf 139104396091627)) (lf 3293511)) (node (node (lf 188431) (lf 6641530511643681980440) (lf 188431) (lf 188431)) (node (lf 63228026183699) (lf 8855401024664405458996) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104933028083) (lf 129753513033766) (lf 139104933028083) (lf 139104933028083)) (lf 3277173))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 1826971) (lf 8855139800492854706200) (lf 1826971) (lf 1826971)) (node (lf 16309215443) (lf 9298239976024551850036) (lf 16309215443) (lf 16309215443)) (node (lf 16980582645) (lf 108863060230186) (lf 16980582645) (lf 16980582645))) (node (node (lf 79791760605864921497911300) (lf 1135014318682636312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745419407) (lf 1134990677303197720) (lf 11745419407) (lf 11745419407)) (node (lf 1810525) (lf 1826872) (lf 1810525) (lf 1810525)) (node (lf 14020102025498824900700) (lf 882803388063350834) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10035172900632860393480) (lf 819750800632234030) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1126002723126591642) (lf 95660598984744) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16040927463) (lf 134149546344456) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 1098999263142838360) (lf 3408153) (lf 3408153))) (node (node (lf 48929945346057) (lf 783709901133381648) (lf 48929945346057) (lf 48929945346057)) (node (lf 13490512009) (lf 963869282075574316) (lf 13490512009) (lf 13490512009)) (node (lf 138554573168874) (lf 882782498684698636) (lf 138554573168874) (lf 138554573168874)) (lf 3244363))) (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 783709901133545496) (lf 1400995) (lf 1400995)) (node (lf 120960373522580) (lf 9150566955237920948296) (lf 120960373522580) (lf 120960373522580)) (node (lf 16712130743) (lf 134152364916786) (lf 16712130743) (lf 16712130743))) (node (node (lf 5033271307) (lf 1116999920441557020) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 819740897712603164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827031) (lf 122609103093816) (lf 1827031) (lf 1827031)) (node (lf 1007679) (lf 9002920932959310135346) (lf 1007679) (lf 1007679))) (node (node (lf 14161191059) (lf 981883680853491747) (lf 14161191059) (lf 14161191059)) (node (lf 614467) (lf 819754091852234792) (lf 614467) (lf 614467)) (node (lf 66527500509225) (lf 909801896486043656) (lf 66527500509225) (lf 66527500509225)) (lf 3309863)) (node (node (lf 10268868744) (lf 1116978477548142608) (lf 10268868744) (lf 10268868744)) (node (lf 129207314800843) (lf 1080973869248479276) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 1044912086343942156) (lf 16040911055) (lf 16040911055)) (lf 3342675))) (node (node (node (lf 10000343173) (lf 117658683621392) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 6715425574329711493144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1108007568553951430) (lf 9298276023513268551766) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445950943288) (lf 129755526299716) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 24740957921293) (lf 131952334995496) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407757334) (lf 963856087935975452) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876131) (lf 1004423676739420234) (lf 1876131) (lf 1876131)) (node (lf 1056881) (lf 129749620555832) (lf 1056881) (lf 1056881))) (node (node (lf 10182836931263069331460) (lf 981886984287633466) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1630279) (lf 963872580610506792) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 666609716570521612) (lf 1925227) (lf 1925227)) (lf 3162419)) (node (node (lf 1286173) (lf 138546786959376) (lf 1286173) (lf 1286173)) (node (lf 59928551661581) (lf 1135026961187029036) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177961) (lf 115458653700116) (lf 16175177961) (lf 16175177961)) (lf 3440993))) (node (node (node (lf 11208351879) (lf 810737553325326360) (lf 11208351879) (lf 11208351879)) (node (lf 837765199679471754) (lf 837753098675372056) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51133398278219) (lf 1004418175020449804) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 15570108504) (lf 16980598971) (lf 16980598971))) (node (node (lf 1171471) (lf 13086851116) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 837755297698627612) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693637) (lf 8117197971152999383048) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 1044942872669519940) (lf 3178765) (lf 3178765))) (node (node (lf 1677910023) (lf 138551552344140) (lf 1677910023) (lf 1677910023)) (node (lf 8486466157489704943750) (lf 1117005965339246632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 8707610877302113878028) (lf 68727060930667) (lf 68727060930667)) (lf 3547567)) (node (node (lf 10537312397) (lf 981902372551442448) (lf 10537312397) (lf 10537312397)) (node (lf 8781650092016033906830) (lf 7896107282434980642868) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 1062930883168108564) (lf 16846315699) (lf 16846315699)) (lf 3260781)))) (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 122056126677134) (lf 783709901133512728) (lf 122056126677134) (lf 122056126677134)) (node (lf 8929206034056095482002) (lf 9150666024534118629430) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114357) (lf 120957688315946) (lf 16712114357) (lf 16712114357))) (node (node (lf 110511187370119) (lf 107212853051420) (lf 110511187370119) (lf 110511187370119)) (node (lf 1974447) (lf 8855401009271242670104) (lf 1974447) (lf 1974447)) (node (lf 68725718605901) (lf 14966997074) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599021) (lf 1098976173398360114) (lf 16980599021) (lf 16980599021))) (node (node (lf 1224996691971784712) (lf 963865988708352046) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16980074653) (lf 109955994976296) (lf 16980074653) (lf 16980074653)) (node (lf 16040911047) (lf 765686707202113544) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 9003056064037875679324) (lf 3391773) (lf 3391773))) (node (node (lf 48932092846101) (lf 900803493189845008) (lf 48932092846101) (lf 48932092846101)) (node (lf 128106595131529) (lf 1135006070465789996) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211051) (lf 9002893890470824935436) (lf 7584211051) (lf 7584211051)) (lf 3391821))) (node (node (node (lf 1597579) (lf 83567380201488) (lf 1597579) (lf 1597579)) (node (lf 30239321546759) (lf 900803493190008856) (lf 30239321546759) (lf 30239321546759)) (node (lf 1761367) (lf 1080981565829988428) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 14093533240) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403029131) (lf 4496654376) (lf 10403029131) (lf 10403029131)) (node (lf 64324987412501) (lf 963856087935942684) (lf 64324987412501) (lf 64324987412501)) (node (lf 1585337443753328672) (lf 1004413780731969604) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2056439) (lf 1098976173398622258) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 837769597188259894) (lf 14161240211) (lf 14161240211)) (node (lf 1663171) (lf 927840484519739432) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205353373736) (lf 7453367386077380771848) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162411)) (node (node (lf 3959644179) (lf 109955994943504) (lf 3959644179) (lf 3959644179)) (node (lf 981897982089117834) (lf 117653516156972) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946281) (lf 8707854071681992327180) (lf 62129856946281) (lf 62129856946281)) (lf 3473751))) (node (node (node (lf 13221666949) (lf 136352529055760) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 7896017195049270280216) (lf 57728185999369) (lf 57728185999369)) (node (lf 9076798001593970114710) (lf 14965997631) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708437736) (lf 13288276038) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 42334217805837) (lf 95668450738220) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968418967) (lf 1134992876326191132) (lf 135801968418967) (lf 135801968418967)) (node (lf 1892515) (lf 1004423677276291154) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 1062977062656868408) (lf 3260675) (lf 3260675))) (node (node (lf 10537312403) (lf 109956263641123) (lf 10537312403) (lf 10537312403)) (node (lf 98531217821735768226848834) (lf 109956263641128) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7181262891) (lf 9395699724) (lf 7181262891) (lf 7181262891)) (lf 3424565)) (node (node (lf 10477894764999764770828) (lf 98961147199504) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12249124504285601153036) (lf 810743595539005486) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986913395) (lf 129752305074196) (lf 7986913395) (lf 7986913395)) (lf 3539297))) (node (node (node (lf 13356032135) (lf 837759151089598488) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 900803493458673688) (lf 59926403964941) (lf 59926403964941)) (node (lf 12765696388745191309338) (lf 1099000914021089292) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846250171) (lf 129757136912476) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301739535) (lf 119857706909740) (lf 5301739535) (lf 5301739535)) (node (lf 66524279021593) (lf 963856087936237596) (lf 66524279021593) (lf 66524279021593)) (node (lf 15638241477) (lf 8707529810309797806088) (lf 15638241477) (lf 15638241477)) (node (lf 3408145) (lf 9003074065242245660740) (lf 3408145) (lf 3408145))) (node (node (lf 10268893331) (lf 981902379597906006) (lf 10268893331) (lf 10268893331)) (node (lf 40136939708425) (lf 1135024762163740712) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 7748434228663000907788) (lf 68727060930605) (lf 68727060930605)) (lf 3260741)) (node (node (lf 990878240020267148) (lf 1117012562409111568) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16107815112) (lf 963869282075770932) (lf 16107815112) (lf 16107815112)) (node (lf 68727597867061) (lf 97867675353126) (lf 68727597867061) (lf 68727597867061)) (lf 3441009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 900803493189976088) (lf 2214797329) (lf 2214797329)) (node (lf 16443400389) (lf 963880277192048712) (lf 16443400389) (lf 16443400389)) (node (lf 2023543) (lf 107764085456946) (lf 2023543) (lf 2023543))) (node (node (lf 109960357789828) (lf 878300893853155356) (lf 109960357789828) (lf 109960357789828)) (node (lf 92487031301390908245950482) (lf 9150566928849641881624) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389369885) (lf 15839518828) (lf 8389369885) (lf 8389369885)) (node (lf 16980549853) (lf 7748524321546269409330) (lf 16980549853) (lf 16980549853))) (node (node (lf 3422724115) (lf 1135002774548742190) (lf 3422724115) (lf 3422724115)) (node (lf 16980025501) (lf 119852807585832) (lf 16980025501) (lf 16980025501)) (node (lf 15503777959) (lf 7453286321284087955464) (lf 15503777959) (lf 15503777959)) (lf 3522845)) (node (node (lf 84628054252200188107210772) (lf 981868287690473488) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 50033081294923) (lf 1116992771199516716) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449927727) (lf 7748542315054057996300) (lf 7449927727) (lf 7449927727)) (lf 3457359))) (node (node (node (lf 1089541) (lf 95668450738192) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 981868287690637336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 65426915254343) (lf 1135026961187029068) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393817) (lf 15838576696) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 13624270987) (lf 102265520603176) (lf 13624270987) (lf 13624270987)) (node (lf 12148170901) (lf 1134992876326158364) (lf 12148170901) (lf 12148170901)) (node (lf 942183) (lf 1062972120760156228) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 990899676335603768) (lf 2023647) (lf 2023647))) (node (node (lf 29139004465171) (lf 1116992774085738550) (lf 29139004465171) (lf 29139004465171)) (node (lf 11953832472922519257092) (lf 837769590141796392) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899593) (lf 8707773004689676255240) (lf 136904835899593) (lf 136904835899593)) (lf 3375405)) (node (node (lf 10537361547) (lf 136347495235600) (lf 10537361547) (lf 10537361547)) (node (lf 51132458688581) (lf 138546787221548) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723052) (lf 9003074034455920082956) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3391835))) (node (node (node (lf 2617368583) (lf 878287699444989976) (lf 2617368583) (lf 2617368583)) (node (lf 32438747504683) (lf 7379517368183718068248) (lf 32438747504683) (lf 32438747504683)) (node (lf 48934106505241) (lf 1004418174752014344) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712106216) (lf 115462277578826) (lf 16712106216) (lf 16712106216))) (node (node (lf 81000834017453136196747268) (lf 98960543219756) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135252212596886) (lf 8043591149838238384156) (lf 135252212596886) (lf 135252212596886)) (node (lf 1990851) (lf 129757338239064) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 8707755023276515573828) (lf 3326211) (lf 3326211))) (node (node (lf 10268876933) (lf 113260637044812) (lf 10268876933) (lf 10268876933)) (node (lf 118211393167559) (lf 1117002666804314152) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 115458116829196) (lf 15906726059) (lf 15906726059)) (lf 3506487)) (node (node (lf 10478164980977407000588) (lf 1116991671687872528) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1504262753983479878) (lf 819754093328646196) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 7718199347) (lf 7453286327881157722132) (lf 7718199347) (lf 7718199347)) (lf 3260771))) (node (node (node (lf 22541129293829) (lf 89620398833688) (lf 22541129293829) (lf 22541129293829)) (node (lf 1351139264859291660) (lf 8855337958876459368472) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 121510733373595) (lf 122605479329812) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084845) (lf 134156257230956) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5301985295) (lf 131954482479148) (lf 5301985295) (lf 5301985295)) (node (lf 11585104751532957909018) (lf 1134992876326453276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1099008067021611204) (lf 9127264264) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522833) (lf 8707809069770579001418) (lf 3522833) (lf 3522833))) (node (node (lf 12282159251) (lf 1117012567442522202) (lf 12282159251) (lf 12282159251)) (node (lf 57730333745221) (lf 1135039055815114792) (lf 57730333745221) (lf 57730333745221)) (node (lf 110016824881924623630630988) (lf 76971719983116) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3211591)) (node (node (lf 516129) (lf 702645107438092312) (lf 516129) (lf 516129)) (node (lf 1728595) (lf 1135006070465986612) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316468) (lf 11140792358) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3539313)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 981868287690604568) (lf 319523) (lf 319523)) (node (lf 14832672917) (lf 8043744296414825070664) (lf 14832672917) (lf 14832672917)) (node (lf 7986667575) (lf 11946098738) (lf 7986667575) (lf 7986667575))) (node (node (lf 1138699) (lf 89620667269148) (lf 1138699) (lf 1138699)) (node (lf 6863008549520194945170) (lf 9298275989428408090648) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 139103053766813) (lf 1004410480989077554) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 9002902918560800620594) (lf 1056879) (lf 1056879))) (node (node (lf 5570453523) (lf 107214463926324) (lf 5570453523) (lf 5570453523)) (node (lf 516143) (lf 810743593928343592) (lf 516143) (lf 516143)) (node (lf 62129454227497) (lf 8560090965708674318344) (lf 62129454227497) (lf 62129454227497)) (lf 3490079)) (node (node (lf 84122707067016) (lf 85764591550480) (lf 84122707067016) (lf 84122707067016)) (node (lf 50033081278475) (lf 1116994970222805036) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194319) (lf 9002920912068589207564) (lf 16175194319) (lf 16175194319)) (lf 3195219))) (node (node (node (lf 1409392645) (lf 102265520603152) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 6641611576436974796824) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12618104419557713690646) (lf 8855419057754612645974) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66528305946681) (lf 115461874925636) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7453250302387237781643) (lf 13086851112) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134152566751380) (lf 837755296490553372) (lf 134152566751380) (lf 134152566751380)) (node (lf 1892581) (lf 1062972120894373958) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 990907372917112888) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182728842672787832836) (lf 102265520750650) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15369576645) (lf 1080963973643681832) (lf 15369576645) (lf 15369576645)) (node (lf 1080992019110461640) (lf 1098953083654438920) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408175)) (node (node (lf 12550627467) (lf 5100634128) (lf 12550627467) (lf 12550627467)) (node (lf 51132458688525) (lf 1117010363385823276) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194349) (lf 9932570644) (lf 16175194349) (lf 16175194349)) (lf 3539291))) (node (node (node (lf 9597689991) (lf 89620398571544) (lf 9597689991) (lf 9597689991)) (node (lf 102816082649227) (lf 8855256894083166552088) (lf 102816082649227) (lf 102816082649227)) (node (lf 8120901657) (lf 122604942196748) (lf 8120901657) (lf 8120901657)) (node (lf 8255135803) (lf 14093582418) (lf 8255135803) (lf 8255135803))) (node (node (lf 9463480452) (lf 109962102112300) (lf 9463480452) (lf 9463480452)) (node (lf 31339772813337) (lf 819740899189112860) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315726437) (lf 630578718380752904) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 8707773037675025088580) (lf 3178761) (lf 3178761))) (node (node (lf 12147925125) (lf 131954482479180) (lf 12147925125) (lf 12147925125)) (node (lf 8486466157489772093634) (lf 119852807847976) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 129751768203276) (lf 16846250155) (lf 16846250155)) (lf 3473723)) (node (node (lf 121506572230805) (lf 963880277192015888) (lf 121506572230805) (lf 121506572230805)) (node (lf 16040714443) (lf 837768491838160948) (lf 16040714443) (lf 16040714443)) (node (lf 16443662515) (lf 8560090972305744085012) (lf 16443662515) (lf 16443662515)) (lf 3260777))) (node (node (node (lf 40133852274697) (lf 963877532842246168) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594819598) (lf 963853888912982040) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191345281055680184474) (lf 14966636582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619436) (lf 1062940778772758566) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13892706439) (lf 136352529055788) (lf 13892706439) (lf 13892706439)) (node (lf 16845856947) (lf 9150566931048665137180) (lf 16845856947) (lf 16845856947)) (node (lf 7047274567) (lf 9127526408) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 8707908148962381332554) (lf 3277077) (lf 3277077))) (node (node (lf 14429905047) (lf 1135043458626453624) (lf 14429905047) (lf 14429905047)) (node (lf 12101532535098123534344) (lf 1116988373152940076) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 139104396091621) (lf 1098955282677432332) (lf 139104396091621) (lf 139104396091621)) (lf 3342663)) (node (node (lf 516111) (lf 6715317487938654404632) (lf 516111) (lf 516111)) (node (lf 12470404365078690807826) (lf 9298122882434240004148) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712114419) (lf 134151559610406) (lf 16712114419) (lf 16712114419)) (lf 3309941))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 1237135) (lf 9150287705672744402968) (lf 1237135) (lf 1237135)) (node (lf 14430134419) (lf 9298276004821570879540) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028021) (lf 111062083518506) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 79791760605869319544422404) (lf 89620666974236) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040452263) (lf 7896134288639582126104) (lf 16040452263) (lf 16040452263)) (node (lf 6241869901) (lf 14966882372) (lf 6241869901) (lf 6241869901)) (node (lf 139105067245805) (lf 909824986230226994) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10035172900632860393480) (lf 837765199141748782) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1532085) (lf 98959536521256) (lf 1532085) (lf 1532085)) (node (lf 16577798375) (lf 747672308692598792) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 1062977062656868440) (lf 3424537) (lf 3424537))) (node (node (lf 48930482233365) (lf 810731499300257808) (lf 48930482233365) (lf 48930482233365)) (node (lf 128106595147913) (lf 981883680853491756) (lf 128106595147913) (lf 128106595147913)) (node (lf 138554371817700) (lf 8117450174931155845132) (lf 138554371817700) (lf 138554371817700)) (lf 3293515))) (node (node (node (lf 1597575) (lf 10939293712) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 810731499300421656) (lf 1466531) (lf 1466531)) (node (lf 134155184259220) (lf 9298239987019668127816) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577880279) (lf 13153894456) (lf 16577880279) (lf 16577880279))) (node (node (lf 2885804043) (lf 1134996726765027356) (lf 2885804043) (lf 2885804043)) (node (lf 1482805) (lf 900805692213231644) (lf 1482805) (lf 1482805)) (node (lf 1827023) (lf 14965997624) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 8117513246216660074546) (lf 974959) (lf 974959))) (node (node (lf 12013723795) (lf 981891933230809140) (lf 12013723795) (lf 12013723795)) (node (lf 680003) (lf 837768490630152232) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820872) (lf 74772696727560) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326247)) (node (node (lf 1269787) (lf 2953117712) (lf 1269787) (lf 1269787)) (node (lf 120410416439435) (lf 1117002666804314156) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 1062926485121859596) (lf 16040911023) (lf 16040911023)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 117653516083216) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 7379508360984463310872) (lf 31338833174537) (lf 31338833174537)) (node (lf 999917328870719638) (lf 9298276037806919712880) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445950812216) (lf 134153572876356) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 42333143965709) (lf 136352529055784) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730988573316399126) (lf 981870486713892892) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1925351) (lf 1062972121162809418) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 1044956066809086008) (lf 3162371) (lf 3162371))) (node (node (lf 86321931657363) (lf 1116999922454822970) (lf 86321931657363) (lf 86321931657363)) (node (lf 47834058006599) (lf 1080966172666970152) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449976939) (lf 91268860657676) (lf 7449976939) (lf 7449976939)) (lf 3277107)) (node (node (lf 15944730714125) (lf 819754091852234768) (lf 15944730714125) (lf 15944730714125)) (node (lf 59929625468941) (lf 1117024657037197356) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974509) (lf 9932832788) (lf 1974509) (lf 1974509)) (lf 3473761))) (node (node (node (lf 13355835527) (lf 878300893584719896) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422562) (lf 8855274908481676066840) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 67626206978075) (lf 122604942458892) (lf 67626206978075) (lf 67626206978075)) (node (lf 16846315739) (lf 15838576728) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140973579) (lf 113260637044780) (lf 1140973579) (lf 1140973579)) (node (lf 31339638497305) (lf 900805692481929244) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852564549) (lf 8559919828922833928200) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 1062957271447437380) (lf 3244301) (lf 3244301))) (node (node (lf 3691192343) (lf 1117005970372755534) (lf 3691192343) (lf 3691192343)) (node (lf 1646665) (lf 981902372551442472) (lf 1646665) (lf 1646665)) (node (lf 62129722712109) (lf 9002758782482003574796) (lf 62129722712109) (lf 62129722712109)) (lf 3178821)) (node (node (lf 121506572181645) (lf 1080981565829988368) (lf 121506572181645) (lf 121506572181645)) (node (lf 16174932169) (lf 8043681235024925491252) (lf 16174932169) (lf 16174932169)) (node (lf 16309182643) (lf 1062930883168370708) (lf 16309182643) (lf 16309182643)) (lf 3285391)))) (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 2214830105) (lf 810731499300388888) (lf 2214830105) (lf 2214830105)) (node (lf 14832787653) (lf 9298276005921082507318) (lf 14832787653) (lf 14832787653)) (node (lf 16980549861) (lf 127554758180906) (lf 16980549861) (lf 16980549861))) (node (node (lf 110511187370117) (lf 783715955829489692) (lf 110511187370117) (lf 110511187370117)) (node (lf 1966254) (lf 9150548914451132366872) (lf 1966254) (lf 1966254)) (node (lf 68725718605853) (lf 1826904) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599005) (lf 7453367409167124955186) (lf 16980599005) (lf 16980599005))) (node (node (lf 1224996691971768328) (lf 963877534318641198) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1482909) (lf 5100634152) (lf 1482909) (lf 1482909)) (node (lf 16040911015) (lf 765686709349597192) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 9003074078436385194076) (lf 3440925) (lf 3440925))) (node (node (lf 48932092846089) (lf 83567984181264) (lf 48932092846089) (lf 48932092846089)) (node (lf 15638012041) (lf 100060658843692) (lf 15638012041) (lf 15638012041)) (node (lf 7584211047) (lf 7453376395475658784780) (lf 7584211047) (lf 7584211047)) (lf 3457357))) (node (node (node (lf 1335443) (lf 89620666875920) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 83567984345112) (lf 56628540153895) (lf 56628540153895)) (node (lf 48934106587207) (lf 1117010363385823308) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 720952) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476770955) (lf 95668450738216) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 981870486713860124) (lf 64325255864341) (lf 64325255864341)) (node (lf 193522637176864) (lf 1004418178778546244) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056431) (lf 8560280139982768406578) (lf 2056431) (lf 2056431))) (node (node (lf 14161436819) (lf 107214598144054) (lf 14161436819) (lf 14161436819)) (node (lf 1728707) (lf 963869282075574312) (lf 1728707) (lf 1728707)) (node (lf 136905372803303) (lf 882780299661443080) (lf 136905372803303) (lf 136905372803303)) (lf 3195179)) (node (node (lf 6107127827) (lf 5100601360) (lf 6107127827) (lf 6107127827)) (node (lf 1053955576127045770) (lf 119852807847980) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 70926084186217) (lf 9003001976861882023948) (lf 70926084186217) (lf 70926084186217)) (lf 3211609))) (node (node (node (lf 882786900221427845) (lf 138549404860432) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1333096278779019272) (lf 8043591147639215128600) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 5973401673) (lf 14966390792) (lf 5973401673) (lf 5973401673)) (node (lf 136905708437736) (lf 127556637229126) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 81000833945388945089052676) (lf 107214061027372) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135801968320663) (lf 783712102170083356) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990891) (lf 1062972121699680338) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 1099008059235991608) (lf 3285391) (lf 3285391))) (node (node (lf 86321931657349) (lf 109964249628744) (lf 86321931657349) (lf 86321931657349)) (node (lf 98530627489893313900199942) (lf 963880277192015912) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 107761535320076) (lf 16040960235) (lf 16040960235)) (lf 3359031)) (node (node (lf 85837127537679366701088780) (lf 963869282075574288) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12249124504285601103884) (lf 9150395804158429397038) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7852679251) (lf 134150351650836) (lf 7852679251) (lf 7852679251)) (lf 3162467))) (node (node (node (lf 1122313) (lf 878304192119652376) (lf 1122313) (lf 1122313)) (node (lf 164929764409356) (lf 7600959361861928157208) (lf 164929764409356) (lf 164929764409356)) (node (lf 121510733439179) (lf 14966489108) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 134155183489116) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301723147) (lf 131948911886371) (lf 5301723147) (lf 5301723147)) (node (lf 1531963) (lf 981870486714155036) (lf 1531963) (lf 1531963)) (node (lf 16443613413) (lf 91268592222216) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 8707773038774536716358) (lf 3440913) (lf 3440913))) (node (node (lf 10268893319) (lf 1117010366271782998) (lf 10268893319) (lf 10268893319)) (node (lf 57730333745223) (lf 1117012562409111592) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129722466349) (lf 9002812825677532119052) (lf 62129722466349) (lf 62129722466349)) (lf 3293509)) (node (node (lf 270363) (lf 1135026961187029008) (lf 270363) (lf 270363)) (node (lf 1966286) (lf 981883680853688372) (lf 1966286) (lf 1966286)) (node (lf 68727329300533) (lf 11140530214) (lf 68727329300533) (lf 68727329300533)) (lf 3457393)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 270361) (lf 83567984312344) (lf 270361) (lf 270361)) (node (lf 14161584277) (lf 1080973869248512072) (lf 14161584277) (lf 14161584277)) (node (lf 8121147479) (lf 108863597101106) (lf 8121147479) (lf 8121147479))) (node (node (lf 900803497552822404) (lf 819744752848519196) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 92487031319405306755432466) (lf 9298140881439586730008) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725718491165) (lf 16376389748) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980484317) (lf 891810588660383794) (lf 16980484317) (lf 16980484317))) (node (node (lf 5570207763) (lf 819754099167117364) (lf 5570207763) (lf 5570207763)) (node (lf 138550948823196) (lf 131948911886376) (lf 138550948823196) (lf 138550948823196)) (node (lf 9076870068535266164902) (lf 7748434226463977652232) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359007)) (node (node (lf 84628054252200188107210760) (lf 1080947480969019408) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 58829979623499) (lf 1135007169977434156) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449731119) (lf 909804096448970764) (lf 7449731119) (lf 7449731119)) (lf 3490127))) (node (node (node (lf 872488965) (lf 98966985670672) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 1080947480969183256) (lf 100617059360903) (lf 100617059360903)) (node (lf 48934106488855) (lf 1117024657037197388) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926621122649) (lf 16375513144) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 11476885643) (lf 109962102112296) (lf 11476885643) (lf 11476885643)) (node (lf 16443154611) (lf 783712100156801052) (lf 16443154611) (lf 16443154611)) (node (lf 942187) (lf 1099000917779185732) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 1062957271447273528) (lf 1958111) (lf 1958111))) (node (node (lf 15944596496389) (lf 1116999922186387510) (lf 15944596496389) (lf 15944596496389)) (node (lf 97926681079912863791333380) (lf 900819985864507432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803273) (lf 990866690986934280) (lf 136905372803273) (lf 136905372803273)) (lf 3391789)) (node (node (lf 14698127515) (lf 138546786926608) (lf 14698127515) (lf 14698127515)) (node (lf 59928551710789) (lf 1080977167783411756) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723048) (lf 91269397528596) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3440987))) (node (node (node (lf 4764852231) (lf 89620398538776) (lf 4764852231) (lf 4764852231)) (node (lf 90068884478223274941366282) (lf 819738700165857304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526426882073) (lf 122604674023432) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 120959835799626) (lf 2056315) (lf 2056315))) (node (node (lf 81000834017453136398098436) (lf 107214463729708) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 135252212498582) (lf 8855247889082935050268) (lf 135252212498582) (lf 135252212498582)) (node (lf 1990819) (lf 134155384815704) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 7748542345840383574084) (lf 3350935) (lf 3350935))) (node (node (lf 12147957909) (lf 113262784528460) (lf 12147957909) (lf 12147957909)) (node (lf 127007486189767) (lf 1135017065582231592) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943819) (lf 9395961868) (lf 16040943819) (lf 16040943819)) (lf 3359035)) (node (node (lf 10478164982626875768844) (lf 1135006070465789968) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1504262753983479822) (lf 7896026217641687826484) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16577896691) (lf 7748434233061047418900) (lf 16577896691) (lf 16577896691)) (lf 3309923))) (node (node (node (lf 40133315338245) (lf 107212584878104) (lf 40133315338245) (lf 40133315338245)) (node (lf 164933992292364) (lf 9150485864056349065240) (lf 164933992292364) (lf 164933992292364)) (node (lf 120410684874907) (lf 1004423673115541524) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558125) (lf 801731996895559718) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11745222795) (lf 136347495268387) (lf 11745222795) (lf 11745222795)) (node (lf 11585104751532957843482) (lf 9150512887853136592924) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892455) (lf 107761266884616) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 990902974870650954) (lf 3178773) (lf 3178773))) (node (node (lf 14429642899) (lf 1135026963804553306) (lf 14429642899) (lf 14429642899)) (node (lf 48933166948361) (lf 1135043453861691432) (lf 48933166948361) (lf 48933166948361)) (node (lf 110016382146554406048989228) (lf 990868890009927692) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3227975)) (node (node (lf 221207) (lf 702645107706527768) (lf 221207) (lf 221207)) (node (lf 63228026216531) (lf 7896134304032744914996) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936101522781798452) (lf 120957419880486) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3178869)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 352291) (lf 1080947480969150488) (lf 352291) (lf 352291)) (node (lf 16443482261) (lf 8855401035659521736776) (lf 16443482261) (lf 16443482261)) (node (lf 16712130803) (lf 120958225186866) (lf 16712130803) (lf 16712130803))) (node (node (lf 1006739467) (lf 107212853313564) (lf 1006739467) (lf 1006739467)) (node (lf 8929061901273753084066) (lf 85764860084252) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16980353181) (lf 122607492595762) (lf 16980353181) (lf 16980353181)) (node (lf 1056831) (lf 7748542335944778924082) (lf 1056831) (lf 1056831))) (node (node (lf 10134659219) (lf 927848737702264884) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 95662612267048) (lf 1597507) (lf 1597507)) (node (lf 66528037642313) (lf 8707664918298619166728) (lf 66528037642313) (lf 66528037642313)) (lf 3522847)) (node (node (lf 84122707067016) (lf 85764859985936) (lf 84122707067016) (lf 84122707067016)) (node (lf 99740291179273090748661770) (lf 109956263641132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 8117513225325939146764) (lf 16175194287) (lf 16175194287)) (lf 3227987))) (node (node (node (lf 4630618117) (lf 13086851088) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652258) (lf 7379481339386699038744) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12618104419007622332438) (lf 9150566962934502342742) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70926621024345) (lf 13154058308) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1155085) (lf 113260637044776) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 900805692213264412) (lf 1499191) (lf 1499191)) (node (lf 1925349) (lf 1099000917913403462) (lf 1925349) (lf 1925349)) (node (lf 1056893) (lf 1062964968028782648) (lf 1056893) (lf 1056893))) (node (node (lf 10182836931263069331474) (lf 107214866579514) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 13490495621) (lf 1116992771199516712) (lf 13490495621) (lf 13490495621)) (node (lf 1117020816129425608) (lf 8707908112678497615880) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457327)) (node (node (lf 14698111115) (lf 117653515894800) (lf 14698111115) (lf 14698111115)) (node (lf 59928551710733) (lf 1135024762163740716) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194345) (lf 107762072190996) (lf 16175194345) (lf 16175194345)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 107212584615960) (lf 10134560903) (lf 10134560903)) (node (lf 129205167055019) (lf 9150404799263056248856) (lf 129205167055019) (lf 129205167055019)) (node (lf 66526426767385) (lf 1004410478438940684) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980599027) (lf 129756465823826) (lf 16980599027) (lf 16980599027))) (node (node (lf 10470137994) (lf 5100634147) (lf 10470137994) (lf 10470137994)) (node (lf 66524279136309) (lf 8855256896282189807644) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852597349) (lf 7231754255613330292744) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 9002920942854914785348) (lf 3211529) (lf 3211529))) (node (node (lf 6641530511650192507012) (lf 136347495530531) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7896134315035445444742) (lf 131948912148520) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772246187) (lf 134149814779916) (lf 15772246187) (lf 15772246187)) (lf 3506491)) (node (node (lf 10537361549) (lf 1117002666804314128) (lf 10537361549) (lf 10537361549)) (node (lf 13893197967) (lf 8855274923874838855732) (lf 13893197967) (lf 13893197967)) (node (lf 16577880275) (lf 9002812830075578630164) (lf 16577880275) (lf 16577880275)) (lf 3309929))) (node (node (node (lf 40134926016521) (lf 981891931351760920) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745452199) (lf 981868287690899480) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675162) (lf 14966669354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619420) (lf 7453367402570055188518) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 13892968591) (lf 138549404860460) (lf 13892968591) (lf 13892968591)) (node (lf 12550758555) (lf 9298140883638609985564) (lf 12550758555) (lf 12550758555)) (node (lf 7047274535) (lf 120955406614536) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 9003074068540780544074) (lf 3293461) (lf 3293461))) (node (node (lf 7896026202252887867526) (lf 702645106632753168) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13490512069) (lf 819754091852234796) (lf 13490512069) (lf 13490512069)) (node (lf 1135039063399416036) (lf 7305793435686459179020) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3424585)) (node (node (lf 10551816850932691550222) (lf 702645109854011416) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12470512451469747699730) (lf 8855419039062914973748) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905641320629) (lf 97867943788586) (lf 136905641320629) (lf 136905641320629)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 1826967) (lf 9297861658262689251352) (lf 1826967) (lf 1826967)) (node (lf 16309248211) (lf 1116992771199696950) (lf 16309248211) (lf 16309248211)) (node (lf 16712114405) (lf 115460130095146) (lf 16712114405) (lf 16712114405))) (node (node (lf 79791760605869320014209030) (lf 107212853018652) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 96218744414351) (lf 9150512885654113337368) (lf 96218744414351) (lf 96218744414351)) (node (lf 8389369947) (lf 14966898758) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 990889780730855474) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1224988445433233416) (lf 95668450983982) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1532061) (lf 100059182366760) (lf 1532061) (lf 1532061)) (node (lf 15638257863) (lf 8707610875103090622472) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 1099008059235991640) (lf 3490073) (lf 3490073))) (node (node (lf 31337759285257) (lf 819738698689216528) (lf 31337759285257) (lf 31337759285257)) (node (lf 15638012101) (lf 1080962874132037676) (lf 15638012101) (lf 15638012101)) (node (lf 138554573168868) (lf 8560172032700990390284) (lf 138554573168868) (lf 138554573168868)) (lf 3342667))) (node (node (node (lf 1204363) (lf 10939293740) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 819738698689380376) (lf 1368103) (lf 1368103)) (node (lf 134154513055892) (lf 981897974504865868) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577880247) (lf 13288128568) (lf 16577880247) (lf 16577880247))) (node (node (lf 5033517067) (lf 2953117731) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579221) (lf 85767007567900) (lf 31339638579221) (lf 31339638579221)) (node (lf 193522637176920) (lf 134155384815672) (lf 193522637176920) (lf 193522637176920)) (node (lf 909375) (lf 9002956961756329164850) (lf 909375) (lf 909375))) (node (node (lf 14161207443) (lf 1080971125033140276) (lf 14161207443) (lf 14161207443)) (node (lf 1614019) (lf 900818886352863272) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 990866690986672136) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457321)) (node (node (lf 3959660571) (lf 98959536488464) (lf 3959660571) (lf 3959660571)) (node (lf 129207314768011) (lf 1135017065582231596) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040714415) (lf 1098955282677694476) (lf 16040714415) (lf 16040714415)) (lf 3408215))) (node (node (node (lf 10000375941) (lf 117660831105040) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999399) (lf 810731500911099928) (lf 57728185999399) (lf 57728185999399)) (node (lf 1108007568553951382) (lf 1826879) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445145505848) (lf 111063962566726) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 42334217707533) (lf 138549404860456) (lf 42334217707533) (lf 42334217707533)) (node (lf 100617327796375) (lf 1080949679992438812) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990887) (lf 1099000918181838922) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1062970465587003448) (lf 3187075) (lf 3187075))) (node (node (lf 99516071190675) (lf 1135009371618508858) (lf 99516071190675) (lf 99516071190675)) (node (lf 47834057990151) (lf 1116994970222805032) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 93467883945996) (lf 7315742795) (lf 7315742795)) (lf 3326259)) (node (node (lf 18143888187405) (lf 837768490630152208) (lf 18143888187405) (lf 18143888187405)) (node (lf 12249052438445024641036) (lf 1135039055815114796) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1974505) (lf 120956211920916) (lf 1974505) (lf 1974505)) (lf 3490145))) (node (node (node (lf 11208417415) (lf 819744752580083736) (lf 11208417415) (lf 11208417415)) (node (lf 1053937981793255562) (lf 9150422813661565763608) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12765561280206010400794) (lf 1004423672578670604) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16846315707) (lf 16375513176) (lf 16846315707) (lf 16846315707))) (node (node (lf 1140973575) (lf 117658683621420) (lf 1140973575) (lf 1140973575)) (node (lf 66524279119913) (lf 9150485866255372320796) (lf 66524279119913) (lf 66524279119913)) (node (lf 15906709733) (lf 8707493781512778776584) (lf 15906709733) (lf 15906709733)) (node (lf 3326221) (lf 8707854102468317904964) (lf 3326221) (lf 3326221))) (node (node (lf 5838675991) (lf 1135020366734786638) (lf 5838675991) (lf 5838675991)) (node (lf 48933166964805) (lf 1080981565829988392) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792478765) (lf 801717703244398604) (lf 68726792478765) (lf 68726792478765)) (lf 3195205)) (node (node (lf 14832345237) (lf 1117010363385823248) (lf 14832345237) (lf 14832345237)) (node (lf 16107815112) (lf 8855337974269622157364) (lf 16107815112) (lf 16107815112)) (node (lf 2007157) (lf 8707908119275567382548) (lf 2007157) (lf 2007157)) (lf 3375473)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 2214830097) (lf 819738698689347608) (lf 2214830097) (lf 2214830097)) (node (lf 16443482323) (lf 981886979388571706) (lf 16443482323) (lf 16443482323)) (node (lf 16980549813) (lf 134151828045866) (lf 16980549813) (lf 16980549813))) (node (node (lf 83572078723204) (lf 878297595318222876) (lf 83572078723204) (lf 83572078723204)) (node (lf 1466419) (lf 9298122867041077215256) (lf 1466419) (lf 1466419)) (node (lf 8389369933) (lf 14967079004) (lf 8389369933) (lf 8389369933)) (node (lf 139104664527069) (lf 9002893911361545863218) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1204243) (lf 1116988376039227438) (lf 1204243) (lf 1204243)) (node (lf 2072757) (lf 113254932512808) (lf 2072757) (lf 2072757)) (node (lf 16577781959) (lf 801715504221143048) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 9003074085033454960744) (lf 3473693) (lf 3473693))) (node (node (lf 84626873552489231146975240) (lf 927825091356721168) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1044945627757707400) (lf 963870381587218476) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211023) (lf 8117459182130410602508) (lf 7584211023) (lf 7584211023)) (lf 3359055))) (node (node (node (lf 1597587) (lf 10939105296) (lf 1597587) (lf 1597587)) (node (lf 56628540137479) (lf 927825091356885016) (lf 56628540137479) (lf 56628540137479)) (node (lf 65426915254355) (lf 1135024762163740748) (lf 65426915254355) (lf 65426915254355)) (node (lf 9150697582724241866934) (lf 14764703800) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624254603) (lf 98966985670696) (lf 13624254603) (lf 13624254603)) (node (lf 1387172460663054386) (lf 1080949679992406044) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 193522637144096) (lf 122608700555332) (lf 193522637144096) (lf 193522637144096)) (node (lf 2056415) (lf 9003001997752602951730) (lf 2056415) (lf 2056415))) (node (node (lf 1220629) (lf 963877534855512118) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 1080962874132037672) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 8707745983091911983112) (lf 136904835915977) (lf 136904835915977)) (lf 3244331)) (node (node (lf 6107389979) (lf 117653515862032) (lf 6107389979) (lf 6107389979)) (node (lf 1053962173196812426) (lf 131948912148524) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242088) (lf 8707908114877520871436) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277145))) (node (node (node (lf 2617319431) (lf 138551552344080) (lf 2617319431) (lf 2617319431)) (node (lf 1333122668064743462) (lf 8855247886883911794712) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 8120901719) (lf 122604673761288) (lf 8120901719) (lf 8120901719)) (node (lf 16712122612) (lf 129755660517446) (lf 16712122612) (lf 16712122612))) (node (node (lf 81000834017446539126980612) (lf 98959536521251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100617260679318) (lf 810733699934355484) (lf 100617260679318) (lf 100617260679318)) (node (lf 1925315) (lf 1099000918718709842) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 7453376426261984362564) (lf 3293443) (lf 3293443))) (node (node (lf 10537345173) (lf 1117002669690388552) (lf 10537345173) (lf 10537345173)) (node (lf 98531217785703672605851654) (lf 981894675969933352) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 108861046964236) (lf 16846266603) (lf 16846266603)) (lf 3424567)) (node (node (lf 10478164982626875818004) (lf 981883680853491728) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1695823) (lf 9150548926545760272430) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 801722101290909716) (lf 7852679219) (lf 7852679219)) (lf 3195235))) (node (node (node (lf 22541129293831) (lf 900803493189935128) (lf 22541129293831) (lf 22541129293831)) (node (lf 164933992292394) (lf 7896107267041817853976) (lf 164933992292394) (lf 164933992292394)) (node (lf 138003542139091) (lf 1004411578487455764) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 129757942218856) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3154239495) (lf 131952334995500) (lf 3154239495) (lf 3154239495)) (node (lf 11584834533905444192282) (lf 1080949679992700956) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15906676933) (lf 93467615510536) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 1044943972181147718) (lf 3457297) (lf 3457297))) (node (node (lf 12282175639) (lf 1117010368419266646) (lf 12282175639) (lf 12282175639)) (node (lf 48933166964745) (lf 1135026961187029032) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792429613) (lf 882782497342423052) (lf 68726792429613) (lf 68726792429613)) (lf 3342661)) (node (node (lf 270359) (lf 1117024657037197328) (lf 270359) (lf 270359)) (node (lf 16107815112) (lf 1080962874132234292) (lf 16107815112) (lf 16107815112)) (node (lf 13724936103172250681444) (lf 107763280150566) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 270353) (lf 927825091356852248) (lf 270353) (lf 270353)) (node (lf 16443400341) (lf 1117002666804346952) (lf 16443400341) (lf 16443400341)) (node (lf 8121147447) (lf 111062620389426) (lf 8121147447) (lf 8121147447))) (node (node (lf 109961364447366) (lf 878301993364799516) (lf 109961364447366) (lf 109961364447366)) (node (lf 102816619602099) (lf 9150666008041444212760) (lf 102816619602099) (lf 102816619602099)) (node (lf 16980353243) (lf 1099000915765919782) (lf 16980353243) (lf 16980353243)) (node (lf 1139548161054703836) (lf 8117459203021131530290) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5570224147) (lf 837768497676632116) (lf 5570224147) (lf 5570224147)) (node (lf 516155) (lf 136347495268392) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 801715506368626696) (lf 1908841) (lf 1908841)) (lf 3408159)) (node (node (lf 84628054252200188107194376) (lf 1116976278524854288) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 50032947060747) (lf 102259682132012) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194347) (lf 8117477196528920117260) (lf 16175194347) (lf 16175194347)) (lf 3539279))) (node (node (node (lf 1409359877) (lf 107214463729680) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 1116976278525018136) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834326425623) (lf 1135043453861691468) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077785) (lf 108864805060676) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13624369291) (lf 109964249595944) (lf 13624369291) (lf 13624369291)) (node (lf 134702322573461) (lf 810733698323677212) (lf 134702322573461) (lf 134702322573461)) (node (lf 942115) (lf 1004413780866187334) (lf 942115) (lf 942115)) (node (lf 137455464202462) (lf 990900775847247928) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 29139004497941) (lf 1135007172595253302) (lf 29139004497941) (lf 29139004497941)) (node (lf 11953940559313576148996) (lf 100060658843688) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9150666052579048063176) (lf 1044909887320686600) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457325)) (node (node (lf 12550627475) (lf 98959536521232) (lf 12550627475) (lf 12550627475)) (node (lf 42336231399437) (lf 1117005965339246636) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200706664) (lf 93468420816916) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3473755))) (node (node (node (lf 4765048839) (lf 107212584583192) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 7896026202248525037592) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8120901705) (lf 1004423672310235144) (lf 8120901705) (lf 8120901705)) (node (lf 8389615707) (lf 127556905664586) (lf 8389615707) (lf 8389615707))) (node (node (lf 85771370446980) (lf 100066497314860) (lf 85771370446980) (lf 85771370446980)) (node (lf 1107986125593821334) (lf 9150395794262824747036) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8929278100447367282850) (lf 1062972122370768988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 909834882774548548) (lf 3547567) (lf 3547567))) (node (node (lf 10537312389) (lf 117660831105100) (lf 10537312389) (lf 10537312389)) (node (lf 127008023060679) (lf 113254932774952) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943787) (lf 120955675049996) (lf 16040943787) (lf 16040943787)) (lf 3391803)) (node (node (lf 86322065875085) (lf 963870381587218448) (lf 86322065875085) (lf 86322065875085)) (node (lf 1504262753983447054) (lf 8855256909476329340980) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16846332147) (lf 801722103438393364) (lf 16846332147) (lf 16846332147)) (lf 3178857))) (node (node (node (lf 22541666164741) (lf 927848735823216664) (lf 22541666164741) (lf 22541666164741)) (node (lf 1433647) (lf 9298059816646293913624) (lf 1433647) (lf 1433647)) (node (lf 138003407790235) (lf 1062972117538930708) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366109) (lf 8707664934791293583398) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706443) (lf 136350381572140) (lf 13892706443) (lf 13892706443)) (node (lf 12550824107) (lf 8043744272225569259548) (lf 12550824107) (lf 12550824107)) (node (lf 7449944167) (lf 108860778528776) (lf 7449944167) (lf 7449944167)) (node (lf 3195157) (lf 1062960569982320714) (lf 3195157) (lf 3195157))) (node (node (lf 12282159239) (lf 1135026965952036954) (lf 12282159239) (lf 12282159239)) (node (lf 57729259970569) (lf 810743593928343596) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824868412175078228012) (lf 1044912086343680012) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3260743)) (node (node (lf 221199) (lf 6420169582758764707864) (lf 221199) (lf 221199)) (node (lf 50033618214931) (lf 8043744285419708792884) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250566708) (lf 127554489745446) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3195253)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 1116976278524985368) (lf 417827) (lf 417827)) (node (lf 16443285653) (lf 9150548940839411433544) (lf 16443285653) (lf 16443285653)) (node (lf 16712130791) (lf 127555295051826) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812045835) (lf 963877533110681628) (lf 1812045835) (lf 1812045835)) (node (lf 8929043885775664726162) (lf 783712100156768284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138553297944732) (lf 1099000916571226162) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007735) (lf 8117477217419641045042) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 963869287243235380) (lf 10403094675) (lf 10403094675)) (node (lf 565315) (lf 1116988373152940072) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 9002812823478508863496) (lf 66528037642281) (lf 66528037642281)) (lf 3162407)) (node (node (lf 10268885140) (lf 810733698323546128) (lf 10268885140) (lf 10268885140)) (node (lf 99740291233316286277107722) (lf 963880277192015916) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 8707809035685718540300) (lf 16040943823) (lf 16040943823)) (lf 3277139))) (node (node (node (lf 4630683653) (lf 113260637044752) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 783709903146827800) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 135804116164807) (lf 9298140915524447191126) (lf 135804116164807) (lf 135804116164807)) (node (lf 66527500640313) (lf 120959433146436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944059559947) (lf 117658683621416) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772796967) (lf 85767007600668) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990885) (lf 1004418179181199434) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 120952453791800) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182836929063844724740) (lf 927843788759089210) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 15369543813) (lf 1135007169977434152) (lf 15369543813) (lf 15369543813)) (node (lf 1117024664621465800) (lf 81373255860236) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3506479)) (node (node (lf 14698373275) (lf 131948911886352) (lf 14698373275) (lf 14698373275)) (node (lf 59929625468997) (lf 1080983764853276716) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974511) (lf 108861583835156) (lf 1974511) (lf 1974511)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 783715955561054232) (lf 11208302727) (lf 11208302727)) (node (lf 129204361715851) (lf 9297978751853001097240) (lf 129204361715851) (lf 129204361715851)) (node (lf 12691900403601495359512) (lf 1004411577950584844) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980599019) (lf 134154512400466) (lf 16980599019) (lf 16980599019))) (node (node (lf 85771370446980) (lf 10939367468) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339772715033) (lf 9150404801462079504412) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258181) (lf 7453115184498247565320) (lf 7047258181) (lf 7047258181)) (node (lf 3260681) (lf 8707809066472044118084) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 136352529055820) (lf 1237015) (lf 1237015)) (node (lf 8486430125394151096454) (lf 136347495530536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 6567788564747913576460) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522875)) (node (node (lf 121506572230797) (lf 1135017065582231568) (lf 121506572230797) (lf 121506572230797)) (node (lf 16040714439) (lf 9150422829054728552500) (lf 16040714439) (lf 16040714439)) (node (lf 16577880243) (lf 945837291111645204) (lf 16577880243) (lf 16577880243)) (lf 3178861))) (node (node (node (lf 40134926082057) (lf 1116982327987077144) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745452175) (lf 1080947480969445400) (lf 11745452175) (lf 11745452175)) (node (lf 9224371956933029609626) (lf 14966734898) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227553884) (lf 8707745999584586399782) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 927837190347636870) (lf 810743601377476654) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16845856939) (lf 9150666010240467468316) (lf 16845856939) (lf 16845856939)) (node (lf 7986798663) (lf 127552476479496) (lf 7986798663) (lf 7986798663)) (node (lf 3326229) (lf 1044956066809086040) (lf 3326229) (lf 3326229))) (node (node (lf 1253401) (lf 83565568262160) (lf 1253401) (lf 1253401)) (node (lf 110514274869385) (lf 900818886352863276) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135039063399416036) (lf 7453367388276404027404) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162443)) (node (node (lf 1269911) (lf 7895909108658213191704) (lf 1269911) (lf 1269911)) (node (lf 12470512453668770955282) (lf 9298140896832749518900) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549875) (lf 11408965674) (lf 16980549875) (lf 16980549875)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p29250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x117a6ccc38f07be0d8a6a1cd431dc60dc4768425784d6095a6a1c37706d63bba6a0cd43031a06246a04d439ae6061c6a14d7f9afe36646c283b51b5536666bf8d99076636227d7c37709be0cda6ccc3b91aff36646cb83bf1afd3eb635586509f571aec33e4fa982e2111a773c3bb076e3b9a7d3c03d06713e960ff819c8673138c19c42578786138c2a4831f043a028401e82568edb1ef43b64fa383fe068237ec7bd0df93e862de86b69f3f08940b681250482131c14f4f9d89da1a443084f9b8ede1bfe3b086fe9f331314263866e9e37144c78d4f97890e286a7cac80d101e1fa27c9c5910ad616ca7c8c6c309593e3e32e86b69f1b0ca425284a306c53e2e14480b301fa0eb27c4c0a704a91d0e40387429f0f38941228dee9f0b04b420542c186320b027c1c039066a020436e87669f0300e419a4f7f8652019407e83629efb02bc1d54f7b836a06cc1d54f7990361ce20e6c4ad039a3dde3e08f75901e1c2a7b9c17103412eb6361858f07ae16d432fcf530f1d197632f865d09ad03862448bac81bb037400b80e0847f088411f4f71815e0eb278dc2211e353dbe27486030a713db60fb81089ed706a42354f698b2216d27b3c591045209ea7b2c665080e11f23e3c7c90f8d3d8e0b781a09ec3196c0d782f29ebf19ac2cb86b69ebb128433686b69eb7012c1a04f598bca04b414f4f578556044c0a04f558a02015c1a846dd90121b727a8c04101b13d2e2b58bb09e8b19dc1e285769e83171479ec6950b050cc618f83309e77130425d838306bd3cc602080da9e5b0c7c19c4f178a9209ac2ba4e0581ae075c1054dc1866a15dc3f0c7690e571ff43f046cd8b520a32363c6cd0ff217d212bc2570e561b1c3b283388fbb18b40bd82d28eff1dfc40387648ee70664105477189ca00fc19c472d822a0502391c62d02f6111a38fc3250b9a04541ff47178cfa042c406880f0dd51bee3f286fa8e0f07f43d9880f0e2d1b5e32486b68d9301241a044f782ce18540ca8647023f1c1c3e48804823b198423e40e3815a035a04cc22319dd025e04c8015012d01d6195855d01720eb2039c15d0013047c08e820a800f038c075807300ea001c00486c9064e00dc01980e101b602bc38f83410dae13dc636837d0b8a16042a683e307d91c7e01b84ef0daf078c6e546c98dae002227cc4410c5d07ee79d871e801300e401a803700663cb469f8d4d1ab60c9c2778341083e0df46ae8d551a9e137431b84fb0fba3d2a003c0e900ea01cc03880eb01c607ec39186d709f23cc426d80370066036c05680af1b6e38146e080071b6a3c5c6df84fb1e961dc43b986c70d921f5c39687810a4e3d442b680089e2f007c193837d0a260d840578dc1015631b40f48dc704160ee40b88a6a8ef30c9c1be83d9068212f41d64725894a169c1f14723806e00cc36b84f91e6a3722390c225056e3c5a36bc039006e13e46de40098012000c79e419b82de066a003c4db0012000c27e80070e3e1c8436386c90fae1cb43c085271ea215b41ce46d58daa1c92368c7230a571ef43bc44f9806613de0f180e083f707ec074807500e603ac01c8035006e34fc6a686d11a8a1b5c79684f90976136c01a80391a9a00dc69f84f70d8e1f5c6aa86371e8a14ac29486770ad213ec6ab8d4f03ce0df457246d19e5a13f4003871f0e461b1c36887d70ef23d2c7a04f5390361f9a7a6c8070efd3cfe3638770800f001c00084fd04613cee40387d68f1b1fbc3c64e058a92151c7024f39900e1caa0fdc1c31e623cec03a807301d600e401a8037006600240008d3f1a9a0c9c0fd8d5b09de0d041be841f1a9e35546ae84fb069e18dc26e87dd8ef214a436887dc83f700d401c8d4d006e34fc79d807500e603ac0fd84f90daf107c6ae44f989b600d401c8d4d064e00dc69f8033001200041a0837d0836353c6aa8d5709f60d3c31b86771e9907ee01a80391a9a13c46ae84bb1e763ce46a2803700ea01cc07584f70d8e07dc0f881cb1e7e1c4c0fd86d7104513de01a80391a9a0c9c01b8d3f0012000c3b8877f1e96353c035837d06be0f6420d8d511ea6355a0fdc4db03f61f5c7a285290cea19cc27b84f90d513d367a687709ea7151c1dc839c9ea3001c001854904a93d3e0b8820a9e9b1b1c7a2c7d70fea3d123cfc6cd0f3d3d2e00480011e9313ec1a74f478a521f6636487d89e8b14a425985ee9e6b13ac79a47458d9a1d127a1c6c90ee53ce60e180e900ea01cc07580330012001c0008f3909fa08c438f87230d8e1b443eb8779069e03847a0c039006a00cc6a68d4f064e0df41a084d909e214a46ae8f3f8c6e355279ec54707393cee0e18f399e623cb279bc7850e613cb601c803500663cb46a68d591e6b0c9c1c383409e67171c29d4f31806603823c2c6d10f093cbe35f86449e5b35342758d589e57201c38f472f8ffa1cba794c21500f23c9e2568f25821a3c8e3e286ef8fde1bba2c3c17502f200c22c1c587097a160a790c17702e600c278fc16d02d600c278ec0e902153c6e03582409e331d5440d880a850f088414382629e2f04842ed829e9e2b2a042288c2c9d7306cc0da83ae9d633c5475c83c31d613c561de83b71d6934c61b4837706e634c2789c63f031a2a02199c31f06653c467888f13006a34fa789cce91e2300dc01d8cd89e033c446d283c11e013c461e183bf1b41) (ReplayFast.packedGroup 6 0x17fc34b506b840a0672834c16f05a93efe02f823e980b30144e982171f7e2b5c1838b8917be19645f890678d7a123c2b89065a03612b27dfc2170d7a124c25687c10f8a3dd43778fbea0c7142411f4103a052040a830c1b508fd417e2898360a0bb195c235505b8d2210a282bc21120ad41660a781eaa0831aec82c900e9033196440c859104a61f9c7bc8755208209e22dbc1bf0cda11fa2d8c5b70d3616c2826c211095930065f88c010d86416c602904d06222b5a826c211092212b43e08f752099416e3618569091e416480789d2a0b31f043e287f90fda19fc35085b2a0af403c82acf7703a1414e07583d4a0a303ac80a504f8dde042a826c30917122f7c065904b834e0742824c1d11eee12b2823c66108fd41167ba8702a08740e4257504183ee0bd281fd011012540f62c785b4a07712b481cc7c70fe140de3c786e8a06b165413d50338a123eea818c10b205f1bcc2da502d83a240ae08690298dde1c3a813c79f0ed5409632b8468a0471ea421c5021818603746a5501f840a068280ec4ab203719fc80cc7f90f81405e80790159e46042a809c76d0e313c9e10b80c71e4d404602d805d0415401636787189feb139c29c4fbf9712030c7b6cf6d03a13c96792900e9f6f07f43e847f3821216cc379c6f30fe53ebe02080d71f4f007c0474f9f89ca3fd27c9c2291bd93e2e1a984489f1303ac0854f838d7a3e0624984aa9eaf1fb42d94f4985ea3d163af87ca9dcf04b42f282a09c0b19f4270867e9b83011c7024823863e3702410c2212009207e1108fbe839b08440e6481d863e3e0a40dc32b1f1513de22a84f690331aec7c9480f89c23d12406c3bd1dcd20261e18fa6900f00e47d7480386363eda3fec16f1f3d0ce618f83388fdf0c7c7c047c98a963e223dec3211e911ee601f8f5684f30c6c13c4259843a096212ac21d04a90e8619183a086970c841a5435186420d42161c319058508ce10d82328463086c118427b863609ea1cec32307390b1618c82c485e30c5c1784295843e0a5219ac31f06691d8e01f833287fb0c941fe434d86420d321a7c321069d0fee19283fa8db31d8c36c475f8ec61d7a3a0c7630e811bce3b186f283fb1f240fe40598f920162388c7c90e211e563e487948ec31f243dc46f18f921bc2009c76100251b9e3b086e68dc31d8437047478ec21d1a367c7bd0d9d1e863de87a08fdb1fbc3f647938fde1e4a39ec7ef0e791cde3f787368e4f1fbc393474b90061d2a3d4c8030f511df6401877c8ff3203c40647b3901e1eca3c5c80f0f151d5e40787568e6b203c39a47cf90361f3a369c81b0da51ec640d87b08f4b206c3d2478f90361e3a3aac81b0ea91d3640d874c8fcb1f943fc47af8fca1eba3c1c7fd0f051b963fe86e48f5b20243d6471b900e1c6a362c8070d891e6640387988d53207c35447d590461aa23e9c81d0d511f4641086a88f9f206435444b98fa612e23e6c7d109711c763e784b88e371f3425c47198faa12e20fec71b03f91c5638c81fc8db31c740fe46d38e2a07f202cc6d900b1004e36980128d9f1b3c00946cb8d96004a362c6c500251c2e10884ad0f82203c38581a7039e203432c867d0f7e206c3aa82ab05e50bbe18b82ee85e70c5c17942f5862e0bd21cfc323073d0ffe19283fe9fdb088c7f64fe789423f9a08ec4a102393eee1108fba9f53128c7d44fc384463f0a807c2171f213dee1958f7a9efb0cac7be4f858bca3e123b8c31f0ee13cee0308f3a9ec30c5c7b04f7186563dc27aac3211ea93d6e1938f5a8d930c9c3644f6589423d921f1c4a507c5098e111826284cf088c1334265844609921a0c327068111e6250847887630cac1d843ab86560eaa1d4c32b075109061108240847b088411e42438442090a134c22304d10a1e05882868537089414d429f844a0a7a205c32d081508ee110823a86c30ca41b0444b8946112a224c4a30891111e251844685470894151429d844a0a72150c22505410d8e194836286bf0ca41af435b86520d6a1aec32906b90eb619583ac875f0cac1d744438946110a222c4a308891206250848088fb128423e447b894211ea23fc4a108fd3ae61958eb89fc70ca47f14fb584463ed2391c4a30e453d661128f58a01b012479a500b80863ef40ae500989d21842803c7c30e0b200c38250059e360904284838ea00700fc19b50019f360cda7ffc1151f953ff627485391ff7131c3084ff980f233ca3a7c8030e9d3fde031820a9feb17cc7f9c3371fe31db43fd4fef82263f2a7f6c27f0162099a7f5c6fd0ff53fa628885090c993f9e0de811c9fcb017c035838e9fc701ac289836281f303e407a8030866f0c7c19b4fe18992009411f4fdf8c463f760b782d29f8f05c47e34fdb834e073a7ecc2110f96073c389c7630e253f5e2cc859709ad3f560b782ce9fa71f0c400c80310013f4628485389f9f017c021808e9b370ed41e18d9a9f9b1aac34b4fcb863e00fc09f8f9b066d3f261968327084d3f1e251862906ae1122425c8c5110201e44254fc594ea01e44ee4fc38656157426b4fc1803a00940474fbf9f723eea7dec021011d3eee02f82409f73144428686b68527087c1494f678442142411e4f5381d20c642c886c31ece16d439ccf530e713ede074827a9f6b157405c82689f671ae42f5867c9f63137c2944eef8b4a168426b4ed1885a)) (q (ReplayFast.packedGroup 6 0x475619e8045002a0ff467d842b085a47528ebc2ad19e547561b08cf6a3a7011468151d1814604540e483bb08c6050437a8f4d0f320e7c25a83fea39f141c1af51cd8542133413451cb85ee3ed28e4c35d19ed471e1af8cf6a38b00341a851c385ee09a28e0c66108f146fe2a98580a37b17142c051bb8aa20eb28dcc5ef0ad214928dbc6370a4946d613384c5047d46ce2ae83aea3630bdc15051ad8146151c8d651af89f60dc4028834ea35b0ef41ce51ab8dfe04fa225c62d089546a625e84bb07b20d7c8d3c01f075908ae10d822b045a40128d2c11b0ba60ffa3f1c3b50a8e15da042c189010902963f287e280a7086c05280530025468e00c802701b5468600f80daa2e701048b945759e5a1f842ba519f8d2a16128cec0192337009c06c480f8a92203a8ccc463073d465e79f834ea32b13ec2935193822a04fa295c52b0e31464679f918f8eca0cda121c2650486098a8c6c4c50af9462e2e283eca313014404251878c72274a8c2c4cd0c21033e05080cea21746048858a7aa307152c1ce51818856113c78a517f898a0eb2845d08b0ea545f608a85cd07f945ee3cf8776a2f3279c2288996951b10b4546517781e607f28bac5350c95090e262801f048545ce0489171803e03628b7c18d010945b62e383e6a2d70f6403a516980c20d828b3c0a70a960e7a8b2c4f122c701141c48340a2c318dc2f9515f825a1794151515d808a0d028adc7410fa93fae09f8feb0be545662ed829ca2af0284069515586ea0cda8a9c0ad04c545461b884fb00a20d428a7c5d302360ff28a6c18b027d3cd60228f34a297173c2f951499e4644ba8a3c155033d451602f823aa2531154894508f862e19643e745e38bc6423a8a1c6590cfd450627886c8a27f17fc3068eeea12303cc848513d8f3e12e289dd0c50cf143263e38761095a07b4235507f890e195c35e8211219241fa89cc0eb0f561e943c987bf07ae1a6c8975137837e19b423e51358c06193a865c6bd219544ce0d3865905e544c635e84870959426e10b909aa25f085c257512d8c3605a4161512b89260742894c1670c2a10e2893ca210ad62872570cb0105c22b82892d0190d05448e22d8451188544862c785b28e1f1fb43875055a0aa12aa84cc21121313be61718ef8a23f0b8c0b28617058544762078480a227147c7654f0fa2263b2c31d8f0ea22718dc31f8ecca21f443c8894bc3a23a2f0c2448acaa23b121c2498ac4a07b147c81e510f88b2443a88dc44d143144662b58682889705ec2255073842a41ca88bc65720c9445610a8194a227444460f845b14dd4446227845114e9443e22b844d1519443630a86449df3059487d4ed99afe203476c83c31df1442e22d8f14824f04ac093820aa213113c4ff51079dee36941db8ee4a20b15b42b48bc886f714841bd4afd891e12442428afca20728e42b48a34a203100422150ffa1fe123c24989fca1ff2a0c2488a069e033c0477050fd871a14fa87dc6c1042a116c83950c182d2430287cc1af0eaa0bd284cc1a70cb6122417a90bb03a13d5e24a85690d76084483f8f5720c915063e790988a7f14fc25d85409edb083c37887111ed943d606290f4a1ef03ac87ac20f21e741fc878cf2302111fce36182170fe543be0a48153006143b638a8108a1d7085c08586e90dde1b4c3e28181095d43a62008446a05740ac0e550e78ab609a2872c21120fd438e32b867ea1c342ec0e750df8926123c57850dd8086024286dc7930f89436616786270541435e1488f60a1ab0a4417950d3a0323eaa868c1210535433e0bd8448a19b05c422450cb8956432680c867ca18f084c3f950658d7a4192862d019095911ee196832b08f5430e0fc810aa183186c16050bf8f7e12b285ec02102b91e5e36c8796a1771c443ae50b98ad641027abc7c50d423d5a385c4930e1542de0b88f8aa16b0c5c3aa86d305e6057c14782d2a167100439150b18dce1dba367c6cf0e6142be3ec8766a15b010c8088030a157404404750a9a03212aa853c50f06c142961f98426a14705bc0cf50a18f521f0a84fcf2321011ece3d987c0a13b084c03c810aa13703ac08447f38b1e03ac3f947458ad2420a0b1c7a50f7e12ba0b0c16302c20a4c3a286ca836306c40d98030858f082c16382888e2b1bbc38a47918f661e4284cc7e70b65425e0a7819e832f12bc80381968eff1dfc19b50958c4a1ada849c393212316541ea508f8bbe1ada846c59504f1422e3e384aea1131e1438c5087807a034a842c40108fa1aac223508381d216443f9508181d2042283fc49320fb1af42564f698f8a1fb437787bf1ef203a42c88f6910060924085507b834e196417a4f4f89463d3a83cc14d028a00c283bc25305e941d60a781a2a087410c2d95073895e401c0ca501b8d86406c80750719e4612ba82bcf790dd1414e32d839308d5381679082d4980b03cc1eb4c0189262f7a5f8c66d09012f7e10880c3201e415c5e6c7c503ee2e2637781088fbf11341a286198c3605a421d45938cb2069c18b84930d7a08443df87c10eaa3dd43fc82f505e6073c0e8867f0cfa381405085490b9e044c06285750fbe3ce43a1871b04aa0a4c30c85930f9d2b5e2c79052902f011c06c47138e26205a4e9cc0506222fc46028c0115ae0844248830905162e245ef89d3179a032c0d380e920df07448148108a0db) (ReplayFast.packedGroup 6 0xd1c08a8cc90ca244421a3c347064204ec8f586c5042206a41cd8707189631546648081086e02fc8764707886a10b4624870708cd484e0978207033a128453884a314de00fc19b876f0dfe179c20785d9081633440879212a44704bc25184a109061224211813b0bb2043c20552218bb6184290fcf9b02814876020921b80be023a90cc2f7062942fe36990bea42f006406b513da27a0ff28f0c18923c14856301864aa42704ec888860320fe29da906c6910afd431e1c190c6902f078c40b514d822a4532901c041012547ee36e86f6a3d30bdc13251e7824247160239202a34b171414651999e7e4712863c4a3094a1e72838c6e10ef5417e2518f25889e116c5254f158946128431f842d1879331e252918a98f319c42c1482386da0da4657480f842e3c921aec29f060502961ae8cf918da324c1ae83b1192231f463c8c8f1046321420a8c8b191a029420f8c94814b136c31b85cd101e029478a4823991a331c64a803d078a152413580a109b60dcc411833504ae1d943b782ed0f321b9c66b80d318fe12348d28417191531e61d88c7d0a9209ac05084db0836321401e83c3191a0dcc63c45638ac6149263cc8230ce231e27c2d0af1f613c5633b85ee998f0c7c40787e1101132f62e685f2996304840ae4ca7a15e0cda63cc4a1093e070c63acf2d2162034a638d20d0ecd308e20e8c6c8fdf0ddc3f7423189fa013c1248230983f106c642435d9846324c636835d08360d746368c9109b631c420884a1190a322c0f3849f083a19c460f8c950ed632f42e691e898e3106c01e8c84984731b41ae84a103ce47ea60fc4a5066e0d941f443f9a1620cd21ccc6c507f21c6a1aec0bd040632c41ae8c7518e207ac1dd8c7919221acc639864b0c6e32dc653435d9962323c1cc835d183e0eec20a86b30c96308c2518ca71e2a053c65bc48915e1329e2508c3098470eec2508cc908c630c260fccb1192232f46538cd486bb32446638c1f06ba18dc6604c1f8d66192a1aecc911982105465f8f85183e0de41b68c5106ba32da60fc4a30942308c60f91110912053c5734f85894612841be8cb7085a30f42428c2c8f2f1e5c1ea4ccf87ee0d1c36244b581d6085c838810a873332143598cb10c96323c64884b5073232f631c863719490e6601e84df23c61d9c3ec8c9f073112d66488cbd09fa13ec25a4cbd9922335401e84df23c61d9c3ec86b30c960e64653c63f194d327e27e84fb192f128c2528c7b1fc6321a25ac4a3094a325c7f18cbc87330f0401e84df063e128c250905f198e33548f187651e9a12d4210832d1f0a327c10f871b1862128c2528399187212242288af5029e479a25ac4a3094212d42e49199218e333a82fc03d09be478c3b587e520be1082908c1210541417e26f84a30942048c20585c9099a12fc2f786710cee137c6498c8d06e6417a907c4a30942129461e8c39072630b2658ccb118d948363ec85249963323c648841f082e32c463e8c89190a152c1dd84df007a3cb43b28f4d2421335e2ed8121056e0a82658c417083e128c35984a1241a335c9098caf195a32ac6588463101a483a909cc8f063e20243b28f4d1912151c908d1991915335e25186b30942331466b8cd3199a32cc1db8463241f30a42278651186148362a984ed0d224792905c333204e46927dec0191f79482615c815ca40f455c8588338a40b12842528f7ca407078c0ae520180ae14041a751ff88b630e2365c79f0d951ed67e986468ba309ac8ab40538b9e1bfc272831f05561ee408985f50be608340d485d1052a0a4c246846902ca1ed43dd874f0ebe1b6488f805320f547f60308f8c86bb128c252835ca3f71a5424f46c78d8e1daa8fccacf09122fb21aec06106fe0d728fbc3b71e59203e135880ea3eb128c25084a507560ea401391f3899a102a8f8d1ab0edd0ec625084a5017215741d851ef8bb60a828f3c4a523cd47b634d84aca3d703b407886c4a3d31f942f751e7889e2a1a8f2c5c50afd33f625184a119f9478e1e08f2ca3c3280424289fca3bf081c20d819ea11b03cc84651d9894612846148487185d475e25283e8a3ab3e6c09d51d3822a173480251d183ca03728e4c6c3201e471e81c85b481071dbc37080832311431e091840aa0bf14942d4857e99fb0cb47c240838ece1f643b786e10eca3cfc27d91af00a2149c863808299f31284252894b8aa20ea23cec06106b91e1635e86828e5b151c2bac4e30ae917462e8865905290ffe035905e86930dcc26f863f048e14a219fc045009633a48e991d923ae01140258ce9022a173419e8017002a0cfc68083490f421e141ff83fd08c210ac1d78cf919f646b421683cf23910d26022833f1a0213840258ce9022a173419e8033002e005419287fb0be633ec8b08cff0e5a33e41a483fd23aa10b42838cf686930ef42a380a30f461e743cf86ff0f0604fc8d6845d079e252c365871909ea0d248e3472d822a17341d7846107fe1e8c37f845b027d0cfe022804b19d204542e6833f0066005c8e88cf9075e11841ff87a30dfe1cb40e48cfd092e16128bcc45b22f14746022804b19d200cc8e891df19f9458626e9160a3bf0cfc8cf51d9808a012c8ec811519d14766022804b19d247648e951dd8b8a160a8edc27d047d476602284c50b9a00cc8ea87a30dfe33ec67982ad2299466605183bb2331))) (q (q (ReplayFast.packedGroup 6 0x34b2758c13703a535c67588d791ade0ed46b852658ce61f3a08fc195023e1912931c17b05a9498640086409de33b941b48ef0820b3c8c082525f88b648e277dc74d05853ba677d8daf076e3ba2922c12924893b8e7828da307863b8a0eac2f70575074e0e981ed03a944662078722a033124c87290192231497624990e51eee0752385c6bd0e1542be8578330a4b72a5c2288c40a4b3019c12051b1856a46c292bcee705ad49560228090a4a706cc0dd83149cb3390c6ad83b71cb149463609228983315ac2b68c18a49f30d42278c2aa49b06fc18140d181a2396472183b31cd5492e035823ea49315ac2b68b609a63116c4ca4d2d9a6e34c46965247837e06d418a524585f20a82921c21508b6185c0b286c1095e1f0c382874f10023c540c982ab0c894906360821508b612ba8b8c01522e148fe2278a30a47b0ba4582523b855637aa91cca3708a22eea8cdc047233533de22c907286d70dac91c8cf506ce33da91cc36f06ea38da1efc3df00d60d7a91bc0ab03ba037a1b5ccfb1c7a0dac725523585fa09a2919c2e305d62c1a918c457145548be5c58569170148b60f480dca457127406e4f078c723c1a8cdc1e323360572093c127081548a622b87b58f6a12ba913ca0908a22c4206ac6170c8d03460688e3f077238e2068c3b5077e3952001c0d5000603428e7c38500c2473a912c38d012d488e7e984aea4371f142d7c7ed0b5d3bf677e8e39077a353277ec3c3076a3542775c0ad01b536ce7758efd076e36ca7b8cb1516ba15c45b943db87b63dc2909c5cf1f3d483e0b39072a41b01841af42958b9e044c14a51f7822610da8f5c01f04cd065e10a819699871164661472d876a1cb288bc487222d446635d9118a25708448954ccb89c6332a43dc21110f5315e10b8c56987f122461f4163889e058a8f1c4ed2419478601e91f68763137c1d8434989fa0d228edc03d23c51f8e27187e2a2ef0c6c8bb509381e6424a829c1af20a54606135918090130c7c4044807863e201a3e4c21d0f911fbe26f87eea3030284894c54904a944962729154a22311b41d750cf8c5a433a838c5030a0a1ada7fbc50923b5334624c8cd09e2b185c1604cf9895a436c1eb4cd18802331a667d12521c9332e1da8330998f06d423e4cc380fe0b7c88a4cc183fe07aa032c065041532fe7dc824102da3fda64cc5e3054121ee24484aa90f321e443d84d698f718c48c0845b14f525b6228896c85630a441584c678b3e135a62bc0e921e2403a62ac56b0d7616ca629c0eb0b1e0f5a628c0ad04d1313e3568696989712148074c498c16194a61fc1a90c792bde10881ce8dc7085c898463d8422074221bc5cf0525058e360821502c644a21d8c3692005015664b832104061284252851700aa104c21b863d18ca3324052803b025e10640f58cd10392208c57b8cc107620eac67c8c990136334c10e826b078a034c5768ae9199e1b8a57bc46307762bb231ec055082618f457b841919952bde64b842d193e325c02a843706da18f427882070946080c20c841f18da07ac61f8af722c6067462b818913fd30fe63682070946458c0ce8c57031229ea57bcc670076031457b916318ad2bde028818906a241c4040463d992e10dc02a8203090618f4216841f03d629b641189ed89461284625482389461284575848515ed18f6241843700aa104c27882030a2e318c052812f03d604bc0e482070942458c0ce91e118a510de02a84f122c601542788413086e325c20c841f0c7a208c4f68c6d040e12840ce8c53031229b453e91810c0630a62438a8294db015464b8413083210dc20f882309e218f49028cbf0772331c66649ed98da081c25184a122c606744f68c52904713c42098419083e18f46369205085a458c20f8207094612840ce882318a227b60c48a7b090a2a22411c4a30942118c6148a89091e116c61f8603241d18f66369205040e128c25084a51996330c2169163033a315c0c48a7b15120e4c542443780aa104c664841f18da106466884f1086e331c6694437a40a3304231820709420ee48b1819d18aa10dc53e45278f320ff21a3c42d229d015628b8055014a31646418c970a2e01546368417240a323435986511916322478a8463021f10746474055991a149c1a3806d190a325c41184df007e0cdc3b587af0ede1bfc3b28f3f0c7a321401f8c971046137c19b876f0dfe149c216810f086a113c02a410f8276043c5368c8a80ab321464b882309be00fc19b87670fb2327c29286c30a4e0d1c3b28f3f025e31ec2508211189207dc02a87bd07a203ac6278493091227b430189ea989f12b462787bf0f62119a624c21100da04bc62484ad0f7e1f143d886ef0216313c0d486a388d21a8c3694c4f840e12840cf8992989304bc1038483084629b400c819f243518f60978c97193e128c250835108be003402a863d027608446248c4b892212246144c49840e128c25687c50dde042c0cf899094db128c25085d98bb2102a293cc85192e208c26f803f066e1d9c3ec8a6d10de327c292852705d63292536cc85192e208c26f803f066e1d9c3ec8c9f08b61494437c5a90e0f12941f64347868e1c1c0c58189189d1c1e62a8437830e32921a3c12f040e067464b83430a2e0e3c642882309be00fc19b876f0dc21bfc3b284a30d6612842528a6f14e229b443792232426) (ReplayFast.packedGroup 6 0x3612289c51306bd277e4ef807914ed4dde03f807d13094dd63148448a1cf0bfc8735373898a12f429e53718bc60a72870c1a721c241ea9b7c5e10bba1ada9b6c509048117562eb85d50d6d4dae10780c303a14da60a5815701f140d60799034994b329410548038b2a08a440153678c3e187426b53658c42192a9b1c5350ca149a60b3845524d11976297865ca6c31b0c897465d8a6619729afc62102e243347b9819f00864d761c1934ea6b71afc89787c30f8a20043f6864126b31a942da40898c421122043c0890002021a903c3c3240d4d5e28786b68e7303cc39c414da0e214da0a2c14d028a03e410581b320f14d5628e8b2ea6a7088414453519f6a0a222ecc4290bb2108a39cc5910b661ce413d41438b2a42440a1827aa2b70c6c2ca915b04f5463625d918ca5f308940b5816f25f14d3e0308092a69b15641d4534b8a9e15fa987c6bf261d495e0bd90cf0e46492c92b53238a6214b432e5315a11a42440a1c7950e7d015602a8c90827b050c002813ca5ff07dc1ea51558a4216c2312c03722a9100e3128402a51b18949464c058b2a3012892c03922490a663138298a5471994951449b8cc2126a947c625251d498e3169262a497144c92543db8aaa0f6a041c37101050e66192839882c305940b04d99a5fe3662968d31524cd497e9689322a47f398c1238df2a47348e492f923e9beb37d461a4ef58d8212aa770cee11b420edc77a5007842a401a6fac45b14fd32de1238df492db32dc618487fa69625b443f534b88b6113c43c534989ae4a6422888e6a68f35341358e00812b006c0118094a68b0d4c867534380be4cba23ac0b708ea07027f9c4e5007e3fcc2fb5321a63e4c82704ce091cc94d06504845b162d4cf699e8e328a1b143411e503b8d8640ec2d95273a4e6287c2278a18a4e7116c939521b8d86486c256533f8b9e00f47cf533d9bfe09ac6a5533b82aa068a99cce331a0209146fc5337a66e3362704ce0904d6355299bc26b19dd065603f8194a307029c8c153359fce46ea999c2451bf5401602b9004a42735641248d4496b32d642288a14917f215422888be9be3013c0288df099ff00e49094ced9bee33fc676824719e537de999824b048a37da999cded049238c2998c4e309be39ba997c50d047d4cb62868285047d4cae01c8f9ea653173480953278b9e17d2992c21124e94c8e5a9844f16994b4622b92d0a6034c0460b532196a6116c509531f88ae116450f531d9c1a09246f4531b9b8a061c71653199e3e068298bc03f1f3d4c5636191c6a1b7436c84850438d86410a989cbb108b628b2988c75b0e7a4232821c56d20854c3e933851d238d4c360d4848915ed4c2e88f9309a07216c2983c6050c994c16302864ea60728dc22c8ba4a603116c535523188b648c297fc329064e0e3a97ec12d084d3d168728f4520f51d2e874849e85631d2c15850c5a18a19f297dc48f09594be614f84d31e3d41260ff820501763c7a78acf1503ea0bca76dc4970d2d3b660da90589aff085c824480d9afe3b6440683c507823b6a824c0c50922412297bc05704653e0635c845b1f01064e22a812f03254bd62b49142a5e73b1c20e8de2820b041425647b58d82185422787b4a5e304bc15d52ef80820242976c6bd19f1494610b9250a2f305fc8bc52eb803600a406c506d8d5a41b2974c29125514b9e8f78ee7084d253e4a7845910fd496e92d845b089e2a2a972c56920c94b8e6e582ab1c414b862ed829ea5bf101422352ad85d24ab25f2cbe9090e2f9296ed0cf221d4b6e7258cfb06e2398a965c5db259536666cc850b071d4b662268af8989f183462752d78aaa0eb2055c0ab0152082a96ac25b06294b4e2ab8266a1830a4486052d1889a2da2967c0b5041542ee85d82eea59b0cb41938420a5974a6c2134ce186ee3382781c6391e051c4e32b848d03521c4a964c48f090e2fb234fc5eb0d821a7a963c32d226e25da962c55704c94b0e2b5856d17e54b0624881cca547126495152bf845244b295ec6b122e90f7e28583dea577140c29d4713839e1c4c7d952b985a60b440bb823e8807100c22352ad8d724ab295bc1ff02394ab610892aca56b0d4c22152b3890e432a958c54d0afd4abe110822505a14ab624985eb0d3f1a7c25552aba11e1964405867ca55344cc0d390e0a54f15342c04c678b46319a803d00703214a9600e802b01bd4a8e2038cc6a54305544e9529fa1b60f4a94ec32d0652110a94dc225065a179426b529990b6217426b529791ee23ec26b429985323f7294ac2ab1c354a4e22b844d17754a4628e852316294a3e2018fa8a51b100c22152898d7a4a22945c0ff04154a2624784a68d3f1f0c3e088010ff2191434f8fb2a4eb49d42545053878a360a3c8d0530f22424a661c16519854a1e32b81a90cfa1c4c0e752858cb20bc2758c0cb1d614a0e3a782c0a5031af48395045891e08543c2449b893641820c7d045031d1a0e36085710bd6123c341527f8d8212ba93ec027004203fa16bc17b05ad42a610686b90926116c3c2d0a90f0949ee36085eb199f124c66752798d62192a7eccfd9095949de3608b70a4eb3ddc31e527388a22da2938c30505460aea937c309061e0a82936c0cb092249ae108904a9a871b046a152698c2a10ea6a1c2151a85499e36184aea23f1b0c2534d43a23e116c8454d2d9a86)) (q (ReplayFast.packedGroup 6 0xba45974dd5828a067a6e9cab108b627ca6e8ca1508b62d7a68fc50f0c420d8a68dc45b1439346671886371c69345e01f83c1243e0cd268acee70fb9111e0b88621088d1ece0d487b29a27084424484ac9a2315b4248903a8efb1ec40fb846886f7499c3e1877d06f5342610b927e9373400409e47ff8ffe26e44d2807f130126e603e807b14111ffe58589b900f228aa16bc62d05ad1fbe1bb8f850fdd1de602787788f3f3eec0b7808e8f374e747f14779848a45ba3bbd1af0da208c2238c55908e20eba298c53126cd12e605c855d04cd12de238934c87f7171c29f433f8786384c1e284b707f612e419f8db889733d6c20d84eb1d590fee1fd833f078a1ddc25c841b06da3aa23bbc4db1bb210642068ddd1bae37541b680108973136c20f841b082a3abc75480111d4912de1c3836507f60cfc1e284b71bb637646eb84db0972375400884191bb912e619f83c5081a376225bc38706ca0fec1e2841f08363abc7568ea909c2004420a8ea4802310b427d83210c6e173425b8011001a0d443bb8f3f1e861f943eb871d0ac617ba1fdc33f077a0f141fd837d09710fee1fd835f0973374420d8e9687f73a7c20d8dd286bf46a41ec8341002a005c8bf835e867f0ef419f801707f612e43bc834109d63a648d48ea08ef30e1c1be8e9889730f141de833f002e0fec25c83f30ef20d941c4837d1a22454474a4779877a0cfc00b83fb0682385c8d48e14897312e41a093c5081a3a4c8d48e9c897312e4206926a89730df474944b78b9a13ec270842d0c6e0ff43cd87990fb21fd48dc43fb8ef213841fd840d06420cfc1de8e191c36385c08a85cd085a12dc05c83fd19e237f43cf8f35043a152425c84fb1c3d1de61fd840d08320cfc7558ea7096e347c1c4834b803e005c049433f878a0cfc2068e1c867f386470d833f069612f426283bd078a1de46848341002a12dc3ff835f07b23a7c20c8ea2896f062408a8325007601441b784b69a13062408a832500760d941be87ff00a212de2168d09096e12cc1a8877b0dfe1b84009813b017e02023ffce9708323a6a3bcc33f022a0d2c01d83bd0b9a1ffc3bc4d098312045401d8051085a0ff49e187a28ef3385c70a855d1bfa087405087788fff12f4262837d0682385c00a83d906bd1de61928051085a004c3d183fc867f0f141a584bd0ffe103420c8543077a458c68a8d131a3e345c1928115067e157427085cd06821de468483871a22087468d842d09f644f23ffd1631a310d2e1a583c5077a444238fc5c707e10fee1e28e1c86971c7c1de83c5022a0d2c74f83af075a458c23083cf07b2346474b8ea900a20dbc21683fa8697045438f83bd083245ec1b287ff22c60e1c1be8d1f1a2e344c68d8d110b9a0eb427d842d079e0d2c1fe517b88321c7c1a0833f0fff45ec1de8e170ffe38528bdc115077a014470b8e1b075e0eb4216836f08c20f3c1fdd17b07f51c7e1de83c50e3e44429e2ce9f23523a5a888d1111c311c7e19d84eb09e204bc1de83f31c2e0ebc1d691a908c20f3c70f8e1b1c2a386438f836d09f610b41a5c34b0f35444670e91111c2d454601d81891c2a3864028842d22a204543bd93c38dfe1b8409d80c5010149ae1be8e9686973d0c1a547b3842212247c887b308d10bbe0d387bf0f821d547ba926b04d60bba21bc6030d2d08be3a1821b0b9e044c38d86c5045e10da9e0c4c7097e14f284ac4a321294efe2479064a77b178c15153bb885244442134feb8b9a04547f553b9876e0cca0f8c283047d048e2208362821b010c0914107820e07c408653b7890a0e4c9dac4ad0f6611aa5d6c0eb17594bd635d92f4a767098c1328027275547ae11e823b098a47aa9d8d309201d4b3e13180b1259d1c9e3938750a75f188c32853ad88b212ba8e3c5910d86471c9b053ab898a133415092b8a7534ea44e982eb16514ea617282e916bd21d643a887300610a4e08d8292a6871ac49a182d4a16313442618584819b42c4066457d89ce4e942be53a7a20a2f142b88c44a74b131425e8538a747132c2618538a743133c260857ca73f12ec1b0535384464d4a9cec7231e354e6e867924b24c54d1e31182d2a453188c8344efba68e390a3ffc3d9075907be22b86c10a460b8411480d524521ffc0f78efaa733030c40e5005843640129cbc4a5071a45b29cac42d22a14e4e0568f309e2b139c2e1857e8f0b1af43c2471f9b72388c38f8e188e9300fc6dc42af85ba0a4432c85eb1e2a1d241574f158e9a1d5478a42b185621d62035d24b01fa01aa876c4930422432a34ec6c316ba1a7435e8b608d3b1a740af89ad06120c44145821716822c345538b1d034e030c07490eca7231884221538f8b8e19429c6c6070bf6135a82ac21120a94e2e15a87dc837306f40dc538989da15f29c3c66509ae0e8c23f53858a0e45a27c5c6211f1506e60dc8030874f10049469101088a1aac31481ff0b0e135c1d38480a70708042404bf1837e2fc2870c25321c11996332866909ad476e27291daa2f745ec1a653818a9e154423c537f815e3cc23edc7af0fb54df605780daa6f709dc14653798f5e1dda091c12300610a4e2e98292873f151c1cf50a1a4ce428421d414381e6050a92ac6230d6d46ce2b58e328a2702e48d9406b80d6144a6c2c5310a5a135a671c01b0052036a1b8cda91b1e0dc41b48ce324aa) (ReplayFast.packedGroup 6 0x107402c825909a60a94017829f0a9618ec708454b89a60a94017829f1d1620a416e892e84b30a9400e81e7005e057420e84d30a9649bc12c89710bd638d417388c08a974cb47f08fd4835b114443e4059800a0a94269802f0982133c26480590d4606b414f825912de21e431190a3083a193a12cc4d3054a00bc15082fb05ee0bb414f84c104b21a4c308854b064e0ca471b8e031a9e095c7278329190e188c26084cf0afe3e849d7454b8982133c193832d085a38ec6a98e0704ae161472e425989a60a9401782a105ee0bb4922802b064e0074196842702ba4be412c854b085a397a2a5c3291ca109663a4802500560c9c194832b1c6e391c6438e031a9e139405183b70a9647843b28f391e9a09648c18277079e4a2a3a4c4c1099e0c9c196842d1c76354c7038257233e39720d6c1ad0e9120a6194832d1d4e10b474d47f58d2a39644ab47498d46352444f88e90186211a351c059000a0a9424184d30982133c26481e7093212747e485e70d4606b44b8887912d61af48518657125e19f4405875521ae0c1c4a046a389a600bc18382a080b3001415284d3098205fc0e78fc90bce1a4c308845100b1073e017801d220d016600282a50906134c017832b065a016414f82a11d3a2fc44b8896b060e227c09b820d01df1af49434059864e384c0028059113e12644ab896b042a12744b88d490786445a02cc17f054a00bc00e81c3026e05746e782e51181001624183270656016407781e7039e1a041598749000a3a8c6b687f51d1d001607781e70906073c3408749099e13240aa84c109a621e422d82b3064e384c19480050d460d9c6b487f5876e255a002c4e51c3217342f98f9f0fea0014293474981de01640f38483039e1a040aa82b3025e0c9c194832b065a112c8dc87491146214c44b82e31d06359c74283b711391d268dc8e11060a0c3c3a4863b1c451d26440897b128a083495446a3864e0ca41958e8d06ce3a42340c02f003a05749358920839f134c017832b065a06b4159889305422fc40e789248863188c32741cf8e9206a40978837041e24740e787090d021b4c21886a28e930c6c99689008d470ca41968e488d031ec421684350d4506b61948e19085a3852077cfc900b3134c01784c10bce1a4c20e8e170c221d2414f82a105ee24a4196832b17e2249432b82ed237224844148483063a0ca40d6842d08620fdc48c8e271a9e36fc7238e03007a062c05182570a96453443286810dea068c91488151e721b14036822700b203bc12c4919864e0ca471b41ad865a0cac5f88925064e38ec49486570c46120c195832d27b624649b189271f5620547158d531ca6370c3b0818b007a4ee4234876f035a46aa9edd1b91242114c85188649c2f0ad43a4c3271c2638649ed87491b720d9c1958e111a92385c8a68f9b27714f6e1948e149c330cb470c52a584061ada8f2c6930c21441e0f3815c9e67188c1684ee182aa109a471c83100563cc4471491d81d63ccc48e87df1201238e193832b11c622dc77084c1099e4794193832b093a3652770c8e3064e0cac77092a5116e0cb419384210982133c8cf4ee191c600ac193801d065a3b8421180df0982133c193832b116e1a3e3478584916f441c45b8ed7077a360a770c327065610749528d959dc2365476b83bb1b053cce0748836856f0adc73348b7876a22da6cac3b30782365245bc3c31b2920c641884c1064e132419488b71e6634b245bccfb106238b445b84c10992092c7998e62a797109c3498422921316442c788f392121f7c4aa48cd8d56193a418c329064e0e3c28b85c727964cb446688f3238e20c29ecd32d05194bde28092f6a7974f5c1948327071e171c9e58e090056133c9968266a7af00ac00e80daa7ab12143c853d3892e365a9e8c21702114f3e10b90f1a1e212b29d0c5c527414f3617282e911894f2e26084cf0b014f262b5856911c540c635f9030a78f4054256503181d6163c28f9030a78b085c81d53c382ce11448395029a05230fa9cec56b22854d360a78422a5bf134c2608327065a108c96f8420a4eb00bc193801d065a108c210860b02b9387606190f69b3b39b470e82a91c5d365e195832d2381363e062820f06520cac19684911afe365c6ce8d8f24ea1b0435e8393085a25ec4bb897126631884880532d8fbe47b614583ec8f1b439438585928f131e243c6878f0f8a47b41ea530f8f8a1bbc84d52df82b2184293fc457261d49ae194832d243f05c422251b98c424a7289cc60325991f7e2d391b8868b0d143ef844d227146e6194832b01fa0f8a8c2c83700f222c28bfc1b508f545ee84d905721191c9607e8724a2df47bc77381290239454631182d305a2081c0bb932d0d6d443631182d11fd24ae243dc1a704221b04227887b0f861efc3e088010eaa3dd47b081cf054e0aac886513d8ad240ea72ccefd1cb144460b8819ea0cb283422c8b26a0ab289422c8b7ea003115c22d8a449f0b0b54783c50f0c5a45a20f7c61703dd3abe0d3849101964152756c77303d53aae1088ea989123f62752c49304224192750cd51007a38e22a7c50f0c4245a22a6c54d0a9e1ada74fc0ab25153a7631191349d33375c50e4e97897a461274ac12d0e453a4e31092de9c3f1ac43284ddda662390c26d8e408c0317e430084d69bb7398c31c8e669bb33c1c7824dd796e2)))) (q (q (q (ReplayFast.packedGroup 6 0x4f4c4b98005265a244418888fb0612228c4a282110352122432d82531e9212a22c2c21720a23422269c52305c2494223dc20507c50cb61b283f0823700bc002802b099e0c9c00e832b1062238c036832d0fbe099c06d811b1c121a546ca432d800a20c4036802b064e007419580db0236462c45b411b800a20f408d8217202a342202cc48910f500be1968059125225ec017888305d20c72196c059005e134c2608005099e1324196847b11aa217494b92ad111511ee196802b099e4cb4133802f0982007402c84d30c22035c9d08fc10b0a11ec719868110964cda23dc47b279a22c2340ce351c6617ac8c293368b0b2204432885705ce152e2f58e3488f7119c44082e710c9119e17282eb13a50cb626984c100b21844193832d084e079c210402f8056133c9968267005e016426984c10c22053c7e4432984221c4a18ec0051c5906b63ca876107264bfc82e402f8982133c0174059861a130401584cf265a099c017c585000a238c418802b1ea23822002c02f064e0074196800500b249ac21084232412001402c91b906224b7a02cc329063a06b400284d309820c9c196844f00b2228c2108423025e05544e986111b2e25cc986870d0e9e4cb448884d3005e23147f080ed126a05bc93782ce81db0b6495f4059863a06b40768059110e224c996888f1fc248a444b80ef85b23e4a076c329089a0014193832d01da119c21084230bce04bc077895101da001419683270842179c211812f01de12240d48af71eea1f042338211063a00ac00e8f9112f2213c1f280d912c6363c4b440ef891208440774467800a44e2076c31d000a11ec23380ed0d7a180c963831488f7001496640ed88ce180c076446780b206b2076c5e7065206b4002832706560cb4211812f01da2fc423d847908ce335c0d2865509263f7c494894912720a440b4861b11920bcc16c92830eb103b6108832912ee497466780bd0ac203b44ac4467825e179c195832d17e211ec23c8cd7034a19547ef8af70e121c443aa88150cfa24a44a490d512710ca618e81ad000a0c9c195832d113e108421185e7025e055449082110652180c4b884930d7a4a1c4b58bf11282335c9548fdf052224ba194c31d113e06b4108832d000a0c9c2118155025e108426984c112de18443608d9712d606a4754431d835a0014193832d269906b60028327065a10842338451063a49d4301917f110606b424386bd0cae179c26984c1099e13249968861060e19f494c832910d9119e002832d064e10842f384d30982133c264887908b625bc93a860322fe25c44b584870d7a195c996890d060e19f447489410653202c12990f8863b113c2288880800b4f5c002425983fe067a0e7c41d0ca50166193832d0d450016002805901da1304267858100b200142e280ec800b0164002828f090600bc012802b064e0074196844f08a211344af8875129a3f7c496861b039e19c430184971052109c4ac8211025e06a4329853512b61b0c7ec41cf89060c9c19489630d7a073c4ad8535071e0f940368955107a03ac10b93c6839f258c35e828f1fbe24b418c84831212073c4ac849f0cae053c3e78fc91016179c9e48678839f120c193832b065a2fc449e82912556246c2f38ee0823703ac07488f281db0c9c194832d023603b40e783bd04b2360208dc329065a046c3a483b71b3e10b46c84259885a35f20e7c32706520cac196854a81db0f0c1da80ec82370c9c194832d1dbe10b476940ed86520cac1968d8d085a364a02cc1cf237249ac02c802f004a00ac00e80ed10e903c62c7921a81db116c4af4059800a073c12c8329253a1ac4195832d088a08141f181ff0d56120402c831902be49ac8dc8483063a0c9c365820d08b625cc4b283931d4203b43db87930d0103b60d4821f1ed6119c350811b229e1e5c3d180ed01e2004a365c21f063a0c9c195888110fa21dc360821103520e4c6898ea10f7e1ec4369846701da03c408d86cb229d0966194929d0d620cac1968445040a0f8c0ff86ab0902016418c861324d646e4241825910a6220443e88770d8212741c988830cae43243e88595265a218212cc45b04b11fd60f3842684b30ca494e86b106560cb4222820507c607fc35584812372228c4b9896504b20e4c3df878f0d0342449968910839f134c26084cf09921fd40e7896f08b621e4340889f03ce3f2418686108d0325c435c832b065a1a045f8894112ae069c6bf88468d03120c34041cf800a1fd44b8848309a6130426784c9106e21e410a8869039e24847e485e7113a227c24c895712d623a42b89116913b085435e848306560cb409b928712d62fc4385894090d34cb44868327065a0c14186860b1282227c21388e9025e438241bc7f5064e0cb441b86a3124120de1478fdf125e25c435e832b065a0a444a08bf1060e25ac44f81a920fe0aac75547f5864e0cac3fa46818d0225aa414c89d093a258a3a4c32906560cb4779842d1dd91a8e3058ee08d0325c410886c103860c9c19686a3084e04bc0aa87130d011a8e4b886570bce19f440a87c71a25152e76a842d1d9d112e0628c5684b3085424e913112f50166194832d24d646e4225886908b624d2002c327065a00141528059237249ac0e782590d26109a12cc4d309820c9c1968611084d016600282a509a6130402c863104b247947e44259800a) (ReplayFast.packedGroup 6 0x188488882b90c9d14f631084f78c16193a077c48d013203bc468448d8132088446b80950046006c246885d10be23dc175882f011e040e03c8d04812b02640818095061e23f204ac02d0452026427b8095091b135426184d10996235c42e9298812b123404a80990046006c0bf82eb011e211c29a88f689ef040c016822901320894011822100360c3446b882f11120b5c42e885f041e239c42d808f11ee01e442386b90a2e13da246c103005a08a404c82250442235c47782d710ba217c18688e710b623dc9d18889041a0bac35f851f1bee13da04ac02d0452026426184cb0a7a00b41148099091a088404a8cec8a7b14f4429c85f11ad123642e88d6820700b41148099044a088446b82d711ce3f54799885b11ee119c22a8e2c81330264429802d0052088c00d8305061a217406b8103045220e4495889504a6030c6a341038052006c04c802d061a035c1828221044637a46a2825310ad0266429802d04ee08940148221003621d47ea828d013208a4435830701ae03bc41a88910186351204cc02d0046088c00d8915020624ac1298dff112e026417380930a6a24ca081c02d107203a4014801b037e0c1c184893101ae225449b8893041e030c0d4848d00da040c9b540ef805a0884077489d9a8a228c6fc481d89c6207243ac02d04ee4692435c02d045208841118ded1bd20b6443a485390a622740168277004600a400d808f051a170c44980d7060e02641298875107621ac03c82e519e502661108223013237a2449c2212672088c0e88893048a22b66a288a384d637a204cc2231bfe091404c48538046006c047830d060a2274451802d00520884111801b01ae214c0e8889304a609146f448a389a20c3c78a48679146219c172891491470b7c16c8862913f4c7467748978442088c44b489d8442008c00d808f19d9225e6f482471c19224e111933c911f1aac1814333807a0cca446c03d1aad222e29a88878c42194243ec4bf10f91d1635d874489a7185c2694883842a4eb2440c6611db5048e287812286bf0df41af40f9800a09dc01680f890ff08447ec4105842e041243ec4c72595087e35e904482c3087c0b0487b8d7a333a43cc20d1f0121de17492428ae7138c2b94875805a245c12988d0803b1b0c00e486d818a237a434d37b00592196063889a90c306d424c905890bf08941108f3290bb08941108fd490af2264061883a90a720ec46c886b00f20742366c2770d99213e91f8e2c909709146f94847844233b241ec22504420b5c26a84c309a2132c7ea8f3310fd20ce0b880888e23180c329411f8d86163c817909a805b00b408f91ec864f372c1538e20842710cc42141d184461b2a0c7d21319b1047e07e85a726a500b6456871110be00b44818327120a0b7c0e8402d8e22217c112822105ae242c016801b1e660b444878613023e244c188830f111a057447f813705d236ea08fc71110be243c22a81670d721c4442f818f106622b4109807905d6047a388c22504421c447ea89028e23063c19389050052088400d884b107a23fc187830d122622344658711226620cc06b80c3115a211c15f860b1ac91c461938905107a23fc186888d034e0c3c48988cb0eba1c4442788328cf71aec2b5867a909f030c895483d864e20f4482484b915a243c1708847864e24140e8c0290036232c41981d111fe0c3444680d70e07030c6a541d185221c0a0c7c1d111fe063c48985eb121e0c9c482822504423ccc481883d852222b4381c22505b238420c7c18f062222320e8c18f061a22320c7c18f1226074418788fe83a31c0c42f81d1121e070c016801b054a0ba409b815d1b751c0e0e8890f031e244c1938905044a088418788ff1faa240c16e867f852238420e8c5e7031e244c1878327120a070c016801b03a2217c0ae867e83a3063c489830f11fe0c9c4828225044248a448182911c220b64456418f8386089401180290442006c0c781d110be3ccc48188cb115a20cc06b808f05be030c03c8cda8cff08941108f330576240c47f82db052204dc6e741d18ce2179c0e844958d764e720e8c32703860c541128192831f179c112890f0bd623fc0c7885f0327055415d418f831e1254483418f915a083448786b9064e2414112822105d6232c0e8818f12060b5c48582bb02ce064a0c7c327120a243c175822502ca20f4978818e83a319640d387010e061d547ba87f920f60744135867e831f08340c78fda907b01e44194327860e0c244658913111a241c97590b10ae2032c6ad41bf837e0c9a41bc5a1051120c631090cd02e23dcc0cf869f80864d3a17ac45b0d3d09ce0d7865b05ea09cc3adc7370eb520a64d9844f135d1f7e00286030d56197432547a3849237ca3cbca4f0ad629423a4cf0720d11c4e2ce93428ac7086c27e85630e351a3e01f868e8e1b187c28a468fa3aa0cda267c0450125132624f85d889830014333866b1b090cae24b847e864f0894111866d06050c762008446821b084424880c5020900be249867e8057001410280f701f60684086819e804b139419b401d842e420a002c31d000a009400e802b012620c2015d3d9005e14d40028025098200ac26783270992007419593630ca6188c12080db247e22ec45b868f1b291b2e99b8d008d47188c16a46819b66366c76e83bd1b15046e10b8d09018e427a017c11b005e)) (q (ReplayFast.packedGroup 6 0x4bc0528139191e10443598207044e0b546458c5918fe011c0f2812119620a7c0bf81a123be131c64291fd06e60d2464387db1da1043e09c810e905b0acc8f3482785563fba412cc8b232631b22e0c5c10a7d1f4625184a50fa1208e0c58fca8fab0aa464a47d18a0e0d8a3c3c5090a751e0e64f91b68f03072468b4775890e2ab23a0c03f13711cf62168f5486b7128c252850706b51bc62e685cf0de2322a1adc38106b51cee2e783228de333f463f46c78a3a148455846af88a21164610465f8ee200fc8f844d58b1e1b0c56b865f0b6504e609c870709aa120c25184a1191a442c35791d908a21b52357c6af0d66485430185c10d2d1ad61458acc8b4709ac64941398272168a0cec0412342024a09cc483040641640a78483040e128c25084a5033a468c09c83e88c132d842438b5a8b47182426a86b50de22bc464186b509aa0c3c36385a28de31acc89a46098942135424489ed0c121acc89a8c31089e323236acc2914f91b1e1738aa68d6b135425086a98c122bcc2438aec8c1312242498c328bdb4b245f945a389aa12848fc456f899a12fc2c044d58e0e128425284d5075232242e283b9192513562e284d48acf00548d044ff8b9a173c6568cfd1935135635a86af09aa157c27f85670ade33141d98cb28adf0efc1dc8caa8acf012477544ff89fe31a41dd8cc489ff0f141dc8c6089ab12f426284a1094a47d47be83ab09aa005c00f83411f1a0d9427f8567078a317c6358c6309c20e1c648801118c9159e26a848318d20e1c052812f084913fe26a84830406107c0f584ff19a631dc6668c69197610b40e4882289ff120c10181eb078a317c6328c63085a29b226ac4d519660f1462e44d5877e0f04634444b8d62168c2cf84358736193a017c6bb0ad600ba219c04121550e6e30485fd09190cae1958a87089e2a12195c45123fd03ee07b80fb10d90c8e27283bf0cee1b1c19c427984f21a8483b42d78ae2085c9df4219818643ca0e8c6210c9d008e6fe826b1c41006e1358e72802721a404a88a90026008c26182230036171c2e283e511720d046718093116a3bec0e8837506ee3b8a109d059029e09620dfc6c30b6904e61c485d88267124422540d788021112069cf7526d5004e009813301a6085c06b8889113206fc18488a1114a445c2b8889a81af085c01680d70272030c84086e90dd61bbc3c78f750f8a4394109893f128e250c84883910432124449d42198cc218f40d2832a842706fc1848974827323640df88ea81af085c01680e9063606a4244813911b223944138309060a165447e88d121ca1af488b865725da41fc3df88ef1d56151c3e785ed01ad04e610b802d018640a4840413381a6004c016831b105a20fc412883b042203cc2ca81bf109206a4244882f06120c14426883521ca1af488b865725da41fc3df88ef1d5615bc2b387cf01af17a406b839b027204cc27f900481a7034c009802d105a20fc4178211034e094c98a908d07221cfc39d87c70f2a45dc3ab8c0520ee1a6432a865b095a12bc4248483086a11e4200884281a7004c06980951179034e06981ab812a22a2069c02d04a645ec0618864802700b418383110026213447e894712ce094c8bd80c712c1004e186830704260c1c0e18013012a22ca009c2170cb2004c472906712a5004e32c86bd005a0c6c11282210b2a004c39f87d1211a094c06988e705ae235c40188a881a7135426184d10996185430d8853252d004e01685950cb21af410b80e906361f1c37887950dc644bc256909b1f124244602848f006a01441b7801301a610cc3ea87410da9034e7aa835109fe456a009c323014600b410c877b0eea1b9c009878301a606ac8b3931120ed084e016831b044a088441f882f107620d42ca86bd0cb2094c846873f0e761cf43e387950eae1aa4602928520ee0a440f68839095e0b5c10946d58f0200b48488c05211a40d48b387870daa025497b4781a1223014846903510060dbc8b387870f021b847a1918908a23d52486c587033901960348064921714cc297848c92131b0c8264907818a3db2482c48f1f21240e42e81ea920306c40f542b18562435a234c46907330e648c748ff81f600c247dc487169d23de20090e9092e4ada479c061099d23be0d48211276904fe10b901680030004006813e8a5714ac1a748e98d7615a487148e38422344246fc48f2279021601b80848a17142c9ab4005800a3752300c0050c0114c6002853091ab00149c648cb800a4e1a332c0050cc90e9e00283a6837300140dc48c9800a4da20d8c00503611976002865c918b001499148c1800a4d9a0a2c005028922ee0028e04916300146c248a3800a4c6244bc005269122560029048912700146334891800a44fa43ac00520f121b600290ee90d70014777485d800a42b242dc0051fad215e0028f8e908f00147904587800a3c7a26bc0050b0d00c60028030891b001426b41ad8916163c2b486bb0cae06b440a867888df3c944e941038bc211bc20540ef800a1b5c2ad938c81af0894110923a81330ef41e18e7c812b025404c80230442006c246882f01ae23dc423885b011e0b7c08140d7813220bc077830d111200a400d80d7091a025411082e110da3582423c099105e03bc016830d1112083c18288d9034e0c3c47e80e9091a0c6c42388e702d21b4c3df90e4908f) (ReplayFast.packedGroup 6 0x3a7a36fc0371d59153601b854c800b00dc00246dd806e4b3a36bc03727791ade01b8c98829b00dc0a64145806e0512055c03701551ace01b936e8bab00dc2ea46a9806e40fa2f9c03724a9178e01b8772894b00dc65f44a3806e41c2250c0370bc50f4601b885c858f00dc16343b1806e40421adc0371b810d3601b8fb8865700dc40f420b806e215a104c0370dad081e01b8f5e801300dc0044203806e1ada09cc0370415049e01b936f024d045e460864e8223386c15f8df2821f00dc0eb8072820b00dc2ab80ee81e32bf435440a5822207140a04037806e0d948eb40558bb646c201bc0f1022e00dc0878209040e080c8eb8383071a32e46488c9f09be041466480a51ffe0ec43b287671e561f641958055194a091c7d882e325ed029609c8c8f18e602948e88c64820b475c01b80f1071a32441c18cb9022e01b40878139191e103c2088cfd19aa31cc64e83b1020a173c3b293170e863be48fb432b822e04bc19790a4820b045c09c8c8f081e33f466a86db193903c608280f083cb171c87e4105a72e00da078c10501e2045c1b38139191e32441ad81e5082231b41d887670fb204e4647922b065507961ad8117020a03c4216832f0272323c06e81e5069a109a1adc10501e210b409c8c8f06b631b4052841118c50d6e08b810506ce03c4216834d1922043c64a8637107d0d3609c8c8f081e322a195c117007e137c64f810f0272323c2508707093e16a40e1852508aa26e2082cc87218e00da078c10501e2322425284a106560eac00f8017011e00da195c10501e20cac1a68207033e045c1b3810f09460d6c0aa8be2869b05fc648834d18da02942f9863f07a117ce651920518b50f4608792a0869b045c26f8c9f06ce043c1d88fcb23321d92195c11706ce00dc08784a30d66193c328838d0c162f8a082c10f09461acc2528bf509ee128c252810f17ea081c8a3832a81e3045c1b384a307a203c41a6910b020a043c2518bea869b045c1b383d101e2043c251834d020a2faa1a6c10f09460d345f54527871a19421a6c0370d66182c912864a820b081c8a340f1822e043c10384a309420edc1da839318362fdc0828c3d01e2451c54440f1894612840878bf702721acc10a860b0c9645d428b80f11875041625184a1006e01b409c86c1020a278a08bc34d022d13fe1b6863709ba10b40088c2c869b00dc252838907d104661828264822f32bc08b810f0d6604641a684570c9e274a1a6c11906ca045c10384a30d66193c8a3910e8233045c25186b302320d34327910e86ef131c25f853a869b045c65a834d0c7632821a6c117021e081c359864f228e274a08cc037071a0462195c4a3094a0caa08ccc91022e32d426e863709fe043c2f987f70fb221bc3c14117822e04e46478207083a067a08bc119069a32842518117221e0d6c6488055048e49ca1adc38d006d045e305834d0272323c2078cad006e043c25186b3094a417c4e98651239e32a42168a4b08b20e3441340378272323c01b8c6d083a00dc6368c4d191a1bec641810f0272323c64a86f10c76106c9958c84806f313464686fb0272323c0978117006e103c67e8835192900de6268c83191a063408b83771922321401b812f0df6043c6458825022a3ffc1ad86f50962210c2934117989a00dc64686fb190606340878139191e1b7c645914d0dea1bdc79f87990dba1eb43bc81170832325241fc6f1262d0dde0878139191e321426f83771ffe322c2078cfd192a1b6c63f483983523aaa41acc7f18da32140c486da905f12fc29c4827821e128c3edc45117c51f5622789d28df712941b2837922da324236fc139081a323a36dc4e5104d0d6e08787790db61b7c79f86fb0e7a45341ad8c6e8fa33a5c8f1434d8272106464741198272323c20c8cae822f311c2e68139192e210c0288ed107fa0d340408635022e04640758217217d1c264c8844f132d043e0878c828b47005485e410f991a04e46478709081e043c2d18843094a091c1228c911916313421691cf190d043e38485e70b460b9409c8c8f040e128c250810f033e1a4c5448a8f0cae1af433e88150f8e1b8c4c8410f821e1c262d182e705b2081c25186b3094212943ea882f025e193c41f87d1187230f46048af905aa4c3411387091ef21d5481a8f61179e304414583091776279c6208c0118851f4641788350fa2010c15285a305ce04e46478c8d107e32c420d84110faa322c642884310721f6a421cc8b085a325a41fc13903ce323a3e8c5a3189a091464b8139191e20bc2088c8b05ce0b9410384a30d66323432781a11519168e3e8882f0272323c64a85a3192e104464584a30d663234327842d0c762da241ac7d518fd1f462d18139191e103c10384a3106a04bc0cf8c8d1916325c0c587d0906b04e46118c8e8fa310b450c45a38d66081c11382d50b4604e4647882f0d26103c1528c8d191631b40c582a718fe176c14f80210832321441f84e90fa248846438631106920fe2d186b3040e32340cf84a30ca249ca41dc26b240d20be64a82ad18d9168e359810f191a193c3598207044e0b540878139191e10444178c8b192a18ec58b85a31072307a2d1c10f0faa31fc15290d105ee31f4090829f099a479c1848c591e2a168a41cc207094a05fc0d091cf190e20d61b3873d26f23b42417c10f0faa0a943edcc910c7e))) (q (q (ReplayFast.packedGroup 6 0x2bde57b9238905f131c4174c9b8e4a0fb2363c6c715fe148c5574c9995622dd47a28b46992f2bbc28f8af098e3137c63847c98f923cdc8b34c7198e20cda1d9cc97076638fc1dd8d4c87670ecc1db8d56992f354471c83c11ca9246e5c18451144902161ba808480230db400848e9a58648ba27cc50f09f10dee22c837a814b00ec052448b891623a241dc03d107521f6266887c909b08447c1459f8b3e2132479c37f11e515ee1c2938482eb0e2448d412382ea3a4a034c069024515e62bd85790026123264ac5110405014e3a380528ac7136c2b1401189ba0042649c6bf2079324636185b2991f119c6eb4c8d8c5a495a645c7dd046e4a6a644c0171f4d321e5d8844f17552bf60098afc990b0aec8af8426990702c405a85e298ff0b6c59b47899102125c20b8478878f1e241e344818902103423f4c7d87520eac262894f803e08fa45dd2af117521c64a7845b08ae21c25facbf5150121be437813892a3116403f8d24886b25445b0435d8a5a14c421a41bb804e06ec1ae4c7796522d8459b8b41055e2d7a0a3c147033d2bf642d8afc98e731cc66f83b519cd31ce1e183b71a65040e081842898df1af489d4a7b889a116453d4833906605c48e781a098db282458b8d43160d251e4a3820298d702dc1d54c69904e08fa633c6610405319651c848f14591e8e67d87a31cc52e7e5cf844d08b228c20a8c151028e00c25cfca2b08a22e7a631cf731131318642b92451fa9317e2ed885a98bb3e1c6904c5ba4963e1262ccb7b206a2eda627d2312605311e6278c4698af0d3411e4c4d8faa2e0a623d06d10b5081e26284cd0c5e081a621c4990755211e51684511755165e2cc8596866707fc05d8846819b00f40668332955b12142488aac90df06e443740f381e6456a620c6bd203930f65b58451144124761d8891c98773dcc92f4c139826113c60b4c3389be30ca61cc03f1a7d2bde0ba8af686af4a34246862906ad1fd63fa849e92b3091c6f745bb8b7615e44ac4c33a15e1492544ca89114530c62c380310012067a456d33d0d9609144569338985314048094c2593a6116c5234c2389e20d0260fc24b183339bc6ac826b1c19305613189290db92d365098451169930465988a2105d22dd2604ce63049633ea602c1710c5d040e081842683f746540fd92f682fb18840be4bf59506298c1578a54815702ac40b493992723f725f1c205033d2f3e05a9234977726cc03d8b52969f3ed42404afd8abe123257cc4a30a752bde202844491fb23f42be46678cd6199c4854a8d89ce160247ec8fd1fe92a2602381a28c8f1afc323414d89d21a240a64a85815e0f8a0e9cf7703a51ace2ea86b3084d29b61d98ef6824f049c10149ed8d62193a4f1ce950fb925261018207129125de3558976924b249436e49b99de23c124bdc69109da25e62a6857e92d3156c4b449778abe24e2336c66d249925d60209237086525ce27e84fb1cf125c64ab85f292df02ac06f45978b2e235495e496b93520b6c4bf4929803e24a2378c1dd01561bc400a80da92d30bfc13242f5842a0bd24b3c881075d25967f18d150e45258e6d186391b4d25860618ad4806f00dc1b0495f802a48dc413495b904e08ea346c68d040525662bd868b1272080a4abc6ab05f60b4a4aace351c220aac6dd49538c464c1a4a8caa71e8a2d024a6c34d04812526333848c928f4254314848c928b124c567410d83ee04324a1cdc5252a399a1b3c3671c6e0db4720436786e60d9c726435786ae14524a0c50b1efd24fe6d0863f1b5119363268ceb031634e249ecf0f1bb124ee6b986371aed24e63158627091924de13b802d04b60bf42c381388e1345e43844935837211fa2d2c277005a16942d088d524f124ce2ac82029263401c441425d84ba0c52497c39b057524b62ae8fb507360752495ce631c7a0da47254929804e05f2493cd55031634fa492c2fd027124863458202888301a4220468f9b4633846c140838106201a326c18d030e3792312c6ab0c99077e0ef8138810b0624312868f0ede00343708084923b05f409c491b89de457248cc3e307d9245e2778580922b012406d4913836204e2488c121006114de8f7829d02e614da487c587033d240e80089d291fb1a2c25148ef855a399a29bc6a305aa141429b48eb91d6377c2068de091d7106c20a8eba89af135c222411791aa045a473c0b70166178a472c44d08a2284a46cc4a1053d219643289b691af11dc33748d18cca11fa45ec6610381049e33281269173352c71781c91b7522ce70d82a71b8922966a78e4f04d6380a450ce0b1aae09ac7354899a5262e942278b9e836f06ec0db80309087193c30e829e8883110485341d7808e03660cc80ab108603640eb83b090df02dc1d74869a1b64392432cb7d09a62dfa42ec4512085215e0b7813886f7085403f837a90a7051c0a880f8909b0e8c334938307c5212617b8ee69087004c055804710ea036241fc0f9051120d613e84b8904f019c0318138904b1394801481f855647da039c04300e51fde05a81388f5b188c3264783983230542b88c248ef313b434885c31e2a4d2c95882092749019603287738ee606340c48dba8ee733cc0c58ce880cb4c6c67d4037806e0192383c037215510ce01b84328a1700dc28546fb806e240a077c03701dd1bd601b937080e700dc03946f1806e) (ReplayFast.packedGroup 6 0x1dcc11b8e2f0d5e33b41b784511f5a387c3288ca90c42168c20b8cc70c06306a357c36f046e16ec2bfc5c71c5a13a429d857f1b061abc539856b0c0629da357c7730d5e2d562838b51882e4e42357c451183a15ac30186ae8aff15fc5a8860323662d52260ce2d110e2e7a1b7c23706de0dc668a8e2c86df38b41b78cf2846f16ec1b882370f0e28f45f284c114560b945bf4be599da3eb49d7828b18ad13062dd8371046e28f43c3801309d214b42608a4513922f4403c8c5f1a6a19944628be4947b28f46d14d978b8e34da51ec787147a33b470f8fad069a17cc78d823d1a5a09f42e284f10d92382251ec5c70f0d08de1b88da9147a08dc82a82e5145528f69d78d9717a108de6d485bb06e2004c274864909822f4411b87da898313a416c82e514a614dc2968c5f0bae130433288c5091a29845388a77020a0a2c2438a3d04a6382a29bc4e925760ddc29d8d8314e60824284856b1e6629dc33185369b530dc438f8d6d9b2e4ebc32886211ad9365e9d786511b2718846b3478799f6092c1228e631be613a43c34d8389d2192495d853b04061424342933886e316ec2f38d8300260dc44d58b0b164e284c10b82db166a4ebc2748d8f0a5a317c46288fb91f62d5262fc4e90412317c8a848fb8caa199447d90ca9b1f13a428b85e725760ddc29d8b510412142432a8f331b1a14dc3318b5486e3360c1b88d81941a36044d343719b0616ec6cb8e1f1f5a35946d386510be618845078a191b1e25fc10b86bd095e1f0c3d48619068634b427886c90682285400a848f018e0dc262acd9318a9369e9d78d8112d5365e6c18d971b471ffc67d4d978b76004c6c18d9712fe085c32484e90a2e17ec3018a210d7a12bc3e286ef0fda366c50e852d1162216c077854d1c120a2c05e90811415366e2b585b09b2f13a400985fb1b2e216c95d4d978b8e082432a86030bf60b6c6cb8d811369365e274853b0a12145c2f390ed1b1a2cec5578f33060e14da6cac6031661364e350867a9b1f180c5104d8d8ad619ec7ca85b09b0716ec83280131b062d34509862105b6194459a84e9046d360e4ef845912fe28243018a21089a286432484e90b8e14ec50e8507217244047cb42378bf6048c9cd87dd24c608dc43591ef129214ea2bfc4ed193a180c2bf49df88b211344438a188b7716ec4ef8e2c82f34e6c11d924b047a05e49ba49df93be16ec2e08cf31a763f141fd8d189a7733cc1b78d1599e60de471845c1a64238b22ddc9df00d634542dd84671ae6274c522852326ee170469b45bb80d62d4c2dd89d3134e283403d8d3b0c72171447e8d368b77004c5a98caf00d633ec5dd897f143e0b746848a0f0f821fe46c18ccf0b7630426c1ca1f0a7e287428e8e629a2b277c0358d1508ce35cc4e98985148a148c03e83fb1a6d35ce23382e719f629d46b4c07d132d34564ef806b1b06277c657806b19f62eec4bf8a1f1a121f047ba87f9199e304434b83110cc227cc50d80c3187d333e3418a1497770ba45dd4caf995e119c51b82e714492d4e6678b528807323c2b58e6480d7443c99089031a2a119c16c82e714ba4b743ee817b0e46498c035840310920f7c92282c693bf35a4716865313da35cc6b488cd0d2e194c6c68e3519e638bc719867713be0dbe2e3836e9b1b362c0e88b4c9b17116422681d11431361622681d114950dbe1ba836f1c4a389c2758d778a0e14ea6b4c65313da35cc6b488cd0d2e35dc6c18e6519f64ddc7338e610cee2fa26c1c9a7164e28346c0c07b19f535de46686971ad239946bb82e519f6399c7308677133201f453b4d779cca23bc46689ed1aca193c2f986211aee35f650982db166935de4b58d77144215c450a4d7785b601ec59f8b390d7a059c4984d738b8635426b4c9ed119a35a4832864f0be618845e88d6d9ada11345254d6d88a60b7c5ea4d6993da233432785f30c42359c5a6911b08a60b6c59c4d6785ca0b64529844d14ad35962f98d431ac3358417282d9144d358650482db160d357e03f8cfa9097212c67d4d539aa60b6c8934d53967615ac59f4d51993a139c2bf853b0a0a24826a1ca25160a34e616f8b7c97a32f4452282df164d34ce09482a09a4b49247b84d1791d22e1a68ad10f2642240c9cd8cb588ce0b9c65a4d1191b23d6409084249a0b171c3294c21890e2a4260dcc21090e306a67ec38b084d29065439035148133be2628fbb106d205e0f0813881bf037c40b81e9085133a634484a299c7194c20993909253037c494896e83bb077409c49778d6225da670c4bb1ff5337e4e98c9f13a62c8c1718a0c99ab48cc16f8b9299a30b7c606492ba2021aac668436786ce24aa669d3a91429327e1758c9e999f2c9c1748a12974b2c2c5d2851f17451a16276854d0d0a15fa666c45117713326228887b13e5331643d8aaa939b261422889cc97f3293c2288bf8926715344994cbf8aaa0ea23edc7db148932ee2138429277611b48f94cb9a5c204a6094812502712f9e4e98cb9164e147c5f34cb98a464d5265ac2d914b932ce23382db167932be58b923d141124ce30193888aab15544994cad8cc6080a655c451165932a62f9894c994b286450890c1141d328e09092fc99432e0458682e51459327e1708a428c9725ec325433f9abe0cfc73b4471a5ae11c4101462b8c563efa64ec4c5097a14ea61cc03d1871)) (q (ReplayFast.packedGroup 6 0x4ec46008d290906121c568855120c22fda1b7c9cd00f2030c06e8cda86433c6c92c808884bb0e04867423780d608dc127c53517c908de035822d046e33cc04a828d049e387c7d68ced1c624ebc44386510baa09f46548f1b1bfe00847f28e27043a104c14f84f1064213ec7158e1111824e5421685d30a863d0c545851b0e39093e29786490a6602542fd8603022e21ac4bc8555020a0824719933d1c52199c332831503d238bc1dc86d4846f08b403588cd13da194c2998cf31c6a025414685f30406230411b8dbb0556384446c8387194508de71a89ed119a080c31085430be618c41b28237083610447128e2b09ca44942e6876b0fca1ebc2f78ed10ce2389c4a08f1b03ce09741444237919a27b42f9865306de37b465485a303b2209a116c06b046e23344f686530a2e14cc67987731c6a060c03c80950be6080c30986211182150c228884113ae2114127822d06de106c2088e2506e238aa1b7c36f1c69093e127872705850dc6272932922490dbe6888e110b9e0bbe10d838707023894713831f09ca30a4892423780d61dcc11b8e1f1f5a33b4654841f1fc908de67980790ee601ac22886490a660e0420b82372722279211bc603082e25e49c891b313d101ae035837100d608dc5048b0b08b2368a11bc06b046e41545128b7f12a228f416f88cd13da17cc5be4237846e01ac1778e2d147a10c46b042ef846e01ac51582e51c5908de0358b9f0c424e3c0358b9f0c4208dc3278607081e13049c88d7719d901ae11b848305de01ac990836f13a62c9c50686c1042a12ac3e286ef0876283459393210a7e2f9c69b807b134d0dbe177806b264208dc241836f19f62eec50f897f0d8244bc3e087c50ff21bbc6678c11062227cc061932503ee4f421b7c2ef0b8201ae1b782ef00d6240c4e98e2d10b6148c1ff93771b2d0ffe4e989030a7e376a035c2ef00d635cc716406b85de0ffc0358d3a87ff0bbc1b7885b07fe29d429685c71a3114b653a885b0a7e34621ffc2ef10b633cc22d8fc487bf1dcc676841109810dbe177823709060dbc99083ff13a62c9c50682151c5a3bd41ef87c50dde10ee4d3828b00f63c7458d43ff85de0dbc99083ff11b638b21efd32107bd0ffe990885b1c590dbe177823706de216c1ff89030f0e171c36443ff88ce216c17382d914ba0ffc6b48cfa87ff4464887436f85de08dc716910f10e2103c2608ced0a7e4dcc9e0900909d216f4343894685df08dc29b86530a2e0ffc177906506de171c597436f89064c2c2b68b2885df0ffc29b86530a2e27b4466852d06de08dc2418d8b11de186442a82030be6184c3108a0f143205a4177853112fe085c1a284a9142e1f0c3df87c10f521d547ba843b08720d0c1f9859f1436435c98688b594221f6e18389f285df283c50e911f2616354c1848311142227cc14882ee8c3314dc1b7852d07fe362c67d89ed119a01ec2f9896a87ff14dc329852d046e0ffc30c8d5f0b8e145c2418a4f26161abe2b68a468c3311646c243ff8a6e27b4466852d06de08dc30c88ef19f637141228411083637cc1ff836a8c33080c2f98d928a6f14b41b7871f0d5e14dc1b7852d0e3e1abc11b84830fb6369c9d78651141e188450c897f042e12a43e187a90c320d0c20c8d2c8fb7277c357cd6d147914de8328d8087ff13041ff452d86de14dc9d786230a5a193a29bcbd11afa0b641728a528a5b1abc1b782370bce13a429b88b5164e284c16d8215166a363c2968c5f0d0e23ea29bc5e70d5e0dbc11b84830f0e14dc0098a4517a2317c10a86550d0e432c5f446af86de1abc46689ed0c9e17cc3108bd11ace2d32357c36f046e1abc29b8b4d14260b6c88c8b348a6f0dbc29b82368d5f2f4488c87da8a6f004c2f3848305b20b94529898b0a6e085c62f86550d0e29dc2ddc6bd21890dbe1b78e2c8aff1884101436f9a760dbc5a686210c9e0dbc5a686210afe19421b7c36f0ca616ec2e380950ca63274539864f1182139c719856d14d516ee1b78cf300f21144327862113b50dbe11b857f19da10740328a60846f08dc1b78371989e32bc716436f846e16ec1b786af06e201ac36483df051624c458d89d3141a269c08d93a8926316ec11b836f06e21abc03586c911b70f7c14588db143e25fc505811b1429236e5dd8cfa87bf179c1ef89d3141a2f9c59786c1042a220c93f87c30d4a49821efc5e711b624c42f382e9191e32cc3169263219e278c3ee821507be47bc93387c10f8a1fe43f68c55195a304246dc8db1263287c50e851d26b625fa46dc2e9191e2da410a86c302ce499c3e087c50ff21fb462a8c1106222ac409b8bbb12611b2667687870516492c69684f10b7e171436485d51c12184434483090406090c16686dc86e31abc1b783708d5f08dc357885b96a6119c53a82e714891abe2dd823706de38b48879321120633b426084170802019453a8a7105ce38bc2428a6a89831c8c78d8443088a144492c436f87f608de11b86af098216ec1b786af11b608dc2748a6f0a5a1ffc69385fb0c06216c5d38209090e19945d04a6f8b7613a41b786af145608dc29d8e2d173e2d5403246af846e38b4357836f14de221c5a64a6f8d5e16ec676836f046e306c530ca451f5a387c32885d50be632a41a6862114a608f478d802114de09f471392e1085a38447158291081619b45304c1b8b76) (ReplayFast.packedGroup 6 0x19244bc88bf187a23542b581051a524cf40c4919b1bc5060e053806b0a6a145c03388cd13da193c2f986210306283450e822114420c44116c9f3142a1244484856d261108866cd87eb0fe21d3c3e38ca521ca1f6a0c1c64f0c42019c655806b0c9e019c31080a70a6a145c0c1831116b211445b38aab0ada12442d8870f1d61060e4f688cd0be633cc0c1806b0c9e019c3108613014e14d428b8c3d08a22d9c59c8d9b0fd61fc43a787c7058243941488aab04170c1c5a140a780d6019c5828a09042a029c6b086230c9e082c30186230c9e179c29a8b15115214cc28b8b19044208248a885db10d62c0c8e389a4844322a429785330caa19949598b1284170ffc91340a7814e38b20b9c5691619029e0338a09042a01ac29a8b15160a489c310913502462c6412e8b070c9e179c9708173041216240534173915214bc29986670cca2c2458982910562062468740a791be2c32033c06b00ce029c3298e1f1f5a38b46768d65275e3c6c1c78be5129a05cc14640a780ce01ac28b85330a6a14bc0538e2d1096088411a936d1ece496400f802100c60a1413e88d9045a1924104820b0d0a08dc7328e090f2e0d6c459422d80ce01ac0538e2d109608d49b68f67050a09f40318f1b044214d429988cd0c9e2304116831122e238242a88918845b14d428b8237045a2614527879726124d82116c535045908de17282df138a2f5c5ec93612072366a11ac067014e01ac716884b044214bc29a85330c46193c1468235050a09f41418ca90416175433386851cca382467d919b1a66371498d8e1b054e1e5a053c0a706e2019c7164101944a01e44db40a780d614bc29a853300ce188c9578e2d0c9e029c2fc85bd0415029e31185330a6a25e473285e70a2e029c51c8981146a085c8e38a23046e08248a885db10d5029e1728d1680cf01ac03380a70ca6387c7d68d6519da040478d838f19c6211c3018be50b0638cc8818451199a15a45de4101a75e029e03380a702020dc66b08d391449040605381010bce01ac29a853300ce217c1ff891b0bf6180c1728370814f019c03580a7020213442978321035614d4146852f11aa041441b820507020222268c6490bce14bc29a85330a2e17ec301889712f213442aa81050a6228d45138a391302085c7a98237144621ac10445318a6a145c2288ccd171e2ef44de80791ea6342c6948d230ad21f241c3848720fe348441d880e814f040432485e700d614bc29a853300ce217c1ff85fb0c06235408285430aaa029c1b8ca391302085c11b836f8b7a082211bc535146a14bc29986550cca28cc24390d32261029e299853512f20d9422889bd00f2342c6948d23051a029c1c3827704aa3484398876d19950406035852f0a6a14cc03388cd13da193c6b285f30c3a188448d88970a8633cc0808311108e08dc51a8a27146227d410884911f221f0c3a790c1061228a2127c6f504520a4473a41018a6a08dc51a8a27147228c44c081011c6a17a41774101842e44b40808752846f114403c89bc82031f1c4828a2c80cf01ac127806700d604043298fad275e194430f8ced1e36253411e838f02e7007c13e8603122a160c093cc1f0d95040611b86030202019c03585330a5e08dc324812702e6293c28b897914a21e5c99c832106e105ce16f836f17ae0c84301897917b215ac99c4127820208dc324806b0a66217c1ff8bf9024e1b0c2fd860312f229443cb9339044e05cc104889310d6292439c8a3a82e7217c29785330caa1994526848720362732093c2370c06019c0c6810100d608dc1ff8bf910be19242998979024e1ab48a885db1216155c365882d00c9049e1ff885f0a5e14cc1048665022e041436580bd139a11444078bf7090e2fea080c2370c9201ac297853300ce0b64172810110ce180c52d897914be15ac99c8f1b1ece0c841418e4f050a295c093842d1cb9040603382e5046e1924035852f0a66217c08085f90cba18042f9886b22a20c24937853102e61a8a080c85f00d614cc08086ad22a2176c2dec86b05190406324806b0a66217c2f3852f04121954333866502022a6454886bd090e19f440a87c70dc62652080c06b0a6625e4080856d0ad62a0a080c5171a0216c46c687e70fd229a454a89990e6a06bc10b8275020242d2298d06300424eaa11bc51700ce23344f6864f0be6188411b8bf906de14c418889f90422291c2b684910a6f4c247c8453197f2145c528879706e30dc44e6436f85be11445ea42378be60b641728a5b045a0c444fd898717be124452a422d85b217cc1728a5b0a2e297c2b589872762123c52a406780d6093c1b78603046e08b4527836f00d629442988e1f1f5a4ebc67688871952273452182271496018c0338fe5042e3004896841313f21d4c40b8cc70f8e44c45264531846e08b43cb836f00d614cc324852f12f24ce429883ff064114c63cb864912f2294443185fb022e041499e828d139a257c43582171952445c3328a4c8a5b300c2b88bee87ff14cc41e926327361f744f18723191647bc2d0866704110dbe11b806b0ca6145c29a864f0c422fe41b783ff062227e4810898488771d4c3a887c70fda403c2d884830ac21a5a1ffca510f2e26141b8d3b1091e291a1b7c6530a6a193c3108bf9119a14bc299851708a2247c08b837117f60c441b78ad086e311442b589cd00f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10046108e2e844301640538e2d044233cc03c8d30844301646798079014e019c4f740a780ce0164053846704420c441738a05132e2f7c2488a808443019c02c80a708ce0b9c54d89972172123c54040a780b238b405380670442147c71882b1062223f4719856d131a037438189fc85630164110851f1c6238b405380670afa38cc8d9856d1505088671680a700ce08841888309140a299c0d386c3132e35fc54042219536160c8d940a788b6029a077c35307d9029e053831100b233cc03c806701de38cc2b689e081df23f46768cf300f245e44d183df098238bc200848913d5029e22d80670b0638cc8d99105186d016603380a705623a6402c80ef06222a8450689d30d820c241628b2481df283474c8c1113a603bc550856b042a0c1c59286591882123c9d440ef8ad60854360849310f242a462087c50c721a842d7405980ce0ac411a80a700d60b0450f82f1062227cc077836f143208841538e1b06121a4c02c8a1086df4e6c31692630fba278c8f78663050a080a110c2211b89016602c916f143508864f98365082e17fc20e841f044233ec72d8e611c7a386c24484910072482a110c12124dd03be188823501de23bc1108e6685e330442b585eb1cce1f4473242c18562019c05382c106221b0c17840ef8fba1c8c2f280ee85e30ba45588309168e0b1675793a884430aa46e28e1b06120882160cc110b06100a158c0a71c59088690885a3196220bc250833d1b31029e033806b24e608b40538235268a433c85981110686088450f8a1712fe18fc5d640a780ce49cc03580a7268a433c859834302221b0c1108a17143625fc2c7821701d633e42438489144208de18889f284431b0c10a845b16c62db44d9858f01d633e4243848916ea087e1888ab0814f029c0338111043e0c442ff822113e637442488bdf12fd08860338111045a116c55881371ba215b42488f9d25e5087e0338111014e088411692730fa2087c50f8a21141e15ac1578a11060e49ec4f9421f88b62dd42b58ecb1a5206246f1841d082e107c76384c11d6a123c73d84fd0fdd029e1108067045a04440538311046e116c50789f30612284414882b1043e3c3a158c0670d2a15bc6e8829d09223a1a11bca1f156208546e884911f223ddc75840a78b06029a110c067045a49cc035822104ba08d611a8a1f05ba283a11ac2e9196508b64e9845b141908860338182843f15b46e8420b99d23dba0c1c8fd1ba204442b68e328223346c5b840ef8fba278c93740a781de116c50e8a210bd6029a077cb7123662dd2053c56b1d99019e0538e1f1f5a03bc0338d651c5904169d78f1a80cf03bc053865300ce04145948a0d1b2a15c4088410580d6029c08293630c4603bc32985e700ce38b4301896b042e060c5108a150ae2123c3c2418385b62cfc59b8571043d041607780a700ce04145978a0d0ca636542b581118bce087c5944105814e194c301810501de029c03393af046d041607780a70ca6019c30185831a4a3b0a077c0a700ce03bc5068451110e2cb2077c067014e03bc443922681df019c03580a70ca6180c077888b187a179c082897f1432085c50a90670ae20882082c06700d6029c329860301de222c61e85e7042a11445ac90670ae219641058cc481df019c05386530c0603bc30386530c06179c9d788870ca2354c45f8183187a286430988c1143a283c35d8169063233241838a110cb20a4440c85410cf6282c2c788111016285c3a7875501fa0b14178822704a220da077c0a70ca6179c70f8067275e221c61e858301de28745078a190ad6332418386f514220a4474440ef814e194c44380670b0630f49d7845116ce15ac0778d290312378c3908417083e3a2475e8eb5229e409c40340ef8b063b2a053c06700d614d4053810501de2cbc361811106222a841848b251d5e2ca2088cb2f166215ac11a40ef845a0414053806b00ce0444301806b00ce029c082822d0222179c29a851705621924299853512f214bc16092af06de03bc7048cfb23364c6a1b7c649255e14cc29a89790d5a45442ed890b0aae38244168d250c990b066a98e64822314d446689ed0be608dc18883090dea250c2d1936d02222cec5518b330d863abc59b42379aa608d62c18e64845b0414716412385024b4a082c105014e01ac29785350a66019c11688af141a2cbc228818d165a188408b81230c9e44d4266854d07fe2cc41908b23053e15ac68e82bf1a0d08b608280a700d614d428b8067046a0c4430188cd13da193c2f98621030608b450e4235820a029c03585350a66145c03382350bce19244bc823705632874510856b1b1a21ec32c88b4846f14d40c6845105620ffc11b8b668563354c6804237831a30f42b58d00846b23344f6864f0be6188461e8183143a366c3f887e90f8e1fe487289f3060e284450a848f0929060e16d845116710416053806b0a6a14cc03381830c9204145978603046a2cc2082c1830c0601ac29a8067020a28740c18649014e14cc510823592f246ca110ccc90cb20c1c50841058306180c22881830c92029c035852f0a6a14cc03389790442230c5b388d50246041499e91c500c908860c1864900d614cc29a89790bce029c297806704420ffc11a88c7167e17ec679818906de231c29785330cce19945a482b116dd08d62b58d290312378c1c08b508443) (ReplayFast.packedGroup 6 0x36ec15282bb119a27b40ea8e3509c23fac71582378be6457a035c049046e01ac06e423791fa18c401a8049054a3c443bc89ed1c6a35441b282371c4a00943b587e518f2019a11bc8fd0ef227b41c38d5083cf433c1904035806a00bc6768049043e01dc116933c80d70c4c2c14035845a012415982b900d623f429f836500b200bc152933d043e4ce46a58cf31c6a38446f680350b9e013c0428c5d07860c8c40e8e2f01860bbc0f38565140501ae035822d83c60372035c07700d6012415c82b30c62016401782a5267a087c99c8d4b19e638d470880350b9e056c1b283871f3e31720adcd3b14e615ac53b405980b201dc71980491892116c03593a702b5087e13e830512d2090c962828704060b34492405980b21dca0c4c5f301bf04a4151405980920ae401780df009201dc0358ff908b6021402c89f10ad627ba0adcdf50ad630da06fc0490c16037c0c4806b00ee116c22c802f00921e0c02c40df831201ac03b802f0092116c02c815b0a5e14cc228821f01be0c143278fb50c4235c4615856b185d037e05680de843f27b4466933d012a037c057855f022d0626466838709d62be20c1c30504c5050e348858282230c3c2c14087a4b615b48854085870e14fa03bc06b0b050166694807f00ee0162035c30f0091019e2fb84b10be1016676682a51d6a3e7c2e782b31d1100be0248059264249cc088802f00d63744033856d0922238c06589090b1e16443e08a170306282a035c059005e287c0358111263e01241528a210ad637442c1848f1e1e179c80c89f302b2021431f93b11a7a379c04391fb027902167878ecb1a523b1c6f185190832021475a402f80b2044493993210092116c10f8b75005e15ac6e885830312050c326421fa4e64c846e8818906262ac20c4c56d0922238c06589090b1e16443e08b63163e060e3c583530e4a0e441e5402f842a116c02c811100922dd42b58dd10b06241446f8d290f821a840c487f91bc600bc0a1c159156101ae02c804900d60c3c28b8111144215ac6e8848f276225fa035c51700b20444024845b042a01ac0c6818b11fa37442b68ceb0b6205643f88ab10f8e12447c8406b80b2060a033c31313e501660248c490092016447280670a7a2862033c4590a7a2d3202cc51700920e040338059143a28542b693b10922123c4f9831314410166228805908a2050c2b693b1090a1244247806b0c424c148808b6e82872d6431093052202492430493b080cf019c024406b987a0c4c5554067936225fc4d6856d042a11442d889af0fe218843e39305120a26d202cc53d16cd01260338049195e38b4033804900b201ac91c934105820f9498980d1043e28bc676822709821004519839302860a2c511421f842e116c03c8bb701d633b414582270216415c62c40d19382116c4c0404980b20344024822d1c5a087c173828b130a291c08d8a3a845b0124068805900ce01ac50f86c112fe085c1f284af142a0b1450b404980b2019c024821f051608b41738c9f273611ba116d273045a4e6c11a421f80ce034402c806b143e265c1f2821e84430a2c51f404980ce0164068806b07ca08842e3823719da0c2c2df85c51a3238cc15880c71a960dbc024841901b638bc05783b91c510dbe1c78e250f363c6c7f1843f076a25947ae8cbf1c510ac668c8c7b09821004209840f14fa0e3c71784891e361b5415889fc86171c244c684c1080234644c9840f090a38ba178c93b1af508de116897f1ba2285c10b86c1018e426c37586ef0ff21f1434184ad1442124411b4221943e265c10fca81150e031c84d86e91ef2171c676828b044e2902068c05900ce01ac068822108ce08541f293a9043e0ba44d38b2b24820b16063930e843f26cc5b180c721361bbc3e284a92512124410f8c10844338b4068c05900ce0b1422d82c105e20164033806b044233b46798065098201e420a838f06a610fc2e283df080232fc06889e085e3019c02c89b3042a49cc03583e51ba22d8c06380eb02121ba43c7828b163e45ec849909104a62db41c88b4708022fc2162c46724e608b411a828b27350b062e38058844349cc7fc8708814f35c4989405980ce01646578e2d00b2029c51a8a0900ce28dc28f8caf1c62019c02c9239014e28d45048a370a3e2894657898104423f4426084e709d20fcc2008a33058228e4989848523921a8418887b313e90b0651b85eb1d9a15a4989422180b2029c5048067195e01ac1c38c5d044223f418893392626037412e4221944a28dc6578ffd0a9628e2053c06700b232bc716806700b232bc053845b044109761e18d4a8443019c02c8caf1ff22702053c2c1162d016603380a713a601641108a4f0a3e01ac1628cdf04ba0bc42378e6285e34d148678a4906862eb44c2425d949e09744258fd109ce1abc732425d99be097423742c580ce029c4e980590442293c28f82c51d8233b423784c108022934523856d090a3b2c79e8ec4858b38b403380a7044201642378985058a23f44c28a4f148e15b40638d7906220372162c9d3149e147c2be879714a24ce49d884c1090e100452642c188b638b2110c05900ce119c7168067014e116c4e940a780b2019c053822108ce0b9c54b42b186162592110c06700b2029c716925b04420ac454b8e2d1a620c448108a0285632a5c54c85eb1c6a3ff467684c1081e)) (q (ReplayFast.packedGroup 6 0x56a042c04f000203541138e2d0702433c0428c6c81ab013c28b800100b2498c58b8a09160e1b0410a923324460352027c0010092013c5cf853d189d013e1c3804e82b70a34327839b050e20da027c0010092056c027853d173d013e0ad85c7000206ac024804f048a0004024860b03a2489c99c860b13da23342f982a3146a211c162c569061e28e2151c2df08a22e3a027c15b000201241c082a3009e14f491342a38b8e00040d58049048b087c0f1c60b13da233429785331952045c2f980210abe0fb41d1804c809f0d94000804926723174271804f1a960f0c01e833519e637b471387651be2140479f83510856211a0adc5c7000214fc91c934102b60e04867808482b7000491c842b0b8e14fc1b2934100920e0457b90cf02b61304200804c82b74ce462e84e319e637b4713803923223d52042ccd5146e0b845134059909638b2000c049010a044402481e3043e0004704804903c60164305815a83c70124000808503c50166024808502220162121d1bf254e0a220c6c0cb018e266a02cc0010092016408c80850319040e2f3935a80b3021447e80850002012402c8e090206078e716884b031b0c3c6928e64810f169c0434085809202142e38c4883130b8c59b408580020124042821f00b217147044119981238b2042c0010092021402c828b061a04640c485c50b7e38244b4830504061b7422092da83131e8c4d58aa50186355208cc28b0b864dcc08c8e08810f03f4144408580b20214000804905160c342e283e51c1201d44b48305061e1b740ff8481093e03c473040858b8e00040248e2d10960e3c2e2804f1c1209448b588b7061a0c14187843480ef0b7c6034001810a01dc0008049010e49cc6768059043e090a043c08500ee000402c818d010e13040c485c5024e4c8420a81e31ba1062613e939b005d021e00085c500ee02146768049048a05640c6841f2642106c20a805900020f940c4932107ca374419e833b002609442df837d06ae135c221825f04c23f34043845b193109160428ced00ee06349908dd10002078e00983e50ee625fc50b8217018e03ac19e833b065e0df41d38a1b090a0e4c1e3418d80b2021403b8001009206340f1824505661f72122c08500ee091400041e38092000403b808500b20634151939b050616740bd862d03c610a434688170e950a8e02c8049000201dc042818d048b00bc78d838f2642090e2e28126809b0c3c0264127824e4cf20c6cced26420e3c1a985c5048605641228189a67a1b2c0c68188848b374403a8e5884871dcc1868189861e06220f1d38b009106264bf89f31442387450b410384fa3fdc00f8182810f25fc5058a17018e45ea042c5c7000102061c783e506c501de024860b1a0a0002026c305061a013201ac63b0c7e39c2017c27d23d50006000802f006a33b2035c2030a1618ba026c04d003e07044134035809200bc01a8001061a0c3c10f858301ba049a026c2411f322532000c035005e012403b804d000213a429c85070a0a3f4441793a5056a4ce4168806b061e0c142b684a30cde4404885400180b20002035c06b08b60b7c605406b952e0b8452d4001809200bc01a8077009a14fc9d28001060a01ac41788ad05763fb45e78265025204e414082a30596498c1018387020501ae1b282b3115a0e1c042863b2666340a000c049006a01dc02680591fa213ac29f8365054a087c77d86cb031a006c31d9125152e01ac3b7876b05661bfc37087e50852019c241856b2172372c0008080809b0134024860b119a27b404382bb061a0c142f981890dae02a490b418989420622043c2b3119a27b40438f3303c6011c32786211251021e4af8ca8809b01dc0178049009a27b428184e9056a17f404382230aae1232043c5030d6222b414292b91ecd013603b8035005e01240438243193a0914111804d0c0a360c1cd87830a0e0daa026c049005e00d403b80870486091464e8377119a087c16282b305ee47a40268269004e03e40c442c5805e00d499c8631009202141b5916b1dfa074453d4245993a18c41528efb0d9622b41ba818d012a14245398a6b0a760e6c72c856d003646a41f38e4f224a4cac1e780510eca12cc8cb4243809200bc01a8077010e0d94297824304460914104855b073509161118631010a0acc496821f2672019477e8a7f0ad60c3c5414085854a087c04282451f0e37ac67f8dfa848718c430586cb1df60d94152801b224a4cac3b284b31e7e0e044528051069e08de1e783ec80d7006c77d932b0b9e008c035401b9aba006c707408789d60e1c64e853b1eb6182c1a085090576005c8e188ac810300e4040408599ea3364681933f19e101ae6ae8d4d19fe352201ac03500b30124027c30d01b900d601a8049005e33b410f8077267900d6035803500b200bc02482a5010a08dc29f8365009e4ce462e84e3010e0ad46dd8fef1c21021e017806b009e4ce411b8085006a01241828c8524c6021a027c035046e3f4427480850486013a160c56b1535090e9168428846f021401a80490c160aec46689ed060a08dc213415b919a27b4186917119510216806804f80d600d402c802f00920a9499e821f2672352c6798dbb1bda013c0428c5d09c60f0c1ba93990e8102160178095006a3c4402c8049010a090c30285fd02b60ac648582878aae156c10442438c62) (ReplayFast.packedGroup 6 0x56c49040598096160c005404b8b8a002e000907500960a34044800b0ca6180c00080890016387c80f8fa31ec63eb42528289012a068a005c04b001600040d1812f00b22c5c58a8a9d0d822c342488f5710fe2c640d38309161101660328001034205b47b98f630346012c80f800b025e004c146806b061e0374704933d0092072c440818f15622dc402c8b6c83971a24448894d051101ae025800b03a6012c032808900160374704933d0c7e34947374065800206840af8f731ec6012c80f800b03463e8c0328b17160e2c4422786170d822a74097828d134a342441c87c316261ea421c83f3012a0c243308b4e80cb00047b98f630096022480f800b00ca068a034c62f01a90196128812f051a0a041f68095061e0c247da872500d201945588b3d1366274c5a382170186069c14890bb03950196032811880d31a242ea806a80cb04bc032806883a72ac45b889b318022dd208ccddb1c5902560aa8153126e0c52034c44f041501963308788809700040d1814f0096166c044800103463e8c04a80650ca63eb42f9872106060ae4301831480cb02540348065001600040d1812f1876382458b89a5153a2c3468480c50922074a04ac04b000201a42cd901f051603540d084b908820f8a034c3e50097012c04480010ca2188430f8653034606840b6806907d10206130831480d3107c040404b8002068c0a78065001600047b18f73043e16fc02581e318763822025c00b011201940008f631ee606840d180131f4601a41c7832f009622541c88095134a2c3c54e8b0d042e03ac0628491078d0256009804b112a382404a855502310256355809480d305b4009806906c6131408cc1550231087e14585bf07d200040d08969040601a40d18f731ec60194044800b025e3e8c1c7841f02aa105420d847d1f9a03c410f8b19162e2a7458283291625087e7308095883e04bc0aa8415083611f47e6809501e223ac75b8ec91d8a13fc76340d182e2433c9ba8240811303442e380890002407c009828d1ec606840b6936d106e0a244f6850311a9082e5b38aab00b22d92068c5c707e200042e381a101120a3413e822301a2068a0f1cb07162226945858345161d06ee355861d15f901360aa814f009a21b20d5cb17160e0b74582418f889e0b7459c40898b8e02240b1c28d02b7169c1f64089811200047b181a102da4db42e3901f05120a3208cc153112a0ea47ae8c67062903564b482028113171c00081a3034205b4146853f07024e8c044886c812b20a4024809516be0b7459b4095818e03c46ab40498faa2cb2005c04900023e8c7b1800b1f5a129467640598d8620e2005c00b0e3d012604a8059001600047d18f63034205b402480d5005e3c6c4ad9259050a144408c89212319046608c8c63024e2a24057872507dd0356676805987f6002e0008f63034205b4005811926da0162005c001034205b400580d51c3e3eb46548cec81a314bc29980d081ab002c00081a102da3d8c9b68535051a14cc29780950342068c068c16d040a045c43685a10173097c144400b800206840b68f731ec6068c0058155029e313402780b9009233b441092590676106c262858101ba38cc7178c87078a352a05cc3870002068c7b9800b02aa3d8c626804f034205b49b681ab10da171c47e933918ba01946a588090eca3ce41468277070246046ff80898172326a032c0010346053c06e404f85ce0b645c9400b801600040d18f63034205b402480951f4633b401788211e3649644ad804b098a228c48b8127015e326a024c28b047633b2005c5c700160e0400088fd034205b47b1936d03460a34417814f0092013c1f680dd11021c9428988ac809f02540d0816d034621b40a782051ec64b5414486ad009b06ec18a404984163ff2005d33b000301240058c49009a013c005800101122c5458b8065161614743ff8d3680cb0344000804f162a01344d293610f861ea450492330f7e1e3c06a90cf162249a40b1800b05c60124731863907da0f3c67d82a5235e1dec3a382931c360adc03241118b4e1c94077c0fd26a103561a1926918a62c441a98b0e81a301347164089809a002c08c404d801601246248001009248e4005934119da13042008405009e313c044804d06fa433a044c0ef071d013e024800b1892013a042c593109901460749014809f0124186828b009e002c00081191412269410a8b1716062a7407489a524822c343e280c51711013e005804918920004005931301a24d0491c804905160c340bc80dd031e0314564845b13e9002e00580490b860442005c71f0092013c10f800b0a6a00040d581e2809f002c299852f0a6a00040d5804f0a2e012402c8a09162a08541c092670f8a1fb40df85890b1e16445878b030e4a03f4144815b0c3a3f0a005c08506ca013c28b80010092022410f85c71fa2136406a8b17114e22ac5048b11162a49043608163042a059c30a87c30f8a428440087ed0c8206fc2e6858f0b1a162c2c887cd0a561cbc005805104aa343206ac04f0b8e035471641e797620bac51640d59cca000402480d505d6270403c8cfa81ab28d41628a2c8113000402785170092016450482150b8e4e9458a838124ce1f143f68305037e16242c78591161e2c0c3928fb510350216042852f01120e040f340898092188400081ab0a5e14d41c08089040a))) (q (q (ReplayFast.packedGroup 6 0xdee10a8a9d067e0eec9338abd0f861c146618ab906f60d0c1ea90cf15850eee1dd8ac90d820cfc10a84af0f8a1bbc54e82eb133a01e4861907287ab2a7417586c1067e483c03c899c87770cfc54e811f11121f7c2f98ab902ca0b7c3888535158e0004361806d20e50cfe08f888908b6114422c8ac915862af43ef857e832b059c2298194853b3c7455a411f823e07be2df829d07d5047e444811f158e07bc2cb8ac8823f16a408f81ef853a2b040f7899c823f2b2414e8ac1133a03ac56386c30b120cfc1eb85170b6a047c3f8879507aa0eec55f43d78b4a0a3219fca9d0d86267410b85891f2247247b485170b4a2ad214ec59b0b4e0a320f7c217053a3e2419f81ef13e90cfe0768abe853b03ac2c486b10dd21bbc3c787c507ae34249208343089e27d48668ac283df01e454e40ed88f22b1c076862b159503b623c8ac7061e156c2418485158a07bc14580ec83df156c2428ac508f22b1c4ce82170d8242cc561844f0c3212ba076cab5156e267410b8a9d0d8218c455c830b03de08a414e8ac3089e422c076429d95722adc06e928f08023f1c89b857915760a74148833e88f3267410b8a9d0a3e17fc565830f0ab62adc241848505ce2b143da86611586100485988f7226e11f423c84c115721ac41008fb51ea60a2455a455b8d82267410b84ad0f8a1fb454e855b068a2b1c30cc7c50dde267410b86188ab715841878ab705ce1b044ce8217095a1f143f687bf0eaa0c243148abb158e147c649855b0b6a1ed456085e70d4a2b0c9288881157a2b149a290d7157118a636086288c571b04247899d0c53085c25687c50dde18661458ab501d2042c302c06d000117fe2b4848f208226722fec6c324ed048e873812287f300f41fc90868bf315448f145f785ca44522f2cf010bca414c77245f18be2124c2448b6b08022dba2f8caab156610040b945ef9e46041a2f6c097000117961e083bf1b490a5615582948bc30064010809281ff016c07f40599a4a01621dbc3b71cfd177636085dc8a8315045c045dd8d862f122e1c3b91dad0d069cf83408b834e9c61b856b186908ce27e8232887f10fc28785dd0c5d152e17b8404828f05ac0a3450b859e18ac7ee43618a160d8223bcc730a9502de05b84772549028e051839e8b5715242d545bda67a3064123889c88ef11dc1d745af9faa41a42ef8c608b5713842bb87e10ee114f629e8b048acb16ac24785648b5725145f94593877e29b22afc2ad230d01962af8ba5252201920f7cab5153a2af456481ef157111ce2398c6a8afb161c436819e8aeb1e7490686291f5115ce31f8f0289bb136c73784e11ce1136e26e84db1ce515962488ad88abf2c5c9488b0a886b10d44b6455b8f861f1440087ed26b2190a2abc5ab24c9154e13f893687f70fec4e9454b9a5e34ac1de8cdc8a832ec45168877171914f65848b19160e0abc58b453b961a2c0c5848b0f0f222c4a1bcc32906f2251a086c10d1afd14e67df83132289140686f8501186d14c6045890c8a57196432b8c0e8a431ae433c45158bda4b242428bfe8a1b123c2488ab28a0b44245024503847a14347cc8c948a03437c2488b0089ff320c4364205840a214c0cf411791821944297811685eb0ba417a40b981ea02e2276c48310190896112891080a700fc029422f855608ba274c20f20dd135e02e879e89a3085442e44b18b16163438d41d383a612ba091c1230405052e0ab814b006103be2d380ee894b031458641d3842a074a240c0c3170111d6063899e88831104717446f890a2a52221c08d011600c2220ce250782352a1c0c38107c510d6248848515f510667648ebf0c6e3b12202c1290535100e03c907287ff06cc05d43ef87de47e21fdc44f17d50fbe242849115a50f9e02f84ce86fb0df41f843df9562113c555436b9e361c941b543c78922267a1dad24503d50df61be8918875307641d843798bc2110a1bbc45708b22a021bac6a120750dc65ba849315610dbe360864486d7492c11d850d00c60f8a1b1c6c10d7a1b0c62240f781ee23fa1abc1290dad0d4699a894a83b7076c09c43458a3e16c219cc08707d904ae0958474866b031408343338da24bda194c6ab0d62251a191c0871e361c92190c55107ba21ba185c23d069a198c185431389761314263921112710c2e11e823b12b60d3400f802111790bbe5c08bb105d228b2168c1d91f490b2e4d989a905ba269a162c63b0c7e36c210cc21704310ade36092230d8219020d5c0b10fed013e0d5804f13a60b845be42a382421ada0c4cb5f03122852149c4c5234d0a1e347828719ca0dcc66e428786ea0de46c342558c1e1a5a0ddc61f037506360c68aa7018626b2122c0a9150908d61e182348397072c19c4243891e31ba11ac03d0ae9087e1028332841723240f540898112082c1e083c31d8d082e6bc83bf1ae9079e9d48cd3148e0b9c54041e38a2a25220e9c217042225f2035c06b196a337a0e5c7e10ae5063e0f38b0c82e7124c3ba415b8d2a416a04aca8f089e2a6a044ceb51d660f146b7406b846a337a032c5211789016658a8173163101365d88b0d05c22e32025c2e114a9002e1a68c68800300040d0816d1ec6002c04481a30026012c3298e1f1f5a1a4427685d5040601342a988c08097012c02c8001051a06840b68f6300161a2c4a68f73203e15bc12184bb0c5e) (ReplayFast.packedGroup 6 0x193e1c580008c9b0d3411f464984fe098a120c2c90a22090401086d68c133c8c9b045c385024b122ddc199000116e634482028b271a4c660453180ba4372295c8270481133e063807a828717140a143f98b724a9a012c4e5004a3e7c3b384b31e8d0ca6194910086e7171430442658b26170c772407780ee07a61c6871e819b0e341f8407786e601dc2c2845304ba0efc0f4824e80ef01dc183830d019a3cc413185bd17020b641738b8d24522ec2066c28d06960f941b2809b06e601dc18684531bba0c1c0e1923f019a072c1fc85450de205bc0b883fb05b20b9c60341cb84ca035436e84c5099a05bc60240cd851a01dc186834b06ca0c44929809b06e6114c6ee8585060e16a40e193630ca63eb430e861f0bce133c8a982650162168436f8543007a120c24c80cd0396085c29585ba899f0d2c1b2809b03860fe42a2937f0c0e2bf21fcc0bd0b7a0fe21d8c08d011621d4487407786e6322403b8307061a3cc413185bd194101de798825c809701dc175804a80ef01dc5404373871223cc8ae84cf097a016c1d88eb906e514b6474852d170d076e71283c31c65005600a801f0a6105b60098015003e05b40ed890e84bb097422946458c3a193a321c0411511047e0b88913023e3dca320c38d0001185e1018661197d17d62b5903a8be734fc1358db688c738a471584631c5d16862a28d4a88a7114c720425d84ba15141e185859cde091c6fc45459ab2091c6a2425d84ba38ca17cc9a115e2161457442d187120002158c2230561002e251862305f20b44005913506290b460b78fdf0d5a1514851400ba45217cc1a682851f7e0b4400542f982de48a47ef82f912ae04e41a680628a8b25c415144a382de451a1f5cbf5148d0f560d58c30800b05bc002437786ee4c021b9c3e903de0f8a1a4c27d12d207c40054119806a0462161c34906e6329a117c4a30ca107f61f583e5237507161599244828300fc18f85cf02260f0c1ea88090cbe050433a86730eca1dac10681c50e861f9440f82952296059483d86170eb21d743ab874f03fa1f4c161809d0a8a08ba265c3630959131e22a86da887715448de43d589c217d47f88808868312445d7429985d6444a06ad2c501a9077e26382990481075e15a91ee821f075c08741599cae0ee47348e57077a48b46ac407f8712077c206921f068201fa087c38921ba45cc0ac810e805300a41ea41f1840210ea031c06303e102e62d080b88627132c189433386664802317c1f71afd18ae0a791108c5301e486190fa8c332e4c2278b8e855f113c59c8b6b055e2d0a252c18d00f612944d2460981de46fa2ffc253213116d6129889e837f042c37981be8b4b181c29986528b2f45249e843e182a243720eac2bb03aa457a1bfcf6511950d06009804500c20d041bf83e102e23d3c0d8896e8aff017c04941dfa5de45cc02d805d03bd038603d849101c105de0bb82ce88df1b54247846e85c715fc5108b3f05c62dd22bfc57f19a22a6a2bfc2eb05c2297a2bcc03d18e9050601f81411f363cb22bac5752146004c0cf81a31c3e194c7d6808d0b0e0a34328832b0c3e02e446a4575802615d40cf81a3011a161c29790a324b214cc14685fb07a915d60d18be30a5e14cc85190330026022c0468c310c9e18741ea828c8ab70e2426744e789f631c2261c4850c11123680f80b101fd11e6390884288a72564712443b83fe24921f5c551122d0f5e152921885ff188c9d982ff05ee45421eac48d10d602e2076c6b10d56005400c80ec87773eb470f8ca8876b277422789da84b7009c00b825b107d087e10f897705a90dfe030837f01210dee0e180dc821f016c00a810f07610cfe1ec838e8643004c00c802123462402166c3b523460a820cacc51179e07aa095c6250d2d01f64db8b7f00fa2c1208fc043033d03be07785c507e103be2e291a523ba0fb408f8725061203bc8d285c523ba0fb42d384e7124213bc7f284bb04820b3408f838f0e4a03f40ca84c3061204e4190812b00864f2a08fc11f00010a7610780c32055093e7178cb71cd100d601a8d18832b17141888582828b010c0a2808e82fb085c78e41458332051208fc38307e103b62f9817c80ff15d490f407b823e01ec4fa80ed1592093c55b899d153a065489a86031d3a0c2435586210ca62ae403f8abb1586145c16c8ac7087643020cac07b13ea267410b811f01da2b24127860515961af418a8195158e0a2c55a80e902161bbc3e284ad09062f0c89b8f5d0b6e102431184b911b219b2127c3050c1605540a390a303271b5c0c940ed957e01ec07689f480ff2a7455c8ab705b2047c1458309156a0c2c1278aba80f701ec563807f032b2b2c2ff8abe80f701fc56586bd032a2b2419f8ac311162af444187c50dde267403d821505390cfe4ce807f15961af410a8451095e1f143778a9d00f20a76145829c832b267454e807f15961af422d8215095e1f14377807905d6430c940407f842a2a741dd8abd00fe26740ca8ac90d820bac9208cf70f8a07e48274195867e047c4448603032a2b0c3109365118a080a0cac889023e0cfc1dd8a9d0c060f5455c837b157a08540ca87010e9a0c2455d90c1061e2ada1eac5f3118a1eb21bdc33f153a047c44482e505be2adc55c8953118a17ca19fca9d07762af419f8215158e499c3e1870519862ae41bd8e9d1591)) (q (ReplayFast.packedGroup 6 0x5761bf85d881ef03dc7de84cf029203de07b8653071a19140ae85c71939057600988b107e103de01982f9099e004c07b815d0bc60764301841d0bf6105c303841f1126111c275835d041215ec18083e30ab2235a1aec0130c0e17ec449935d07c60e1c02f846511aa0e8c078415d82ba0ea404742f98026133c3058653071a0d7426682f900be0f821aec60b0ca60e34009844b0066116217cc60b0ca60e3400982f90aba0d741f842f98c16004c1ee844b05120be4329415191ce0542275c88d1c7d134e0cc8530899f30e42618f11071230e42618033099e30e42618f351e21133e61186528987353401d8dbc897316742cc859b129e4b5a1e0cf790eaa048a1cec59d0b3649f211bc4b91c5e352c99e85c502ea38941e08dff0142160c3488e3523b61d947a680ef0b8a10ec2c08e290a8608dc1ce44b99e824cf2257c0530db50dbe7e9836e8947155499780b688eb459432944659c3e1c3222ec5c504b910fe358843f07c51166049840d80c21992201c0170c850ff644c815522210e1e473886c836f022c04681b686ef0314267435f80f211d403d432580be156a18ccb9d0a462ec217dc17121090be62e3828c856313ac1c3827ba2ba000213cc5f31b95096e6e3855f1cd909262618b5b091e2dba101c20305f61ada114c3e307d1082e1e783e883bb0d8c25741bf8b020fb42a8872482eb05d400040cd8ca60334000417b8402082a08ac95b036a140a054c217037d0246074810b206e424203fc68102f622da008c0111a963cd40ba8389008a4504719807f081a38bc3298e2d03ba0244798923726fa02a47a78e290772198a03fc1751c6601147758dff0a923cd4718838907ce37b427e821b228238d426e8dbb1c5601fc19281150b9a389c38c87a107fa10b471640118022103400882290712104c05e8f35117201e4716865304260dda114c1751c6610341e28e2e802302f479a81750452458c2788e351c5638cc71881d106be389c0088e2c845345941c482271c6a0f9c79a8e2b0ca6458c716838909c20c942e68e31023237b460b895d09fa0db4713835f1e7638a41e78547211246b2113c1751c6507467198e29077a352a0bdc63702b23c3a0b4cf170d9a46020b2c0af122901fe8b184bb071245a403f842482bf0bdc4aa413f8b9e0aac98b4123834e094c13c40d1851612e203cc13f02ca2a9c091863100f2148c572815f154e01e409f80dd00f603441248ded0692171499e40799342085c09180d100f21ed4575416580f22bac2278122827f01e45758123089e048c3188aa7192e2bbc068807915d6185432388050f8e19ec4d040d1827e034456d413f82460b8455340d1824603444fe8aa705ce128c56740d18a3a048a03cc12300f2034429f407980f22b9409180d108ba27f2068c0d115b618b40bd8079024643342898f730516316a068c07915ca048c4d084d3154d01e609f89a1024618c455380d113fa116c03c815f87ca0be209fc13f13fa03460688f72827f2bbc4d081230c622a9c64b8196824701ec578812315b604fc4fe815f134203740b2845115d618840e884590ca217ec499860b15ca2b3c15882db267905960af8aef027e27f40918adb02ca1b0c55382df0805048e09f815f15e2188c0b4843100f600044bd8c891f5e048c7044169827e27f410a815f15de2bc4228845915d62b94867872321664d1474e834307e62bb45748af301e2195c2c7913125da1df43df413f82be2bbc4d082170d862bc444d82270d162bac1148ae901d6163c005800115b601b4046808b063205a430d8f89027e1ba4241878f0da61f3c56b865508ca0e4449a8aec8453089c578815f11360a3407e85a700160004046808b1862149c355894d04b60e0c2ed422787e2057e57889a1042e057c5748aa70c0a089c4fe828b00162b3456d80e904520f94572883115d63c7422686e90dde3de43e2827b0d3612ba113c15f15d20f940bf85ec82bf18144d0821715e23e243748f79154e1a3456d815f001627f20afcaf11342085c7c486e91ef22a9c3468adb0c461bb438280eb051601ec566859504f64234113825324c60b545718aeb02be0c1422885f7159d1a364d088030d6919ee227936088bb1174716453f93fa14761758aa68a27144c5728aef0a3a18c429f8e308a272b94577851d0c6214fc553807b05ce2b3c182830f15c62bcc2c186591b3615ac3f487f90cf6179c49e40d18116144c1c180d08a27498c56d868b15e22a9c17085128d1705c47c58833110d144e5788aa71342022c046806d0026085c3458aef192e40c45748353268a034456d8f53159a03f439280871e9e06e4289468b954e3f1c1458fbf159a4e6c7c98ada8d0f18ec91f40d9808603648cd4685848e37ea341c3430e4919be5ba8b3f05ba2cc227bc6b109ed17be2f78d0883bb45c402e81dc815b171c056856724060002056c6530cde02b479880008cdf181c2e2936303764dfc000466d87060002333c3650bd9199602d83e28cc7304c22684571859133600b801f11ce02421bcc4cd06f1077602d81dc8c970f7407f4051936e2ddc10b845700a234222a6c5c30d6e009c324812883eb1534546864a832f085c360807908b60bac96890fb032e1a9c0fc81f521d5176e088828c824b176c15a83090542049466b819f0bb60ad418482a10032491432fc7070001) (ReplayFast.packedGroup 6 0xc245ed422186be0884147425592aa0dc41534219952e0b0451b41fda74e08620fac8c10ca1074e8a28203059106fe69f82ad1ab901c603883110237123c08d415785d2048a08dc9b500e2120c124830d02ae21841548b6b163206fc056828b02462c84227811a837f053c2c1805907e238cc2ba90a30cdd055e2418071049206d40ab84330001055e0da81eb02ae197a038c0710a19059e77382a282070e4419783c880e3120c2488aad0cc2040c4f98071086e374c10a8167155e499c3e18801086e048c34b85e70c1e2a84174807b1e5e1a948214167886e048c442869704aa311c2f385b91542184c174836f248101c62e28aaf0d8615844f9821513360cb455284a500f61fcc00e8aa9153e169c07e81f5155611440b384d103a61a943e087c521421e2c37787ed0686041c2d883e300e246bc0df83911e7e13648c783c883eb10042608353226e0442081caad0922120c4cd821703ea048c081856104ca2abc0fe8aa508ae499c3e287ed084907f60fa8123133607f420084a507be18142f742658b8a040e2418aad0922266c0fa81230cc2040c34b8265154a115c145807b02362a7a132c1f506a2100420983df01ba1792081c483155a12444cd81f50246085c3308103154a0d4420083df15561a5c30a85e708260adc2f282650a2e02bc7a8833f07d9040e2488aaf09062ab44cd81f50246198422b86c702061a5a212caa50d8e16c45574351910a4704330847d03fe06860d0819f01160e1a0fed1c11fce0d440fe83e50bf107f60fe842083eb22143308603086e11648e08421084a0d449c084ef1eb623041f281f488b303742038409094a180c187926f05462a82223c447092e269403d8b19161a112e35e862f21e9111e4d2807b1626120c252844b0d862c540d484e901d2111a225cb0d162606a46bf444785162c0a1ffd0d71e32122a1e9c5c503750ee631f8122873f0ee41cf401580260052154c1b505f5008e151801b0552008a16ad0d920d10b4e16982d487270e4c0d483ff276e11ac34d87b70f260f4a1ffc6990d424a7c68941978a3e065a117c61f045d02de2aa80b687d730e426143e18c062202058c0b10c910f062d68556859f1614719414580260512164c16f0a15045e2d281168447088c27f4297852e0b3a101c8d90592080a1b8c2a9055a36e219cce350d0a39c20becd091e4605f2153cdcd1c460a9c4aa42a39a960a8c6ae4303851a0bce00981b7011a154c18142cd9762030c4f0428f8902272a110c22106bd09be1bb89c10196268a110c377019626da10cc5c11761048e58b822102460dc45ba8ab11366034e10c90e503ee034c3e04123962e0884558812309222d7a091c12316e208845588bdf136509b69368f771211094e0db8fa2824726cc5af8b1704422ac424889070e7e1d741458b1f01d2048c1848b4684432d7c58b830706222d1c5ba865905ae26ca0ecc48f25c905ee35e92fa8297088454181d914fe28b42c1856b131a300403c826d14c6196480d848308de0c349518a4704de052c05e91a304ea1cdc39a91c510261fa49718c5482970a3c51682211506076453f898d180201e42b5826d14c6196480d846f090606d41298a3f10e607ac0bd814b104e0ce20bdc873145a26340ec8a7f04422a0c1368a630ad6196480d8483180201e41298a3f02f60a3c23783ff07220e9426a8a78851f28b41108a8303b229fc4c68c0100f215ac1368a630cb2406c241846f1f6a4184334826919120002136ca2d04422a0c0ec8a7f131a3004183807884a728b41108a8303b229fc4c68c0100f220641838a62847f0844249856b0bea1a847524221861e28b418880790442030c4c64221862203745238a151a96079c16c8e9d14a907664c681d906120c445318079145a030c1458a3f01d2094c1e0873304d907662f681d9150628b41108447131a0f9453c80eb043201e4183823f22160fac1458c8c847f298c2238a470a6a28549d78a5522b20b6433f41d99506263451681d900f2030c33390f707c229aa0ecc30714c62a0c0ec8483093229f40d7823f204a0fcc18087f4847f19642238a470f761ec43af880b05e63ecc1478a8083b308fc0ab81d90cbd08fe180842884432a0c223844b060e28b45318459090611bc0da92a304420b3411f828f03ce38d211fca15047e055c71687070b8e3022166c447060e4a8c1378e1a847f0c1c5318a2d088e07ac2b380ad19c23a5c8048195051628544ba8a3f047e16d2137d211059908865168447148e179c2f5867715020a3c110826f0eb64a12147c447051e291a22cc659131a085c2238a472196179c2f58a8108b20a3e147829114aa0a2c8864459931a085c35e84ab0f7e1d54942822184a60882225ca8300f243fc516884d0f823dd435e898d01864dac0fb8596888f17b41f28a79131a03ac1868a2d00f20a2c0618219147e45ec54182530612298a1f0c3e514f10c0613d817506022d7c1458001161a0e248b1834b1696067425e826708ae3822180c001056216fc180827b0712458c2ad83e907ce0d2c25e884f00ba103433180d7075d0f761c491630ab60fa41a584bd09e2259c206427b85a209ea0c3c6cb267a061c13c435d98fe2ca213dc2b10ca613c413d430191e6000217cc2ad1b950b0e26f82c285a73f54313921085470aa46a442098d56255c16982b30545)))) (q (q (q (ReplayFast.packedGroup 6 0x6ac07f892482fb05b40ce80330b8e005c2e2817d0b7a060e091863f1c1105f60be834b0516060a0bec34b012e0a2c0be81cb04ce0c2474b417d839e005c145819d0066171c2e2806d0b7a048c165863f0bde05f40638b1c839f025c0b7803320d207bc14b81cf0d621d240588fb5045107ee14581ca839f00cc04b8fd503de0ad43a482bd033a171c2e285a9183216f444e88a5039e136c0fd41ef8b8a171c01980971faa1d2415e819d01f616f444e88a5039e082c19941cf8b8e171401980970e92067415840fb85ee1532019c05f24060f9c019805f04fa0d2c8da4033802e171c2e2805f012e16a460c8efb0b7e1784049803305163efc925814709ea229410182b506d2006c31c8c70802f067400b816d012e1714716825917c63d3c0f78857002208dc92f802f0b8e097200bc01707d2166c04b801309a603ec0e740178d3e025c2e2934f002e4cf4873911100c20d820f7cf4f0cc638b20e7c139056e0f8a0b6c5c701ed057602183d481ef11d40ae80f7012e02b40f783e90b8a004c2d486510ca63eb4117854f039e2f8c1f18341060e05b47da83bb11aa150c1ae85bd059e114c11a85a086bb0d9c5a5415d82ba010c328861d0c4602b404b82131f5a08bc32980f703de0fa42e280130656024c20686030c0e23547e183a306b703c4450824f1619057604b8fad045e194c44383e9002609642f0860702b903de1f4809706b60f64145800b228a02b407b80ad08ba1714068835d055608da1aec36716150d6e05683518b8a39621a0c34108da3eb4117865300260d042cf88d486831c4424f42b1983238241b688a485573bec60c8e0905862272016c0430126048c0478e1f07760664014827f005905360a7805c823f2f8c08f402793a22584042401586823f7c00983f1004e00540d18be3008a0e2c618865309e2004c0fa828d029a02e2013c2b1055500860098027004215f21a0c3f10682107c327865286830d041a881a31e6a194a1a8d0a30c1632e21a0c20120d60e2402286a8866b0114383432786ea31ba18ec039066d0c662b68536860739ac6ab83c31c7d0bfe230817309122aca04ad12301290b060a5813700f105660ac8ee8856f08dc17e8fb48557107c32940a181421b3c8c0414185560502157c3271c650aa62f086a906960702080c101160906260ed8d4a8097012c0c442a782960d7417282df17a50a7e07e8380852307a400042898d7a123c87842878506215c29541bb93a62194582407d86322c32028c9d300fa01445bf40eb8692382201bd1691f4600da054c0eb0b1e02a20dcc2770b8a09dc00980ad050e0a2c2e385ed0b4a194444583e5000206ec6448fbd01fe3dec0dc86fa850f0c1c14580d505fe188460a419383261bd213bc27716e61af44d88217010a2d7402c807102f6034c3e08aaf0ff2450c1838b4481a7124c0694277853e0c4455785fd1362085c5ae8071018a0b0212fc715021506e623884730c4624720c9c29b073a1012014c001011a06e4000808b011a002c0099033005227b40c940298a5e0004005801300520814677839a805314d40a485330a5e000400590330026097c01380b900524b8430085d705e60c5212fc00101160234106c0130af906e6000800b011605340098e1f032720fc013857c829b40cc1dd4149829e15d2016c277005a0f5414441478592451202ec043011e0ea42d1405b88ae4b62024c123055e012200fc05b00ba007c1ad40cd83720bea042c085146a051c0a48193038626fc1538baf010a28d40a68bb90386037410684510922368425480cd0f8a10743778d41066905260a48bc48327051c03d830d056e2e1a0a4c2eb1629051e0428a35029a2ee42288e2c810b05245c38085178a002c18284f70c16051c0c9408582922e1c1878bc7137e05345dc844f170e0c34042807a829305345dc825f178a113c15281492146013c716425f8292004c0058be30346067c1438117011a0a34677825f0b0d0a1e0a68bb9174611341a0414982aa2e1c0a7807b029204bc4df8217029a2ee40098291063a0a1c5e3849306820aa42278b91178a4ba423c8117173219ac1818000868338b415bc2b716290c762ee86bd178e0a7e30180cc852305545c38149029a2ee45d1844d053e177435e800b08f22f1c5c8830917320a4470d429f829e01ec14f8287178d0a7e1b789be850f26fc0a7807b06122e640d38d7f175d05361a88a35029a0a1c0a7807b251e105420d814902aa107c391829f170e0d046ce428786a2444451a414d86be0c441a88a3506be26fc03d814d092e2efc5d782a703520a1c31085dd2582344c09787c50dde0cd403681a2850f01ec1a88a35137e0d7c0a68baf092e2efc1b8821702e211241a18393176a42dc1f8414d80f60d7c0a68bbf03520d4451a89bf02e22ebc1f883ed1f1617746bf414d80f60d4451a89bf02e2004c17d831d0802035c10081bd0842108c1ad886d06b20184153814d050e2e8a1b8c35f06220d0403d435f86be01ec4df8bc706df112c5d7435f86a218ac51a4351937e0d445e2821524821f143778b1505d618a21a8c17f110e4894000408591e223b45c38085060a2e62154c44f08a20aa45e2432d8c424ad2160c4ad179a35fa15bc2e705b20b945e28b910553002c51a42a786ee030c5d742659702127403c8221092e2fb41458bcb0bfe) (ReplayFast.packedGroup 6 0x8600c80208413169c14f40b38166192a100c6b104810506270814083c30f5c12a41d78d5a08220e8c49100f5059e25f821282b718249e84143850a080a015d1dd028617141f881d102b60c4418780dd005603be110817513a500ae0ad85c507e203bc0a181d108763cf4015817502ce10d46ab4167854a47042db816682eb0bc416289628057056c2e283f101de0fe40a181d1124210ec1f68f3d06e605d40e681d703c238b4220823701c24c4c22791c1175600ac859843e83c30b9c25241d7883215cc785863b1dfd056e2e283f1028603bc1fc81d1087615bc79e837307da05d40f283810402407c1888309061e411c06e81d703c2073410c815b1b390866070823705d20ecc0a541e18286171479e83f101de0fe40e883ed08760c4418783810402411c06e81d7061215bc0ba82a302b748440ad41d78442274c1f78dad1b4218ec6ba41d18c82194a0e6c26f059a01e20d9c1cd03ee4f3a0a4ce45055a36f2056c149029e02b40d14195863603a436c40ed9b920b0c6da40138ac20c1c188814d009214b40f48059051a065404b8c89002607840d9881701da3a5c0fe826905ce4cf2076c1e90e0e03b432841b381620a0c2de4195832a05241f841958a5a07a42b081fd22220b9c718933d0a3e3ed40e8924f1c59004e0a681e90622012429680590ac20c1c0f58cc1064206cc92381d7051a004c1298219267a065474b827b110e176210cc2e505ce0b6410c934714b2121c52f425385160c444508349049e0162009c01308850576009815c83eb004c0fa42358026094a0d0c0130341033600980cc82a3004c0a842298026100a10fc013070d06de00981b68427004c1bc420b80260ca2103c013076107ee009892e83df004c1ea4005802600120f1c01306fd073e009821e8383004c0f141178026045a0ddc013126906e60098c308363004c46841ab8026242a0cec0130df500ae009802a8327004c1d3417d802619720b9c0131129054e009886c828f004c2c34031802600c208fc2ff02e62dba08dd11d08fd03de20f801081130afc02b823280ff0f043df890880d70a2c03f829101aa17141878309024a1a240359151191a00041648c8904c603dc657811f069a3efa035c00100fe180c2e2829106220a2c1858309061e1a4c06a811b00d617b4644838904c6022408f8540823701fc30185c505220c44145830b06120c3c34980d50396047c0278e2d028e226408d83890881051e888841702a64d7490f411b80fe180c643407f8b8e01fc188830f0516171418480d50026000432981fb023614e4021811f028e220415441478ca617141f2888102322edc5bd8b9b17824f545d8411fa67a38242de83b91831046e03f86530b8a0c2400081fb06220c3c14580d52146067c12c8193061609544e9811f011a046c35883dd07d6088417882ab009d047e00b81ba8237000406a8013112a1aa42df83e50c2d01fe187811b023e10a42e2830901aa00042f686531f7a32241f2814704aa274c4408265075601fa0a3c5bf0d6d047e2e2888106120c440008fbd1912070419a411b861e0004188900a822b012400040d5800201de06e8049860e046c0568013022a047c1868311051601dc06a814f0b8a0e241c68e2d214601248a282cf08a609741df922d049d046e186811506220a2c03b80d5029e005c2f0816d07d206742cd86b70592051c29e829100221172056c07701aa17141c480ad031101de06a8115029e171403b830702da022c29a83e50776194c1c480ad08ba180c267828b0236218429d8e5900ea0aaa03bc307022a053c18680770516051c3fe819e80ef0a2c18880d5022a0c342e2806d00ee05f40b78fd505aa178409483e524f905f608d812305961b04793804e81ab045418685c501aa06ac0dc817d05160c44183814700ee31da0bec11502fa022c009808d036203540a785c50a6a0f94183936307762f8c0cf86530c2602b436f85930516120c03b8b57135a2d8458e8b410d3a085c83e8595211e1efa0dcc307032506ae08a814f214505f600b80d502da05f408a830d009e0a2c164417d860e178408a830d05360a840b78713094103561808115029e36ec00985c501aa01040ce80db23464dfc1b2811f0136389491687631c5e1d942ec8f4d1c6638a4230839e81ab0a2c18081150b8a16a40be80171c4a4cf41b2808b06920c1c0e580d50c6214d41f28d1f035505f608a806d16f226ec07489bb042e042c37787c506222ecc83e8483042504562e281151c5a0a2c1838c8912ea098c99e817d005e4c4a0bec097022a25d464485c507120f946b88c43088100be04b838d07120e0c71683650b8a16a431888870ca2211c3118e251c6200bc0be41ab9c6205f64b98c32822b025c1c48383061a171c18883650b8a16a41458307191201744ba826307d605f40dc93af022a01da0bec5c70b8a16a46578c191c12229477d863f09cd00be90e802f2679047e0a7808b023d03de716933d2471029e7168237014d00ce02f85350775005e2e380f7039e025c2e380170bc20d2c0ce80130b8a0a2c60c81f107a22f8c0be4017812e00cc00b8207069606ac0e781ee840f010c9a786a903e20bf408883e883df2f8c12c817d8516072c1338f4f040d005e0d580170b8e00cc0ce817d0c7217142de812282fb05f40ce85c5003506ae0be8d0481ff)) (q (ReplayFast.packedGroup 6 0x5741b284e306621dac3f28e351c5a05cc1c68653006a274c8a582b31c2105ce71a86771c5e05741b284e306621dac3d7817f1c5a0a942f585e902e60e147138ed1082238aa0b9c06d02ba138c19887670fb21d9418f86531c62048c2b18ded049a03641a487291a9637fc3e390e5107505c635f80a90c7e12d205ac08105be02d20b6c0270186281c2b58098804f26642b580d6802300440134015802200520b3c01104ed058e00881fc810b00440424151802217720a3c0110b8104ae00881dc8237004429641158022132a085c0110bf90166008805880cb004403240ff80220df2078c011249d03be008836281d3004492d40d78022265206ac01115a903460088bdc818b004453240b580222a5a059c01113a1029e0088a5a8133004450140938022300a048c01115b902260088a9081030044605407d80222bfa03bc01107e101d60088bee80d7004454c406980222ff202dc0110519012e1488710809300441f6404581d20394894403385f239ca017d1cb1bfd0086301812a802f02641db8e80802300041458011070603542e28033005e011400b8c890096079c0c790cf060a442c1318e08802f00bc145806b00220f941c683890092005c06a802112d2072c07f81f1060a16ec0b8816b0992046c0f080ee8043004404680330b7e0a2c0358383071a0e24024801701aa17140b9819f00d20c1401081d300b613cc20b841d226e0d6a034c1550629016e046828b01aa171411a830503a6073c0e088d9111d011601780330b7e0a2c035801107ca0e2400b80d50b8a05747168045007a016c046808b041a01a499e807680d312340e580b504460c1417b8f4f0d66184412a83fa80b701140088e2d005e00cc2df828b00d60e0c1c683890092005c06a85c5014e32248858dd10692098c0b385a1060a0bdc110805d0c220952022c02f0b7e0a2c0088389002e03542e284bd008a029c6448266808b0a2c25d84bf01aa0234045820d008a2f8c12c9111214601a405d404582ba03542e28223267a00f403b402f806600441c68653008a00bc3038011011602341c68651051601ac1f28049002e07d41e9848d037209846248314808b00442d28011071a194400b83d303ea4ebc035804918920a9c046808b01020832019c0110712005c06a8350802f00cc1f280168067005c1688001008a0124048803303a202ca019c045002e022406a85c70122012402d808b02a2024c1c88075006601f422e84b721460caa059c0d50b8a0c0a03ec0d500e2111c252893f024500ce024807b042201b406a85c5006600a403e409381aa17140c44091809201b403c8045072226ec5d4821101220a2c5bc4089802e171c0228001009201ec10881c900020114024807b042232241d684c500da171c1c880d50b8a0a2c7df807d84ba024a02dc017008a04540448001071201f403d8e2d0b8e0e4406a806b051602cc02d845d17522ecc4348b7880b70a2c0228fbf00be05e402d851109460eec91c85e321450226000838900da171c08a8045072201ec035828b042202cc049808909723efc63e85111eba0c52044c0d5011248fc22e93af0b5e4c4a049c9a5161e0244581408981aa168422e822105b22e3203ec0d5161a111c220405b847a0a4c11d4045800203442e280d50b8e306411b828b00d6004402480b307060d941f28389114a382431f804500be0eec32681cd0a0212dc6ab40458b52171406a8c1909f63774704863f0a4a1f5c7958f3f02c622742de805701121cf4119818d02460af43298417057232e46b540178002004606a85c500920044022807d031201f40b6801700920044022809700da03541458177009e45141fe829108ba016a03ec16d002e01f40bb804c80fb024c024807902da005c1088bb100fa1ed45d54093809200440219111012d0146073810a8023171c049805f012e01b406a85a900220fa42cd80c5002e05b4145806b02ee1aa403d8051060a0ff402d845d11c2065202dc123094a17bc4d2405186961784923805111b20ebc078849f1d2e3672008d15d097a308c049805f012e0d2c0a3934f01aa016c1f480c5075e05d406b8339109e16840b6830100221a1c0c883b480b7024c02d83e9018b166c206405ba2ba12f4611809300be025c1a58147269e03541d780d702da004418081750a8a0ce4427868700b6113406289e682eb05b461180d5024612940ba41c98392052a0bec60302f9081e99e801b0abe09e20e4c3e5009201e403689bb17523e2437787c5248243945d887111765058e1f582aa807b00f46a540778b8a16a4719872d1c510106000807701ba0004020935d07da0fc44ba820702c609120aec0111c49043e79c872b02d103de13f815c802307240008f35071203dc32983251c5a004420d810f11e6025c20a921f0cc6497c2d083c5049d0726113800081470ef4051403b839200ec2e84253854a0c520e2c6590e2d06565d989bb11ba1e345cb417782ee428c2f641778bda3d8c021834b01261aa42bf88bb02ee177c0e24191818a2b9a01bc0370a0e143c328417d805605f20b0c4510322474c21c40bf889e185485081f902b50286249900f0f821fe47ba87bf0eaa1f2c35e8317228644cc0d3904b0cb23d1405f867d0b9e05840ca86d301ce0282120c60302fb1a5c0be812a843307a40d1421382de0b52044c2470111) (ReplayFast.packedGroup 6 0x8fc01a89d50aca2f7a01ac03513960c2401a89c7002200940e183c704d900d601d802500222f7c248802b07c2274c24180c3000201b42f7845b006a069414e812f04b2052a01dc30900221b0c01281c300760fbc5ef403b938e273c68987c11eea30fc936828e802300940e1801101660844000806d01a6041c04986eb06123dd4068904b092201d2012c0250166035418883070126034432c82d700e9009601e8025133e0c444ea4025807a00fc1888b31007a00fc18886c3009201dc02081b517e6031c0128a51032e3ca44e984830b4a045c26281e2804b0c4401e804900b62fcc01d80ad004a274c28f8318808300ec01e803f06220c1c5f0805b0d8601245ff81af0cb62fcc08d8515018e09cc7948f27276a0944528806d07220c8c0a7819a807f00f456c802b0442037403c856d00ee35e4550803f09064ec4125880e807f090414889d30a3e356201ec671007a42e42b2803d217219c4024803f00b61454012c0fd0b4e053c24181b51db204e40b5807705a202b483a842904524e4c6708024807f00f485c84830ce200040a6897503d6491c28a403d8076267c18389c70cb2419c4e5403b842a085c4c280b3133e0c4418389d5138e15ac4d3803b092a204c3f6834522aa274c05689c88077275424789ca806b0fec17d8c248067000c04b402f810e016a012c4d7107d007e7ea9069024a3f32007c003000100361c48119005613740018365001e398c7208dc91ce2007c4128823262e0e0c3b2800d0966393479f834f079e0122007c3890056194c001800f054a0524019802507860efc12d922d037d009600182a504aa00ac213842910923d64916820721460bba007c383071200ac26e800306ca10a4916800f07d636f46e28dcb1a7e03b419b83c306921d943b4810f1b6d003e1c481190ca610a4916802b09ba000c1b2800f1cce39146ae818b005e1d02007c3890232194c214922d07d600ac26e800306ca00d46ad8d4d1aaa353c4128823004a3fcc16193170eca003c00685a10ce219d433985cb1e723cfc3de8349028e03cc8948d46806b0e2408c8653085248b41f5800300560d9401a818b1cca392c71e84fb1fe60f0c7a58c70806b0e2408c8653085248b41f5802b09ba0d940178741027a390c71b86f90dee1bf427d86e50fb21fec294852500ce114c2b585690692455c700402f8386073200fcdc9055a39c2001c01f1b7601b40ae803f06ca00ac71984e3066e1dbc373800300820cbc0c48d4b071a38c41c18e27005e179c5f1808b011a1d9479c8769063e00ec6ff834900b637b485182810436015c0dc89370baa026c06f86c502263842017c1e906ca007c6dd815d000605fc01f802b1c66138c19b876b0f5e38b401a845f003e00bc15283651b760574001817f1c6a1b6c708802b1c6638b41c180411c4e352c2168e2b025a0182017ce35000605fc0ae801f1b7600fc1b2802b1c66138c19b87670fb21dac3f28c811c5a1d040f48e31006a45847f984b30b9619dc03f85248007000c0208d4a80073ef4644815d003e36ec0158e33017a00bc01e80450006070c09b88b90d2605b451c400382ba007c6dd802b1c660cbc0ed8e2d19123ef4017803d054a02f46408002808b01b40ae801f1b7600ac719803f06ca138c19b87690eca3ce43b786e7065e076c7168c891f7a00bc01e85e7052238c401d8dff054a02f464080450007000c00982c0800700fc1b284e3066e1dbc37386ff00da15e4001800f013e027409d81850302097a022c671052238c405e8fbd02ba36ec01f84e3066e1d9c3ec8765063e070c09b88b902da103c02a83491c56384450480851bda174c28f856280771cac271803f0a92095c78b803b107609ac06785770b5a071c02281c4807b0cbc0ed80bd1b7638cc71a803d1bfe4cf412b883b0e1616aa01ec255054a057c8e6402f8056057419781db003e0d94719805d02ba32247de80ab1c5a36ec271803f066e1d943cc876b0fca38d40478e2b0ed21cac7a68f390ede320401e8401005e12bc708806102d237fc1a4926303a900be7168dbb09c600fc19b87650ed21cac7a68f39014638a401782bb00a62932017c4e302d200ba030c32f1092018497340539b7606040c28e35007e138c19b876f0dfe02943b587e50eca1d0c79c8c81063e0aec708892300d2273c09f85cf052a1ee40a093270962030c31a86330cb201147db403d9c5638d46408dbb065e00f443e8407057638445fb8053149502ae7168dbb09c600fc19b87650f321dac3f28e35011e38ac7a6832f085600f42e4887d262e131c708403d997600f4205408f9ffe32f422a917c80bb00ac0ae8fbd003e36ec01f83651c66138c19b87650f3238b402e840f1c56015470883470706389a02ac2b523de0154030c2ed04ae37fa02ec32f03b636ec01f8e3309c60cdc3b786e71c5e00ec3c08dff02260154708403d88c2028c714401f9c5a05740158365008602ac0b984e31f9e023c03080f71bda389c19887651e7e1cf40ba8e2b082e38d400f803d00ba0acc2088e110e7638ba0bac2a500b905ce0158e32815700ac719815d06ca138c01580f706621d947a6808b015605cc0cc8043041a068420e8417013638a47178463073d03de0ae832f00820622055c1990156016c07b933c82e705cc0ae836509c60cc43b4872b01161f8c10f8e2882e7))) (q (q (ReplayFast.packedGroup 6 0x119c0ab4007807e20d414880070056006c99e8c190c72016c142828300120064186830f00821eb47f48022808300ac0e681631ab5008e0158fbb024e129402c8d5a80334cf400882030045001e41a802b267a006c13c82ad00220aec003850900b6018c182828502521b5c10080b7058d001e41a802b003609e499e82ad0022001c006857f012e017c00c81df02ee49c2003c02b106a306499e86cb030e382432981a3000e3c4a01fc0af2346036c06e83db008e0c34008820304a900f60b1851f00b100ee392805a807309fc02d40358052016a018c0851792065c58c4025860a0042010c14b000f001c010806b004a12441888098804b001c010806b0622001c04c8007010a005c010806b042e031c18480c5034e18148164021802e001c10b808501a615c404c8027222e022200ec30d0021001e00b8007018e085c01d8a3911be1a840ec400780b6012401e856d0072001c03b83530e4a0e441888017003a403c495846e803b005c3e087c50f161bbc3f683c9020e16c4197806d0a2e0e3a003c03d000e007401d8a8e803b005c24790b8800f00f42b68039002e085c03b80070f4e1eac3d2878b0dde1fb43df81070b62403c625890500da145c241802102060cfa003c017007a15b400e87f3007200ac1b280070906123c242802107220c4454a92a3006a009404a8a9b26c21f043e2878b00820f22012d2a3074a0e8c0da81ab004a36942168d9f081206746d783a5067e339c19d833d0eee078c01882391ac500d61d1802b002e085c05f8a9b03560f646c88025a6fe059419f40218056005c10b872504120d0c1aa80bf004206d424d906103622a6c303862480432a540108a92800f15b43f982170d86403c18c8f27279e4f143e081f901ca039c00386a50b1a162c39a878b004a0f341e584df006a0e44341843c807b005c10b8859007628e4632856902f61d143e187c114461ea43c583cd07960e4403b8365007a0f3c392834306a628c4144832711be07e407280e709ca1a942c6858b087a203c0038034807b005c10b803b147205ec3e287ed0ad21b0c8908a2e80770c4401cc02b002e0ddc06e8049007200f42b4856d147201ec51981330922288c01f8a3700760e8c1ec80452202082c24b860d1f99011691c84971b4100fe01583e0807b00e400b80dd06ee01dc1b280490056007401e807b1446124448487c10f160f341e5832f07221c9410483530706056445b847709be48e418e87651e5608c40828d62807b005c01e849117bd00f603b80490056280401e848321fe198421b8a05007e0fcc08e81ff008a47046c483d906760cf40c985051b49011600b804900ee00f4015832f09da0f646c880410f8a19ec22289fe8083085c36186ef0fda042408385b1068a001c28c8082807f281401580171b3e10044ff85050cf618540ad87c303f2408a01ec017003a27dc4288365079e085c361900f06323c9c9e293cf0f861f04352858d0b1607e407280e7000e1ea43c583cd0796137c1c880350e4a0d0c1a9843d13fd00e600b837700ee0d9410b86c3090a312c3df87c10f8a1ec43c586ef0fda00f403d88510ada0c647938c9102120f3426f80390d4216342c581f701ca039c234403d802e312c3e08f7506ee30fa01dc56d002e0ddc03b8049042e1c941a18353017e28c200bc0d7002e25f401d8993035200f40a582111f221f047ba8981019618f201ec03b1326005c244897c807700ec4cc84970056260400b897d01ae052c06e80cb0ada12446d5403b9302005c4be823f01ad005e00b8027836a126400084331f7a32240ce4017802e0c444cc40178ce2005c0138980802f264c00b85e700760c340088431130e035c0a583ff060e262200bc4870cae31bc0f680d70d8619e440a8761204a0fcc3e384a721920e44409873703e6202c01d8077005620ac0a581ad072e0e544c7832d132210bc1fa83f70f9e16242c8898301fa08244c0897f01fe4ebc6c68275130e0dac28d80c90456005a01dc07701ae1b0c1868011132e0c444cc85eb029615a4247803b1326195c0d682430a42263c0f688150f8e1d8486484a7204a0e4438483f306a64ad422286b108f500ee18889990296123c06b8569061a00444cb85eb00564a8c24c8f0d20123c2428f897e802b0054098887e806f0a447d64015a01e1f047ba8217014204d47ed4011807600444db8015144a011400880371716046c01e4037802200dc03d89b70076010480787c11eea00ac1f08b85044230fa01ec011006e01ec00a8a25136e00ec020900f0f8a1fb437787c30f521c1410b88cf11a61b0c58281010b6616c4193803d213a041c352858d0b16145c28d85e703f20394060936502c22e0a01bc011002a28944db803b0082403c3e287ed042e1b0c0e1803f1716040408d85b1064e145c2f387ad26ca350c9e18b82802b0044015805126be00545c1804b00a601ec056907516fe00dc0f4844d023626e2029c011136e012c5c5844b1701012e025805193a6014402983110235014e00889d3136e00ec02086c300f62c1428f822101ba06cc6ac812f0431014600889b70076010480787c50fda0d1458240418082070c008803f1716123c5c0404593a6065c5824041802201ec2488011170100fe188807a807b01bc028403b8022021201ac3990efe0e82012c21d04e1004601281c30022) (ReplayFast.packedGroup 5 0x498c024402585c6498c04a4015852200ec00080150022003401280310006010412c90a31e9e011401f89c0808b021428f82e10c32398a01fc001000601b4851805d010a1b0c086804c8063019401f8e62804b02144d28b190246085c08c85e7161a01640388326802b00240068031008a008404280250012065c47a88f91736005402ec01d00f5011604289c10056005c022829880b718fc737401980b60a9400c401b854a006a02bc55300b5015615282d280a70a1c02d405185e6016a027c2a50a99011e152866e800b001402d4043854a16ba019c2a50a95004602d8205002100b6152831280530a940274027854a32ba011c0f500b5007e152829a8033066404580d9008604840a18047044a03ec0d080f9036e02ea006cc490021002600c800900e201e4004800d004e0922004c01f0032266c0048021061a004400082f500660a4409193af12d5007e004801902ce403c3e087f9003e01ec1838b0925ea2c3200fd0b902cd00260068019156601dc010830d002200041c6803300120b6c9d78b3e8033003400c89b500262c6200cc019135a034c58640198896059c11f89a4801b0c442528077001a0c3c00c8021001238b200cc311094a01dc006801902450036301817d001a111a00cc45b0041004e000806d002601dc061820f020e034c37787c5003203bc09581151a26070c00f81c301ba001c0f285a0803f120c0918b6f089e116c2f88b6b1442487c1ac808d0199006600980770186001c0e1863105224ebc00c805b0116023401480371c3e08bc071827f0aa616840dc8357062a00b405c81fa803301dc148806d0186041c37787c501a6004c00381c31f5e0e0c2d08167101e4d8408f93311879004e00c80770186070c006c00106120c3c00f8013001a3b9c67e401f861e00441168043054603ec868801b1961006603b800705220004001806d01860dec2d0802b0d121a4c3018309061e00642e18fb5016216e42ea8023003e022c046805b03de13e40b38123021606ec0888171127e04342448c268047070c0398022809727a422789f0803700440038fd502de084c1698125233a006a024c167016a0bac17080a6808f0b4c86840458ad226ea020c155002100fe1fe8010806328e401889c2802b069c35d84930e16005200dc02b003609e4156933c80770c3c0084023924e008200cc2911832060c99e4007800e19b403b4007800e00ec02440138576095400840078032016c1418285000e0a4401588350002175402f937f01d64cf460c863f00260104187868900120cac010821f2145004e02d8307061a05140088d3300260aba00cc2910002017c1dd40098022)) (q (ReplayFast.packedGroup 4 0x34000800900060b64172801515360c44502401580220a449d7871114bd004603b800d002a0064000801102cd006600a800b002601dc006801d0002059c001808b05b200640568005010100661488018803b01dc0068021000200241728002803301f49d78090802b19c400580770056001c2b580190002022c7328df9003e005400e401f805600340a79097060e0014157816b003d007603b800b00020234001806d0026001c006825300ae00d4017812315ea091c0544019801615ac015800700120a441674015805638cc148805a80230b9c001400b802201dc005800d0002000c01380290116428c0b78005025e01ec0a88015061200b402a805302a606940de80e110fd00565e482e71631004603b800b001a0a440008711275e000c58c82d91729002e03b800b0ce200340008003004e00a404590a302de001400c81d700a2094a005c671001a01dc008800b015a00dc1298001006a014401c8032802301dc148800d275e00046b08002801b0054000802503d2001c03b8001002200ec001802b001a00c4020884f059e0964851801d1e9e00f42b5857101e100f6025801315c100c60158123006218fc02c8e6e8063059c0158e63007a3992012c015000207a400480770002000c003802b109e0b3c00680310ad600ec012403181d2) (ReplayFast.packedGroup 3 0x3b8005001e002c03b8003000e003417482dd05ce005c4d4800121463f54021808d01160022002c077001e002c03b8003000e003400280190002048c046808b05b227648518fd5008600260118224800b000c006801705ca0022001c00b0026004403b8007001a0054318800100060b7417380090116001418883091546428c0b78054800b00240238005156500560058013002201dc003800d002a0004001808b0032048c16c801d06220c2456f801b009e3f5200ecb01000a303200cc001011a003414880ad006a1c4402b8252802b002c009801100ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29250 : (runProg 6 (evenMask 217) (s29250,get4 s29250 0) p29250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h48 h72 h82 h84 h86 h88 h94 h96 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z4916,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2110 106),Z5584,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3002,(R (R Z7192 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨Z163,Z4116,Z163,Z163⟩,⟨(R u88 Z1159 88),(R Z5027 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2347,(R (R (R Z6185 u18 18) u82 82) u92 92),Z2347,Z2347⟩,⟨(R Z3202 u30 30),Z7375,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z354,Z4316,Z354,Z354⟩,⟨(R u94 Z1483 94),Z5192,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2610 49),(R (R Z6762 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,(R Z7844 u108 108),Z3432,Z3432⟩⟩,⟨⟨Z569,(R (R Z4735 u72 72) u86 86),Z569,Z569⟩,⟨(R u104 Z1850 104),(R (R Z5331 u86 86) u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6995,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4936 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5778,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7225 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4170,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1286,(R Z5059 u84 84),Z1286,Z1286⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6456 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),Z7609,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4400,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5221 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2666,(R Z6819 u92 92),Z2666,Z2666⟩,Z3500⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z4759 u72 72) u102 102),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1897,(R Z5377 u86 86),Z1897,Z1897⟩,⟨(R u127 Z2847 127),(R Z7027 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4025 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),Z4964,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2235,Z5860,Z2235,Z2235⟩,⟨Z3092,(R (R Z7254 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨Z258,(R Z4232 u84 84),Z258,Z258⟩,⟨Z1364,(R Z5080 u86 86),Z1364,Z1364⟩,⟨(R u113 Z2528 113),(R Z6612 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7679 u92 92) u108 108),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4492,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1761 u102 102),(R (R Z5249 u84 84) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2699 u84 84),(R Z6889 u92 92),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3543⟩,⟨⟨Z669,(R (R Z4797 u72 72) u86 86),Z669,Z669⟩,⟨Z1942,(R Z5410 u86 86),Z1942,Z1942⟩,⟨(R u104 Z2897 104),(R (R Z7045 u18 18) u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4064,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1069,Z4992,Z1069,Z1069⟩,⟨Z2295,Z6072,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R (R Z4279 u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1403,Z5126,Z1403,Z1403⟩,⟨(R u49 Z2546 49),(R Z6726 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R Z7759 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z513 15),(R Z4618 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1815,(R (R Z5284 u84 84) u102 102),Z1815,Z1815⟩,⟨Z2753,(R Z6920 u92 92),Z2753,Z2753⟩,Z3613⟩,⟨⟨(R u94 Z707 94),(R (R Z4874 u72 72) u102 102),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 Z2010 104),Z5531,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2955 113),(R Z7114 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z755 79),(R (R Z4921 u84 84) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z2116 106),Z5641,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3006,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3006,Z3006⟩⟩,⟨⟨Z167,(R Z4126 u86 86),Z167,Z167⟩,⟨(R Z1181 u95 95),Z5042,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u48 Z2352 48),(R (R Z6204 u18 18) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u94 Z3210 94),(R Z7576 u92 92),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4336 u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z5196 u84 84) u86 86),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2624 113),Z6780,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3451,Z7849,Z3451,Z3451⟩⟩,⟨⟨Z580,(R Z4739 u72 72),Z580,Z580⟩,⟨(R u104 Z1857 104),(R Z5338 u86 86),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2806,Z6999,Z2806,Z2806⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3918,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,(R Z4940 u86 86),Z922,Z922⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z5802 u102 102),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3061 127),(R (R (R Z7230 u18 18) u82 82) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4190 u84 84) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1292,(R Z5065 u84 84),Z1292,Z1292⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6536,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7623 u108 108),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4420,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5226 u84 84) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2671,(R Z6827 u92 92),Z2671,Z2671⟩,Z3514⟩,⟨⟨(R u15 Z622 15),(R (R Z4771 u72 72) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1918 u102 102),(R (R Z5382 u86 86) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,Z7031,Z2859,Z2859⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4030 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,Z4971,Z980,Z980⟩,⟨(R Z2240 u108 108),Z5930,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3099,(R (R Z7259 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨Z266,(R Z4252 u84 84),Z266,Z266⟩,⟨Z1382,(R Z5086 u86 86),Z1382,Z1382⟩,⟨(R u113 Z2532 113),(R Z6656 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R Z7684 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u106 Z489 106),Z4512,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1784,(R Z5257 u84 84),Z1784,Z1784⟩,⟨(R u49 Z2707 49),(R (R Z6904 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3563⟩,⟨⟨Z689,(R Z4816 u72 72),Z689,Z689⟩,⟨(R Z1947 u40 40),(R Z5417 u86 86),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2912,(R (R Z7050 u18 18) u82 82),Z2912,Z2912⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4072,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1074 u86 86),Z5001,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2318 u47 47),Z6096,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3164 127),(R (R Z7287 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4292 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1410,(R Z5157 u102 102),Z1410,Z1410⟩,⟨(R u113 Z2569 113),(R (R Z6731 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3392,Z7766,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z531 15),Z4648,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1821,(R Z5301 u84 84),Z1821,Z1821⟩,⟨Z2767,Z6962,Z2767,Z2767⟩,Z3635⟩,⟨⟨(R u94 Z717 94),(R Z4893 u72 72),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112),Z5550,(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112)⟩,⟨Z2972,(R (R Z7173 u18 18) u82 82),Z2972,Z2972⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4925 u84 84),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u106 Z2169 106),Z5696,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3013,(R (R (R Z7215 u18 18) u82 82) u92 92),Z3013,Z3013⟩⟩,⟨⟨(R Z189 u72 72),Z4134,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1236,Z5048,Z1236,Z1236⟩,⟨(R u48 Z2363 48),(R (R Z6224 u18 18) u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u94 Z3221 94),Z7597,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u1 Z411 1),Z4364,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R (R Z5202 u84 84) u86 86),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2635 113),Z6809,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3456⟩,⟨⟨Z587,(R Z4745 u72 72),Z587,Z587⟩,⟨Z1871,(R Z5349 u86 86),Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z7007,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3988 u72 72) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,(R Z4946 u86 86),Z940,Z940⟩,⟨Z2193,(R Z5809 u102 102),Z2193,Z2193⟩,⟨Z3071,(R (R (R Z7235 u18 18) u82 82) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z232 65),(R Z4200 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1311 u30 30),(R Z5071 u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u49 Z2511 49),Z6556,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R Z7644 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z460,Z4450,Z460,Z460⟩,⟨(R Z1733 u42 42),(R Z5234 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2684,(R Z6851 u108 108),Z2684,Z2684⟩,Z3524⟩,⟨⟨(R u79 Z645 79),(R (R Z4781 u72 72) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1923,(R (R Z5388 u86 86) u102 102),Z1923,Z1923⟩,⟨(R (R Z2882 u24 24) u40 40),Z7035,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4049,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,Z4978,Z1023,Z1023⟩,⟨(R u48 Z2249 48),Z6000,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R Z7264 u18 18) u82 82),(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z271,(R Z4258 u86 86),Z271,Z271⟩,⟨(R (R Z1389 u92 92) u95 95),Z5109,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u113 Z2536 113),(R Z6676 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z7736 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z499,Z4588,Z499,Z499⟩,⟨Z1789,(R Z5274 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2732 113),(R (R Z6909 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3577⟩,⟨⟨(R Z695 u30 30),(R Z4823 u72 72),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1990,Z5511,Z1990,Z1990⟩,⟨(R u49 Z2930 49),Z7098,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3769⟩⟩,⟨⟨⟨Z152,Z4082,Z152,Z152⟩,⟨(R (R Z1099 u18 18) u24 24),Z5016,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2329,Z6140,Z2329,Z2329⟩,⟨Z3177,(R (R Z7291 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z318 15),(R Z4303 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1469 u30 30),(R Z5163 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2575 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3397,(R Z7789 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z545 79),Z4692,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1828,(R Z5310 u84 84),Z1828,Z1828⟩,⟨Z2773,(R Z6974 u92 92),Z2773,Z2773⟩,Z3642⟩,⟨⟨(R u15 Z728 15),(R Z4903 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112),(R Z5557 u102 102),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112)⟩,⟨(R Z2988 u42 42),(R (R Z7179 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R Z4931 u84 84),Z811,Z811⟩,⟨(R u106 Z2179 106),(R Z5760 u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3036 63),(R (R Z7221 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4142,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1265,Z5055,Z1265,Z1265⟩,⟨(R u106 Z2381 106),(R Z6332 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3232 63),Z7602,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4384,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5207 u84 84) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2658,Z6814,Z2658,Z2658⟩,Z3464⟩,⟨⟨Z593,(R Z4750 u72 72),Z593,Z593⟩,⟨Z1885,(R Z5360 u86 86),Z1885,Z1885⟩,⟨(R u127 Z2837 127),Z7014,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3998 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z962,(R Z4951 u86 86),Z962,Z962⟩,⟨(R Z2212 u47 47),Z5826,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3086,(R (R Z7249 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4218 u84 84) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1333 94),(R Z5075 u86 86),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u49 Z2524 49),(R Z6584 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R Z7665 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z476,Z4468,Z476,Z476⟩,⟨(R Z1737 u42 42),(R Z5241 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2695 u84 84),(R Z6876 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3536⟩,⟨⟨(R u79 Z657 79),(R (R Z4789 u72 72) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1932,(R Z5405 u86 86),Z1932,Z1932⟩,⟨(R u104 Z2888 104),(R (R Z7040 u18 18) u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3739⟩⟩,⟨⟨⟨Z113,(R Z4057 u86 86),Z113,Z113⟩,⟨Z1049,Z4986,Z1049,Z1049⟩,⟨(R u48 Z2260 48),(R (R Z6036 u18 18) u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 Z3128 63),(R (R Z7270 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4266 u86 86),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1396,Z5114,Z1396,Z1396⟩,⟨Z2541,(R (R Z6714 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3347,Z7744,Z3347,Z3347⟩⟩,⟨⟨(R u106 Z504 106),(R Z4604 u102 102),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1800,(R (R Z5279 u84 84) u102 102),Z1800,Z1800⟩,⟨(R u113 Z2743 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3593⟩,⟨⟨(R u94 Z703 94),(R Z4836 u72 72),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u104 Z2004 104),Z5520,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2946 113),Z7103,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3794⟩⟩,⟨⟨⟨Z158,Z4098,Z158,Z158⟩,⟨(R Z1153 u24 24),(R Z5021 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2342,Z6168,Z2342,Z2342⟩,⟨Z3198,(R Z7334 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z343 79),(R Z4307 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1479 94),Z5181,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2596 49),(R (R Z6756 u18 18) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3415,Z7813,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z556 79),Z4728,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1838,(R (R Z5318 u86 86) u102 102),Z1838,Z1838⟩,⟨Z2781,(R Z6980 u92 92),Z2781,Z2781⟩,Z3649⟩,⟨⟨(R u15 Z735 15),Z4907,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2102,Z5574,Z2102,Z2102⟩,⟨Z2992,(R (R Z7186 u18 18) u82 82),Z2992,Z2992⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),Z4918,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z2112 106),Z5585,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3003 106),(R (R Z7193 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z164,Z4120,Z164,Z164⟩,⟨(R u88 Z1161 88),(R Z5028 u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2348,(R (R (R Z6188 u18 18) u82 82) u92 92),Z2348,Z2348⟩,⟨(R Z3203 u30 30),(R Z7568 u92 92),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z374 u24 24),Z4318,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1499 u95 95),(R (R Z5193 u84 84) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2621 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3433,(R Z7845 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z574,(R Z4736 u72 72),Z574,Z574⟩,⟨(R u104 Z1851 104),(R Z5334 u86 86),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6996 u108 108),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4937 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u106 Z2184 106) u108 108),Z5781,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3051 127),(R (R Z7226 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4184,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,(R Z5060 u84 84),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6464 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3240 63),Z7611,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4401,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5222 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2667,(R Z6821 u92 92),Z2667,Z2667⟩,Z3505⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z4766 u72 72),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1911,(R Z5379 u86 86),Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R Z7028 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4026 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,Z4966,Z969,Z969⟩,⟨(R Z2236 u108 108),Z5862,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3093,(R (R Z7255 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z261,(R Z4242 u84 84),Z261,Z261⟩,⟨Z1366,(R Z5082 u86 86),Z1366,Z1366⟩,⟨(R u113 Z2529 113),Z6616,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7680 u92 92) u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4494,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1765,(R Z5252 u84 84),Z1765,Z1765⟩,⟨Z2700,(R Z6896 u108 108),Z2700,Z2700⟩,Z3553⟩,⟨⟨Z671,(R (R Z4798 u72 72) u86 86),Z671,Z671⟩,⟨Z1943,(R Z5411 u86 86),Z1943,Z1943⟩,⟨(R u88 Z2898 88),(R (R Z7047 u18 18) u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4066,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1070 u86 86),(R Z4993 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2300,Z6080,Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z300,(R (R Z4280 u86 86) u102 102),Z300,Z300⟩,⟨Z1404,(R Z5129 u102 102),Z1404,Z1404⟩,⟨(R u49 Z2547 49),Z6727,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,(R Z7760 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z517 15),(R Z4620 u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1817,(R Z5290 u84 84),Z1817,Z1817⟩,⟨Z2755,Z6930,Z2755,Z2755⟩,Z3620⟩,⟨⟨(R u94 Z714 94),(R Z4889 u72 72),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2029,Z5545,Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z7116 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4922 u84 84),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2135,Z5650,Z2135,Z2135⟩,⟨(R u106 Z3007 106),(R (R Z7198 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z176,(R Z4128 u86 86),Z176,Z176⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5044,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2356,(R (R Z6212 u18 18) u82 82),Z2356,Z2356⟩,⟨(R u94 Z3212 94),(R Z7577 u92 92),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4346,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1536 94),(R (R Z5198 u84 84) u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2632 113),(R Z6781 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,Z7850,Z3452,Z3452⟩⟩,⟨⟨Z581,(R Z4741 u72 72),Z581,Z581⟩,⟨Z1860,(R Z5339 u86 86),Z1860,Z1860⟩,⟨(R u63 Z2808 63),Z7000,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3975 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z925,(R Z4942 u86 86),Z925,Z925⟩,⟨Z2189,(R Z5804 u102 102),Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R (R (R Z7232 u18 18) u82 82) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4191 u84 84) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1298,(R Z5067 u84 84),Z1298,Z1298⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6540,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3253 127),(R Z7626 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4422,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5227 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2673,Z6840,Z2673,Z2673⟩,Z3517⟩,⟨⟨(R u15 Z630 15),(R (R Z4774 u72 72) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1919 u102 102),(R (R Z5384 u86 86) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2860,Z7032,Z2860,Z2860⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4044 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z990,Z4973,Z990,Z990⟩,⟨Z2241,(R Z5934 u108 108),Z2241,Z2241⟩,⟨(R (R Z3118 u108 108) u128 128),(R (R (R Z7260 u18 18) u82 82) u108 108),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z267,(R Z4254 u86 86),Z267,Z267⟩,⟨Z1383,(R Z5087 u86 86),Z1383,Z1383⟩,⟨(R u113 Z2533 113),Z6660,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,(R Z7685 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u106 Z492 106),(R Z4553 u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1786,(R (R Z5268 u84 84) u102 102),Z1786,Z1786⟩,⟨(R u49 Z2719 49),(R (R (R Z6905 u18 18) u82 82) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3566⟩,⟨⟨(R Z692 u30 30),(R (R Z4817 u72 72) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1948 u40 40),(R Z5422 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2914 49),(R (R Z7051 u18 18) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4074,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1086,(R Z5012 u102 102),Z1086,Z1086⟩,⟨(R Z2319 u47 47),Z6100,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3165 127),(R (R Z7288 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4294 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1414,(R Z5159 u102 102),Z1414,Z1414⟩,⟨(R u113 Z2570 113),Z6746,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3393,Z7768,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z539 79),Z4676,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1822,(R Z5302 u84 84),Z1822,Z1822⟩,⟨Z2768,Z6965,Z2768,Z2768⟩,Z3637⟩,⟨⟨(R Z719 u80 80),(R Z4896 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),(R Z5553 u102 102),(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨Z2978,(R (R Z7175 u18 18) u82 82),Z2978,Z2978⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R Z4927 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z2170 106),(R Z5755 u102 102),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3018,(R (R Z7217 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4136,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1259,Z5049,Z1259,Z1259⟩,⟨(R u48 Z2364 48),(R (R Z6228 u18 18) u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u94 Z3222 94),Z7599,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u1 Z414 1),Z4366,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1545 94),(R (R Z5203 u84 84) u86 86),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2636 113),Z6810,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3458⟩,⟨⟨Z588,(R Z4746 u72 72),Z588,Z588⟩,⟨Z1873,(R Z5350 u86 86),Z1873,Z1873⟩,⟨(R u63 Z2824 63),Z7010,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3684⟩⟩,⟨⟨⟨Z35,(R Z3990 u72 72),Z35,Z35⟩,⟨Z941,(R Z4947 u86 86),Z941,Z941⟩,⟨Z2197,(R Z5810 u102 102),Z2197,Z2197⟩,⟨Z3074,(R (R (R Z7236 u18 18) u82 82) u92 92),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z233 65),(R Z4206 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1320 94),(R Z5072 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u49 Z2515 49),Z6564,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),(R Z7648 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z465,Z4462,Z465,Z465⟩,⟨(R Z1734 u42 42),(R Z5235 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2687,Z6861,Z2687,Z2687⟩,Z3527⟩,⟨⟨(R u79 Z646 79),(R (R Z4782 u72 72) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1929,(R (R Z5389 u86 86) u102 102),Z1929,Z1929⟩,⟨(R (R Z2883 u24 24) u40 40),Z7036,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4052,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,Z4981,Z1025,Z1025⟩,⟨Z2251,Z6008,Z2251,Z2251⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R Z7266 u18 18) u82 82),(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z272,(R Z4259 u86 86),Z272,Z272⟩,⟨(R (R Z1390 u92 92) u95 95),Z5110,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2537 113),(R Z6684 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,Z7739,Z3327,Z3327⟩⟩,⟨⟨(R u106 Z500 106),(R Z4590 u102 102),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1796,(R Z5275 u84 84),Z1796,Z1796⟩,⟨(R u113 Z2733 113),(R (R Z6911 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3578⟩,⟨⟨(R Z696 u30 30),(R Z4824 u72 72),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5512 u102 102),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u49 Z2932 49),Z7099,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3771⟩⟩,⟨⟨⟨Z153,(R Z4086 u102 102),Z153,Z153⟩,⟨(R (R Z1100 u24 24) u30 30),Z5018,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2330,(R Z6152 u108 108),Z2330,Z2330⟩,⟨Z3182,(R (R Z7292 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z320 15),(R Z4304 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1470 u30 30),(R Z5164 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2593 u82 82),(R (R (R Z6752 u18 18) u82 82) u92 92),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3399,Z7806,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z550 79),Z4704,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1832,(R Z5311 u84 84),Z1832,Z1832⟩,⟨Z2774,(R (R Z6977 u92 92) u108 108),Z2774,Z2774⟩,Z3644⟩,⟨⟨(R u15 Z729 15),(R Z4904 u84 84),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z2083,(R Z5558 u102 102),Z2083,Z2083⟩,⟨(R Z2989 u42 42),(R (R (R Z7183 u18 18) u82 82) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4932 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2180 106),Z5774,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3037 63),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z194,(R Z4154 u102 102),Z194,Z194⟩,⟨Z1282,Z5056,Z1282,Z1282⟩,⟨Z2384,Z6412,Z2384,Z2384⟩,⟨(R u63 Z3234 63),Z7604,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4388 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5208 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2660,Z6815,Z2660,Z2660⟩,Z3465⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4751 u72 72) u84 84),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1886,(R Z5361 u86 86),Z1886,Z1886⟩,⟨(R u127 Z2840 127),Z7015,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4002 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),Z4952,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2214 u47 47),Z5854,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3087,(R (R Z7251 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨Z244,(R (R Z4220 u84 84) u102 102),Z244,Z244⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5076 u86 86),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u113 Z2525 113),Z6596,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R Z7674 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4478 u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u106 Z1752 106),(R Z5244 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2696 u84 84),(R Z6877 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3538⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4790 u72 72) u86 86) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1933,(R Z5406 u86 86),Z1933,Z1933⟩,⟨(R u88 Z2889 88),(R (R (R Z7041 u18 18) u82 82) u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4058 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1063,Z4988,Z1063,Z1063⟩,⟨(R u48 Z2261 48),(R Z6056 u92 92),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 Z3140 63),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4274 u86 86),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1397,(R Z5118 u102 102),Z1397,Z1397⟩,⟨(R u49 Z2542 49),(R Z6719 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,Z7746,Z3351,Z3351⟩⟩,⟨⟨(R u106 Z505 106),(R Z4612 u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1812,(R (R Z5280 u84 84) u102 102),Z1812,Z1812⟩,⟨(R u113 Z2744 113),(R (R Z6915 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3594⟩,⟨⟨Z704,(R Z4862 u72 72),Z704,Z704⟩,⟨(R u104 Z2006 104),(R Z5523 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2947 113),Z7104,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3797⟩⟩,⟨⟨⟨Z159,Z4100,Z159,Z159⟩,⟨(R Z1154 u24 24),(R Z5023 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2343,(R (R Z6172 u18 18) u82 82),Z2343,Z2343⟩,⟨(R Z3199 u30 30),(R Z7341 u92 92),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4308 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1480 94),Z5185,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2597 49),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,Z7815,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z557 79),Z4732,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1843 u40 40),(R Z5325 u86 86),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2790,(R Z6981 u92 92),Z2790,Z2790⟩,Z3651⟩,⟨⟨(R u15 Z738 15),Z4908,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z2105 u42 42),Z5576,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z2994 106),(R (R Z7187 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),Z4919,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2113 106),Z5586,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3004,(R (R Z7194 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨Z165,(R Z4122 u84 84),Z165,Z165⟩,⟨(R u88 Z1162 88),Z5030,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 Z2350 48),(R (R Z6196 u18 18) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3208,(R Z7570 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R Z375 u40 40),Z4322,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R (R Z5194 u84 84) u86 86),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u113 Z2622 113),(R Z6767 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,(R Z7846 u108 108),Z3434,Z3434⟩⟩,⟨⟨Z578,(R Z4737 u72 72),Z578,Z578⟩,⟨Z1854,(R Z5335 u86 86),Z1854,Z1854⟩,⟨(R (R Z2804 u86 86) u102 102),Z6997,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3895 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4938 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5787,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3056 127),(R (R (R Z7228 u18 18) u82 82) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4186,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1288,(R Z5063 u84 84),Z1288,Z1288⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6476 u92 92) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),Z7619,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4404,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5223 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2668,(R (R Z6824 u92 92) u108 108),Z2668,Z2668⟩,Z3506⟩,⟨⟨Z618,(R (R (R Z4768 u72 72) u84 84) u86 86),Z618,Z618⟩,⟨Z1912,(R Z5380 u86 86),Z1912,Z1912⟩,⟨(R u127 Z2850 127),(R Z7029 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4027 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z978,Z4969,Z978,Z978⟩,⟨(R Z2237 u108 108),Z5872,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3094,(R (R Z7256 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨Z262,(R Z4248 u84 84),Z262,Z262⟩,⟨Z1367,(R Z5083 u86 86),Z1367,Z1367⟩,⟨(R u113 Z2530 113),Z6624,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R Z7682 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z486,Z4508,Z486,Z486⟩,⟨Z1770,(R Z5255 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2701 49),(R (R Z6901 u18 18) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3559⟩,⟨⟨Z676,(R Z4813 u72 72),Z676,Z676⟩,⟨Z1944,(R Z5415 u86 86),Z1944,Z1944⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4068,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1071 u86 86),Z4999,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2305,(R Z6084 u108 108),Z2305,Z2305⟩,⟨(R u127 Z3162 127),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4282 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1408,(R Z5148 u102 102),Z1408,Z1408⟩,⟨(R u49 Z2549 49),Z6728,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R Z7761 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z518 15),Z4644,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1818,(R Z5298 u84 84),Z1818,Z1818⟩,⟨Z2757,Z6931,Z2757,Z2757⟩,Z3632⟩,⟨⟨Z715,(R Z4891 u72 72),Z715,Z715⟩,⟨(R u104 Z2062 104),Z5546,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2958 113),(R Z7165 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R Z4923 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 Z2167 106),Z5652,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3008 106),(R (R Z7199 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z182,Z4130,Z182,Z182⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),Z5045,(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨Z2358,(R (R (R Z6216 u18 18) u82 82) u108 108),Z2358,Z2358⟩,⟨(R u94 Z3213 94),Z7589,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4348,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u96 (R u94 Z1538 94) 96),(R (R (R Z5199 u84 84) u86 86) u102 102),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u113 Z2633 113),(R Z6788 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3454,Z7851,Z3454,Z3454⟩⟩,⟨⟨Z585,(R (R Z4742 u72 72) u102 102),Z585,Z585⟩,⟨(R u104 Z1863 104),(R (R Z5343 u86 86) u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2811 63),Z7001,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3978 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R (R Z4943 u86 86) u102 102),Z926,Z926⟩,⟨Z2191,(R Z5805 u102 102),Z2191,Z2191⟩,⟨(R u127 Z3063 127),(R (R (R (R Z7233 u18 18) u82 82) u92 92) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4194 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,(R Z5068 u84 84),Z1304,Z1304⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6548,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3254 127),Z7627,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4436 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5229 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2678,(R Z6843 u108 108),Z2678,Z2678⟩,Z3519⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4775 u72 72) u84 84) u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1920 u102 102),(R (R Z5385 u86 86) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2870,Z7033,Z2870,Z2870⟩,Z3726⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4046 u72 72),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z991 u18 18) u24 24),Z4974,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u48 Z2247 48),(R (R Z5964 u18 18) u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3119 u92 92) u128 128),(R (R Z7262 u18 18) u82 82),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z269,(R Z4256 u86 86),Z269,Z269⟩,⟨Z1387,(R Z5093 u102 102),Z1387,Z1387⟩,⟨(R u113 Z2534 113),Z6668,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R Z7687 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z496,(R Z4556 u102 102),Z496,Z496⟩,⟨Z1787,(R Z5271 u84 84),Z1787,Z1787⟩,⟨(R u113 Z2727 113),(R (R Z6907 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3572⟩,⟨⟨Z693,(R Z4820 u72 72),Z693,Z693⟩,⟨(R Z1950 u40 40),Z5429,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2920 49),(R (R Z7052 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3765⟩⟩,⟨⟨⟨Z141,Z4076,Z141,Z141⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),Z5013,(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,⟨Z2326,(R (R Z6104 u18 18) u82 82),Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R (R Z7289 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4301 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1447,(R Z5160 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2572 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3394,Z7774,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z543 79),Z4686,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1826,(R Z5305 u84 84),Z1826,Z1826⟩,⟨Z2769,Z6970,Z2769,Z2769⟩,Z3639⟩,⟨⟨(R u15 Z726 15),(R Z4897 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112),(R Z5554 u102 102),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112)⟩,⟨Z2983,(R (R (R Z7176 u18 18) u82 82) u92 92),Z2983,Z2983⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R (R Z4928 u84 84) u102 102),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u106 Z2171 106),(R Z5758 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3024 63),(R (R Z7218 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z191 u84 84),Z4138,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1260,Z5050,Z1260,Z1260⟩,⟨Z2368,(R (R Z6232 u18 18) u82 82),Z2368,Z2368⟩,⟨(R u94 Z3223 94),(R Z7600 u108 108),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u1 Z415 1),Z4370,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5205 u84 84) u86 86),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2645,Z6812,Z2645,Z2645⟩,Z3460⟩,⟨⟨Z590,(R Z4748 u72 72),Z590,Z590⟩,⟨Z1879,(R Z5351 u86 86),Z1879,Z1879⟩,⟨(R u63 Z2826 63),(R Z7011 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3994 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,(R Z4949 u86 86),Z960,Z960⟩,⟨Z2198,(R Z5814 u102 102),Z2198,Z2198⟩,⟨Z3083,(R (R (R Z7237 u18 18) u82 82) u92 92),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z237 65),(R Z4214 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1321 94),(R Z5073 u86 86),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u49 Z2518 49),Z6568,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R Z7650 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z470,Z4464,Z470,Z470⟩,⟨Z1735,(R Z5237 u84 84),Z1735,Z1735⟩,⟨Z2690,(R Z6874 u108 108),Z2690,Z2690⟩,Z3528⟩,⟨⟨(R u79 Z648 79),(R (R Z4783 u72 72) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1930,(R Z5394 u86 86),Z1930,Z1930⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7037 u18 18) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4054 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1046,(R Z4982 u102 102),Z1046,Z1046⟩,⟨Z2252,(R Z6012 u108 108),Z2252,Z2252⟩,⟨Z3124,(R (R Z7268 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨Z273,(R Z4260 u86 86),Z273,Z273⟩,⟨(R (R Z1392 u92 92) u95 95),Z5112,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2538 113),(R Z6688 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3328,Z7742,Z3328,Z3328⟩⟩,⟨⟨(R u106 Z501 106),(R Z4592 u102 102),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1797,(R Z5276 u84 84),Z1797,Z1797⟩,⟨(R u113 Z2738 113),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3589⟩,⟨⟨(R Z697 u30 30),(R Z4825 u72 72),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5515,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2940 113),Z7101,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3773⟩⟩,⟨⟨⟨Z154,(R Z4088 u102 102),Z154,Z154⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),Z5019,(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨Z2339,Z6156,Z2339,Z2339⟩,⟨Z3188,(R Z7320 u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z340 79),(R Z4305 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1471 u30 30),Z5170,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2594,(R (R Z6754 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3412,(R Z7808 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z551 79),Z4706,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1833,(R Z5312 u84 84),Z1833,Z1833⟩,⟨Z2776,(R Z6978 u92 92),Z2776,Z2776⟩,Z3645⟩,⟨⟨(R u15 Z731 15),(R Z4905 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2095,Z5560,Z2095,Z2095⟩,⟨(R Z2990 u42 42),(R (R Z7184 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4934 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2181 106),Z5776,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3045 127),(R (R Z7223 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4156 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1283,(R (R Z5057 u84 84) u86 86),Z1283,Z1283⟩,⟨(R u106 Z2393 106),(R Z6432 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3236 63),Z7606,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4392,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1659,(R (R Z5213 u84 84) u102 102),Z1659,Z1659⟩,⟨Z2664,Z6816,Z2664,Z2664⟩,Z3467⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4752 u72 72) u86 86),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1894,(R (R Z5373 u86 86) u102 102),Z1894,Z1894⟩,⟨(R u127 Z2841 127),Z7023,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4016 u72 72) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z965 u84 84),Z4956,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2215 u47 47),Z5855,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3088,(R (R (R Z7252 u18 18) u82 82) u108 108),Z3088,Z3088⟩⟩,⟨⟨Z247,(R Z4222 u84 84),Z247,Z247⟩,⟨Z1341,(R Z5078 u86 86),Z1341,Z1341⟩,⟨(R u113 Z2526 113),Z6600,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7676 u92 92),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4480 u102 102),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u106 Z1753 106),(R Z5245 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2697 u84 84),Z6881,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3540⟩,⟨⟨(R u79 Z659 79),(R (R Z4793 u72 72) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1934,(R Z5407 u86 86),Z1934,Z1934⟩,⟨(R u88 Z2892 88),(R (R Z7043 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4060 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1064,Z4989,Z1064,Z1064⟩,⟨Z2262,Z6064,Z2262,Z2262⟩,⟨(R u127 Z3151 127),(R (R Z7281 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R Z4277 u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1398,Z5124,Z1398,Z1398⟩,⟨(R u49 Z2543 49),Z6721,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,Z7747,Z3352,Z3352⟩⟩,⟨⟨Z506,(R Z4613 u102 102),Z506,Z506⟩,⟨Z1813,(R (R Z5282 u84 84) u102 102),Z1813,Z1813⟩,⟨(R u113 Z2745 113),(R (R Z6916 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3595⟩,⟨⟨(R u94 Z705 94),(R Z4866 u72 72),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u104 Z2007 104),Z5529,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2952 113),Z7106,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3799⟩⟩,⟨⟨⟨Z160,Z4104,Z160,Z160⟩,⟨(R u88 Z1156 88),(R Z5024 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2344,(R (R Z6176 u18 18) u82 82),Z2344,Z2344⟩,⟨(R Z3200 u30 30),Z7354,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4310 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1481 94),Z5186,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2598 49),(R (R Z6760 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,Z7817,Z3418,Z3418⟩⟩,⟨⟨Z562,(R Z4733 u72 72),Z562,Z562⟩,⟨(R u104 Z1845 104),(R Z5327 u86 86),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2800 u102 102),Z6992,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3654⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4912 u102 102),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z2107 u42 42),Z5578,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2995,(R (R Z7189 u18 18) u82 82),Z2995,Z2995⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z753 79),Z4920,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z2115 106),(R Z5623 u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3005 106),(R (R Z7196 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z166,(R Z4124 u84 84),Z166,Z166⟩,⟨Z1167,Z5034,Z1167,Z1167⟩,⟨(R u48 Z2351 48),(R (R Z6200 u18 18) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3209,(R Z7574 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4334 u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R Z5195 u84 84) u86 86),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2623 113),Z6777,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3437,(R Z7848 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z579,(R Z4738 u72 72),Z579,Z579⟩,⟨(R u104 Z1856 104),(R Z5337 u86 86),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6998,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3911 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z4939 u86 86),Z917,Z917⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5791 u102 102),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3057 127),(R (R (R Z7229 u18 18) u82 82) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4189 u84 84) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1291,(R (R Z5064 u84 84) u102 102),Z1291,Z1291⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R Z6492 u92 92),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨(R u63 Z3245 63),Z7622,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4412,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5225 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2670,(R Z6825 u92 92),Z2670,Z2670⟩,Z3512⟩,⟨⟨(R u15 Z621 15),(R (R Z4770 u72 72) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1917,(R Z5381 u86 86),Z1917,Z1917⟩,⟨(R u127 Z2852 127),(R Z7030 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4028 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z979,(R Z4970 u102 102),Z979,Z979⟩,⟨(R Z2238 u108 108),(R (R Z5886 u18 18) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3096,(R (R Z7257 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨Z263,(R Z4250 u84 84),Z263,Z263⟩,⟨Z1381,(R Z5085 u86 86),Z1381,Z1381⟩,⟨(R u113 Z2531 113),Z6628,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z7683 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z488,Z4510,Z488,Z488⟩,⟨Z1783,(R Z5256 u84 84),Z1783,Z1783⟩,⟨(R u49 Z2706 49),(R (R Z6902 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3561⟩,⟨⟨Z682,(R Z4814 u72 72),Z682,Z682⟩,⟨(R Z1946 u40 40),(R Z5416 u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7049 u18 18) u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1072 u86 86),Z5000,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2317 u47 47),Z6088,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3163 127),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4290 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1409,Z5155,Z1409,Z1409⟩,⟨(R u113 Z2568 113),Z6729,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3380,Z7764,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z519 15),Z4646,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1820,(R Z5300 u84 84),Z1820,Z1820⟩,⟨Z2762,(R Z6959 u92 92),Z2762,Z2762⟩,Z3633⟩,⟨⟨(R u94 Z716 94),(R Z4892 u72 72),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z5548,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z2965,Z7170,Z2965,Z2965⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R Z4924 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z2168 106),(R Z5675 u102 102),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3010 106),(R (R Z7201 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4132,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1235,Z5046,Z1235,Z1235⟩,⟨(R u48 Z2362 48),(R (R Z6220 u18 18) u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3220,Z7596,Z3220,Z3220⟩⟩,⟨⟨Z406,Z4362,Z406,Z406⟩,⟨(R u96 (R u94 Z1539 94) 96),(R (R Z5200 u84 84) u86 86),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u113 Z2634 113),(R Z6806 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3455,Z7852,Z3455,Z3455⟩⟩,⟨⟨Z586,(R Z4743 u72 72),Z586,Z586⟩,⟨(R Z1868 u108 108),(R Z5346 u86 86),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2814 63),Z7005,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3986 u72 72) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,(R Z4944 u86 86),Z937,Z937⟩,⟨Z2192,(R Z5806 u102 102),Z2192,Z2192⟩,⟨Z3068,(R (R (R Z7234 u18 18) u82 82) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z227 65),(R Z4198 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1310 u18 18) u30 30),(R Z5070 u84 84),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R Z6552 u108 108),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u127 Z3255 127),Z7629,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z459,Z4448,Z459,Z459⟩,⟨Z1712,(R Z5232 u84 84),Z1712,Z1712⟩,⟨Z2681,Z6846,Z2681,Z2681⟩,Z3521⟩,⟨⟨(R u15 Z634 15),(R (R Z4778 u72 72) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1922 u102 102),(R (R Z5387 u86 86) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2880 u40 40),Z7034,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4048 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z992 u18 18) u24 24),Z4976,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u48 Z2248 48),(R Z5984 u92 92),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R Z7263 u18 18) u82 82),(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z270,(R Z4257 u86 86),Z270,Z270⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5106 u102 102),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2535 113),Z6672,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,Z7733,Z3325,Z3325⟩⟩,⟨⟨(R u106 Z498 106),Z4582,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1788,(R Z5272 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2731 113),(R (R Z6908 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3575⟩,⟨⟨(R Z694 u30 30),(R Z4821 u72 72),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1977,Z5497,Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R Z7095 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3767⟩⟩,⟨⟨⟨Z147,Z4081,Z147,Z147⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),Z5015,(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z2327,Z6136,Z2327,Z2327⟩,⟨Z3175,(R (R Z7290 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z317 15),(R Z4302 u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1468 u30 30),(R Z5162 u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2573 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3395,(R Z7788 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z544 79),Z4688,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1827,(R Z5306 u84 84),Z1827,Z1827⟩,⟨Z2771,(R Z6972 u92 92),Z2771,Z2771⟩,Z3641⟩,⟨⟨(R u15 Z727 15),(R Z4901 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u112 112),(R Z5556 u102 102),(R (R u104 (R Z2081 u72 72) 104) u112 112),(R (R u104 (R Z2081 u72 72) 104) u112 112)⟩,⟨(R Z2986 u42 42),(R (R Z7178 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4929 u84 84),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u106 Z2172 106),(R Z5759 u102 102),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3025 63),(R (R Z7219 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4140,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1262,Z5054,Z1262,Z1262⟩,⟨(R u106 Z2380 106),Z6292,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3224 u128 128),Z7601,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u1 Z421 1),Z4374,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5206 u84 84) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,(R Z6813 u108 108),Z2647,Z2647⟩,Z3462⟩,⟨⟨Z591,(R Z4749 u72 72),Z591,Z591⟩,⟨Z1880,(R (R Z5354 u86 86) u102 102),Z1880,Z1880⟩,⟨(R u127 Z2834 127),Z7012,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3996 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R Z4950 u86 86),Z961,Z961⟩,⟨Z2204,(R Z5816 u102 102),Z2204,Z2204⟩,⟨Z3085,(R (R Z7248 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z238 65),(R Z4216 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1324,(R Z5074 u86 86),Z1324,Z1324⟩,⟨(R u49 Z2522 49),Z6572,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7656 u92 92),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨Z471,Z4466,Z471,Z471⟩,⟨(R Z1736 u42 42),(R (R Z5238 u84 84) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2694,(R Z6875 u108 108),Z2694,Z2694⟩,Z3531⟩,⟨⟨(R u79 Z656 79),(R (R Z4785 u72 72) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1931,(R Z5395 u86 86),Z1931,Z1931⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7038 u18 18) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4056 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1048,Z4985,Z1048,Z1048⟩,⟨(R u48 Z2259 48),Z6016,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3127 63),(R (R Z7269 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4262 u86 86),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1393 u95 95),Z5113,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2540 113),Z6696,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3339,(R Z7743 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u106 Z503 106),(R Z4600 u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1799,(R (R Z5277 u84 84) u102 102),Z1799,Z1799⟩,⟨(R u113 Z2739 113),(R (R Z6913 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3591⟩,⟨⟨Z702,(R Z4832 u72 72),Z702,Z702⟩,⟨(R (R Z2002 u40 40) u47 47),Z5518,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u113 Z2943 113),(R Z7102 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3793⟩⟩,⟨⟨⟨Z155,Z4092,Z155,Z155⟩,⟨Z1129,Z5020,Z1129,Z1129⟩,⟨Z2341,Z6164,Z2341,Z2341⟩,⟨Z3194,Z7330,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z341 79),(R Z4306 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1478 94),Z5178,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2595 49),(R (R Z6755 u18 18) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3413,(R Z7810 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z555 79),Z4708,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1834,(R Z5313 u86 86),Z1834,Z1834⟩,⟨Z2778,(R Z6979 u92 92),Z2778,Z2778⟩,Z3647⟩,⟨⟨(R u15 Z732 15),Z4906,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2096,Z5572,Z2096,Z2096⟩,⟨(R Z2991 u42 42),(R (R Z7185 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4935 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2182 106),Z5777,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3049 127),(R (R Z7224 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z199 1),Z4168,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1285,(R Z5058 u84 84),Z1285,Z1285⟩,⟨(R (R Z2398 u102 102) u112 112),Z6448,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3237 63),Z7608,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4398,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5220 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,Z6817,Z2665,Z2665⟩,Z3498⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z4754 u72 72),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1896,(R Z5376 u86 86),Z1896,Z1896⟩,⟨(R u127 Z2846 127),Z7025,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4018 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R Z4957 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2229,Z5856,Z2229,Z2229⟩,⟨Z3091,(R (R Z7253 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z249,(R Z4230 u84 84),Z249,Z249⟩,⟨Z1343,(R (R Z5079 u86 86) u102 102),Z1343,Z1343⟩,⟨(R u113 Z2527 113),Z6608,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R (R Z7678 u92 92) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4482,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u106 Z1758 106),(R Z5246 u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2698 u84 84),(R (R Z6884 u18 18) u82 82),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3542⟩,⟨⟨(R u79 Z660 79),(R (R Z4796 u72 72) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1941,(R Z5409 u86 86),Z1941,Z1941⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7044 u18 18) u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1065,Z4990,Z1065,Z1065⟩,⟨(R Z2266 u42 42),Z6068,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3152 127),(R (R Z7282 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4278 u86 86) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1402,Z5125,Z1402,Z1402⟩,⟨(R u49 Z2544 49),Z6723,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3355,Z7757,Z3355,Z3355⟩⟩,⟨⟨Z512,(R Z4616 u102 102),Z512,Z512⟩,⟨Z1814,(R (R Z5283 u84 84) u102 102),Z1814,Z1814⟩,⟨Z2750,Z6919,Z2750,Z2750⟩,Z3596⟩,⟨⟨Z706,(R Z4867 u72 72),Z706,Z706⟩,⟨(R u104 Z2009 104),Z5530,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2953 113),(R Z7112 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3810⟩⟩,⟨⟨⟨Z161,Z4114,Z161,Z161⟩,⟨(R u88 Z1158 88),(R Z5026 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2345,(R (R Z6184 u18 18) u82 82),Z2345,Z2345⟩,⟨(R Z3201 u30 30),Z7360,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z349 u72 72),Z4314,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u94 Z1482 94),Z5190,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2608 49),(R (R Z6761 u18 18) u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3420,(R Z7843 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z565,(R (R Z4734 u72 72) u84 84),Z565,Z565⟩,⟨Z1848,(R Z5330 u86 86),Z1848,Z1848⟩,⟨(R Z2801 u86 86),Z6993,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3661⟩,⟨⟨(R u79 Z747 79),Z4915,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2108 u42 42),Z5580,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z2997 106),(R (R (R Z7190 u18 18) u82 82) u92 92),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29250 ok29250)
