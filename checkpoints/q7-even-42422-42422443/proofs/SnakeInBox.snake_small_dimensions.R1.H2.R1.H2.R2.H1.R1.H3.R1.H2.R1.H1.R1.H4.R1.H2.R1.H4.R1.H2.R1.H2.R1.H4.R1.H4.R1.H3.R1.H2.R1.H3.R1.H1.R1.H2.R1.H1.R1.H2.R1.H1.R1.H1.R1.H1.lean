import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s40192 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 8560172056890246201400) (lf 57349)) (node (lf 59927477723179) (lf 864776894657396764) (lf 59927477723179) (lf 59927477723179)) (node (lf 59929625468997) (lf 117659958689846) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722712109) (lf 1099000918181838922) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624369291) (lf 3277173) (lf 13624369291) (lf 13624369291)) (node (lf 103916265447573) (lf 102258474057768) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133264076869) (lf 123159664394326) (lf 51133264076869) (lf 51133264076869)) (node (lf 1135043461982863540) (lf 13288128524) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12147990677) (lf 138549404860460) (lf 12147990677) (lf 12147990677)) (node (lf 7010609527555859234970) (lf 138546787287080) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 9150566962934502342742) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 9002857866071852417044) (lf 2072701) (lf 2072701))) (node (node (lf 270363) (lf 9150287701274697891856) (lf 270363) (lf 270363)) (node (lf 1728707) (lf 1117004865827602476) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 14966636582) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 108864268189756) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3162451) (lf 1098979471933669432) (lf 1335435)) (node (lf 8781505959233624260750) (lf 1134992876326191132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532717199) (lf 9298023806540972556346) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 122610311331932) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 3506557) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669479) (lf 819754091852234792) (lf 135802102669479) (lf 135802102669479)) (node (lf 103366625961301253300994070) (lf 8855365009061525962828) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781943) (lf 1098979471933243404) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416376981) (lf 12483584058) (lf 12416376981) (lf 12416376981)) (node (lf 35738221977645) (lf 819754091852234796) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725987057693) (lf 1004384089891045384) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104597278908) (lf 972858890620960788) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 999903581216882830) (lf 918813493921415184) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 12027736546106338197510) (lf 1117024657037197356) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693637) (lf 13556768842) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 111063962566726) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 8560199085085080240196) (lf 2617319431)) (node (lf 102816619602099) (lf 9298023790048298139676) (lf 102816619602099) (lf 102816619602099)) (node (lf 7584096273) (lf 119859653066816) (lf 7584096273) (lf 7584096273)) (node (lf 7852679219) (lf 108860778528776) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973581) (lf 918823944650850332) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136297) (lf 1116992771199516712) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882133) (lf 9298167931624653324364) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445145505848) (lf 990907372917112844) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107144219) (lf 688163) (lf 6107144219) (lf 6107144219)) (node (lf 106115557138589) (lf 1008906378532012076) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103053652125) (lf 107758515421196) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958111) (lf 134151559610406) (lf 1958111) (lf 1958111))) (node (node (lf 88859811120682653817520134) (lf 123154966773776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 102266661453876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 16375513183) (lf 16577781959) (lf 16577781959)) (node (lf 3522863) (lf 14496399448) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1188959098322862084) (lf 3309923) (lf 1098989367538319434) (lf 1188959098322862084)) (node (lf 64325255864371) (lf 7896134290838605381660) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410953375891) (lf 136353133035596) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528305913909) (lf 8117513223126915891208) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 102265520603180) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780468) (lf 14630469672) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 104576584825608357357895706) (lf 8855446074954330406990) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1121530463204868280) (lf 115458653700116) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 51131384569877) (lf 1080977167783411747) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 1135012667535654956) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 1004393986301149204) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 118759201898546) (lf 3195139) (lf 3195139))) (node (node (lf 1333122668064743432) (lf 1008885487811330064) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 5167996997) (lf 9298077846437966217268) (lf 5167996997) (lf 5167996997)) (node (lf 131957033582820) (lf 1044942872669577284) (lf 131957033582820) (lf 131957033582820)) (node (lf 3473723) (lf 8560118005998136262698) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 90119) (lf 3293511) (lf 909828287046959160) (lf 90119)) (node (lf 1351139265865949226) (lf 1008892084880736284) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 121509793849541) (lf 918834385179476022) (lf 121509793849541) (lf 121509793849541)) (node (lf 68726792233005) (lf 1004423677276291154) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957888523) (lf 3375481) (lf 24740957888523) (lf 24740957888523)) (node (lf 846777897163571348) (lf 113254932512808) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 48933972254741) (lf 123159932829786) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 14764703756) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 864790095440904244) (lf 3691175955) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 1080987063388209192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555816989) (lf 9298167939321234718810) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 8117450179329202356244) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221199) (lf 810727101253877776) (lf 221199) (lf 221199)) (node (lf 11953940561512599404548) (lf 117653516222508) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892515) (lf 11946156082) (lf 1892515) (lf 1892515)) (node (lf 3195157) (lf 120958896275516) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3342675) (lf 882808888305942588) (lf 1089541)) (node (lf 16174817425) (lf 100066027552796) (lf 16174817425) (lf 16174817425)) (node (lf 1071978770998050958) (lf 117660227125306) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 828737101985054728) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 3408255) (lf 5301985295) (lf 5301985295)) (node (lf 135801968320663) (lf 918833285130780712) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 981896874993287244) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440393833) (lf 103361341259788) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14564139159) (lf 1008908582051905594) (lf 14564139159) (lf 14564139159)) (node (lf 68723839311917) (lf 918833285130780716) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718491165) (lf 1004413776705437704) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056863) (lf 93469628776486) (lf 1056863) (lf 1056863))) (node (node (lf 4362346513) (lf 1116971880478507024) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 112161863598126) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547845) (lf 14497079384) (lf 16443547845) (lf 16443547845)) (node (lf 3375401) (lf 134153707094086) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 8117513256112264724548) (lf 9597689991)) (node (lf 133603213615283) (lf 117658213859356) (lf 133603213615283) (lf 133603213615283)) (node (lf 1513271053890715664) (lf 138551351017536) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 16443662547) (lf 120955406614536) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731948680) (lf 4496654376) (lf 9731948680) (lf 9731948680)) (node (lf 66524816023593) (lf 1008908577555300392) (lf 66524816023593) (lf 66524816023593)) (node (lf 1549291054346977364) (lf 981897974504915022) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905775554745) (lf 120953527566348) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550643867) (lf 15033720928) (lf 12550643867) (lf 12550643867)) (node (lf 864795044787683484) (lf 918836583665713196) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 9298167940976811278492) (lf 115455096930316) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658067577) (lf 107763548586026) (lf 8658067577) (lf 8658067577))) (node (node (lf 127005875298439) (lf 7600977371862391160848) (lf 127005875298439) (lf 127005875298439)) (node (lf 113813212455051) (lf 112162266251316) (lf 113813212455051) (lf 113813212455051)) (node (lf 1908841) (lf 1099000916034355242) (lf 1908841) (lf 1908841)) (node (lf 3309875) (lf 134155183489116) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1188972292932182020) (lf 3228009) (lf 9003002015344788996178) (lf 1188972292932182020)) (node (lf 33538930286613) (lf 1008892084881096732) (lf 33538930286613) (lf 33538930286613)) (node (lf 1089990970752647314) (lf 119860592590926) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434528969722038816768052) (lf 9932275724) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7748434236364146507923) (lf 1597484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 16912449576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 981902372551442516) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255332443) (lf 9932996628) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127663781805736280076) (lf 117658683621460) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 14362001452) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709958095064) (lf 1004410478975811604) (lf 123709958095064) (lf 123709958095064)) (node (lf 3285391) (lf 134152364916786) (lf 3285391) (lf 3285391))) (node (node (lf 90068884478223274941366282) (lf 8265105194513416765456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688581) (lf 1135006070466052148) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255283307) (lf 1004413780866187334) (lf 8255283307) (lf 8255283307)) (node (lf 3408193) (lf 8560118010396182773810) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 945857084065988664) (lf 1106053)) (node (lf 11745452199) (lf 837755296490553372) (lf 11745452199) (lf 11745452199)) (node (lf 14765629642) (lf 9150593966940080570422) (lf 14765629642) (lf 14765629642)) (node (lf 110016824868412175078228012) (lf 1099000918718709842) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42334217707533) (lf 3506553) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098981675520925844) (lf 123151745122344) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 64327672045589) (lf 131956428636256) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 828753594659684364) (lf 7986667575) (lf 7986667575))) (node (node (lf 1499287) (lf 1135006073083625524) (lf 1499287) (lf 1499287)) (node (lf 35738222026781) (lf 1135039055815114792) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605901) (lf 1826879) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792886373586534460) (lf 909808495837659156) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269903) (lf 918813493921382416) (lf 1269903) (lf 1269903)) (node (lf 125358017388738) (lf 138546787287084) (lf 125358017388738) (lf 125358017388738)) (node (lf 1990851) (lf 12819333180) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 108864805060676) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3539285) (lf 9002956967253887303740) (lf 1409392645)) (node (lf 131954281660560) (lf 7527109337371195686940) (lf 131954281660560) (lf 131954281660560)) (node (lf 7583948877) (lf 136351925076026) (lf 7583948877) (lf 7583948877)) (node (lf 8855513644349823500462) (lf 7748299118475156291592) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892722831) (lf 927831143100301328) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651826838) (lf 981883680853491752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 1135019264605585484) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 990899676335603724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14564139145) (lf 105564055699520) (lf 14564139145) (lf 14564139145)) (node (lf 68723570810909) (lf 981883680853491756) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218715) (lf 122604674187272) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 107763280150566) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 352291) (lf 105562780467216) (lf 352291) (lf 352291)) (node (lf 1035941177349128326) (lf 136351119769646) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274535) (lf 14967079004) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 134153975529546) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 8117540277710028996676) (lf 11208351879)) (node (lf 6863008549520194945170) (lf 136349911810076) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 50033483997203) (lf 8265123235300205346880) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315731) (lf 6789149491433807593480) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570224147) (lf 1335336) (lf 5570224147) (lf 5570224147)) (node (lf 136901614297269) (lf 12885426216) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711885015) (lf 8265105228598277226574) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238745) (lf 91269397528596) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550627467) (lf 927853684363739212) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898681500) (lf 1116994970222805036) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 794719) (lf 120952655151116) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 118758665027626) (lf 8658034801) (lf 8658034801))) (node (node (lf 1035927981061849222) (lf 9150503874056812068880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 119858847760436) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807751488355205487820840) (lf 1004413779926663224) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359031) (lf 6789167522324991524902) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138699) (lf 3195245) (lf 9003002018643323879512) (lf 1138699)) (node (lf 11363464596172608782356) (lf 8855401011470265925660) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 64327403610195) (lf 138552290541646) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641320629) (lf 81371108376588) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182981059645553156114) (lf 112163272884268) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 138001394393267) (lf 1080976068271767592) (lf 138001394393267) (lf 138001394393267)) (node (lf 120410684874907) (lf 1117012562409111636) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 7969822183543728963604) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230805) (lf 1080987066810892384) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115624304824) (lf 16643981356) (lf 106115624304824) (lf 106115624304824)) (node (lf 942181) (lf 1004418175557320724) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 111063023042616) (lf 3178761) (lf 3178761))) (node (node (lf 129204361715851) (lf 8855446040869469945872) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132458688525) (lf 105565330604086) (lf 51132458688525) (lf 51132458688525)) (node (lf 7181262891) (lf 1099000917913403462) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 8117414170323392626744) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 9002983986652628320312) (lf 1138823)) (node (lf 16040452263) (lf 85767544471580) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 864793388674187322) (lf 5302214727) (lf 5302214727)) (node (lf 7584210991) (lf 118754504335448) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107957927) (lf 11677319208) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 138554572243056) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 972878680487821324) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 927841589735833654) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860085) (lf 918829986595848236) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057749) (lf 127556167467103) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664395965) (lf 945837292856688660) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564823) (lf 1080943082922639376) (lf 1564823) (lf 1564823)) (node (lf 1026932878448541828) (lf 1135026961187029036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315726437) (lf 13154115652) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 120959433146436) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 8560280145480326545468) (lf 13221568645)) (node (lf 32439284441139) (lf 7527136358968959959068) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583948817) (lf 112163071557696) (lf 7583948817) (lf 7583948817)) (node (lf 16175194345) (lf 97865662087176) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706439) (lf 89620667007004) (lf 13892706439) (lf 13892706439)) (node (lf 31339772813353) (lf 12214255656) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061472918) (lf 8855419052257054507084) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943320) (lf 990902974870536204) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 118759605059720) (lf 13690830883) (lf 118759605059720) (lf 118759605059720)) (node (lf 139101174472891) (lf 864791188308672556) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053766813) (lf 778252) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 118758396592166) (lf 2056383) (lf 2056383))) (node (node (lf 1466531) (lf 113259361976336) (lf 1466531) (lf 1466531)) (node (lf 50033081294923) (lf 819754093865517108) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257863) (lf 1564780) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 14093746258) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 9003002007648207601732) (lf 13356032135)) (node (lf 8929061901273685835922) (lf 8265060165114212745244) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438002440724053245970) (lf 117661435084876) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 7748515291257270468616) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 136350381572136) (lf 10403094675) (lf 10403094675)) (node (lf 12953526453) (lf 13690830888) (lf 12953526453) (lf 12953526453)) (node (lf 51133398278219) (lf 8265123242996786741326) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933528) (lf 103364025614356) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1286173) (lf 1080976071694614604) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 105558753935404) (lf 516143) (lf 516143)) (node (lf 1843423) (lf 134155384815628) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 134151828045866) (lf 8657969217) (lf 8657969217))) (node (node (lf 57727112241161) (lf 8855364976076177129488) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 138550545711156) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803303) (lf 909834883244310596) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309881) (lf 8560118003799113007142) (lf 3309881) (lf 3309881)))) (node (node (node (lf 5033517067) (lf 3342701) (lf 5033517067) (lf 5033517067)) (node (lf 134702591025331) (lf 9150593952646429409308) (lf 134702591025331) (lf 134702591025331)) (node (lf 51132995624981) (lf 16107044948) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641205941) (lf 11945787404) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537312403) (lf 123156241842220) (lf 10537312403) (lf 10537312403)) (node (lf 102816351084699) (lf 1008919572671741992) (lf 102816351084699) (lf 102816351084699)) (node (lf 8191345281055680184474) (lf 1135030259721961556) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 9002839851673342902292) (lf 16846250203) (lf 16846250203))) (node (node (lf 120956816408724) (lf 85771570872336) (lf 120956816408724) (lf 120956816408724)) (node (lf 680003) (lf 963882476215304236) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 122605479493652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 127555697705016) (lf 3293449) (lf 3293449))) (node (node (lf 1053937981793255562) (lf 783712100156768284) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5167947789) (lf 9150449851752004452406) (lf 5167947789) (lf 5167947789)) (node (lf 16846250155) (lf 1004423676739420234) (lf 16846250155) (lf 16846250155)) (node (lf 3227973) (lf 7453367412465659838520) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 882806689282687032) (lf 90117)) (node (lf 59926403964941) (lf 10469310492) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132458639373) (lf 123157516910646) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930637) (lf 972892974609006674) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 3309941) (lf 13624500363) (lf 13624500363)) (node (lf 134702859493557) (lf 105557411594280) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327672078421) (lf 131955757547606) (lf 64327672078421) (lf 64327672078421)) (node (lf 1117027414004498612) (lf 13556596748) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12147925125) (lf 11678277678) (lf 12147925125) (lf 12147925125)) (node (lf 9224227824150620029098) (lf 1008923970718318632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555817045) (lf 9298140915524447191126) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 7453367392674450538516) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270359) (lf 9297861653864642740240) (lf 270359) (lf 270359)) (node (lf 1613893) (lf 1135019264605519916) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 12819185706) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 111063291478076) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3195219) (lf 7453367414664683094076) (lf 1597579)) (node (lf 12953444497) (lf 95667980976156) (lf 12953444497) (lf 12953444497)) (node (lf 131405532684431) (lf 112162668904506) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 127550597431391) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 3539325) (lf 5301739535) (lf 5301739535)) (node (lf 100617327796375) (lf 837768490630152232) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 9150512914241415659596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 882808885621522444) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563860629) (lf 918836589504331834) (lf 14563860629) (lf 14563860629)) (node (lf 35738221977629) (lf 837768490630152236) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556749) (lf 12818907144) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056891) (lf 9002983966861419020308) (lf 1056891) (lf 1056891))) (node (node (lf 2214830097) (lf 927820693310373904) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 1135043453861691436) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 14966931530) (lf 7852564549) (lf 7852564549)) (node (lf 3260711) (lf 120959567364166) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 909834884116725828) (lf 4764803079)) (node (lf 100617462112403) (lf 112160655638556) (lf 100617462112403) (lf 100617462112403)) (node (lf 1513271053890732108) (lf 123158187999296) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 7718199347) (lf 111059801817096) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140957193) (lf 1134996726765027356) (lf 1140957193) (lf 1140957193)) (node (lf 35737953542185) (lf 1135007169977434152) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526963769431) (lf 9150666036628746534988) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955257345633878072) (lf 1098993765584617484) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107389979) (lf 1335380) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472885) (lf 1116992771199516716) (lf 139101174472885) (lf 139101174472885)) (node (lf 1135030266232520908) (lf 122608700391436) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1958079) (lf 97867943788586) (lf 1958079) (lf 1958079))) (node (node (lf 100617059360903) (lf 131951059927056) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233316286277107722) (lf 105565196386356) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781927) (lf 16376389748) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 134154915053656) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061023700435124228) (lf 3342691) (lf 8117540285406610391122) (lf 9740061023700435124228)) (node (lf 33538661834773) (lf 9150512887853136592924) (lf 33538661834773) (lf 33538661834773)) (node (lf 1089990970954113218) (lf 138552156323916) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329169461) (lf 9002956938666584981512) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013756563) (lf 105564055535660) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 15033172008) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 9150593980134220103758) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 118757188632596) (lf 2056315) (lf 2056315))) (node (node (lf 85835946946058649289785356) (lf 1080977171206242382) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581121) (lf 13690830892) (lf 1581121) (lf 1581121)) (node (lf 6510321753) (lf 1004400583371014164) (lf 6510321753) (lf 6510321753)) (node (lf 3219847) (lf 120958225186866) (lf 3219847) (lf 3219847))) (node (node (lf 1400875) (lf 1080943082922999824) (lf 1400875) (lf 1400875)) (node (lf 6241755211) (lf 8265069185507607035956) (lf 6241755211) (lf 6241755211)) (node (lf 136355080093924) (lf 107759388057668) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506491) (lf 828755797172748330) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 7969939296925250109496) (lf 155655)) (node (lf 1433647) (lf 1116978477548240924) (lf 1433647) (lf 1433647)) (node (lf 120960038027460) (lf 9150503894947532996662) (lf 120960038027460) (lf 120960038027460)) (node (lf 110016824881924623630630988) (lf 1044950569250971730) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 15944059559941) (lf 3424633) (lf 15944059559941) (lf 15944059559941)) (node (lf 1098981675520925874) (lf 5637505064) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327403610133) (lf 131956025983066) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147479) (lf 15570108428) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 12080930868) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 1117015860944044072) (lf 1548349) (lf 1548349)) (node (lf 51133398294605) (lf 9298276037806919712880) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658288700) (lf 8560172037099036901396) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778267) (lf 819734300642836496) (lf 778267) (lf 778267)) (node (lf 11953940565910645915652) (lf 119852807913516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990891) (lf 14966734898) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 127555966140476) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3375445) (lf 9002893916859104002108) (lf 872488965)) (node (lf 12886327440) (lf 7600878299267658596380) (lf 12886327440) (lf 12886327440)) (node (lf 1071978770998018190) (lf 119859250413626) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 74774038544392) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 3506559) (lf 9731956875) (lf 9731956875)) (node (lf 7010591510958326464662) (lf 927840484519739432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 1008918473160163404) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440295513) (lf 909834881834975244) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12416360585) (lf 1135009371618508858) (lf 12416360585) (lf 12416360585)) (node (lf 68723839311901) (lf 927840484519739436) (lf 68723839311901) (lf 68723839311901)) (node (lf 105181121531399715726983244) (lf 1004418174752014344) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1007735) (lf 97867675353126) (lf 1007735) (lf 1007735))) (node (node (lf 6509830161) (lf 98965710602256) (lf 6509830161) (lf 6509830161)) (node (lf 127007486173319) (lf 113261375242286) (lf 127007486173319) (lf 127007486173319)) (node (lf 134155989721284) (lf 14496292952) (lf 134155989721284) (lf 134155989721284)) (node (lf 3424553) (lf 118760812511306) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10134560903) (lf 3244381) (lf 8560235113882099269700) (lf 10134560903)) (node (lf 102816619585683) (lf 119857237147676) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728595) (lf 9150503900445091135552) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 127552476479496) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 100066497314856) (lf 1204243) (lf 1204243)) (node (lf 11511308769138242388008) (lf 1080966172666970152) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1549304248486510676) (lf 1008919572671791182) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 136905775456473) (lf 1098999263142838284) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698127515) (lf 15033983072) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898730676) (lf 102260219002924) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1135028616763637916) (lf 122609640030220) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067569) (lf 108863060230186) (lf 8658067569) (lf 8658067569))) (node (node (lf 819750800901554310) (lf 918813494458548240) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314784459) (lf 113261777895476) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500754985) (lf 1004413779524010034) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326259) (lf 15570141288) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9731907719) (lf 3309929) (lf 9003056058540317540434) (lf 9731907719)) (node (lf 64325524332597) (lf 1080949679992766492) (lf 64325524332597) (lf 64325524332597)) (node (lf 8929206034056095482002) (lf 123159127523406) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676543674628493180980) (lf 882786895388639244) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1220629) (lf 112155286667299) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 927853678659469352) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 1008923970718318676) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 134150351650836) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663780156267462668) (lf 119857706909780) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705601568) (lf 14630469676) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15101313244) (lf 1004411578487455764) (lf 15101313244) (lf 15101313244)) (node (lf 3293443) (lf 103366441533496) (lf 3293443) (lf 3293443))) (node (node (lf 90068884532266470469812234) (lf 9150548910053085855760) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928551710789) (lf 8265123228703135580212) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 1004418178912763974) (lf 7315742795) (lf 7315742795)) (node (lf 3440961) (lf 7231970454783723536440) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 9002956965054864048184) (lf 1138821)) (node (lf 11745452175) (lf 864776894657429532) (lf 11745452175) (lf 11745452175)) (node (lf 120960038027460) (lf 9298276005921082507318) (lf 120960038027460) (lf 120960038027460)) (node (lf 110016824881924623227781164) (lf 990910671653404760) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 42334217805837) (lf 3539321) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 131948911886376) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 136354475212896) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 91266713174028) (lf 16712130803) (lf 16712130803))) (node (node (lf 1761431) (lf 837769597188259894) (lf 1761431) (lf 1761431)) (node (lf 68723839311931) (lf 1135043453861691432) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398229021) (lf 107764958093380) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245789) (lf 7969939277134040809492) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1564827) (lf 927820693310341136) (lf 1564827) (lf 1564827)) (node (lf 112163408068740) (lf 1117010363385823276) (lf 112163408068740) (lf 112163408068740)) (node (lf 1990819) (lf 12617244732) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 111063828348996) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 8117540273311982485564) (lf 4630618117)) (node (lf 131954281660560) (lf 9150422815860589019164) (lf 131954281660560) (lf 131954281660560)) (node (lf 5302231057) (lf 138550948364346) (lf 5302231057) (lf 5302231057)) (node (lf 1974385) (lf 9002677715489687502856) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 1008895936393117712) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 1008905279020367912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 8265105227498765598796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528305946681) (lf 1044942872669356044) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 101165137297544) (lf 963875884313002048) (lf 101165137297544) (lf 101165137297544)) (node (lf 68723570745373) (lf 1008905279020367916) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890977949) (lf 81370235961356) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 108862791794726) (lf 2056439) (lf 2056439))) (node (node (lf 417827) (lf 7527136352371890192400) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 7084369478396991160372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 15570821224) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 118761349382226) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 972885278900027460) (lf 13355835527)) (node (lf 8929061901273753084066) (lf 138548935098396) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 63228026216531) (lf 9150593972437638709312) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 7231952413996934955016) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570256915) (lf 112161125400616) (lf 5570256915) (lf 5570256915)) (node (lf 12953526455) (lf 918839882200645672) (lf 12953526455) (lf 12953526455)) (node (lf 16711950553) (lf 8855401038958056620110) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238713) (lf 93468420816916) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111115) (lf 112155823800355) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 1135009369000722476) (lf 532543) (lf 532543)) (node (lf 778331) (lf 12818677772) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 120957688315946) (lf 8658034785) (lf 8658034785))) (node (node (lf 8486322024707295297670) (lf 9298077826646756917264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 123157382692916) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282160193960349040680) (lf 1004418177973239864) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424567) (lf 9002776811174164250662) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1812045835) (lf 3244397) (lf 1099005860212736104) (lf 1812045835)) (node (lf 11363716799950966136882) (lf 8265123215508996046876) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 48933972369429) (lf 14362001492) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664576181) (lf 1098959680723648524) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182981059645083369476) (lf 113260637044780) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916399583387) (lf 1117004865827602472) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855771) (lf 1135026961187029076) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598971) (lf 8117396136133673811988) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730843) (lf 1135030262339436640) (lf 121508719730843) (lf 121508719730843)) (node (lf 565315) (lf 16912449580) (lf 565315) (lf 565315)) (node (lf 942183) (lf 1004421474092253204) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 115461069619256) (lf 3211529) (lf 3211529))) (node (node (lf 129205167022219) (lf 9150593946049359642640) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551710733) (lf 7527136373262611120182) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 1004418179181199434) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 8560136028093227171896) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 9003002001051137835064) (lf 1204359)) (node (lf 96218744414351) (lf 981870486713892892) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449731143) (lf 8043645209526441345082) (lf 7449731143) (lf 7449731143)) (node (lf 7449927727) (lf 122610042896472) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017453136398098442) (lf 3391869) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101717107957911) (lf 918829986595848232) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587207) (lf 138555109113976) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 990893079265738764) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 1008906383028650038) (lf 14429642887) (lf 14429642887)) (node (lf 33539064438813) (lf 95663149137964) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555767837) (lf 12818677855) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105000128732) (lf 9002956945263654748180) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1826967) (lf 1116971880478474256) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 1080987063388209196) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 14966882372) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 127556503011396) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 9003002003250161090620) (lf 13221666949)) (node (lf 30240126951443) (lf 8043645193033766928412) (lf 30240126951443) (lf 30240126951443)) (node (lf 7584096333) (lf 113262583201856) (lf 7584096333) (lf 7584096333)) (node (lf 16175186152) (lf 101164197019656) (lf 16175186152) (lf 16175186152))) (node (node (lf 13892968591) (lf 819744752848519196) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136309) (lf 918834384642424872) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 9298140910026889052236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 1044946171204288524) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 118759605043336) (lf 13691543628) (lf 118759605043336) (lf 118759605043336)) (node (lf 103916399665309) (lf 12214255660) (lf 103916399665309) (lf 103916399665309)) (node (lf 139103322218701) (lf 1826828) (lf 139103322218701) (lf 139103322218701)) (node (lf 2023663) (lf 120957419880486) (lf 2023663) (lf 2023663))) (node (node (lf 1368103) (lf 9664364560) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 7896026217641687826484) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257831) (lf 884831) (lf 15638257831) (lf 15638257831)) (node (lf 3408175) (lf 134154512400466) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 1044942872938086468) (lf 7305658333200028598407)) (node (lf 1482805) (lf 9150503880653881835548) (lf 1482805) (lf 1482805)) (node (lf 102158438020455122562727954) (lf 119860458373196) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867123) (lf 8117450172732132589576) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013707411) (lf 138549404860456) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184565) (lf 13825065000) (lf 136902151184565) (lf 136902151184565)) (node (lf 67626206978123) (lf 8855419053356566134862) (lf 67626206978123) (lf 67626206978123)) (node (lf 1121531563521933496) (lf 107762072190996) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18143888187405) (lf 1080976073842098252) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581247) (lf 981890277923356716) (lf 1581247) (lf 1581247)) (node (lf 1827035) (lf 12819005460) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 101167015591986) (lf 8657838145) (lf 8657838145))) (node (node (lf 57728185999369) (lf 9150512881256066826256) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058123378647646346) (lf 918833285667848244) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803301) (lf 945863680263340100) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359035) (lf 828753598149492774) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 103915996995733) (lf 9298167905236374257692) (lf 103915996995733) (lf 103915996995733)) (node (lf 64327135158341) (lf 16643981396) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461493) (lf 12348489740) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147925139) (lf 131952334995500) (lf 12147925139) (lf 12147925139)) (node (lf 138001260109995) (lf 1080977167783411752) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675162) (lf 1117024657037197396) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 7231970434992514236436) (lf 16846250171) (lf 16846250171))) (node (node (lf 990895282651873428) (lf 702640712344371216) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1614019) (lf 981896874993221676) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1098983322371915796) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 12348915768) (lf 3326217) (lf 3326217))) (node (node (lf 1053944578863022218) (lf 810733698323644444) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7315628109) (lf 112162400469046) (lf 7315628109) (lf 7315628109)) (node (lf 15772246187) (lf 1044946171204460618) (lf 15772246187) (lf 15772246187)) (node (lf 3260741) (lf 7748515317645549535288) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 9002893914660080746552) (lf 155653)) (node (lf 59927477723149) (lf 918820090991149084) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551661581) (lf 131953610063926) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 1004421478253002834) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 909820593553129611) (lf 3342709) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 134702591025301) (lf 360488) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133264076821) (lf 136353804124246) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135041812513980596) (lf 14093533196) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516339626117) (lf 819754099167117364) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150620029082) (lf 1135024762163740712) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555817037) (lf 8855446079352376918102) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366077) (lf 7748515297854340235284) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778273) (lf 79167790317584) (lf 778273) (lf 778273)) (node (lf 11953940565911115702338) (lf 1008919572671741996) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925351) (lf 11409285162) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 115461338054716) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3227987) (lf 7748515319844572790844) (lf 1335443)) (node (lf 16174817455) (lf 6862999529118679597084) (lf 16174817455) (lf 16174817455)) (node (lf 1071978770998051014) (lf 113262180548666) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 134155384815724) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723147) (lf 3359103) (lf 5301723147) (lf 5301723147)) (node (lf 135801968418983) (lf 864790088797028392) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748167) (lf 9298086866831360507980) (lf 119311441748167) (lf 119311441748167)) (node (lf 9150697582724241866934) (lf 909830483788398604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416376969) (lf 927843788759089210) (lf 12416376969) (lf 12416376969)) (node (lf 68723839311925) (lf 864790088797028396) (lf 68723839311925) (lf 68723839311925)) (node (lf 51132995575837) (lf 9127583752) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056887) (lf 9003001981259928535060) (lf 1056887) (lf 1056887))) (node (node (lf 4362346525) (lf 79170474704912) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 98967723868206) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 14093639762) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 127556637229126) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 9002920942854914785348) (lf 4764917767)) (node (lf 133602945179827) (lf 113260167282716) (lf 133602945179827) (lf 133602945179827)) (node (lf 1513262256589733904) (lf 131954281152576) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 16577896691) (lf 115457848393736) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035172900632860393480) (lf 2953117731) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023605) (lf 12482723880) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769429) (lf 9298276018015710412876) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775554793) (lf 990910671452045324) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361555) (lf 14362001443) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472861) (lf 864793387331960876) (lf 139101174472861) (lf 139101174472861)) (node (lf 1008927827197264028) (lf 108858027065356) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1827007) (lf 101166478721066) (lf 1827007) (lf 1827007))) (node (node (lf 127005875364007) (lf 136349106503696) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 7527136372163099492404) (lf 120410416455883) (lf 120410416455883)) (node (lf 15503777959) (lf 1004418176765280294) (lf 15503777959) (lf 15503777959)) (node (lf 3227955) (lf 127558113624156) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1188972292462395396) (lf 3178857) (lf 972892975481421906) (lf 1188972292462395396)) (node (lf 64325524299827) (lf 963856087936303132) (lf 64325524299827) (lf 64325524299827)) (node (lf 981902380672499858) (lf 13825114190) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389332) (lf 9002983960264349253640) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161240211) (lf 360483) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 16107044904) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139091) (lf 9298167932724164952142) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 120956211920916) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127537679366701088780) (lf 1135020366734786638) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806208975238779568160) (lf 13825065004) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6510321697) (lf 1004403881905946644) (lf 6510321697) (lf 6510321697)) (node (lf 3227907) (lf 127555295051826) (lf 3227907) (lf 3227907))) (node (node (lf 32438747504683) (lf 1116971880478834704) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315497035) (lf 1008905279020630068) (lf 7315497035) (lf 7315497035)) (node (lf 136355549880550) (lf 122608700719172) (lf 136355549880550) (lf 136355549880550)) (node (lf 3350935) (lf 9002839863767970807850) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 8117513249515194957880) (lf 155659)) (node (lf 11142328850567594852366) (lf 1134992876326158364) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120960038027460) (lf 963870381587464246) (lf 120960038027460) (lf 120960038027460)) (node (lf 110016382146554406048989228) (lf 115455969452114) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740957921293) (lf 3449251) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098979476296319124) (lf 117653515894824) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327672045637) (lf 136354072559706) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 884748) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237139) (lf 927840490224205876) (lf 1237139) (lf 1237139)) (node (lf 35738222026805) (lf 1135030259721961512) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605909) (lf 105012488036360) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 882786898073387028) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614215221262) (lf 837748699420753936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681115943859833552900) (lf 123151745450028) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 12819300408) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 12617351228) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 909830486070214716) (lf 1409359877)) (node (lf 16107700398) (lf 7084387479601361141788) (lf 16107700398) (lf 16107700398)) (node (lf 8781650092016033906830) (lf 123157785346106) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 81372987424776) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 3539327) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 98961684070440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 1080976068271833164) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926621122665) (lf 945863679390810124) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14563844233) (lf 918839888039215168) (lf 14563844233) (lf 14563844233)) (node (lf 33538661785629) (lf 98961684070444) (lf 33538661785629) (lf 33538661785629)) (node (lf 105181121531399715726917660) (lf 990866691188293640) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1007711) (lf 101166210285606) (lf 1007711) (lf 1007711))) (node (node (lf 6510092321) (lf 100065222246416) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575865442498) (lf 11677630510) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892455) (lf 14967046232) (lf 1892455) (lf 1892455)) (node (lf 3457321) (lf 127556905664586) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208302727) (lf 3277149) (lf 945863681135755332) (lf 11208302727)) (node (lf 133603213631667) (lf 123155772080156) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033618231379) (lf 1116998268757901376) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 9127690248) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 102265520603176) (lf 3422724115) (lf 3422724115)) (node (lf 106115288719541) (lf 1116994970222805032) (lf 106115288719541) (lf 106115288719541)) (node (lf 136904298930391) (lf 1080977167783460942) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775456441) (lf 127550597431308) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627475) (lf 16644333688) (lf 12550627475) (lf 12550627475)) (node (lf 1135012671898730652) (lf 981886979388424236) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1135030266232406172) (lf 118753631862796) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8658067553) (lf 111062083518506) (lf 8658067553) (lf 8658067553))) (node (node (lf 1035927981531652258) (lf 8265060158517142978576) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410282221707) (lf 12080283700) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642281) (lf 122607492759602) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 134155988795496) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9731907717) (lf 3342697) (lf 1098993765584830546) (lf 9731907717)) (node (lf 64325255864341) (lf 1116978477548601372) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133264076883) (lf 131955220676686) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676557187076642734132) (lf 909808493555515404) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 46732801187861) (lf 112161125400620) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399648939) (lf 112155823800360) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139035) (lf 1008926169741606996) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599027) (lf 7231952420594004721684) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736230924) (lf 123156241842260) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705568800) (lf 15033172012) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15101313240) (lf 1004413777510744084) (lf 15101313240) (lf 15101313240)) (node (lf 3318163) (lf 107764488110136) (lf 3318163) (lf 3318163))) (node (node (lf 102816082649227) (lf 8265123208911926280208) (lf 102816082649227) (lf 102816082649227)) (node (lf 42336231399437) (lf 9298167918430513791028) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 1004421477447696454) (lf 7315742763) (lf 7315742763)) (node (lf 3473729) (lf 7748479288848530505784) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 8560262128882793775160) (lf 1204357)) (node (lf 16040452267) (lf 10469343260) (lf 16040452267) (lf 16040452267)) (node (lf 14765629636) (lf 105565599039546) (lf 14765629636) (lf 14765629636)) (node (lf 1957999) (lf 1004423677678944344) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93696104730989123407855638) (lf 136347495268392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 138553498501216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 882806686598234124) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 864791194952532022) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504365) (lf 810743593928343596) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605853) (lf 115461539487826) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 8117513229723985657876) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1826971) (lf 79170474672144) (lf 1826971) (lf 1826971)) (node (lf 1026932878448541828) (lf 1008926169741606956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 14966816828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 115461874925636) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 8560262131081817030716) (lf 4630683653)) (node (lf 16107700368) (lf 9297996768450533867548) (lf 16107700368) (lf 16107700368)) (node (lf 7584096335) (lf 918836584202731578) (lf 7584096335) (lf 7584096335)) (node (lf 7584211049) (lf 91268592222216) (lf 7584211049) (lf 7584211049))) (node (node (lf 13892706443) (lf 1080953530431176720) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 1135006070465789992) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 8855401037858544992332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926621024345) (lf 107759387836428) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 118757323341960) (lf 1008911880586788928) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115557187765) (lf 1080962874132037676) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103053766861) (lf 122605478772748) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056431) (lf 111061815083046) (lf 2056431) (lf 2056431))) (node (node (lf 1368227) (lf 8265006115321614434320) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 100067638165556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 15570108511) (lf 16040927463) (lf 16040927463)) (node (lf 3326251) (lf 120960372670546) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 9002983993249698086980) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 918820091528314908) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 63228026183699) (lf 113263388508236) (lf 63228026183699) (lf 63228026183699)) (node (lf 16309182643) (lf 8560117987306438590472) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 10939433000) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184567) (lf 1008911876090232872) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007638) (lf 9150548944137946316878) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641107641) (lf 97866467393556) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698373275) (lf 112161125466188) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 12885426220) (lf 516155) (lf 516155)) (node (lf 778327) (lf 7248535564) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 127554758180906) (lf 8658034753) (lf 8658034753))) (node (node (lf 31338833174537) (lf 927820693713305616) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478226456770) (lf 131953475846196) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13282196222757368004648) (lf 882808887433527356) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506487) (lf 6789203551122010554406) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2885787659) (lf 3260781) (lf 2885787659) (lf 2885787659)) (node (lf 103916265447603) (lf 9150566931048665137180) (lf 103916265447603) (lf 103916265447603)) (node (lf 51132995625029) (lf 14630469716) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028069) (lf 11140382732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 83418980840616371454885892) (lf 10939433004) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001394393259) (lf 1135019264605519912) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407790235) (lf 1080987063388209236) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 8560117993903508357140) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730837) (lf 702640709391581200) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 927853678659469356) (lf 581699) (lf 581699)) (node (lf 843811) (lf 990873288258060308) (lf 843811) (lf 843811)) (node (lf 3227913) (lf 118759604551736) (lf 3227913) (lf 3227913))) (node (node (lf 837765199679471754) (lf 9150666003643397701648) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241755205) (lf 864791189650931766) (lf 6241755205) (lf 6241755205)) (node (lf 16040943787) (lf 972888576562495562) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 846777892263657528) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3260753) (lf 1044936275868319800) (lf 1335431)) (node (lf 131403384971407) (lf 1008892084880769052) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717255) (lf 8265006138411358617658) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 1099000919121363032) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017453136196747268) (lf 3416479) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135802102669491) (lf 1008901980485435432) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003847) (lf 927853679062138956) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 1044936275599491084) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 1135007172595253302) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860077) (lf 1008901980485435436) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057741) (lf 74773166129160) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105000128700) (lf 8117540251321749930004) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1564815) (lf 1134986279256391696) (lf 1564815) (lf 1564815)) (node (lf 12027736550504854511682) (lf 1117015860944044076) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047258181) (lf 13288333382) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 13154222148) (lf 3490079) (lf 3490079)))) (node (node (node (lf 107762072748165) (lf 3211609) (lf 9003056046445689634876) (lf 107762072748165)) (node (lf 92487031301390908245950482) (lf 8265006121918684200988) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510190609) (lf 12885590080) (lf 6510190609) (lf 6510190609)) (node (lf 1990771) (lf 103363220307976) (lf 1990771) (lf 1990771))) (node (node (lf 7600842263877932630150) (lf 837759151358033948) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558569) (lf 100061195714600) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 8855446073854818779212) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 111057922768908) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269787) (lf 13691805772) (lf 1269787) (lf 1269787)) (node (lf 139100906021045) (lf 918834384642424876) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890863261) (lf 122607492284428) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023647) (lf 127554489745446) (lf 2023647) (lf 2023647))) (node (node (lf 30239724216359) (lf 117657408552976) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385855918146) (lf 8264961099116549947444) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911047) (lf 1826924) (lf 16040911047) (lf 16040911047)) (node (lf 3440943) (lf 120960775323736) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1122313) (lf 3162467) (lf 9003056050843736145988) (lf 1122313)) (node (lf 33538930286643) (lf 9298077833243826683932) (lf 33538930286643) (lf 33538930286643)) (node (lf 102158438020456222074355730) (lf 123158993305676) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 9002893888271801679880) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161191059) (lf 98966985670700) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 688168) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961290) (lf 9150566958536455831630) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1121531563521802424) (lf 108861583835156) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 33537050976269) (lf 981897979403911246) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 1008911876090232876) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 9932890132) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 103366038880306) (lf 3162371) (lf 3162371))) (node (node (lf 1333122668064743462) (lf 963849490866536464) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 8634058124478159274122) (lf 8043699249423435006004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465828) (lf 1004418178778546244) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391803) (lf 9002839861568947552294) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460787) (lf 98959536521256) (lf 134702859460787) (lf 134702859460787)) (node (lf 46734814781461) (lf 16912449620) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863588) (lf 12616957964) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 99516339626131) (lf 136350381572140) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001260109979) (lf 123151745450024) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029609626) (lf 1135043453861691476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 7969840197942238478356) (lf 16846119099) (lf 16846119099))) (node (node (lf 120958896808090) (lf 8043483056850111528976) (lf 120958896808090) (lf 120958896808090)) (node (lf 1630403) (lf 1008918473160097836) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1099000914557960212) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 134152767569976) (lf 3178765) (lf 3178765))) (node (node (lf 8633913991695749628042) (lf 819740897712603164) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241755149) (lf 113261912113206) (lf 6241755149) (lf 6241755149)) (node (lf 1126030764498567338) (lf 111057922941002) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3293509) (lf 7969876246530466807864) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 891813888537444408) (lf 548869)) (node (lf 1351112876580225036) (lf 85767544438812) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 59929625468941) (lf 136351656640566) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722466349) (lf 990907373118521426) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 24740152582155) (lf 3252619) (lf 24740152582155) (lf 24740152582155)) (node (lf 134702859460757) (lf 112155286667304) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610181) (lf 138552827412566) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982748852) (lf 14496235532) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 810733704834072708) (lf 837768497676632116) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227824150619963546) (lf 1008926169741606952) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057755) (lf 9150593986731289870426) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 7969876226739257507860) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 221207) (lf 783705503087001616) (lf 221207) (lf 221207)) (node (lf 11953868503918561476612) (lf 1080977167783411756) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990887) (lf 14966669354) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 118759872987196) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 7969876248729490063420) (lf 7158066364012550996100)) (node (lf 16174669969) (lf 98966515908636) (lf 16174669969) (lf 16174669969)) (node (lf 999912930287337614) (lf 12482936890) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 9126903816) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723143) (lf 3383707) (lf 5301723143) (lf 5301723143)) (node (lf 135801968418967) (lf 12080021544) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415315) (lf 963882476215369804) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 1044938474622779404) (lf 2039929) (lf 2039929))) (node (node (lf 14563860617) (lf 102265520816186) (lf 14563860617) (lf 14563860617)) (node (lf 35738221912093) (lf 12080021548) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718556701) (lf 14966390792) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 9003056024455457079316) (lf 1056879) (lf 1056879))) (node (node (lf 6509830173) (lf 1008885487811002384) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 7527082325669036064814) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241477) (lf 14966997074) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 13288439878) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 7969939303522319876164) (lf 4765048839)) (node (lf 102816485367955) (lf 10469670940) (lf 102816485367955) (lf 102816485367955)) (node (lf 1513271052682756112) (lf 136352327729216) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16846332147) (lf 118756383326216) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956873) (lf 10939105320) (lf 9731956873) (lf 9731956873)) (node (lf 66524279119913) (lf 102260219002920) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900407449987498068) (lf 963883575726997582) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775554777) (lf 118754504278028) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537361547) (lf 14362894422) (lf 10537361547) (lf 10537361547)) (node (lf 139100905971869) (lf 12482723884) (lf 139100905971869) (lf 139100905971869)) (node (lf 1135030266232520860) (lf 122609103093772) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1126035162746568894) (lf 103365502009386) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 127005338427527) (lf 138548129792016) (lf 127005338427527) (lf 127005338427527)) (node (lf 129206509478091) (lf 864790090139303988) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870068535266164902) (lf 1099000915765919782) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277107) (lf 14764834908) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1188972292932182022) (lf 3211625) (lf 9002984000946279481426) (lf 1188972292932182022)) (node (lf 64324987412501) (lf 981870486714220572) (lf 64324987412501) (lf 64324987412501)) (node (lf 1089988771729391762) (lf 117661569302606) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582258228) (lf 9003001974662858768392) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161436819) (lf 1335340) (lf 14161436819) (lf 14161436819)) (node (lf 94902964506261946789871642) (lf 16643981352) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510733439131) (lf 9150666037728258162766) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 127553281785876) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 117653516222499) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 688172) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106390194929471084095537184) (lf 882786897200971796) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3260675) (lf 11946262578) (lf 3260675) (lf 3260675))) (node (node (lf 58827831877675) (lf 1134986279256752144) (lf 58827831877675) (lf 58827831877675)) (node (lf 5167996941) (lf 1080962874132299828) (lf 5167996941) (lf 5167996941)) (node (lf 136355549880548) (lf 1099000917779185732) (lf 136355549880548) (lf 136355549880548)) (node (lf 3375425) (lf 6936804531906789441586) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 8560235107285029503032) (lf 77978150488493595035746308)) (node (lf 11142328850567594819598) (lf 810733698323677212) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758972100) (lf 1116992771199762486) (lf 13758972100) (lf 13758972100)) (node (lf 110016824881924623630434348) (lf 122609640243282) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 42333143965709) (lf 3473785) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675319574676) (lf 119852807585832) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51132995510293) (lf 138553095848026) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798647) (lf 16375513100) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237127) (lf 1008905283517022260) (lf 1237127) (lf 1237127)) (node (lf 35738222026797) (lf 1117024657037197352) (lf 35738222026797) (lf 35738222026797)) (node (lf 51133398294557) (lf 122605479125012) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852565098911132447113276) (lf 9002893894868871446548) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269911) (lf 9664004112) (lf 1269911) (lf 1269911)) (node (lf 125907840311429) (lf 136347495596076) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925283) (lf 14966784056) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 134153036005436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 7969939299124273365052) (lf 4630585349)) (node (lf 16107552912) (lf 102265050841116) (lf 16107552912) (lf 16107552912)) (node (lf 6510207053) (lf 131953878499386) (lf 6510207053) (lf 6510207053)) (node (lf 16040714415) (lf 7231790284410349322248) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 10939924496) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925142) (lf 963869282075574312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 1117004865827668044) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077785) (lf 972885277557686284) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14564139157) (lf 927847087293972544) (lf 14564139157) (lf 14564139157)) (node (lf 68723570810925) (lf 963869282075574316) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890977997) (lf 74774039224328) (lf 123709890977997) (lf 123709890977997)) (node (lf 974943) (lf 103365233573926) (lf 974943) (lf 974943))) (node (node (lf 319523) (lf 102264245534736) (lf 319523) (lf 319523)) (node (lf 963883583311200390) (lf 123156980039726) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274567) (lf 14764728412) (lf 7047274567) (lf 7047274567)) (node (lf 3522857) (lf 13556875338) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 9002956971651933814852) (lf 13355786375)) (node (lf 133603213598867) (lf 131951865233436) (lf 133603213598867) (lf 133603213598867)) (node (lf 63227757764691) (lf 1135012667535818816) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880243) (lf 134149546344456) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 105564055535656) (lf 5570207763) (lf 5570207763)) (node (lf 12416639157) (lf 1135009369000722472) (lf 12416639157) (lf 12416639157)) (node (lf 15101272279) (lf 1117005965339295822) (lf 15101272279) (lf 15101272279)) (node (lf 136905775325369) (lf 134148204101644) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698111123) (lf 16644595832) (lf 14698111123) (lf 14698111123)) (node (lf 1135011022429913244) (lf 1008908577555300396) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1826911) (lf 122610042732556) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 115460130095146) (lf 8658067521) (lf 8658067521))) (node (node (lf 1035923583015338118) (lf 8855355968876922372112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206375243915) (lf 117659824472116) (lf 129206375243915) (lf 129206375243915)) (node (lf 13282196226605860044900) (lf 1099000916571226162) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506485) (lf 16375513196) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79174032212100) (lf 3178861) (lf 990910672525819992) (lf 79174032212100)) (node (lf 64325524299797) (lf 1134992876326518812) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972369477) (lf 136353267253326) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028083) (lf 945837291111350284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981046450943836164) (lf 112155286855724) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648923) (lf 1008918473160097832) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855819) (lf 1080983764853276756) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 7748461254658811691028) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186389) (lf 136350381572180) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559225) (lf 16107044908) (lf 12953559225) (lf 12953559225)) (node (lf 876645) (lf 945837291984273428) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 108863999754296) (lf 3350935) (lf 3350935))) (node (node (lf 129205167055019) (lf 8855419019271705673744) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625469003) (lf 7084387493895012302902) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449960523) (lf 108858899685446) (lf 7449960523) (lf 7449960523)) (node (lf 3506497) (lf 7969840217733447778360) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 972878681830260792) (lf 1335429)) (node (lf 11745419407) (lf 918820090991181852) (lf 11745419407) (lf 11745419407)) (node (lf 1695823) (lf 7527136375461634375738) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 1044953867785855064) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93696104730989123407757334) (lf 138546786959400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 136355548954736) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130775) (lf 909828284765110284) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 12215148598) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 11677319212) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555767885) (lf 120959097626716) (lf 53332555767885) (lf 53332555767885)) (node (lf 139105067049149) (lf 8560235087493820203028) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1237135) (lf 1008885487810969616) (lf 1237135) (lf 1237135)) (node (lf 125357547602052) (lf 1117012562409111596) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876069) (lf 13154902084) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 118760409858116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 9002983988851651575868) (lf 10000343173)) (node (lf 1466419) (lf 105563585773596) (lf 1466419) (lf 1466419)) (node (lf 6510206993) (lf 9150566947541339553850) (lf 6510206993) (lf 6510206993)) (node (lf 7584194665) (lf 93467615510536) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745222791) (lf 89620666974236) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558581) (lf 864791188308672552) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 8265123241897275113548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66527500640313) (lf 1098986069003108364) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 118759605059732) (lf 1135012670153392192) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115557187741) (lf 1135006070465789996) (lf 106115557187741) (lf 106115557187741)) (node (lf 121510733389981) (lf 1564684) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056415) (lf 115459861659686) (lf 2056415) (lf 2056415))) (node (node (lf 1400995) (lf 112159850332176) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 7527091336166825705524) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 15571083368) (lf 16577798375) (lf 16577798375)) (node (lf 3391789) (lf 127557442535506) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 990899677409542212) (lf 13355901063)) (node (lf 8929061900174174208146) (lf 8043699236229295472668) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102158438020456222141603906) (lf 13690896460) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 9002839845076273135624) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 123156241842216) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 1116998268757737512) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 9298122896727891165262) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 101165002326036) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8043618171440365453450) (lf 1008918477656555596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 918839882200645676) (lf 516151) (lf 516151)) (node (lf 778319) (lf 14966161420) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 11409391658) (lf 8657969249) (lf 8657969249))) (node (node (lf 57728185999399) (lf 8265069165716397735952) (lf 57728185999399) (lf 57728185999399)) (node (lf 8043708269824413548682) (lf 136351522422836) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13282196226605860028456) (lf 945859282216828988) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3178809) (lf 7231952430489609371686) (lf 3178809) (lf 3178809)))) (node (node (node (lf 5033271307) (lf 3309933) (lf 5033271307) (lf 5033271307)) (node (lf 101716973740181) (lf 9298140883638609985564) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327672045651) (lf 15033172052) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028021) (lf 11408850956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10182981059645553156100) (lf 117658683621420) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138001394393243) (lf 113255335444520) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675210) (lf 1117015860944044116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 828743702544842772) (lf 16846315707) (lf 16846315707))) (node (node (lf 103364630364308) (lf 7084252365015470014480) (lf 103364630364308) (lf 103364630364308)) (node (lf 614467) (lf 112155823800364) (lf 614467) (lf 614467)) (node (lf 942187) (lf 1004423673115541524) (lf 942187) (lf 942187)) (node (lf 3260681) (lf 120958627840056) (lf 3260681) (lf 3260681))) (node (node (lf 1053944579064422562) (lf 85764860084252) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7315497029) (lf 8265006136212335362102) (lf 7315497029) (lf 7315497029)) (node (lf 16846250187) (lf 1004421477716131914) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 9002857885863061717048) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3293521) (lf 9003056044246666379320) (lf 1204363)) (node (lf 131403384938639) (lf 1116978477548273692) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 9150449853951027707962) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 120953527591004) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000834017453136398098436) (lf 3441021) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101717107859607) (lf 1135002771930857512) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 8265069198701746569292) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 101162317971468) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659209) (lf 864793393975787578) (lf 10134659209) (lf 10134659209)) (node (lf 68723570860061) (lf 1116988373152940076) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555702301) (lf 122604673400840) (lf 53332555702301) (lf 53332555702301)) (node (lf 139104999932092) (lf 8560262109091584475156) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 1826959) (lf 9664036880) (lf 1826959) (lf 1826959)) (node (lf 12027664488512300269574) (lf 1135030259721961516) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852630117) (lf 14966898758) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 134153572876356) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3277145) (lf 8117477227315245695044) (lf 1105927)) (node (lf 92487031319405306755432466) (lf 9150449837458353291292) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7583932433) (lf 117660629778496) (lf 7583932433) (lf 7583932433)) (node (lf 7852679251) (lf 107761266884616) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 864780749122306076) (lf 1187857) (lf 1187857)) (node (lf 66524816023607) (lf 1008906378532012072) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348821) (lf 9150593979034708475980) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643491687329514818043960) (lf 1098989367538040844) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3959660571) (lf 13825761358) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 100061195714604) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218653) (lf 122607894986764) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023615) (lf 11140956198) (lf 2023615) (lf 2023615))) (node (node (lf 88859811084653856798556166) (lf 119856431841296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 9297978767246163886132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911015) (lf 16376127604) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 127557845188696) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740061023700435124228) (lf 3195235) (lf 1098986069003436100) (lf 9740061023700435124228)) (node (lf 31339638579221) (lf 927827290783072284) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605361377491) (lf 131955086458956) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 7969939270536971042824) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 100066497314860) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 14362001448) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 9298140911126400680014) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531562716496056) (lf 111060607123476) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 51129237020685) (lf 1008919577168183374) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 1116998268757737516) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 14966489108) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 107764085456946) (lf 3187075) (lf 3187075))) (node (node (lf 10920940896786378440712) (lf 981863889644453904) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1679437) (lf 8265060178308352278580) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465828) (lf 990899676537126980) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440955) (lf 7969885243834116915238) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11476885643) (lf 3178869) (lf 11476885643) (lf 11476885643)) (node (lf 134702322573461) (lf 100059182366760) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158293) (lf 119861129461846) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513076) (lf 13153894412) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537312389) (lf 136352529055788) (lf 10537312389) (lf 10537312389)) (node (lf 138001260044443) (lf 136347495596072) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956382669815962) (lf 8265123247394833252438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 8560136008302017871892) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 120958896808084) (lf 8264843985735028801552) (lf 120958896808084) (lf 120958896808084)) (node (lf 1663171) (lf 1080976068271767596) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 12819152934) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 107764756545596) (lf 3195149) (lf 3195149))) (node (node (lf 33538124898317) (lf 837755296490520604) (lf 33538124898317) (lf 33538124898317)) (node (lf 7315496973) (lf 12214501430) (lf 7315496973) (lf 7315496973)) (node (lf 62129722712141) (lf 122609103372362) (lf 62129722712141) (lf 62129722712141)) (node (lf 3342661) (lf 8117450199120411656248) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p40192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x113426f51ab8de60c0a7dacfb51f2a3b6c23c8f98960713142608b02872f00e41cb51a98aba156426a51a78b76178a8d2c6210c3e16528d1c35f02220aaa8d0c1a70a3615443a991350d72467e42a888b911a222a8cec551034e146c2b3519b8b76177a8ccc21103ed465e10c863904593afe1f584051d7d4656787905508e6413a8c9cf2520b211f483451918e661c6a5a8c373006a03cc730838a88cf19542334a3f96a228fc519830f143d463e2ae8c1d22f61a7c25c518d9e0240c423e902a88cf039c2334a79a31a29e428b8a5aa31b146c2928cbea31743d48bb8594a31315443ad856722022fe260fc37f0bf616525a8cc1f16be0c445a8430586ba0c128c3c18f02651ed63f287b4a30b066c099518381ba11a28c0d17722f545fe8bf847508da3e5a8bfcfb309023e528becdb11b4e11b46d6517b809a07428bcc55b0aba118a8bbc5c30b7e1d1a11ec1b30479307e18d8327183d45d61c080dd08cd45ce37983049f6b3ed477084751dc93ed6247847d1f6945c61c08466a2df16bc02185d522db01948b5c86b0ef3213c3bc508b8e7e1cf4845516982220ac28b3c37d0b720ec28b2c1b50b7607321b8c35b06860dc28b1c0a1041d45862bc81c10ede218a8afc33f0a82456a183c35d060d45761ae86f3060d456e0a4817ca2b317ec04181faa2af1d2432f870aa29f453c0f551558b3a17528a9c62d0c521652265c49b09950e1e1b9838683d706c403a81ea9d5726dc521808d16c51ec610187b087df3aac1f78eb107d63b221f7ceab07de0fa475a4eb98b3a0e2a1f7c3ef1d573af475c84011d5540fe1fe83f907ce40fa8a8c5ed036201d489581eb229f42ac3be514d8e661b7a8a5c113096d45261ae86470c960c228a3c033228145160c78134a28706c403c81eaa28316841c647b1880a16842f68373036201d401981eb0f620e323fec84f0ff944fe0c78138a27b213c3c6513b8c721d1a733c7190d0139863ff878f8fca1e3a72dce611cce11ec72d51398b0a161c37f4c1d8b8a307289bc0ed02cd071e39c8735038e088289ac4c50acd44ce1ad837086d71d341a981ad06520daa898c74f06d144be1b983f70b420e22896c3f901862732895c07521bd1e1e3e18786a25344243a3512786fa157c2ae83b4a24b1b343a35123891603ca3e1c8950f85448605880c8a23f3db40ea8f30a23b3e742cf8f9ea237039c235429586ae0a5288cc02f0712018488bc7730fed43f61a990fca22b00bc1c441cf836a016410c81cea2270a6460e49c9888210d44e451118fce1ee645387b8a21f0674064510d90a61e4e44e8792a217044c09c51098dde1bb42ca51078be618c2882c1b5039d30760da8c1ca2071bc429c871e8853157c05d8428a2031fbc42bc85910ad43fe1ab82bd21fb06b41b650fb82220b4c09c50f98dd6050c17450f786ba1bec87ac61f0e8d43ce2ad835d0dfa1d1a1cac03b072943c632a80e704a943be32285950d2a1a0a876c2670926033407a50eb8b66011c1d14773912e1dca874c04300c9439e10580bf045d43963798746a1c71bc438d50e18e06101c30850df80560ffc86ec0c30131436e3af87f4a1b31c0c248866aa1af17b4101860ca1ab0bcc0d050d387121844868c7f910e7221c43950cf8c6608ba866c7050cd5432e2d790c78c6e174a3d8d0c70f614326351811d055d203640690c7912a1fd2862c019002601ba011c02300260e5a861c11f034143062d1803509260e3285fc6530dfa095a85ec6a3023a12da3c5c87b0f1542ee40688950ef942e63628746a16f1b043e888a7111142ce37884fa8adb15642b6400787ca001a309c6cb0e8d183e1bf90b28adf184c2b7860ea16b04840d050b38bf6020c1ec40d98df60c0a06bc0d901ae0682214c62f085142862af862f08590e4e1bd8392a12306e413f9090800f001c00190a0a163044416781328f4f157c214476f8ede1e9a404c84f101142be108822e90032254406439986f60e623afc75f100142b6400889510c9426e1bd909aa15722543d850a9803e041a853c803101d209e08981a08ed31da441350a5800e0004851c5af0741219e2ea87638ec6219a3e3c7690f8d200e3b18802a14317ac1e0509f86f60e5a84ec611101a225443747a1912e1e8284dc5a90731204e06d81068edb1db440947c59cfe169c745479f912a1e7a3d9c7c5110e1eca84cc5b10ba9425e08c8115004d4256087810d004d424e378814b09f5307602c81d09837156c1e2842898331f6c453889897f30d4c1b54ad780f6084c0fe468784ee036c12a46818d0e15fc3404ab7956e0b1415b82c315812ade55b8bf905722b5a55bc2bb058e2ada10dc1b5043607d25a6cc1906420c345a68b4f0a062d2a60ccc1918360c545ad850316b9306e60e8503183530665ac8315183127764f289e109862772848c0db0c960952847c111027142360a3814b07b53fe68469009080a3fe2846c3f307da400a811c4052045422e0b881a0a11306440be5087891a11d48095085a10a421c8448f8ea10b4214135825d1ed142261308f5ca10f3dac842cf7d04ca3d6a841cc5d088226da840cc91087a270a83fc43b086231aa83ec05100aa068283dc46f09023c5283cc37309120e1a83bd06f20ee00ac73450779c5a41be01680311c4d3b167628ec7080641ba762c40508023b1283ac1ad06d1) (q (ReplayFast.packedGroup 6 0xbaa91dc14309c148e607c8026a46f065c09a52358b7648ce0269104a463065c09b47d58f2a1f52917c18105d548b6312863aa45716ec882522984122fe2913c74f17f148960a584fca44717141d9522182f2487e0c880c8a43b1b94270521b8fca228290cc3c509f9485e1e284288a7b14f42b55215878a484e0aa86fd09f91ede0d2875917f108263c287ee840f06b43ad8bf90fd21edc10383ff0411484629f856aa41f1d6c5fc520da21a05a2905c5a50bc5482609f8168a40f1d743fa5205809601ba901c1410dca113426f520186de0d428ffc61d041d47f62dd917aa3f7169c2dc85e2a3f31da43fd51f78dca137a8eac88110c547360cb8138a363220442951af8ffa1e6a8d6c7b50f39468620a840f23330f142a3519580f6020c3d3404b8092012c0d0518f801e1e6a8c5c623085546062d191d4a2d3188c31d51638e9a14842b351519c5a11fc727514781ce195412b51418022006c08351358e16167c3865131836a462a10fc361043d434e1b990d2a25706d48c751238d1646ba88cc35f22d144560da9180a1ff0dcc88c50f5836a4732876c4c5234143868de9194a1b300b489150a38ea644d283cc59f21b141d62cf90e09d73156c8d848ad8aa646b2455c20322a122a62029146914f00bc75c48a58dde43d244ec1b52331226e1ac9162912f0d4c898489586e64502446c3732229221e101912a90fb0dd485148598eb643fa427c03521d90db61a9836c841b0d6410641e9836207a21cec37507390e8e1ba83a2852f0d5c14b41c1835e07020dfc1af037d083e1ac820e87830ddc1e0423f836608fa423c35320e90da61a9836886cf0d4c1b3436586a60d921c4c37307111fce01a9078870b0dcc1c2438d86e60e3222cc37908b10e7e1ba839e87430dd41d043a586ea0e9222bc37908ad11761bc845c89c3154c27044dd8aa613723f8c7f30fe11f063f987c08f5f1fcc3d7418d90b206323cac8590f291f9642c88468f0b21643c247838fca1e0a3bdc7e50ef51f2e3f287ca801f213c007481f909e207a3c0c84f0f011efe43e87be8f5b21f43d6482f911a20ba41bc88d106d220644e889a90872274421482d913a20b23eec89d0fb91ede44e87b690bf229c42f4841914e2102419c8a710651f6e45387da8fa3229c3e8487b90f62202426c87b109920fe43d883e9097221c425481b910e206a408c887102120f644b883c9033225c40c485d912a21723aec8950eb9208644a88208e6322b4398486391521cc2430c8ab0e61217e45287308af3217c2bc485d90ba15e23cec8630af11e6e4308578831b1e740c6476b8f360632007c76b001d1d9e3b3800e8ecb1d9400747618ec2003a3aec75d001d47d620a83da85cf0d5417342e986aa0ba2175c35505d5137e2a984de893f155424f44a38aaa128a250c55509410efe1bb83be87870ddc1e143bd86ee0ef222dc37908b5159e2a88566a0f7122483d51d1836e47428e0c1ad238146ae1ae91aa872f0dec1cb50b38ab642ca8f9c7350e3d45ee0da917aa29715748a54c1f836e307a8b9c35d22e5460e1c09182a3e30b641b851ef8b4e3e72889c5c5222547b63ad90fca28717c48a141c7816e071a88dc655223543061b990c0a17f06e485f50f986aa43e2875c37521d50e561bd8394a127169c84f40d986ba036229cc539212508861b08220885b157c21641f5836e07d20fcc1b703f107de0db81f689ef156c27b439186f60e421eec37f07b90f5e1bf83d687ab0dfc1ea468783721a1a213c55f084d10962af84248857157c21542ad86be0ab2158c35f05610ace1af82b288c70e04231430986ba0c22181c35d06050c061ae830083a306d40e841cd836a07320e9c1b503a507ee0db81fa843701ec10d4ad7836e2b5a128c1b904a109560dc825488d70e042354465870211920e5c1b503950ece1be83b28977157425d44b98aba12e225bc55d096d0aae1af82aa855f0d7c157425983720962129c1b904a5095e0dc825683fb06dc0fe43b586fa0ed21d8c37d07610eb61be83ac875f0df41d743d986fe0f621edc37f07b511a61c084688967157425944b58aba12d28f5c623183513fe2ad84fe89f7156c27d44f98ab613e227ec55b09f942361bf908c8ad315642b4456b8ab215aa8e4c37d2391470e16b91c2a2f30e048bc5159836e456285ec55d217943c60dc90f0a1930d7c86451e98076426a8f3c5a50cfd47967b691e389263df20e7c5c5039d3f467488fdb04063f423ccc799031947860b781a0a3bf00d41c551dd9cc20e2a3c6c84f0f1a03ca8edc5870cfd1eae44687aaa31f044c8c78134a3b31f5441cc85910711f4e44687d2a3af05240bb51d58cd20e2c441c7fd1105474e0668b50a3a3084c03d81f8a39f44f444151cd80a2471488251cb8b8616ec36d421f8e8e087c0d051c980b217141da51c783721bcc3768258a38b02dc059802687170dcc1c551c386be1a6408882aea38315443ad8566939310ec4e451bda37a11c424584871e0946fe18891b8a37b46f423f847b1e0d46f67898493208d119e1c08466a3770c9c8dcc51b231146de0d28311236b04fc0b351b388fe4122825c49308fe412a8d8c153015606828d7c7530aaa46b422688411086229c44e8851106a44d40c184a290b71d4c262851b233a069c42d81670f2f1fcc3cb5189835a46228d6c1430dd6) (ReplayFast.packedGroup 6 0x4de444250cd85320742442c63f110a19a486686b11cfa39ec13a8bcca6f30de431f9161019e4de29d4c6f30e394ade2d892b6a2c3096c137826d04aa095c7468e7d1cf60a4c14c82ed1cea39dc0d785b103b201042f691608b97172c9d3c2671cf1172e31f80cf06f22b740ec8e751cf23a340e8910503660a4c108823d1cee1f0c3e585ed10fe1e742e58668a74b4e9474745d58b5e17529d2d39d1f9d4e8e1f983c0a7433f2c9ce87c4a73f4de4414539d87fe315a9cdc00d21bd4e6608984b4a72f19ec38e52e38d464b8a84ec0770bd60fcc84e83c0a57709fc95d539589c6460a9c9c75506d24e1c35e539185061a029c7c2830daa399a93dc1a524f54e3606a864308b54e2e1898b24a7131b5434053878fe2224a9c2c87b10e94e0e3aa86bd11261fc41b653818eaa0db29bfc7ff0f1e03ba9bec57d0b1619f29bdc7ff26f31e3c07951cfa39e03d29bbc5870afe178a98cc38d21a21832866c47f0c7e433283ac5ed20e9429e26c83c29aff1d0c6bf9318a14b018c8b585d2800f106400390a721494dd62d785d2a6e718ec1195371839a15ec0e5936f8022427a9b6c64922e146b6404879a8be317c48d69142a6d7076c01793698ffe1dec032534983ee4d240fa476b8fa61daa9b3c0db04b14d9615e8c0ea6c7190443d8668a6c3138c23151d38926474a9afc6b117ad4d762c5867ea6b70d741af83610396006c12c858703994d6603a8098a6af0d741b093558bf6020c0fe534f87ca18329a5c5ed10b935fe9a58d7ea1b30334133934f239e43629a7c59b04ce4d3a9a9c3a30ae61162403c4590ed31da4403535190061d829a7c64126794afe95f8c6b086627029a6c5c500b2074a9a5c35f06c245929a4c5850032074a9a3c03b07250e562d38394a68b16bc1ce5343894a4d0602783b280f301e42f883c2a67f01dc86f533d8d5e122c334531986c20d6c98c533b833204ca99cc6490cf94cde2d38390a66b039c32a8258a66700e41cc533181e6473c334532f8c96094a996c075013947668ec92eea65716bc994c04307454c9e2529174a64b1294991c5b907654c8632180d508b14c7e01b92548f9308f43c687c8a63b12f409a531b8b520e5a98cc63b04594c5e2d393158076427a989c5a7072d4c463249182a61f1b6c09786d8a61b0d7c1b0930b809a072a984d30917860c4c5e0530986320c9460a47318fe21cc2983d307261231ac21c89c0a613110421a89b8a60f270c63684371921498e3299262a60b023c0d18168a607063c27f5301822604d297fc07d081d4bf688b8386a5f7055437e84faa3631d348d852f9815602b401352f7828e051497ac06d00d6009a104c20906d94bce09f86e705d14bc635082b2a5df1a440858296a4b30ccc0f292588fbf1f4c3ef52ed8fba218a920c31f24814bae84b802704860aba974cc97086a31ba973c435149d48369068566a5cb4b945cc850914414b962838521143516368ac81b709fe01fc0a781fb0b1a009a971c11d09754b8634586bca5bf05140bb40e181ca03840d04ba38c0e180c5d152dd8a3a147c2828a76a5b7491c088827b026d4b6628e851f0a2e29ba96bc2d902654b560a4833b02ed338e67189f3085e276a671c43d0866338a969c35d02920682968c149060d4b3e4e28c97087231ba667cccf086e2792947c1f90c4e4a3a966c62f017610aa441c5a30712220c33252a782164a9a965c30f03ca48f2964c44119254b1e12d92ad2109483e0d682eb83ca0c3c3758143241e0bac962c7dd0fd14a6694c8388841b4444106515d867e4572961c1ad241d48ee375923aa49f14d492752c19926271421b8c6ea57f10bc21e89b8a57b05248b952bb8c961a0a95cc1410a1e44da921d2a502aa490c18345e78322474418345e58bca15ec2f352b3a566053c12852b780820702959d0f12566094a95ac5f903f51c36372870ca567194c27d52b185561a7412b52af847243e2956c0db04a14aae08e84b8a553044c25c51b18ace46c438552a78d220a52952c3cd02a613f2951c14f03414a8627e929f83221e9a94ed23f02d11f8e3ca87e2a48304fc373924102d14a6e3c187fea533175494bc7630fed49961ae9264a52b00dc0258026a52740dc77e8493204d4a4601c8392a51f17ec3d3528d8b820eca90cc6f124314a2e3c98168a513044409b528783f24a162be858b0d05490e0fc81f50bf6490a941c6ef03f54a062d28682a4ff14042b5527d85a644ca93dcbf902d249e63ca87eea4ef044c25d52758386092c0135257827e495a939c145028e009a92bc31f24ad49c63249174a4df06841518220a2bb05248ae526d8b521a0a935c7330e3d49a6308878310f1499e34d8746a4cb1bdc18292638c9e1d1a930c61d0419497e8fa8412a4bb04fc1888168a44f0cac913461b863e186a92dc73b0441496609f92578dce0baa92ac5a9213d209e2ae8826a4a722043f4523981fe48e2928c4cf2215493e378814b243149363b18870a49714ec2b55249832e04ca270c6eb0772138289ad09705611a3e37e84fe8c371b9c09f83550a421d340d3855110a2214c3ed879311020bac174816702d21c34385913500ea17b432080cd011e183443790ab0f8621740f4823d0d1e186c42f524782220aba127c6f7029a093c184524590821e42921c15509f94906386923f8f2e228a91ec1430dd6))) (q (ReplayFast.packedGroup 6 0x218441c8cb5093e128c02283a0996b15642ae855f19a214245304cad8aba157c2d885af1ac247246b54a6d8c8219943818d78943735f46bb8d69091a36dc2ac873d0ab635cc36c86af143633c23b0c7611b6d286e67b850914d9277e528850919251d863b08d7109b2067c2ad89df1ad64f0c69080c91969277e2ad855f083231a23b0c37b00ee0ddc2ae855b2236358c8bc84650366161c2bf80cb00360e5c8938d211ad600ac20c80430ec2200c2f84601881a180450d89df195a32e639e93ca995b4cfc39e855b0db232b465c84d908da33c265cc5591c22120c2b18cf6995b156c70e8e0508ee32b24efc601081a286c99f8cb913bd32d606189be93bf15642ae855b13be3874708846d1969277e6db86af1c0a11dc4ef4cb98d4e46a250dcdb71c0232e450d86b10d5e37440978df699731cf49874a1b9c024cfc6f98477033e15642af8a1b1bee33dc09680c9199d286e99f84bd143532d626c8ced098633a2656c4d919e127b62ae855b26f121b606d82568c0337e4208933f1c1236dc3a0855d0ab638841f9863b0c6e32e465a844d195910366db89ed1bd236c46d1934f0e6e0fc42068d9b0b3a00cc30083890ff221b470753cd8ab2156c287851b196d180623a860090db20444364de9882247a24efc4d9033e15642ad855f199233b42b18419086e37b49e689de9437067c2ac855d1be637dc6fc846d0ac633ac24d8de9278603249ee8d2893db4d3c0cf81950ab635dc6b681791ae2136450d89ed14ce11d46b4931b1a420324061897c93db35b46bb934f1ae2136439b808d13da104430049eda69e35c40cf85590ab611d428d8d6913da16a41cb80c8943713642ac855b1716286c28d8b94a7bf1d8c2e7532d8c96036c13f825690db17ac4368da6a5374cb494d8894a7bb030c4f053db89364f662b18ceaa7af011c2d983a0a7ab190c22c53d38aba156c23291790036161c89353d190220ee29e7c04f224d4f369e180c8a79704bc36d91a8a7934f148c293c78daa46a29e2c5a926294f0e2ae855f25cd4f0621a8ceea0eb080c83a53bf8b1611aa537c5590ab629bc679850919f14ef62ad855f2777020c2fd83dca773192c12b53b78812029a9dac0c312f54ece38c8546a7631c042a352e9a5d2324a053c55b0abe0f5c1ea80130afa0e62052c0a5014e1d729d7c87b0cc94eb62ae855b26794eae201838ca74b1c7c141871aa4c302a4930483d907a1fda9d1cc81086e319a9ced39f273943f63ad90fd041b02a430e820ca743033c31f918ea73f1d0431d52ed8dd64bb4957539d8ab21574640855d0abe4e7421a8c66a73b1574641539ba4a61c2a9bcc0dd08d54d460ac80eea67f15742ad933ea69f19248bc533f81ba119269ecd4b1a7a4cf61c0911aa63305d42a352e7809e0eba911ca6f22c3141c53351518dfa055418350df8bd643362d09318a14f01649114d5b8aa2146432e90a3233e1af24a9c33d22e525069738a448f0f0334320826701e61e1c11f4939a52e174a442c59b267921b603b83f1214d1f262c581fa8f4b10644ea47a385da45623d0c00f07211e7636c876f8e7618ea300c44b0a0213dc26c83f11951175e26c8ca883d7161c0e841bf83f2161488240d38bf60f6a007c03900760e0c2d4838f0b4e07ac007915080bf0ffc31b860c801f0044009802901a6003c02f40878422441202fc47f1d1d003e00880130052034c23c847f1f9a033c2be83791f9e3f242eb8203040a3d647c781fb03f20bb410582111ed23d040d985b103b201040df87a50ef2003c043805e8baf36fc6e1857d0b2e15ec2eb8fb107b60f64275860103b607647be8f4103a2441414f80bb034118061ff8ad88baf4cfc2bcc78310f217fa228c07707e60262069c4511dcd01ce1bc80d300e61d72228c4511c59117609481a088a315f42cb857b1cd211447748eeb0afa165c2bd83790c7e11dc76f8ee507b60f6427584d70f92117410182050ede3b4c76c8ed103f607e40d785b100820b8c176820b1daa06fc06a87a30f3e1e843e388650af208fc30086610ba1117620b863f0af61e742eb886f08ba21da3e4cd5f1ab6076c0ec8ed71da207448828217053e06823cec41710ca21ac22ec75f10421e042f88edd076612649cd845c8baf165c1ff86370ade19742eb47898012437a228c4511dd11dce1f383c088a33bac31f845110021db443783f30bd60de449c879b0b623b442ff876f84063b4c10881f888a30fcc2f5807706f20ee41e18417089a11441d88edd0b5e010c1d1893926a117fe2f58637269d07ae9d081eb1cd24e7477445cb85da095a1dcc0770bd64e8a0f5c029002a004c00893a503d6389c9ce8e4c83d715fc2cb857b0b9607ac2bd939d077117c62d7804307410ee631f80cf1ece099c3b981d91e7e074414987c883d715ec0f581db03b24e747bd90cd1e7d07ae2bd85970c7e033c2bf857d06f21e2412d826f04da095412b81eb101620a4436845908b6126426b83b307b617c42d780430742174c4a08c5707721e742ff8fae8be30b8c7b78f811f4e3e8414c82ed07e63ccc7a589530b62080c2f841eb85c60a4c3da876f256e221414c8f7b1ed607ac1768f44910b0b8c79f81eb1e5e0bb479441eb8bda080c0f547898af6033c3b9d39f0c7e033c22c8499076603cc3c48773273a43a47d345cb8b960de431f91611d1a) (q (ReplayFast.packedGroup 6 0x2c40d0484b8a12159a412c84b1049379e226850f1e29372631385949afb14bc2b54d6d8c9619f26a7c08109d60f6a6a3c7350e3534fe75c92f50ab64a8a67ad0950265333616e813694e311cc245848919ea379a530ca61086a29c2535c1a702cd297e0d2925c928b38049de8dc881df099c6c540458bde06542e480ef008a25146a7805f01d634d466681790b92017c70a815f0e8215642af8a6914be18ec21a8a6a999b1d042af85c9276e37dc6668e1a928b01149a785ef0e82157c2e489451a7e352c704805f276e34d46f98e0f199b18ec20c8637199934fe2f785c909364e724a2c5ef128a11b424d85590aba4f624a2c501269e15640ca85c91a96017c0af80eb1a6a05e46b640458b9201146fc46e989364c82355c6b725d101166cd8d471a7e4eb402280cf1b4d063613c8254808b4eb469a859d006a0e2c3fd883f0ffe1e3c3fa80450bdd029621a8b64808b20843af83750c0215742a7855b1a22369c24d84cb073a0e8c2648c7f128a116435580a5008a1ba40c64d3f8bde351c6cd8d350b3a00d41c587f51042362c066934f1a7d351e0778dac9a7f369c24d93d49a630b4c09b4cf5a69e37724f1c55d18e52186325867e81df03bc6cd8d3f0bde1d042ac855f0b92278c0218d311a6a00b443085990c76432c31b886b199a33d43bc843700c5218669889e3263634fc69a80eb0bde067c0ca80c91bd210646a393b702f2355c4308e209a8f35f46a34de98abe27540618d3a9a63172468fd3c50ec1278e98d85c913c6017c68f49e3a63634d42e48d31273e18dc0cf85590abe333467a84370192278a6bec0c3132935869118a689a7f03bc0cf81951ac234fc0758d351afa366c98d80c91b1e37a469d8d270daa0a0c0618e6702f225ea69fc5c900be1d840978d3e9afb03bc69a819501d605dc0cf8d9b1b2a34ec98d815d1a4e03249da4d6183b6366c98d8d2681df03bc6b08d69213a167469a8035019e0e2c3ff878f1b2a34ec1348d7ca13b17246fcc05f1a7503be6b4859d0b9234ec02f80311a6a033c1c587ff0f1e03bc6f4c5590ab605649d98de89ac335a42ce85c91b1e1b5409787611a6a00d4067838b0ffe1e3c6b082831cce03bc6f4cd3b02be36c26b0c5c91b1e04bc3b080350b3a34d41c587ff0f1e35a436a8d811ac2033c01a8d3b1b2a35e46be4dd184220bb4919858503ed35f60ae80f49ac309e46b04d799b16098c6ca4d618e6e0654325829919a60954129836f003635826bbd3510a8d21860af93b48d6b126c639418d81de132c35a8141034e063420d88609adb158c5344d6b86de0b826b0c1cb04220c1a69acd351ac2366c2498dc29ac335846b4d34f1b4d358669a847d1b3534d669a857f0b5245e46e1847f1b4d34d61cb85ef033e157c2e48d35276e4e7c0648d271a76368c6908dbc9a6b34d46d884791b4d34d69a78db10922370a694c02d21d1348606184190c6e27622f7c55d0abe17ba687d36f075d334e14c82e0997303ac0cd931c943703ac8c248878aba157c1d646018aba157c30047818256349a2ebc77b10150fa623a83e90bad1d8602f8d348c231d7c8754453836216649a543bb84aa0c2202fcd5f1b7a0eec6db87410ab2114c6d8933f00be36b48be863b0c6e158c67a405f9b6e4ef46c384531b6218446cd85ed0406166402f88770f02221c3b04611880e17b410180750b320dcc0198a1b1b864cfc6d3847511521ec43fa87ff0ff20b8c410878310e64cb404e86111b1614549c64cb58a2a14846764453a77a361c9db8d9b080a00cc2cc83890bda080c03a84050066114a656c7030cc929b694b838894370dcc246907521a222a24f7d0d107111d86693931f197117fe20c93d688a715642ad89ee87e34f7c3fb43bb87e2114c6de8da307e617ac3b08db70b324cfc3a083bb0e02427430888770f02114431d80c3083217fc2bcd3c31b3d0eee1dd84531b7a36dc2cc87611b4601dc1f985590ab6151c0ac8579013927be3ff87f90f0621cc04e861112c305649d845ff8b3215642ae8d291a5601dc2f586370bfe21bc43b88010f020ee41e18451086e33d42268d048ec3368c0158dbd1b6e1d8469348398b3a0e22229c4531b791db60ba85590ab64eca229cda3040a0fcc2f583bb07e24cfc6db87410c76114c6db86370b3215642ae855b0abe36546cf817523924f0c2a38d811a4e1c042d881d90c1649342e944538c6e17ac1bb85990aba156c2af85af08320ee4669896119b61db43cd84531b4d1d869e180071b3d1ab60978d8e8d530dbc14083508c0316c42d785ef9b0247246cf4455835a1d6c1b6910123810fc66b6845507e1136e1b7823488ab36dc3a0855f083235e431d863718d90fc66b68db71ad60fc46bc855f0aba47246b093c31a4201040ec802b27a635c40d7807706ee32b42cc85eb08aa219486344558eba115442e440d8d0a0a0c36f43f19ad64f0c6908db70e82067c2ad80c91af218ec061863713dd0eee6db855d032a157c20686011aee35b40bc8d7d0b361d846b48033091a4eac3ff877b14360eec6b591c927863584690804103b201921ddcd7d1aee35a4246859b00664eac3fa880107e201dc0ca8179097a0eec20c83be877732b4246859b00664eac3fd887b0fea1d7c1bb8d0f0aba153c2ad84d909b635c41c0911b1ac606cc3208a6d0d521ab442e85ef0776) (ReplayFast.packedGroup 6 0x3c32a72cee904ce3d9aa71c64b04a953860588426a81f1d54a074fdf808601047ef54df97b22f4c2838bd0a9bb17d40fe54d58a12146c63a494f8b7a0eb24a5c57b29a9251e4a7894b0986251aa6dc7550eb2325aa6ccc3f188e130461e54d7898631642178c66a9ab15f43184c37828204fc61b54d38a52145465b4bbb8d162eea5a9c5a116a553063a187350e825302a68c5f307b14f2e3aa88638d1a218a4c9d3cb29a2264a86ac7430e8252dca3590d4a9a310bc4c854cf8022004c05e54cd81c60bbc12854cb80a60ec2a64c5f503f1531e11c92a6a98b147c5765401a7e25002a61c07f034153068bb81d2a97f325c2618c82a9534254a548026a97b069ca0654bb8b2611a2173c7e305cd516e621945b1871455e37285150282455aa5cc1ab281952de2fa81f6a96b1cd438e54b386464ae2a58c4d30ad923a647488e70b294bbe0de92eea95f16d42f054ad803a0ec2a55c13301f6040c97c54a981f604caa40c2cf2901225e0d2832b112e4e1c814523f8b0e162c31848638aae13843758862a2af059c91f9156a93715046a34a119422283c1888b22a2631d0c39a87410e76469489881b70372526a508c323061a2842a53c2af055a046488254a586064fb418254a382a207e2a50c7350e760934a4dd49b056551862939460a93f45f4207546d8e92069ca36549d827e0c5c89b549b831e0c22a4cc1b503720ab28cfd19f0d7d51b619885210cbe51b42b354978e6a0d1c38e549591321c2a431c84310c540b62da85dc9b9318ac6e450298e92197435e4ea9a05a3aa481454939e3211bc78654918662284aa47cb6916e213045b3548d85021c72a45c4b70966046c1d8548987020df425948ff91fa23fc2ca54878e76044c26886d90c9212daa42c2bf0135520e08882d7027152061229246a8ff09bc7e1547d84ce3d82392c6eb0286137a361c6490d051afe36187250d7d51ee0498a5ea8f3052c0bc547786261b9ca3ac65d0e1525de0d38976a8e7198c0768494a8e3198432f8b00a8df145c28c8b82a8db2154429888b11021af43959156a7f712e49fd84b2a8d701ec0fc5469993631f43308bd8a8cf33143308be0a8cb318c2178c70a8c713fc0c784baa8c31c2c91f8166a8bf198c5eb545d8cbe197455651d5a3aa1c32a2dc42f1875516619a8ac4a8af2db45b2842f16c5515617681f6a5db154c9765453811e2852a28c01f003602f2a27c2412191513608e82b2a797158421e93caa897042c25152ed86ae4bb2a24c2d50db5511677394451f99175e021932b0bae018aa23c33504b20a32a22c2671ec9510e19c834304ad51063a685190acd50fe290832b108d4fee08b8468a413069c18d9208a6eb010c9fd93749ff3038c0d04cf59ff23a7c74a83eb1d2d16062c1858119e950f60aa814d08d150ee08e82b0a87316a42095437867e1c7a85bd0b725dd50d60719406a86706941958896a863210c3f4542f81c211a2a16c435152150ae0a0929d0e1950a636b85e489fb502c27e418185da0a320b6c0ed02d705ac0c0816ca72f1cd49cb542781da216a8aad155252e0e12a12c2ed0699508e2808414933326644c99421886a265aa0fc05503a1172e13e85caa83b0b7c2f2541b84ce3b4aa0cd3f71f3a0fe474654178c0a181c63154158a6a1c6aa09c1550611504602c9104a22f445c03449f18c0a181c57a49d993b227c421789cea81f0da49c386c0a81b1a346ad540b82aa052c1a7540980ae12b41d9540785de095aa02c0ed0282216a9fed3fd16860adc5af54038d0216aa44ad0d111295006098812509711f4e3f587d325dd0a5e088924704f604ca0c1c88911261f443f8829703060da29ffc2f303f54ff615d82c51671440606d8254908f47048808846a7f745ac031409f81c211aa04dc68d0d81000e04f800301352d4e0178b529d4b013c8b34b5380c6445c4464b45968a0c941868b52968b2d1418c8b609d473a941f58ea2a7f34fe47c983f31cfd4fe620283eb1d054fde1fb83ff1cfd3aa61f68ea8a0c3417c83083ed1d9d4fd606f825496232a4c578860916214fce3209180a7e3013c1d8493992720e2207ac0f5001a02729f7c01903f14fb603f81f8a7d705140745275837249d29f4c5f323e9434e2d090d2995b167c6564d5b8e92356a86fc3eb21bd4b6e16792daa4871bf492151238986448a88ad30d22294f9e24393b49c2b038c70a484b834e212a8efc59d23bd43961ae90e4a197166486544e182861382901c50f2405428e2a890a283d3080c0f447b7864e1eda9e6c52527994ade0ec92b6a7cb133c2b452f3863e4bca913c1a5244d486629a921891530dcc45448a786e6229a423c75b108d4f8e058918a8a73156c29c53e1837206dc9efc34b27bb0d449ecc14906114f567a08ed109263cc29e9c59d11194f2e575843715dd07a603a85ed03d14ed62d1838aa763138c1ed53ab81ae041a9cec3c9016a109a955c6a325554e362d286d1234d4de62da85b70e8d4d4632582790d05021e2dd8086a697169c9994d5b898a356a98fc68d05294c76299856aa61f32244df843718d14a8e0a584faa4bb09b4727524d8e761cd432b91a4a447015c1d75185831e05e28bec5f307b945e629b8468a23716f41d850c780a6068284ecee304c63d82710c0ad0341386e8bb907d03a138560ca81931c13498c12b4de98abe)))) (q (q (ReplayFast.packedGroup 6 0x54a65728ae308762b6288dc04f2235538687091bd091211bc78d54ab967606f458b548d8c564d04a7053cb8b7a10749f852cb809a3972835c5130a3e33b2308c6110fe92a265448a929d5b11fc7564f279cea07fc7944c11a0d611f47934a9d90e255a4775487188f6124c77046158c2a3fe44388138944756247e04a01ab323dea438cff90c2a04d4431c735050a523230ad57d0c72189431186150e7621c41b895171402492c2b58531019214047fc80ad1cba54a41588e3510c52806abe863910e2545c1b886250c46188439d8ff929f60324a9480ad299649dc72e83811c6a554ca554871aafa18e431286230c2a4e94280827910e248449258531019254a411480ad1cba52c41678a0110c655d4ac58b5516c60ffca998a229403304451b4871825e487c54e957d0c4a18e415a93a50a020b3cacf82792a5247c425e86230c6602fc30a8a012a664b2caba958b10e22d52965c5012b2d2a761a3817690e3140438081a506ca46249e587e707be14d43ed8a9d2aea1124ac5881910e215ba54ed58115922a749658b06a79746241b287ef0fce1e543dc93cb15222e1458e8b41015206f410753cba79651eeac59574a7972bbca3d8ac894032804aba958b143a11545094a01941211545004c1186a628a45228a511496290c9e58a2e97ef2fdc15e82c91821568622a8c47187a305461f9123188155e6abc8e48ab3f16fc0e648ab85ca22aaacecad115ce0afc55c55038e861cec93b84d52a06139c413559b8d6e2bfaacccf45040639eaacbcad123122b8a052cb6f014a2db2acad51923122db2ac5d42d2b165512ac9ca83152a0afc53f4abb95e62b4c15f8abaab230854116558f9ef639340ea8f3e84f31cd413c558d840608147a3558b840655ea13cc5f5296e0cf413c94a2a85b50b471355899ea2080c743542d840638da544d42d151155d6aba8e4cab0f3fe409c558595b62b8c21a8ae498a72b44542832714052fde62982c117ed2b5656a8abf057e2c2aa8fd51f18bd560e239848520d13c56245848308e23c525a5cb5914320c445a5558195061154548557da3e255f2abfc1d51e8155f6abb822ca31f011c8c7557b9d16076473a55799f8a076479d5577815e032279acfad03b23cd2abacf3f03b23f2aab9c04100863ccaab8ceed1df211ec777556f85920b0459c556d819e11f45a84f3d805e4fca725c29105320a3a71acf3d1c9638d40eb8e3a9e7b55b40ed81d51e7955b679681d91ef155ae2d0859d1f9539762df91049cb316fc10c91049c6700bc8c04e319c62124c23e90129c63401423f8ffa9c5f39647178e3108f638ca72cce59092611f47314e599cba11fc72c556988fa3eea5a9c3f716a519ae43d863f0cd5559e71e8f8b03b23cbaab2c0cf240d558e7ca8edb08fe3e7aab0c6770bc5557e0d2868b281f0b24a07555d98f2319421a8c76aab7173464955598982320293bd27709a955263179548aaaf0b2461c55558cf65552511c1a514460b2415e8c06a72f1cd438e93972aab19cc8d25531862254c2aa9c8d511ae236426288d511ae233c45b91bf1199535e83f94d725d12c0e5738b0315b9554654891891505218e56c8ae715322b4456d8ac515722b843aa835910c5553e26985e4a0ff41fc648554d885e31b2aa5cae715ba13145715549a3e208b2aa3cc3918ae46ec52155459eaa076479455438c6e3a2a124c5f503ee09242ca55138e76544a4b7d095027125a64b7896d098625a2aa0c46f090e398a88bc88d005e445aa82c1b92a0954fe0199268aa07460ca81953a84f309e438e553d8caa540aa9dc2890e320a32934c5ed040601d49348098aa73168488e55378cf616aaa99d533146e2d5418d8c14a74b1cd49d255358a1232a2a55c0c91ff252aaa99d533064e0c445a35533942a0c3c51755298e6a032490f80ab299254a2a98c13f24f554be0d294f8aa5b04cc09d811309a954ae74f83e7201154a619e83069857050409f8c2a8fc31cd438e82890ce6298a3dfc7e10f7e4982a93c311064e2d22a85c7552a160db260bc31b182d54963a187412a470384232542f8d16503a52fc73b0b7a522c4a74a338e861d04a174a2386ca1fbc3f3879514661f6c3aa8a2324f6297c0a08c2aaa433c5423d8f0894d705042848a6aaa33310ca8c8c44aa3f10d462a551d8cee0a42a8dcc03180a10d45fe507fa0fe3172a8cc4351875092619e82492945545e39d95158cee1b6aa89c6770db9528e8d594a322e53fe60cb80c8986f30b464492cb175d288e5258a2f14464b2c50a4a758dca050428a84de94c73fe412c4a5b84b20a3a519c7e50f2a30dc5318a3314b6138453a4c37986e05a2a88c4cf0ad953b633191b0a63f063c0cb8085212907f63a187410bea07f4a76807b03410ba698f818705d1543e146857f04b140fe32e84c50a3246c21f7d03f07dd543621b8c3aaa174e1c35f5509a28e4b8a0e0c0470381455e198915699c310cc67052e1a70e4b82a83c4cf026d54167fc8026aa07039c23455018a621c6aa7fd4cb097553f695f89b6a9f7040409954f98d1a0afca0754f78752016aa7ac1a50646503aa79c2f90515518e39a873b28c553c60d2940ea80f1d0c3a0873b056606847fc9406a9df0c5c60a4ff98e861d0406f8ff8a9db01fca6e54eb8eaa0da2a74c313145d539e341871a9e1b16f41da43ed87da) (q (ReplayFast.packedGroup 6 0x3ff2a8bc1110d32470c16b8137265a1b7285dc2dd0bc9114616b9118852b114485d83b8847708ec14a5513868244ca9a5c62322424d2c2a0863b2a074c4c20a53a7a74e39a2a0dd41b1e854d2e311863b01624f8c890837d0c461e9c2af80bf0b724d049a595132a0616942f186972172229489486f100420f6aa89d0c325ee163c8465503aa2e540c0bc95130e35545e0bb871d2a271bbc84655038e2e05cc3a384b103414d2e9a5870126ae360c69b8d971b720ffc2d0953ea9cf19bc36c40698d2e12e2033c0690002019aa6bc33b25a14a6e202929aa7f715ec2bf948b27f611a400d83b0a95b2d541648b70a92f0eb44a794718b821d1aa15c57d0b1650aaa08d47128214e2e984938aa91b45140bc52718a721bc4938871aa903134c2b4543b81fe03e41b091c50342051c91c542b8dde539aa08cbd715fe198c58953e7836a08829e5d1590441496e92d82b2a74b15ec84f405380a60eba9cbc1a917f14e2e624830d18654b6e0888132a57b06a4a855229835248a4062526f8af649a679d8424a0bb19242314c1198224172891c589295940761108230a023401c5938b55064a2dca803d00717860ca45ec500786420cbc6244fe380de0124027842a9e770ecc02987a69d3f2c8c9c58b369817013c0374bf383460ccc046942a967f17dc1ea4abb8682298e16c9132841b1cd431d40f78bb6176488440f1841a4b0a022c0451b6d001607b800501e128ee2dc85e09467146c2818a3a92b7040497b8176928f140c891492d805e4f9a478c69d2901218e351943a8fc31714a08478d867e4af230ac0cf0f1916461b0926e84f31cd42da8a630e39092613c87430e6a1d0439d85912a26092489d85e4849309241bd87350c2a1d0413c859110c64454a8983710e861cec2b680c70fc2446c95483970b063cec06b90c325ea01fc46088f11ee9230659f9559192612fc64242498e6a18543a082790b22218c88a951306e202fc3a1873b0ada092406387e107be1054207911b0a6a0dfc954917d2a4a01c401080830102430c80188c091e33bdc511959291831cec95495130e022304aaa8fe290c71cd439d924702224b6c09b827f0e39092630a806b04f21644a898371017e1cec72c91190fc2446c801873b25523dd447880212a26251c4b487012a6e535c31086250492218a478d5130e764aa44b4870129ae1894a64886391e23dea3f0c62f0c4608b22c8c5910fc218e4aa746739576218c3398c4a90c70af41648c0a8fc31cec05f861504f20dc40638591249615ac298806b1cb2446426795250e861d0409381a1025a01b4a8b92910e0254ec431807102a2020403f87e11d7a523413e911b200623064788e9e90c754141bf8ebd1279164630a80c704f21cec096806b1cb244642c885b50c723cec2f0467385822fca2c8c73b04f218540358e59223204b40638f3b072e09e430a80c70e7601ac72c9119025a1d0c3a08127034201b41b887350ce6525c38d85910102054c20785448ce7545c3398863082a103c9e5950290c7545c26a8673025a3cec3a18741024e068425e87350e76218c311895b22363af425d9503070228cc38f955502960c2c4608957125a46e44aa4863a006218a2c8c7350b21298e33d95608b231c74146833d14c61644a825003ab3a301e60382c105922fc27f1d5a71ee9301e60382bd188d3f8697482c92a313cee2bf867b05220a3419e8a629def3efc0eb8f389d2f16649344bb187fe0f9474b48f19762166431b88f10c1617b47a248f190ee1ff44788f6c9d7b4fe475e4bb1a00216845d84e9f9fc6401c77b9021202240748018fdb03620dd40238035092655948ef4bb19d3a3f84a9f900092d325a41fb83ff1d2925a680183f91d3d256e311837f29a20084aaa48f1871200cc73d4863845a56444b48cf512b6218c47888ed22a525a6317837f2afa5342431cf7b0c6e550a316c14b02f90bae0eb8f3a84f34e9431686210c2a188c31287430e821cec13c82eb0cf619dc141839702620494a00856d018e218c0d08535081e02048be48638c4656a44a393972ab22532175c2dd0e6a1c7419e94970c5a189413c93a50a02188430a862304520ad439d8131280215b4431853512d25364aac8a5117622dc46188c93191a06941754969944656845b648638e8618540928741018e0684316873b026215b431186212802525c3128279274a218cad4806d072625a42a25549aaa63e32316d549274a185439d911b0c5a19ec339867723e204c4954856d072e08b4ac8958129ae56a2316c61522364e9439a873b0e3a0c2c1a1862d007204c416e92a92b2a492c1c955a99446515aacac5012b225654ad3d2e92ab32cfc2629558ab4b16d42d385e08c5b1cd438e83430c5a08b259fcc7718f6130c639462d8e6a1c7413a83430616525c30a93a50a02218c39d862d2b2204c409282dd280215b42f295372b2a1d0c3a080af034215b44b48b3eab2b288caca4969928e25a259fc7350e761514a9286572b0125a669f84e729c225a258dcb3f037a2c6aad1c43b0862257aaccce7f04063d22acbcb7516fa10d45bf55698f561faaaa9d5692aa556262f983d4aa4f2d5ca938a16aa87550c821c2031ea9256e4ad895922a53af675e83e707f2410a75eceb507c23af2ac0c535081e0dfc8be957d8042454aab4c205040239daaa9d58d1cf9) (ReplayFast.packedGroup 6 0x208c1e2845718a233546e090e319ae19746634c518aaa15442ab94b119a12c1e41183c50aae2c1c62884cd18dd31462ab855110460f146354beb892612446ef4b07904615442ab83c5099e115c6e08b0721c63392583c551078a155c32e8cca9047337426785530aa233b42a885531b82208c683866117d619746848457097a11148f88b0718a133be058842a960f15442a9872f030a1c84185940f160d208e2688cdc88af37042a985550aa2115c4118cef19fe14ec6748d030cba52c46804cef8aae15542a8852f078a3342411c4570aa6155466f882318fd337e2aa85511901208e22b85570aaa319c22b882309c603d41c88cdf1b8213a42988cef0c4652c48164cef8a9e1554215819d0e8e1b2c6398c870cba321266fc4451b8215547058de108f631ca411ccdf09d613a42718457088a03d46e0854f072233bc20f841d1a2a50249a081a11a26208c0178d0c9a2b153c2dc85c11a321d1a677c54f075a525c2dc8d1899bf115c66ec5530aaa31fa66dc5530aa2322266cc73b083a12ea22bc45717c7154c2a884cf1911115e26784569047168c8fc8d1488af370407a844508ae208c5f184e3109a11ec70683f70aa231725f1c4e909c60dfc2ab854f0aa214bc29a83c512be332c672849308f6198c7058e0d1a2a35bc5f18ca50e0a33646eb482389d2138c22b837f088a03d46e085570a9e154441184090a5e14d41e28de11a26376c6f1895f1996339423f8705194a198c6b38dd517c6336613d865726f21652411c4cf09d6138c22b844501ea37041c88de119b234944114cd99a260dfc2a884d1104e107c93b8949194b16dc34d8594909b154463b4457909a138c1e583d10b0a115c6e0882307fe0fdc07a8cee9047155c2a88c9f0a62133464e8ca50cba328a22bc0f51b82155c2aa8e0d0722378c2d1847b08ae208c40191f9000200bc1cf8d2f27e237ba426cdc119b2213407a84451c460e446f18cdb0aa61544ae78cb6909b370466c85f30bee161407a884d0722347266cc5570aa615441e38cd9099a14ec6648cdd0cba337a68ec633088a03d46e085530a9e347426685dd1a3237843a383f7094e32a423d8e0a9a3b154c2a88cb70c0e2e52426c0f50aae154c2a8884d19b20f1c65b83f707fe33be1c88d40909b213466dc4cd2b3921362f985f7088a03d46e085570aa6153c68c863b0e8e33bc66d84a7078e382c1c8847b1bc1205e31b8d84888b205c222481d84221f8240bc8171b7603d41c884090c6e36146d048179b76205c2228daf1b7618dc6e080f50aae1544221881d109a572c248909f00763572222cdc11b7611146cc481787f60ffc6a844458b360fdc2638445102e20643af87f7268a43041c2912f111a11ec0198d1c9a8b206c4024d3387fa35521dfc033077e20341c44d1d9a9234cc6a28d1d0b0e4d0c6a64d858aae15441f283bd088614ae40c880e81eb36146e0852b01e934e63118fe28a5b1de4033452b8b4e15fc2ab85530aa236ec69c863707fe110c40b881d0ebe20044269345077e36746d08dab081236bc29587030a5a572c6d2815f090657446ae4dab8aae57126c9c0391815362620f94ca9b0b03d42d38db49a4b378c1ff8d4081eb03d46cc483d87f6378a412c3f51c3d131e2ab855107ee18dc22144458aaa154424386af070a20f426343bf8aae154c1df40f581ea209469287f71032155c2a88dbb07ee11140618d389a6735246998d45264e3532412c5971a4a00bc446912f2b9d03d66e08dbb07ee165c07a87f5070a43042438d5d025a36aa07ac82101ea11ec22b40f59b760fdc40083bd0afe165c07a812d104a0e146c287fa904b121c24688249b0b213441f85550aa21324ae588259c26380c9ca8df481eb36ec1fb8801077a165c6d08da51aba124c8608035104a1ffc3fd878f0f062134ae58daf09c634e46c28d9302ba081413780f49b0b43043ff878f2ba60234101884f1b0a1e8c6c455d38aa62daaae5c5530aa2572a8fcc47b23f157469938daaab9f0fe46aa51f9871647e422bc5530aaa18fc22b48258aae1544222957d070914ae2a985550c7e11dc295882508ad14ae2a985510e0611dc29555cd803645c2ae5c7030a550ef62ab85530bd60ef29a2c5570aaa4d12ae4c03900dd0efe03b83be81bb037401355c78aa2155c63555c598be45a462a55c3805e4da69b48388ab83139c23484652b7f1a6c95455bd80d604e21e1c5eb078556ee0158062a6d701049b554fd89a201a295fd4fd257e317421b8c54ab7352dc9aa87a6ab6f19bc33a8dc8ab6b0d7c34c874681a7020c06955ad80b256b2ad9c3470e4156c62ed85d90b2956be34b86daa0fb41f40e954538122514aad6c5c5076156ae5b98b270cbe2dc2ad4c69f09714ad617a92b4ab433b6c1338f5eab3b16142be85e2a4af498c12947e3827e495c3f19304a8d351a4a2f8bcd0cbe31eaa2fc65d28bd5656328864d0e8d564e34d87470ca212eaac8c48d09263b92657ccb117b6197c65755818b76074260cc7490dce495c60c870aaafb206c3fc55658c8e19143a3556185061b4c73352e183521d54970836caab3068c199808d02d1555637983088e131b942868708aa9f06a41878bf8a3ff02a48ff55438c3a06f444d553fa192133c85e85690a6254f2a9bc7930fd20d92a92c6950d26165216dc2db2a254066805901908f6))) (q (ReplayFast.packedGroup 6 0x345eacc8f9c9a270d741af827704a1341e1fc83f51d9133fe368920a99cb00dc9d581712185337e66f8f2120a611f48324cdfa9261224239904c99b704441af874719b6446266ec11106be1a8c431874719b70acc16782fd1c29336652a8cb10a4232aa66bc1b100ea1d725f1c6d109a92c1e0d7918e914710ec5c2484d8aba157c0c548438b76178241ec44115f11f3624d8c6685d322343ff878321b9053e0a780e884e70aec11c86e70cbe0ba43e6827285d31f443ed82e8906b1f8405d95ac8e5f14840d391b08e5b143445647298a1e4ae492288ac8aaf0ce48b94555908620d22a9c287050604da2a8c1a72419062e2dc83ac81eb062c2a884cf0aaa155c07a8c668aa315b40c5440b82a6336a1dfc2dd0d0908ce94e870a831703d4ae341858e16494ca7540f5830a03d442641858aaa03d4a888c7281eb102c2b5840b01ea08cc2a985550a6231fa07ac55501ea08cc64340f5881608cc2aa8551263a2924205856d081615446be883d0a4e03d41df86a70cfa1a0411986590e5e1cb40c581850e52155425e88a3104a23c46008897187e0b64899830b0e1622843ca816907fe0fe46f14897857e225a451c40b0aa235f4119855518b120f607a85a522d2102c11985550aa235f46438c590aaa20f43018c82907b03d42d48be28aa308cc66e44f987323af2263c1550dfa0c12256c2df2265108e45187f117f10efe1df840b8466337a1dfc233160d0ef62dc9340846708cc2a985512a2232221c0c5a50c7508cea88823286fb4e1c35d4233870208cc1de837d077e10941e8837f0d3e06742a780f52aca02c407a8551129216542d2863b18ba270421f8c90877f1ccc2578d0086fb06740cb854f0e8e0efc1be83a7083e15444a48beb1a2e31721dfc4bb09de10921dec233033a153c07a83812aca065c0c883df078a35f490c842506fa0e9c1de84d10d2e1d1c25b86f909ca205c20543bd81ea19f42d2863b0aa232446dd80f50b4a16a431b83bd1bc10e0611981970e76108c25c84d10e7608cc0cb8423097603d4324842103220e0490c867d0b52103a1c0c73b0466065c21184bb01ea19241c084b9084202c4267855118ba188c2a88d171b9225c421f88b2846720f467f84c70aa208cc66b87a684670efc2638cff107a33641d484ad094a03d42a88ce518ba188c39a841d09fe053c0a984f90c5e0df429a868118a2009c081840f2636448496b823299cb13441df4cd98aa2109c66bc3c518b920f61ef84c701ea2094089883d084e10ac66c84e319c920f607a83df104a131c1df84ab107a1074683483d907a1e9a628c5830b2619f241ec54f107a31443a384e919ad33fe26783be98a3344c1fb8d1a97c7573c6f148258b520e4240bc5a9213e005c2ca44c797c60efa222c5a50cf90efe62883bf0f4e0f1440b8391098e0efc3d383c5102e11141fb8824888b10ac1d387a707a20f141bf80f50a9e154467f893b0b2a11143228199096d33fe1bf864909c616542b48956904b1e9c1e283911b31205e07a85510b52169431d84c7102e378431b856d1921205e07a85a9098e16942a883f71b56317431b85691c2e138c2378e0a898f378c70c846f090238342718e1e877f03d42a8862319fe131c2d485a5077e0f1427185691922317440b88251bc5205e1fb86371bc1131e07a8cff0c921ceca4486270c5634642ca43bf81ea16a42d28d17077e0ef46ec88171bc10ef626383bd1b41131e4078819098e36d21dfcd1701ea16a42cb8dfd1bc60efc6aa4d1781ea16a4683cd171bfa0f846f14cff8e76341c67f4d198ada15444a4444597d61d1c3d3869b07a2165207ac0f5088a15b268bc3e507ee3762681c2df0465336e0a7802688bf0b7409d40f58aae15446358cdb088a03d42a785511a060e0466f845f1292372468b84af074e2fac2ca83d10f4e06743a34d179b92109421583d1032e56a42ca4d158c4652ba681c5550aa2320466d844519fe340c39d8d078e6a107498184b69a07044c2228cff074e0df466d80f50aa212dc399869b1a021e9c1e889490b2934060c8841f09fd33fe25a84b3032e1cec2154369a4f20da266dc44518a315b466d44459a02154c2a884451911115e0c884fe888b345c22b8d01088a31441c080f50aa2337c4a48d0698a315542a88425094a3202222cd151a2e340422b80f50aa2337c628837d088a1e9c67f819112e61bc427f44459a2e115c6808d1509f2111407a85510c46325429a839118ba52bc6814d159a0215542a88c811b82345432e8d010aa2134464944f989ee13e439a929e8d1f05543474d179a02571a68acd01109934361cb840e9a0f117c6e44d01a9623402681cdfb07c23782680c4cf0aaa15ac66e853118e6340c6e0865d1a01340e2aa8c849a0315546434cff884a1e9c25283a703222fac27f4c51a8c610925f5c6f50df21652411c6230f4d115e62884cf104603d41c888230aa233fc22b8dc11a02340c2ab85511046327c2a98cb707a6255c628845706fe03d46e0854f094a1184278845f195637245f5848d085635d468b8d51016244b494a8d2c9a0732ac23d848d1c0d34066e08457104633fc2a88553196e377c6f1870321c6330267fccff07f634ca67fc82301ea0e4422b8cd699cb20f466bcddf07ee387a41ec3f51079314666f84570ad52c1e2aa94b11909208e2ab8555160e) (q (ReplayFast.packedGroup 6 0x103436c565591c624dc18e891eaca306e40db83010606064439a8d2e89f3240cb2884f8aca714bc1ee5651ac9a160c010858f002e15ac29783dd213e103a27cc90309f224eab27d57b1c4d13e6b26858f0b0600841ec801709f1593605d862f1a5d15562aa88ac8e5b1a44396562b8a2a5802388c4d10e2131460aa962a877f160c2c983bf18a118a63148220ac970b7c16c8680ac930dec07f92f901911c4634b92a9022608a416f910b026e00dc605470f8e221c8c387564786f603dc89d564584960c224adc37b12b5590e31794d0ac831294853563f8e6e4b4ab1ec211045958ee3638746ac7332545268515191158de8539635ab724462b19c6251ab957d639d86d88b8f1a542e3537f806a033c9bf838a98e731d46138c7d18e61f7c5ff50e1a37a4384a7095f482f706441a5817aa7371d3c9cd8366ac630dec37b86fb2b612c1e2d98b06a093121c2389048ac5f120c240846d209d58b628785270a3634224dac1a7034a068c4da562b837206dc37e8308ac4f02ecb13562981760b7cb13c0b1045558961bd8197016a02e409c80dd026d588e7b784191ee1588616f822cac3f0b7c11a4f2189a63c82b08c6912c21527628d949ca85b50b4726561d8d320ac2b0dc74d0acd586619b9132ac2f198416292e0905b125441687baac2b0b4cb09c33922653b060468ec0a0c3146422a50458482491a49ec68d057640a21bfc44d0946061c8fb437b86f60dfc49e4e038282144c1938e029d7f418475f904507e63ada396d6110aaa1cb2b08c44d289542b685685d4a35f16748ef85af235d212e3a9884aac1f0cdcaff560d86de55228dac31f23694bbe15c92eeac1711cc824534588da3c126efc32b1bbd404e9a2848708de404a11fc643047d58260bb9607831e04da535c79514d558163a78366ac0706940a08166ac031b943a7870aa58b4b149795143811a49ea43ac22700dd1ece0ca8746855b1a64156423f81aa0b9411f87b32285203620c92b9101a0ee2335c66b10e957fe0a48300abfb15b42a34de184820ab415587331bc157ee0ec8f38a1a31684101860d21a22232afcc7330db907062d981c0abef0d8c11a55f59e4611f483355f38e661c72af8c5032145538625e94e0abdf197c7c74d99868a12b21bfc37f1b3157b619c84ac8e0f55d4abc87072acd57ae1a29132abd3023c767437b86f60dfc207546181da198ca3055e7a0c6414423d9070abcb188c21250a181764282af1c10102f557869dc914701c642caaefc2d50d320d7c15782ad0336046472c8746a92b1b9490187490cba2104a4a55dda68e05e2aedc2d7251106060c08290abb3149c52c55d7a2f205e2aeac11309a23332ae9c6f108d1574600a801302e6055aae7d5cf1dd6099476a55cf84c609bc7b455cb8e8e13bc82d557daafa111aae3c6790dc1502ea0582f72271571615895b98b821a8c9a04fd9837a3f62ad9c2d3234556868618178aae30b4c431556b958a09cc5745509886a2b6a533c5050a3e145c53354eb8a6a0f72a61c08107b952ee2e086972681524e28e85171601446e311911a91a72354469851711ad5226ad08f9ea8cf138c2a354638a12211aa2ec6790b5534b62148d2ca6bb35bc3578d74961315f49ae4afb95f610dc584544d9f2e3ecc23e8ee28c931924234541180f601f42fe540f8e761b7a9f7d56b1f3a16647cd52938cde19d42ca502b9f7e1ac47e14f01a87604da77dd29320563bec2438f00a0571224245902aa7cf0d84059808103414d167fd847120094cc678784831e114c9e2fc8304a607170434b83b4a5730fe401983889adf35bc7668d6f07ee3aca957c697096d4a9e77382631ec92be62198af8a53f02c405583d8a53b190411f5279806616742d88938a4cf3de43578f7c9e1b188c78647a18f420e4a929c0b110454916089869709a212da906c5bb239147e62a0841497670b045d944cd899a15b28f0d2cd23bb544485351c98222507a002d1dd000946c6351944c8fbf0c6411c92af0fbe4a9a696cd2d2391463e2758156a25b514c4cf50e3841607a286ec5f709d20f6a839c5db2a49419604185fb03f1416eaca84688bbb161c2bf85dca09b16a4342502d89c611a2805c25b28213ff6167828888a31a642284fe789821b02790d5170482470a767c13f063e05a2757c623075210aa711d5092191387e0fa80b52b7138662be858b0d09385e01a937a9c2708e47f34e0d8aba499a705d26304b1381e8428bd69c07024c93d4dfd8c7e033c9984dfb842e44126fac0d7020e048c8f04def85de096206ec03701b9378e0cc81349bc3063c1824ddf8e9e050428a927a9bb70f1429a8623254103be6af80ef1b8537662bd85870d09375e0e681cb0b0a4fba139c31904e537562a095b29b8307d403d94c29b770b546dac6990dbd36be27284629b5738c4ab84da5a8ba2ad26bacd751d9e0fdc75b4caf995e517ca334da1aa7a4b8a6cec5cd03bd36661bd8ebc9b0b0ff41fd8eb49aeb0fe41ff905e9adf0fe41ff905a9acf3b343588ece9abb1cec96582b09aab31441454d518cba406a683c3f71a0d35361028e7a9a930394a5d92729a8316842ce85a320e5342e7fe900b08fa3bc25d1c3ff07ee3aba5d0cba3174218246854d338b0a15f42ee4d2f836e4f9a696d0bd1839349634c82ae9a3b090c1554d1b8d32446268cd27302ed) (ReplayFast.packedGroup 6 0x7841a587a90f5a0d740a487d10fda37a4961890b280224549778932881b0efc0638017045203c418c840d0b1e0d2cb1f891c8b1f06e4080828d0da204da206c639002e08a41df80f10632164c0dc85830b1e063c0cd8199024e047c0bc840d06960a3485c86ff072e14dc27488c6881b0c642c9858306764f6434295f8855b08a415682290632049416e834b123a1cdc06392d2855b06e48e184f9018e0ab40de8916855b13e40da81b71e5a3ca46c081e5055a4f64969812722990ab6156891e802f236c0dc81b50452005c8d1840c8fbb3a2c7aa82031f95103627c81b5036e400c48b81bd1fa1005e1148583077e16242f188db01e20c640db8131024a103414180172666288c4a6935d1275005e18c80f104520efc092840d06760a0c098856d025623d41bd814b003a160c00b83971a921f7247ac593004a160caeb8179072e14dc3eed0e111ea249a3d9c1930f6510360dc81b505c21f7448e43bf8452236c1df840d117b160c2c485e2881b06d40db947a877f03c418c8593004a06d42068e3505ba0d2c48e8c510e6611a41df440d81e222f410343bf877e0b7418c81b90b06005c206812f213e242ca448a9d12852496195962a9247069ca4e492186525812406c483209108ee2d0880c8213042411d491da7c20c6248dc14d2c8924663288dae922702e4757491181c637ba487c2d325b5243608795bc9213045468e490389a6545a47fc69329cd23e606d8d1291ef0dec10584f9238923ce2fa90d491db0b14a7a48e98e9e51da471c52520d5237e245958291bb0694a5948bf8eaa521245ec8bd117e160c00b83990b1e032494f88c79d7a24ea45fc3190b06005c7fc8135213e22fa45ec229063200742c18589002e12f436b84d1213e0ecc9f188bd1ff204cc45fc175082922f62b083190616516ca3288c723111f7639982b28f77105429b83dc840f081c2c185892962178a103c5c911b603c418c84f9037206d44b98229126a081c3f587e70f561ee43dd895f24c247fc0f281bd1252246c9ec833b0e66243c15982c31ff201740f047bb8b9213e42c181b50b12448402e85e308a2246c0de82bd03bd081e18c830b0e9e22f2078c319061613e42c981b9004a00842c781b5068a03c4103921126961f740f288e311f223cc30e80a9041e06f446f91b1117e4624280842f0f7623b245fc1b9036a46c447b88f90b26160c2c78589098623a23eec207269648440dc878d06320d1418584f9036a247c49489250c3a02a410781bd122646c40dc878d269648442c980250042163c47f85410f7722fc208420786320d1446e40f186320d1427c820b045606e43c68319068e0d1418584f924224d2c48187bb040e238c07888f2840f0c641a281b90f1a48449a5834712061eec27c81b5036e3ca40de82068f770c6418584f9125224d44af82c324c21eec3dc87dd0fce22f41b28723245d081e9a58319068a164c0dc8025003a00842c781b50b1206dc1038915125e46c41da8f4b08323d3445fc8bf07b9081e0dc878d06320c2c27c8593004a06d496182070fce1ee4930892512a2246490785412362257429c814b24e2575a481c319061613e4487890901e22432480c3dd082123d627c896b126225b490788f4917f45c429c4319917e0c640dc81b72356248245fc8e709f2079445f48ff925224942178922917f06dcaa988be918702c43d342ad837206d415a82bd055a244a107d2c32222083a45fc1b71ead0c6647f88c311b60c640dc81b706520cccb2a95ff117d230e46d8319037206dc49b88ff061e0c9c49595ff118523fe48888da91fb0c3415b8e1291d3114447f48dd89f2082c11548db8b26160c2c7858911d1233608882b2918f147428c8954917b06e40da836725860ad448188d69177594c1ec4319863223344634319836e0c64aa448b7837206d4ad94319916e22f418c48b789f206e40da81b72c1e0c0c1808733031e3c9c15988b711b606f448e48b789f222dc19981bd117522f625688bc919b13e42c98583036a240425688bd226623f433f88dd05a6197c46f81bd1e8122de0dc81b7118e0ccc18e88cd2c1e22da488c1b72a91241e10590ce92070af48d1891a91f73bdc7ba48e183aa3ce245ec1b905b247c46aa431986322374483831d12210c6645e8319065e238245ec901062a24aa457c11329f918b6774825f1ecd13e6481862d044e13e445748b9898a510245ac3472bc522c6010858f081e53ac20a44f9920613e4b2688b1129122ceaaa8348916310dc49f462d8c5a13e4481964d1162255c4a8843512b122c627c89032c9a22c44b1842f12e122c627c89032c9a568a316c62d116a13e4481964d117222c445948b989f2240cb2684410872257a45ac9030c5a13e4b2688b512c610dc4b848b1886a22c2316c90306c2088c0578d2f0e8222f462896570c5a22e4b2888fb036e0d34aa448b9920613e4b2688b912ca23cc21a88f892cb240c27c964d0c0a259421a89728c5b0c2c31648b9815e34bc3a0822306c259647c6862d917214dc316565998a20d34b28c5372ca1595e45e8535120602bc697824918a21cd43a0822306c21c7c1a496518296568406453d9837206dc9ec48bd8042163c481964d07ba103c2c18017213d22e618596511172238c45f831b123d22e645e88b90622238245ec30f064e22f2206c5930b06))))) (q (q (q (ReplayFast.packedGroup 6 0x227e31e863f13da369a30ed3ad1b15142644f8a52871b167401a838c89b3385c860446d971636b21f1c5cf0c6e36f2142c2c926c9029e65d819b12fa029c09a8cb512fa11b49a785590aba369c2bc93db1b59029e4be8cb50b5229bc30e80a70a021cdc39e855b0abe00ec142931302561b7c38f8287020e1a0c00f858b12010a164be8cb5269e0f8c2af855b0c3a00ec0cd8139050a041c00f85a90a121a0c2c583dd09b114262368cb50c3a15643698db7008a2f8c503850915f92f8e0ec8d2687c7187401d8cb512fa066c09c8285020e006c00f85a908da15642ad8ced17c61b4c9cf83e297c7156c2af8cc90aba33a42ac8ced0d0633c42c3858b0986449c1ee8ded083237da4beccb526364f22236ccb50ab215744be847908da32ec68f8be3262e35ca68fccb5197625f423c8d1e9977508c053497d996a4d3c05383df12fa377424784811ae238140978dd3025a34ac5ee8db7008a4dac9e9497d996a4d3c4be93c51ae125f665a861d269e4c6c6958d4b033e15642ad815f018603244bf850312f932d653785010e6e1c6a537c61d197632d45374cbb8ab2156cb168cbb0a06143453d4cbb8ab61564b168a770a3229ca65ac61d0ab2156c65a916114d132d62ac855b1969187628081950c3a05e25eec6d123512e66989863a971715642ae88c08c3b083c0538501262e1052107c0eb1bf102a6054861d041d22d65c8850717151ab628c850317310f8e2ad855f27823322053c5010e6e029c38d8dfe814f156c2ae905d0ab2156c1f180a7196e2df469d84d9277a36f41018d8689b3368c26c8da6899336b43568d5e814f0f8c28081950ab6132465d88b5014d0fa602085ee814f156c1f18bdd1976029c6cd8d4307d2369c9de84751b7a361c69d820316ed350e2ae855b267e4eb482e80ee814f0f8c28087370ab6029c6d1871b269e47a46d38d431abd2f765ee850317b537fe1f185590ab632ec6ff8cb687d3156c6d38d9b07d2368a6ffccc10a1a32aa65dcdff0a32140c65d4a579bca29742838a569bff32c42838ca89bcb14242908cba9a87136423c8ca889930f8c2ad9239080f101c28d9534880f295c2818a548807010c26444018b36370a1f1c40107f60f8c6ff4401814e10046f284071a85100620084031aad48e62ac855b247229a452c850b14e548e62ac855b279a238c655519d898a4672917c2d70d32114436f85bb2466423a903c2b105660b3c12b51c587260e44008857b07611c2e33185270e1546b6298856aa34b1cec31586271e4f455c36e48a19e4e3cba44fd4e9146d0dfe45087e5113e20dc1bf46918d22512a166c2cd2265455e33c86710b2920ee2da85a726de0ec2264c49b019e132441d875f10424d4a856d32b03b642b208bc26d1bf9002e00581170969454e2d286d310c144d60aa86fd22a20c1483290f10d1d44c63789414a2531a5c36e51099e86080c7b350f584063f3a784cf1d20f63c226d9c5151b6543be3f688d0a1ab068c8ab48d58fda2352867c1a30a5257a23dfc1e50f7e4962863c53728f1425e2d28684a12b2f3c5e984bf179941d602b90c697e714545f9507392da05e2835c7352c6218ea824d18702ed40fe12b90849fa33fc47f684751fd53ed60dd91770b76011279ccf8f04ce3d72780c0b9004d3abe16792889c27156c29a90b923221d1a6f7c1ab207d37260c781769b6705048fb9431286536be3f084292b59355621c9420801712cc955869b04a90006000800b01e535268d683a088b7033c22d48cf8fda233a69fc5db2c6225cc0ab4cdd832a33723e0c7c11125060e3aa88bf057e1a340c14d1d9c4656b44314d198e761b6a689c0f92c9132b601680648b7b16f4a3845558aaa58421bdc37b1e0132961bd929298a30dec8394beb86f6352206ec37b01b9205e1bd881692e70dec5f5497186f63292205c37b081525be1bd8d1892db0dec93940f786f603da4b5c37b2a4925961bd943a92c70dec89a495f86f656da4aec37b2b6125661bd896e92af0deca82495586f64c7a4a8c37b295125361bd8dc892930dec69f494386f6493249fc37b25e924ee1bd92f6926f0dec97c493586f64baa499c37b247124c61bd9152925f0dec93a492b86f64a52494c37b21e9249e1bd91a4923f0dec894491d86f643ba48bc37b221124561bd909692170dec84a402786f6009a2cac37b0b2924169d38e8e88d71944272846a91eb1c0c2b748e7a0ea4e1465648c78d2e575426882870db91fb600b88e68fa30dcc95c8033240d0ab633185190e15005e27c82ad002e06d40db87d1059e245a156c4f90fda06f415647ed837206d48d18916855b06d40db858e802f1fb40dc81b5002e468c15682b9122d1fb60dc81b5002e468c27c81b7120a1f460de858f9cea163c79f40258b0616242f04017836e06e418c836f09f2082c115822d002e0d241a89555032a1bcc1ae85830b12009431c91250bc51eee2d090fe804b0c641b784f9041608ac116801706a20d241bd81b70372555462883190b2600942c1858922d218ec90f873b226204ac098940105c257d42358719072e3ed44a147a99cea163e1018f28881b551471b43bf849218ea156c1b71401081e20b957c83c31eec20740f19afe36cc0eb8d8c802f005c11481b923860efc02e88db01e20c6418584f90b120ab42e48207081a0ad409282dd0d9a) (q (ReplayFast.packedGroup 6 0x38ca0cac5590e7a06546db884d033e357c99f9276833f03bc15a8a1a832b03bc15a819b026604262e4820e81df029c6d88741033e157c6c781951a4e34ec1bc8d9b021203bc9db8db71b3e368c6de80c90c7634821bccd3b1a4e06546c783791b6e21346cf8043076a16846de4379825e357c1c18378876b030c1fc90fe873f2c944238b3286f301146cd859d2ada369c9a793ad1b8601cc6c54195832a36b2138cda7267e357a0cacd8f008a15642ae88c105ba4252051c0eb026501ce2d18cf080cb161c34140458dd201940978065008a01cc18586e914de028c6e18d5f032a1a9c36b8db708021804067847f1a2218741bc8d9b23be1fd43fd87f7104221ec3b1845b08b219942e7849d04e10de60538db10abe4edc63284191b4509c63a586e5014e153c31a863723a90656051839b00ca350c2ac873d24ed04262ac855d0dae1352077c55d0abe03ba051c04514de0de42ae855f1b8618746cf85ef1abe21349e1847f1b6e349c20080a30fea229c6cd80ef910e15ec68740a38c0206bc42e406580e6029c6d8819b014604d40ba80eb04b6019408480db020e00446cf8d3b076a017a032c19b014604d46d68073014e36c40ba80eb1a86011418580ef00ca15642ae855b1b86369c138847109361f3c6748ceb14d62992068c6d91181028e0518d5f02561ba2051cd430abe369c6d680a31d4a034424d8d9e81a3350c6d3847313c5028e022873d0db211b2022c0730dd2096c0538db1269e4e3c38c80a301a204248a98db7008a18046d38dad1b3611f401a859d07161fd43ff87f70ebe1dec3b188a91b3e06549e7857b10c21a9c1f1419597c60fa4693410981de362a068c073014e36c438c80ef04b616a4342864b1b15028e03980a71b621c643b686e901de096c3b091531ac501ce3748073026236b40518df91a86369c23980eb1b2a1d042ac855d032a157c0bb85791a76126c31d815d14c233aa039c0d100e61ba49e38dac81a3028c65c8df8814701cc3a286e880e7370c6ca89ed0c7e1ba41378d5f0f4a366c2d1847b00e636dc3d8812b0d5e349c4968dbd0ff61c149d7407393da1e946cd826f1abe03bc6c586e90f6203443fa875f014636042dd829922f601ca068c6e9125a1e02051c26f0f6227b42af80731d4a22a46cf40739a4e27b43d28d9b005e11ec13780ef1b16344431f8d430dd201942ac855d0a9e34ec264892d0fea1ffc3fd875f10421dec41f889f0bde3604441804309960a644b38c0d08b20e7c675807300c21a340688109014606ac3b547a584de357c37480651a7604ac264805f08e21e924f6cd431b4d1e2e9d68dce8eef007c0fd46e980ca363a077c06501de09941318dc31b1e1ba40978d5e8dd337e4369846c81df08dc3748d7900ca363c37480cd01d608dc0538db10ab2156c5ee8db701de4e3c9a78719008a36b46d384730ed215e46938be3005a010465687770f1635da42ec85d13da36f25eec0eb046e029c5ee8db08dd308dc03280a71b6236543748d650ec22f76ab080ee8dd301946c780a71b621db46fc8dc30f6234ec99f8da708e204ac693802b0f4a366c49687f50ffe20843bd86e90bde227e02080c300c11e966938d3b014e36c40cf855f072a102442680c91b46367c06187a48f630194264474584b61b4c9bb92808e6f4dac453406580ca1ec439b8db703ae011239bc7b117ba1ec415a819b0e7a1cdc0dd82b11ae11cde3d882b5033601142d281370f620ad40538db10e8a1cdc0cd81950e7a347c3b69499055e0ac432592bb265a3ed42ca922f03de0c1a441cda7093617ba3d8cd2b1992036c03282c704b6029c6d88dc304d636540ba80a71b6215642ad85470a8a041c38083df005200ec99f8da71b86366c44f847b1105019612d80a71b6215642ad87b119da34ac99f8cc901b6369c6e185ef04d636540ba8d29025a15140838d2707be00a401d80431b36019423d92fc9a5333b469580a71b62370c1358d9502ea332406d82b504b6066c6944cc99992362a676c7b1008a2f740538db1056a096c0cd873d1b960abc3258dcd01d633b438c8d729b9b1ec40538db1269e15746d68da71abe17bc3b6849b1b2a36f469d82051519372e15a819b1ae3347c09b47b1856a1cf40cd81bb05621ec46b88ced014e36c4695871904b6357c12f8d8b0c9635ce39e8681212e1b7a6b8c2b519da029c6d88d2b0e324d3c12d85590ab6399c36885470ec2056412f8d3b1b4e362c018864b0d0a094c2d48dbd05da366c6c3847d04064a6a695cdc304da357a3d8c2b50e7a066c0dd82b11a3e34ac36d93171a3e332499f825b1b4e370c6c58d9b04d64ab423d8d9505c60bb469d8d870f6236f2695d1a9056a1cf40cd81bb0562347c66480a71b62096c6e18d8b04d6036c6958d949a9700dc0834d2b82ea34a608380370271347e0538db121221db46c5825d1b2933c613391d287d300b40328d2907d133b66c78d5f04d236521dac55d0abe0ed23f9c03526f61fca664c2611b850ed62dc83b48ed3126c4548769264132ee1a28234996b4efc1ee49df93be3232002c035000922a624d90ea8c2336046de8d9f1b3634ec6d38dad1152126c3084b8b96622ccc2838b3694df156c2ae80ef267a369a30ec63f0c8218746d349ed8bd617b46d193bd1b0d25f62ae855b1b964cf46f949018aba156c6e6933d1c1d) (ReplayFast.packedGroup 6 0x37e67fb8ff30d5e3fba6fbc60f1d7937d66f587332a2937ce2498641235d37c60dd8d7f0342245431a4ded8ef6019a6f5c6770e393776ace81fa9ba71ccc36d4dc19b9e370451b4dcf86520c9c5294dcd88f63a126e5d1751d0917c620c85f11a8b351422347739f06370c03b87729b8f25ac2004dc58b464a047e74dc39f0610647c04dc18666312249cc59d127136f609281a09b6f01042d890a49b63049c0d04dad84da3e3a6d3ce8b0d623a3a26fc96d0341128606d8026893f215442888371082127c250872b030e137a119c1410dca08ca6d1d14f26b1367e48b871a9b3725cc6af4d95921604da6c7c9ad138a0afc4d84d8ba7fa2c8459282bf17ad35de6bb899e9b0f0d44a12828c9b03102c27d4d79a55233926bbcb65086e2db26b9c73f0db9067e0cf8bd697bb1a345ee4d71859e34fa6b4c55d04a934fe88c84510b6e178a00ec01b003a00642ec8d3e9acb13d46af4d638c7252ba6afc5f707b9356627987b29aaf114453885e30b6e1daa6a1c6d3050635aa69ec9af184a10dc61642ff85fe07ea69dc43715b52ff64d6843717f9077e15e81bd03bd2eae21b8baa91eb54344d8466b8b3e1c0c33588f49a6b1bc40ab409f92e6027a695c35d2c620e1a1e6c40b079a0212694c2df0db9349e0a880269a430d6c2bc4d1f818e0682688c3491a1f157c1a84cf19d023e9c1018f4a99db3d4c74482031f8d33ae5ea8bcb086a2f4a674d5332a9133965b88b6909862db2671c5210a0e292a66dc151199305340134cbf86ba1ce438d834c8cb71b7434982548ba315cc32d85d0896312c49464cb981020f6a5f5c14b17d5303608a80e897c72acc55694b915412f760de82c1216d2d4649b80c8954b3fe409a4a7186be04440d04303a7ba0c0a537c0fb020623da535c0af0341299679c8ed883bf077cab491ec94c333bc7f14a5795ca263c5718cef2a11115e1e886f908ae10b250dc2cf29f50b3619a82cc93db307c20749e38e1a486c8fb497d83da45424b3c2ed228d2596293836892c3044ca834953866a298a4a2c8f7044124b6108906480ab015402881a085d300bc1fc82e89257166c84c491fa34624064318466914710c4451484f8926213c73093b483370d841af819b1afd22a634b84d10db9229e45388a91e36123478248a988ea11dc78748a7aa423c92452c07f0341227e34c9448910f1b9c18f872e9107052419b817690bb21345b78b630c062dca426d41718be182464c483f87b20f5c2fb84fa90732adc5508bd7057e2a92000c00120e916f600085bc90430004b234805800258ea3e7c00124ad1f0e00093e68f630004ad047a58002572a3c7c00120b50dee000837a8f1700046fa46138002184a22ec00108b91e060008dc08edb0004705476b8002336a3b0c00119c91d1e00095228e8b0004ac947418002382239ec00112c91c1600095948dd30004ab246658002525a31ac00120f9187600092048c230004ada460180024eaa2f7c0012185172e0008e1a8b230004710457980024de22bbc0012275157e00090e48abb0004931455b80024b4a070c00101c11566000892a8a9f00042c844cb80024992025c0010095087e000821e89930004452449d800245da236c0012229116e00091248803000448f43e9800242e21f1c00121ed0e8600090b481af000406b438780021d1a0d0c00103410da63a4947484e304fc3738232847b06941888369236d03be0d283232a6e2372068d185026d027e0009595013d029e16484c508a9028e4b586dc813b10a49474099800241d41d8405fa5ba295a022c68312a619f2006d065242500062af80a301a20e0c0008d3b0066017c7528dbd1abe367c99f83e3047600348978da30c221fd49de92352156438c6c3400d80020344138846f1b59000602280d1006a0004067847d01de4dec1c34001813a157c05180011d4a034401a8383008a03bc11e85a1225e1fd43af88010132029c9a78deb1be610642ff85eb07823714006938d07d229c45a840a78132034401a823d225e1fd404e80ef1c023844053878a8133034401a823d225e1fe443987ff0f061fd485585a1013a03bc1db8d69128a356403a90d7040607a431990e7013108f604e84011c49029e066809d0abe028c0008ea51be21064022875f0f8620042ff83a11b8e029c11e4401a69e383a1d0c5770ae60e82053c29323f9027605380ef013a1004480409d8aba156c04e80a7080234f21d0c3c100120e8204ec001013a1004053855f01463a940688d87277a25f411d8d9e880301cc06840a781a2168c200409d81a2168c01a849307161ffc3c180a71b6215642ad85ed00ea080c04e90d28003034401a8db701de20e43fc887300024ef4068859d1b0e34ec6de863721ad1006022956c8003368c051857901a200d46db80ef10721ffc3c787f50ebe180402285ff1a6a106400083a081df03441fc80ee87d338749a78e0487c704b405143798c96172a0cacce31946274421b8cbe81a30de46d683791b36065405185590aba1cf498980d086f3366c0ca80a30ab2157439e84d5262604c436d420f8b0e15fc2f0419f97a6130c5e7419b980606f45d741959b364c6c05141098bfe10649e88804813b258404e40ef87ee355a051c0ef056a066c09c80ef056a066c05181950d4e349c0228d5f04e204246db86d1262e370c6cd861d08f6))) (q (ReplayFast.packedGroup 6 0x103c75e8a9b03362ea49e38c388747089c31c806320ca494c11483a31ff2443c09c81b70bb61764365861321321f462fc81f687474c4c8328ebd081e17649f8923518aa2b64b11820798720af42288bfa8113033442780890fa107066108a35145a0c745204063a41e18e41148227017e081c7fc910f243e4f341d19121019202b4915916719e2018c68b85a7262e567445e85e31a7e35c47da8579038233a40bb91af222a0d2a0e0c55f2276401caa44063a85a010c149802f00c60184167877b0ffe44bc9e790ff0382168c3748fce8383371487f4063a85a00bc02187a900c62d4c3b8879f03823cfa1d1d3cd241e081c11482270c660e8a3bad0ff0b463d5c7468fcf03fe350caa443a3a85a448406480ad22ce33c40219165017e56748018a01025e41dc03087710eea1d7c40d93d10b4e178c2d683a327b2158422483df266d4f6624c84d4a7a71d545ee53d1a85a010c05f907700c21dec3ff877510361dc43af80ab1a2e44bc9e8849909aa158422483df07b23af29e8d0eb1e7d4f369078207045215b451193cd224203240569167255623029e7c3f907ee3a323d4ca01285a07543d4958ea79b3fe409c80c9026a0b8405580ad01f6040c1408319004d081e9078229044e031c91a88bd2626081c0988a011aa64f346d891a301c624fc040840f1d7a3184aab8ad8a79b081c9078131140208a48014d539a6e36e41018d82840f483c1139235018e18e42b68a23040e29c466e88c0840f483c9898d172b3a031c114820720060f7c75e83f91a0e0fdc5008d4f1aa636f2103c2270452483c2b68a232792345c207900314022304092812b0ada22f406386390452089c31980bf24ae178c2cb838120461cfc69b9401040e4ae2811c8271292020449f80e5029a408a9e4c05d0b922b645d48c3918ba4f1e0ef8bfaa787015c1c3520fa41e0324ace91d0a1fb2f7c22a8bc495d70dd45834a9b95a62bbc57590fd15354f061f38faea77f1064295c3b90a56111a907d20f044e031c538959d27d92ec65d8952aa4e739ec7b78f711eda08ec7bd520f844e5674a3580c9044e56740fb81f902a20d74a35937720ca18e411493130342103c75e8db1104e17bc09286730ada3dd49ae83870abe474c17d828924e642140cf5023a1c231d46138c3d175a483c63b4ea3a0463a8a9dec1b70242035c01d81a100b64ede03f8026a75f076c3ee5043a0863a2a9d6cadf15ba12fc57153ab9ba656bc33253a786ba0bb41f4845b0519408e1f99022a73f04441af86a325c61d141c380e509e533a61a48ce897673efc0ed8e4689e7063c25d84f308d120e641c8bd705922eca9c2d5672aea0814b27537982261a929b5ce3501e212740e65365a942501a9aec5b70d494d660e18026946b0c3c1948a3498430c9c199831b18414d4e49b855aa69f0c84196832f14814cfe329828aa67b324c601952f14994c863d395aca63f3ed415752fd9f6a491a97cc35b19fe49cc38a8d20a5ef176c2ec86cd05ba100497acd2b069502de0cb80b7027204dc01b806ea5e301fc9ff52ef882a14bc9dd5271a30e4b6c93852eb86b643ec89f927089b3124c26c52dd895e0e1a969c5fd0b2948e61a8923906994b0e03f81faa53748ac013913b12354a568d392f0a5271764695840106994a363a886c0a513168ca9c8fcea4eb1ba434146fb86121bdc37d52738b4a1ba433f4f259fde3c92876c66121d949c62dd863492a3040c4a8526584820d3204fc09f070d498e39d86dca4af16e4ad4509986ba0e1c1f19098a4371ccc90d4e1d9c3a1e02926c96b0db10bde17b84ed2ba148e613a8308a45f472c36d869903a5474e2fc91d2a43717f47da520581be35a28f4c6fd2825477e8738610a3ab461c18451d385ea07da8dbc70522e146be0978178a3530f243d3405780ae107c0d05177a18e1bfa8b0c0010765454e00f80bca2a31ba4341857b0d49453e02a81caa2771ccc17882b2a24f127431a483f907e0fba44bc68d112d44960ce8780a22b1c5c1c350f79f6a0e1a873c73305e20aba181c34b049a0c0a872c05103a1438e1a682490691099e7be8f5b04ce3b5a869c001075d430e34c82d12a2942e6312820b09f20d844b58386a16f0b3c92350b5893a0742856c2a1070d002e878800a9f3342b47cc84911f3d42b624784931f9142ae24788a6a14b229c2499192a1331bdc2ca507d9c1a1a7c2ca50759dc651f47e14d5b835637bc3958d5a9e23329468c4f0f8b361ac485646fb8df61652127c24f06121bf42314e738b0a3c3a738c47d09263b0a737c7051cdb03848b84e6b9cd639cc23d8e6e87db0fb478843eb9cd639c41f58e6ca0b71534a33840ea07b40f42478491200940f67ff849320353fce249849120a13fbe244848b090a41627e3c5bd07613bce779901b08fe40327dac6a10d3a16527a9c20b09f20d840f682f3121606827a5c715070d3ce60fd858b04b13c6e4e48f1a8bef17dc1c34f1b887a2762787c58b0d493c163a887531921398636483869c671a941c34e258aba1a1a710c2f30691387617981a09c371b3c1c34e178ca61bfa708c361121629aa6f5c19714de04ca258c319122e37aa02bc0570961383e03d80bc9bf337e4707903d0d6640d2707c6b10d6e40da705d07b2066123c77e4e0998ee53545234e0592d61b6a700c093012225e26ffc1230341) (q (ReplayFast.packedGroup 6 0x92493982e100d601b40928a71109e0acc4b6895702a233a200bc06327de001c1138633017e419475e8fcb0b5e005c35385cf10d6207c22384191f5d005e05f863300c6089c31d8743018e001ca64801320ca3af4965873b0452401c66487f8800f018c113863b018e1d0c39d8007002e00e46788071011333241f8407180c6031c31d8743000e005c67882270c3e00e4310873b045218cc6648e8120ca02fc82283ff20125154a539002802f001c03182270c764b2c31993ef002e1a9c7408fa51e663e442d88070802f018c113863b000e33c41148633002e018c063863b0e86089ca64807f1b6215b200bccf120ca4b2c39d80bf078638dc12493c8800f005ca588006802f005c031863b018e1cec114800701120fc404b95530e760fc40d8834b06a208ee092855a83630b741f840978072089c063860a8113001c3538063044e18ec965863301120dd49f7959920860fdc2d785cf10ca21ac3af87fd257244bc1c28e751cee00d487584531cd21264227863d1b950226113801727c608a404440718b9e4a5c95c4007802e0dd403182270c764b2c063861f0e764f8c1148633017e001c0d895531e7a4f24140825b050609d482185af00e239dc7478e791cd21904229887f110a3712038d55306ea4b2c3a182031e9a0ffc7948f591e863b4c0d78047019a19040188071081233b40af90790922473a038d4d107aa01c43ba875d02b21df404b41b18072031c3a1873b20ca33247d0408983c641942078ebd18ba0dac62a40078c66018c11382290c76005c96593ef04760c0c9e4800720ca554cacc828304ea0a0404481b1040617b46f940899cee3ca47ac8ed31e8600cc0d780470111001e9fb840f000d0c0e03182270c764b2c31087350e7608a471b90652aa6280480188cb294e14fc1819403124d14fe13e82450b56249a00bc063044e18ec96593e30452092400b856b249614fc8d692912b123af4458820718722f245218c5701de316a458d2cb0e764f2471b401780c6089c31d861f0492031c31093e3045218cc7aa801710e71cec1f8884f194a21a609886d88c171d0c66443f1a6361b6a00bc6a70e021cec9f793f7002e0fc4acc90430b5e173c43588690ffa21cc95c860b0bda39da1f8c2b527de1a9c3a187350e7606dc8328ca5081e1b646a3871d097a14043b0945521fa52244829445257216bc1f840178db6005c652830b0631005e36d86df194a12f446780171162235c46991889eab0924965873b279249cc7aa8fa0a7934b2c06387430e760b84036812514e2332442782b32aa624ec17790e2a4e738dc7aad0651e7b3cf45004e37a00e49ca11dce8b0476080c8328f5491b338dc1008e3c9197233c00b88d929320afc46553c785f229c2430c5970b363f3c141886127bd36de0ec8db68be30f942f853bf9c863eb401591ae9f5b3e8c7d64e439f46390a79acf351c854bde01d8936a41f080c0158f55235f16649ba5009a0123dba87fd5491d1a42660ff8f56999306dc035812503421e0403f8cc8a08b08147c0502380d624ec7edccdb06993d361018fdb024a38747d18f4c9f4302fc7d08bb11cf640269df8f709fb708147c18fa387fe4efa7d0d003007244649d292328ff340243dd8fda8a9302fc9f78f9d1d1a3e9c01992b907f21ffc3fb87831032111c20c8faf20ca3d5c0ff80751f1a025c0ac8351069a15247bd8281050609d47748fcf00e63d9a2a4c2b5208a400a1e1d3ef27ee33c47408f9120ca00cc95c840f1f421fd43ff87f70ff217ac03b88010f06206443983c3012e112430584d70a0e05642a48fa2a00f0ad479ed119200537ce7478375050209d47348df31cf137160988a2296a715ec2c3867c800f02fc5a98e7f1d06001c6e24b53817e2d4c9df8f9296a7080c05f803316a644bc3fb881908920dae5d48c3918c64984888836a84773a2c7d6823b1f3537c61ee84eb0829371620c8b529aa7020420583dc9a8b07e46a1c07f1b61045e0168116984317648b2922b1be200743084b5387ee55f48974a9b890e3cf2520c48727e528d61f287bb8bfe10646a2477586a20d3413a91e8899b55cc87f419b837a2fea031c7bb0eea066c03184cd1ff2176c98a8a3500c6176c3dd877503364c542668aa48f7713348904775899a487c8878ff90b22459a0cdc063109e133490f910f1ff2066c2ed85d90c7208a411393e30eea1b5c3098a010b22032491580ab1b36081a3bac4cd033650b4678804327c6018c427910f1ff2176c2ec86390eea04e422d8d9b00fa03223bacd17285a3fe405f8ebd0f76520c3ba8138946b1b5c09948d183825522266d31300c6234436986d7146a3a942ec9341099a494c42780c7033608a411381250256354c81148d180c628d475285d926821334929804f109e066c06386390452089c03684d111524c6c4684a3580c6213c2ed819b0bb218e411493e3146a1b3484c82dd025633a46a9893b25ee05da51ad31300c6213c0cd8227246a031c31c82291402081c035806d296223440938d530342252430980811abd234668b8d53246a11441e793cf2791213e00b88d0879f206c1e78c5112ba1ba436e481b9216009c06b8136840f103c75e820715b10e8e98d8d168337089c31c806320ca494c0f181b70bb6176411485c907460ad436b86cd0ada42640fb85f90c220e1c887931300ba) (ReplayFast.packedGroup 6 0x15dc2bc86a30bc633942d2823b0e3529de003856d22d2515a3bfc0c725964d92058c229000e236c006824f0f7609241408283059e281c058877f226229dca818aa494ef001c2b685d72b3a4ddc38b91150af24d742f181132602169c063840f298606823bfc0b1000e15b4a2b45d78e7e378c6d48ea51af102c6114800711b6003412787bb140e0a0cace925327c647ec0588cbf0e361bc420a83db224202040928de8816308a400388db001a093c3dd8a0727c647ec92980b1056a092414082832b3a15b428087170efe175c890893f14ee36a407090e1171a211c5ac4a7796ce538453b80e08eff353c3bf8da927851dfe6728113104e1cfc3bf84b6940f0efc00647bb85ba0d2453388ff0c761e7433a89268eff138c2a2424f801a001c46d8229068e1dfc170835f140e093c09792112696001c04a92208eff1dfc36a86d7001a48449a5800728ae526c31d477f801a093e908934b000e236c66b893b025605e404ac54128ad003612781290452001c04a835105ba00342b584cf0a021dfc3dd4d458cba4e6a606c5850b161a941f147bb96e62dc450a8b6916ce52545b5477f84520d341ae82270eea3ae4a6481f90d53567431d400d849e12f4114809506a20b3c16e834d056a089c00386a90f761404972800d0ee91aa65cf8b5d168228745ce88971719093e04a86a90452001c46d834d06ba2a94063806d204636f204ac2b5000e08a404a853d049e12f4098812f0476488232fc65f0dca4e6a127c007044e236c3bf80c71276281c5388d7f29562a1211dc501196d02560ac8229000e08ec2b0856b0ada52c4267931d271e05d40b984bd026244846a282e104520d2c06480ab07ae443c00388db044e18cc05f9077049e0e4499b83930f4215ec2be857f002a182c0fc9171150a51a404a8e62849f0324055910f007a24dc1258c0d08c6093ca6487049a8b0b3c19d8b0699d34d7437f8576847708ec0988ce3800e4484a2b423b800e236c11d8ce319ae044c00388db00d601b40958a0720e61cfc25b80070a86138c929945699c7001c46d8ce51b52281c66bcd131549281e063893b1b7908ee11482dd069608ec00388db14ce281c412879c997316f48b0423b818e08ea65bcb5508aa2db2606d21f019200f46068936960f2dcc5a38b6b16762da43968b66940f001c31d861f01924a7c5034a779b2e121c2448d7a94db18ec8b4917c94cf18e451ac6cd1a5528c61fc8b62944b13a42a14a079d7a2d8a3ddc45516722d7c5b08b59297a284a3bfcff90f75112690f841120ca0c2204ad57b2a8a01d404a877f103211241f38f3492af14345ca48d7958a2ae45708adf0aaa2b72469d46b1a89233e5748ae30a42280a465ccdb1b6122c618c817d02fe00dc4b648859a2605da042c18f010a2452187c30f064e28c243fc46721c121ce90f8dfe90d70bf4071825890d30c3c1938a2483ff3e1c74381ff1ea121862058cb887c30f8475d4839863201ac036893b12de05f4095812d023e422c36f481f9ff253ea3fccff902651f1e2ce8a6d0b9d1eee09c81351a261aa23cfc4911de51df643486da8ee30d441a68767848242da3aec407196e32ac2878a58880f299c20347438e86281428b8a068e87146ca624643897a442c581463da2ee0d32305d105243e01522f8c6e90cf9175e1e4925283372b640cd8ba8888f31642238c608a931d14ad485948a7f00d4734452d83ae3cc21fac3f507f23a6a229c08512da05441a640a9837a02a2227c6252595111e2618c5c8787408c538436b92d634aa181c35d03410a4e55b883883cf0c64652871c83631b64141940e81ab58e467194d514a502263a1863a80c7140c53b4047a23618ea003c0470e8618843118063000d01c6296886a800f487c04c800680c7011c88d8006808f018c31d4017869a0d441208308800f005c7d38063000e005c90f8ff90c761d0c1138633017e011c2c88e5c808f0dd4aba8fcb008e50b40218e8d1e7e3d5c01595bb1b6e175c3b8859b09321e7c66b8fcf256e032c9b682931f7203540678f6721223ba2023d06501123a3200bc00700c618ec1138633017e011c67894c9003239747d28e810b32390400b8f32808f018c113863b000e487c3a1804700aa3972023c3750c66018c1138007017e011c832942d2086562c2d791af2196483c73a907710ca39dc3af879f08a64cac95b863d09320a4c8ba8e850c7e190c74790911cf1011e0238e75146a3a0a023d3bf1f5a390c2f88f34802f00ac6db4007800e3e9c031863b0c3e001c00b8621045201c40238e8d2132552439d83f10072031c3a18125109e21cc81181a0808f001c746863300c6089c31d92cb000e005c03880bf01124264aa48fcb06ea00e406387350e7608a479f8f57035e011c03a81b10606096c1248283050209d44308fcf1dd23d9c3208031019a1d9c58387c703ce4a72181c73b05c201ac0928a71056602044ab41b184523cf204bcb03144502269e0809680e3018c113863b0e86005c01c80c70e76022403840979e7e1eec7d7407180c618ec003809700e23a3204bc063044e18ec3a180170072031c6644071844e419411493c125961cec31980bf200e1fe200bc0071f4e001c031863327de005c7e58d170b5e01c435385cf10d61ff495c8e8c80e3005c0318007044e18ec39d82290c66152496580c70e76)))) (q (q (ReplayFast.packedGroup 6 0x4ddc438860b1166492c3bf48b3845200340638227246a4ddc43883510a7a1dfa438ca71286a468a305cd8b140d03c6001800d116638d4078800711b608a411388710c16044496d857b0b0a161c31086a11a264c7c687886c9167026c001800d000e236c11480c700d601b40788a131b1622cc479863b24961cec88d8a3114ee438c4658f7494ef24ec2a087b0946312f46bc4a13844e04446ae863a91e7000c04d800d0452001c6c58e7b14624a447b648b38452001c6c580f100da01ac06388db06961eec46588270ada33947ba43cf91660d42127ce9907fe405a04dc00d0136093c14b83cf0bb618e400388db04521fe443092930d96561a430c17501f232fa1e7d4b119c50a5e6bf8d8d03aa348a127c09b00060034114824f052e18e400388db10c203dc30983ce849f001c114809b001a000ca58824f06ba0d2c1a4934b28ad093ea5885d90bb618e400388db10c21004a5d824e90c3089c91a845100da01ac06385db0c72001c46d822920460d2c6d881a12c620dac40d920503e64f7a14bc35d06960d242a095028137000c006822701e20a5c71a809b0d32470c36d864b286a015411d429780da031c00388db04521dbc31d86db0dbe187c3108db1194a408a04dc227013508ee72e863a813708349b54003801a08ec479800710c20034001823b0b922a541148a8311b6026c5098297057e29dc53f42978eaa0d9c3f5888b0d8222fc344829714fd284e25e856d0c85026e0038a9504522a0c46d8227018e48d404d82bf14fe24245978ebd081e2a1a04dc007044e48d406388db12d22a1c2078b51000e08a45418a950eaa0d9c3f5888b0b9229fc50984bd0135218611d800d10c223ce98993170ff12186430800d000e236c479486190c208ec006800711b6089c0639235081e2a945a8c909165f29c4040893e963755bc5af82bd16852a9611d886100da01ac11380c700ba172400388db0452284c46586cf249614f41a648cb86ba232a509c56d0eff001c11382290b921dfa430c23b0006003400388db0452089c4308a1314ef0d7c08892db0272040c07d893710e5284e60391650786563c1fb8b6290c3000c11d959d0b92003400388db0452089c063923500d601b450991a314e2446413d893b10c21a247578ebd097a2d5c5c08a17059253c2509c227246a001c1149003140f25a458c8b3d037a3f5c5188e90911b21dc3fe888d1c750f0e88f8e52847708ec503823b077e001c46d8229018e01b41e14a07877e08a43b7811114361dc211dc00d000e236c11d88f38ff221e608180fb16a121c671a80f1103f487c8a7481796be46245ce423b84760224093806d00d6031c00388db04520684465893b21c618ea3ddc96d1fb5159671a8a848477000c0069587018e0efc2b6800711b608a40369023047633948018f74847702244134003801a089c11d85d900060d7c2b2860b1ff258722b2d23308a1000e11d8639001a001c46d8229044e000c19e867701ee1c6c280856524961eec25e86131afe554458d910f0cee4c4c0968d972a764cd44388dbe8f7719dcac38d73079d1596001823b000e236c07b86390b92003411482270aca184ca58910f0eff017436745658cee001c46d80f70e360d1c19e86390ada35ccac3890d018e01b440d801f0eda0a3408f89490a89000ea58823b0bb618e4006800711b608a41138633017e159436886cb1a560d340ac877f07be207c06383971a1a01b481190651b6234dc001878310f236e46c1953921ad1dfe2b284d1045208ec31c800711b615943658d2b069a176400681010ff2001c9a0824e8acb08ec00682290aca1dfc1a6835d2b0e0f3e989890d0c72001c46d80c700da0f3a3bfc90d0c72001c46d8101103e04dc063806d262606641e7c3cf081d1b3e5aa8a85162e2db40ef8b3a8acb08ec2ec800d000e243446383b3049f4f8ca2b423b800e236c006863b0c3e18848ab8d1881631a8c26a400d849e0034114823b0efe1eec31c80b106920b84351855e81631eec2e480b10efe133c11d84bd056a08a41138007059e1b3c2b28cb68f7702c43bf84cf047604a409884bd049e003415a80070452089c503834905c21a8c31d916907c6188447987bb1a8e515c90f9149102e10523ddc5010e320e7c3dd94568eff08ec058824f001a0ad43bf8a12943f2d545b894f11429284e003822909aa46b45aa8a15164e2d9c0778b6a92374bec23391e88f7744c45ca8a1f108e2d64509940516b51dfe11d80b10262003412482cf140e4ddc9ae877f0ad6443c88a477f8476135405846cf96ba2c745488b41173a060e0de81828acb15945aa8b7129f22cea24ec1bb039a11266bf849c847702c425e824f001a0ad4114800729620b7436786d50692157c11d8d46816315b4127800d056a001c46d8229044e1eec058834905c20d743798a770efe17242bb86890d460a7448d84490a0214d4552839f143e2cbc5ae94f114392cbe4238b5921da284a552caa5143e2cbc5cacb5d143a2e540778b8c965f13142618b88943f2d7c50f8b8f01de2e5a552cb2f17ae1304596491b82220d74063806b00da33240d0815125351dfe088800711b608a41a486f3044e18ec8b488f312361dfc09a8aa5197f032497b8414954b14d408380130076527a53bc229000e236c006824f0f7602c417083490de60d742b682b514ee) (q (ReplayFast.packedGroup 6 0xc2c2b6808901fa52c41148227077e567447995328497001c46d8003061604142b6808910f203f612586cf243d0226082856d099e12f4a588003000e08a41138b1b01fa48440448b5c8d9f01ac036812d12dd02260828007044e000c2b694b1097a133c1148b1b01fa02242e48a1281fb21e48d680fd0eaa28540d2836d0fd620dc5b38b3b16d258445b540fd963e2e3c5c98b43172e06f48ec96108113000c185800711b6256c04480fc88bf1d4c330919f2339092e53880c711090416114800716aa000c18580070452089c12581050b9218e441c87c10c16117c36786f3147e22fc9a58b50947f2ccc1868b4e8d9f182c185871f0e3a140422a8b1d0d9e287e37492808f8320e408285c90496000c185800711b608a4113959d08be287c9a5810112b642c458d8b51163a2e745a087c11709287e1858b6d117e2c6c1648a3f11e70904a5148bf835a11542808b5a820b092c001830b000e117c41c88f30c16287c12588f30c1620e422f80030616001c9a58105180d1f060de88bf0f8247fa50fc105143d23ce1df845e9073092c00384b196ce2db42628b7088bf000c003845f10f2092c0018229044e001c2588b5f0c170b0c1648bd68963092c001830b000e236c114895b020242c458d84b1173e0c4c96a8b4e89630c2c22a850111e5117e001800710f212f4001830b000e236c5ae895b0202372409a424b80060c2c00388db049618e42ed85d908be03dc25886110e3a30843698d8d07d1117e001800710f2092c31c80030616001c46d8229044e117c3058b5f0586308459b8699062634ac591460b92b62e52125c0070006182c185824b10722a965938323142920e616e8df48c17092c001830b000e236c41c8b950c1632fc16b8aa4997f4d2c001830b000e301c0828c2185860af45904c0796660c345a7915f28ad182e0038003061620e45ca824b2696089c25e94830c160b0c593460b96da2c5c59d8b6523da06f4305424b8006001c46d8229044e21e4185883908be2e545af82b505860af459b8b210626470c96d81111646092c07f9352972b0b740808dc929f52d7e1858b5f173e2e4459b845528de2d1428092430d592d7e1928b3320c22cb222fc30b097a117c5ae4839818e20e25aecb73064a2c9a22fc95b0202117a5adc30b0e3e1c8437986592a1628fa5a8c4550a02515ca8188f2820b041422a4aa58ede1b6c53bc66f0cea28c6493863a820b14040824a1f96660c8c50e4105841a1c7a07ecff9243e03240bb8591015603f40828026940f391cafd8fbe91e7487c0be487996e60cac50a47f9864a0c8c51046cf86be35fc0de8b40852f1a2c3aa8367270e3f9a001c007150a000c0038229295a21e2054ca7101c6468a001c0a90006001c46d82270ff218e4367829710f223b48b2922b24e21a648e180110032006c0568d2b0e82040461048ed9c7a075479748798152000c7b546cf800e089c114805d0ff21724a5880a9246a176c69f86ce90e71b4414847fd9b3618423fcc7f9000602a43b547f98152000c11385d7259618ea3b5cf6b1f16076c71e45d79ed63cbc0eb8f8a81531ff415a8229044e001c43987fd11da4ddc31c85c90bae0ad40018007045202a416787f9097a04bc43c84cf2502281c3b5817711e5281e399871d28d23e3a43cc11106be21e426a86a3236212ec2bb953d01ce42fa479cb71143e1a2c5b4487986be18e426a8cdd000223ca3fcc11106be001c2b68f8719ca4aac66e92571bd20262054c7fd04520b8447685c90bae000c11380071b2221e425e812f0ff215dc50393e30152133c509cb7116aa2c5c59d93d316d1281e9bb85b919fe0a3c479801b00020bf412c48f3a242459a3fcd377000e08a411385b70d4a12ac26787f890f3000c00388db0ada3e1c6728879260123b63fe82b50452089c00388730bae000cab3487383761f849f188729167124c23f902490ef1d541b34817820603ec01345d78ffa205c43b93e30262567498980c7000e236c2b681250256175c4a481a129863af42078b6290ef04c440b87fd0b72178c2d293130006001c0958efb16cd205e098881690e72dc45aa8b1716ca1d548ff911106cd205e40b93e30ffa000c0038229044e15b405492ab19ca3e1a40bc1310ada031c3fe8003000e236c6c88f8719ca04944138949102e4fc42c385c1229621860708468902f494c040893f01ca1dbc8a547fda9620b5c0038229044e1ff440b87f90bb24484a6580c8902f000c1148227000e559c3f087f88ffb52c416b80070452089c02e87fd0b921b3a3fec2272962001c11480470ff34f8c054477f829a24fa054cb55162e2cec5b680a916c9182e88891fe83072c9459b943f141d03c625e910b19c9026e3b79118801b001c5424003800e2a14001800d000e236c11482270c66026c078860b03060f7c3fc886106a21c049258ff9019204e405684bd262e48ac20a958f0a0215bc40b88770ffa1dfc16382c916491dfe3fc93170efd060e006800301e2182c14b85c90136001c46d8229044e060c08892db02724c5c25e8873015602b4499922b2b1e446434493f716522d5c5c088ed142d060e006800301e2182c2e4809b000e08a411391651b16563c7fc8e7b02720ffc25e8b1916ae2e040c18b3c8eff39ecac783c3006644ba305c0f10136000c00680070452089c0639313246a) (ReplayFast.packedGroup 6 0x3be624384891df101ce77a9001203e01cc7f4509d8bea17e41f4490192024cd284cc4250852567a333c6671ef50aa6b1e8211066a086e8e99349296e086c1c382a91c39227606f8258870b096c50083852c7a0cd444e4385aa720e12845c2f902ad0e161e183850ff63df49b18f5a9a9b0844500466d866a07d2333cd4d1ed515c633685710ccd2fce302874b17e541f611287e0a0f757ac11a50798a322ab2830c1ef0455415e10a94c89fab2cf45a48b19037a08e47ea5053a75e50b208ac1152c39391e3628e46a0a305bc02a504f8966429a822c003135512ce85e8c1d096612d42e1941e9c8f10043749096845b0d6c11648e191c2391a071c0e3060d410e7c3826b1f852c4606f825693e327c45885033929a1092816c4411335409e73a815d1da1018eb16851900c5401e8038c76845b0d84115c22d04553d8e34c8f629e1341ec784848526893c2683d960b1e11382e70590268903120467c5025a2b210a27b1c9311ec5408e20a840f09d2357a80bcc470b9a31127d7cfaf076540266248c430a0e3102803c45518793fbe984938b17b136ce2268db29f83140c28c8c8e9d633f047f78e869b0b4bbc2074d079a0e3612670c43f19c136166c2905707fe3ac27f9c63b22d253426ceca9d2ac529a6238848b1dc118a647b862891c7092488a488f91c629a23d6cd9d0b9a1eb4447928c9fdf08147c34fe7aaa643fa7edc58522f618a27b1cf6308013c36786863a9faf08ac9168234845b000c1164a659f3e3e5c2388f9487f3573c53243e187f20f827d7d1390b793eb606984289f4f4edc0d04a6d94da103a7d2c173034113fe20584fe9f431c542bc4d2d9a5a1f8266bc73b2435301e2bd91da970f10bc5c340df81be301a58dcab92ad62b9a453cb1b114e124466b4f038e7e1b6a1f9d41b1eb10fb65428b710b9a2dba1f5c3eb07da0fcc2028f029ec707142e34f578bee0f527aac7150d0932fe65f92e29e9b4ec42c5902c9ab3356452e4f3da9c6192c181c0e301be0c0c1294f3597ae2a9c2e68bd49e5317dc1ed4f278af2441a792cca50a8d3c1e91f86e88bef17cc2fb49cd90fe41d24e4c9c91399368e37986849943357c8be8610978f2f9422a8bc6939f17b46d149c99392273c21b8ca09de7184485a4eef88ca43820fec427084a4b340cb81fc9d8f17e42fa8e60997b32f483241b18e7606c275dc87916a93ae61af90f69d4b4b346554e9fa2e2438274cd0dd070d3a062c2857d0b1627b2721c6a1246539065748ac515c6221c5014e378b0a15f42f04cbda59a183a64fc29124ca0a3229fc0330a7d27364e68c9f087232f236cc7330db1355686d93d695d717b45754c15aa3e31725face73070d2bee5fa841488eb11d48334941928229324ccc32b182920f64cc8afb1332355441e4dfd929a10aa578caf1132211045774df795b231842e68c5e9beb44e42244df3a06e3bf424890329be33b8c0188e869bcb283c59b831f1645378e91a92ea8ba3166c2e8411788fe045a6e5c52728e5371608892069b071304b0b470b86621c2a1bfc50d06fd2d7623e937e918f0b7446342ad8e9a0ab2508c6ed2ba525be2028d8290d30c644b7451f8a3e2d72190c32114211fe69a787f886430c844344dbf89163fca6dcc199240922ee28f8de48fc714a43f146278bf622ea114c6530451069e0d3916288af189c22b418d8c960632535c36114d5286e0888a1a9b531d4c8ce486b8ca621aa6cbc4e3081215f41ed801f0afe11a2224c1bb089136462e183869b1b0cc4a304d838bda43426bdc47f1bf935e619391429ae7143ca4a4729862e1ca2072c0e52b81306618f8c188fc70c7c3f14935a93224d2691c99315dd343e2918a7a9a1b28fc5ae8a6899570f7c6fb4ba39746414c1fc8ec6890312046864c9d9956327421b89ca99f333e47f7933099f3414482a84911e0d313667c8eed08e63fea5fad653081d2c7e8778b1e850b0a145fa82c1189934362438f2487f7414c1fd905099f311bc2448eee9177020c45d4ce39be2103a488c28d12220a4266ec2651ec5245615794991229312e18c893302ed2f1698f81b505552bce94a85e295a72f1456982c50c162bca569cad3058e312a5e2caa90c162f1266bc4792156413a664c5850032441265fc655287a451a0c2c74903092d868ba84fe92c70aac15881b91f690ff6a4c896287eb0fd45b083fd1d2930866e38ca51ae5301e07181a0973b17646288f26972f425416182b917e12e5618c89369727280c574832b15a10eee00f81510775152608992a90e7e15225b0c3f51ffd2d7e99e8c4296bb14942948cf895932afc5868ab3161609cc5644b5b8eaa08f25a8d09d1f0d2d3e2c585f926ba0e1a5a2c31118652c7e49392d2963b1a2c7f34b1ba32642948d988a6947f158496c8a3e954b289c5e1832b17b12976070878e947f336428c851b14b9284e5aa8b71058a2c9a4adcb7111e72d5415f8b3a917f1a5c36f4885a0fa0e1a0c1c7f9030521ce07b845a90732d1474f47f98ff252445b0418383062cca3e0ca1516e62db4a1f8b548d9f472402a8a6b22090efe312959e84970a3419e825884530bc4129422781020f5a082c873026d03f602a910481130bc413a8740801b13942a14007837a2c82001c00d000e08a45aa81050ada000c185800711b6022407e8aa5020a092c00388db0006))) (q (ReplayFast.packedGroup 6 0x24c048897a94ab295404689ca808b15b402249ed95ce2b7c2608adc91fb263c0468a02907b17e437f47ed95ca18145744643889203f2266d5ad220d0e1606f8254855348b41154239956a2f8c4c4409d8076180204bcabf16160aec5594045855208e411a8199008a13341548097211e473489f88270276040411c83850fda4534370809d281e03fc1158a9b1a5e3d4c70881f10c860d2a3f6cb0313d90e1611c809702760aa418c83848c871b7c33a869518410b9e5418a7f14fa23f45404239a39a032404b95eb027604048e68199227e209c84782a9099a011411c8175066e0b9c370940f229a0274374822f04421a148ac85a907de104c57842e78d022c0c5648b971f7a2bfc28c8b128473025caf5813b020247340cc913f104e0114256868116063ac453e8163a0863dd204bc4cd012e503c8e68199227e453488582a9008a32e43f64097812e0aa4ac38234812f011454281632216011404b41638552473402281631522032454984411309058e8e6813b008a066426682a90c8643ec88580c903c60c2c075822f042a20f458791f1067245648508bf518a22c2c5058ac113362f5c56681ab011a04fc11c82e702c531465818b9697eb1c5437490be961f2ecc5818b97161640b45874bb3850e1a025cbd02b1ee9190e02286431d622a12154c2a9099a45a24f6c2931ee9243611291332c32474c0fb94b717e922f6879834e90b33d3c21544cdab0e13323e6c5a32149133642c84cd0f9a473411a822f21f604e40879581117a088242cd1cd01922162470c1b7213a455c7234859a21613340cc91cd008a44fc11782151e9e1fb621595848333066409c47d39d7a2b623e6c4cd0bc91b3e54a8a7f057629f2305d1d3070d13368e68639227e08b48858f4f08560aa602280031a7502de5738ab905762a9a04ed13f211e172a022c60b045602740228e35042206ec8a6940f0dbe184434b90530551027609d860b04561fb4022822d227e02740dd85bb232e084436791c9046a176c05b8019003601640e1806905524b345118cf1257e432c6cd90b9079632d4532849b0f9a320421b89bc85532d545b68b3b16d20af43e98858816f560477991c32bf258c4996409d8276182c11587ed008a08b405b8213042a027407f81010272242c0f882a9070b344c11a42a98bb617646288e470db902de05b8003117a2a6a05bc22b046a02dc855409d813a0114305822b0426032411582150fda08d42ed8d77085217ec1b59158813b04ec98b913f045a04ec022860b17661ea404e813902263d3c0868003041e38dc48680bf04560854ac7845111c21fb435382a906a20d2437983e9172e54e41e18e7b080a1332154c7a91766563c13d828712a20aa48b8808319ea404c1c2409d8c1608ac10a8213027601143f682350bb6176479b8103173a427c2c581f10bf627b404e92bea15718e41104bb3a156199a305c045045a44fc87d860b229a172c71a460b82764c5c8858045095a04ec87d8139021e457cac08bb31b320cdc0ba860b16da2d9c25f8b688c17563c3d4915908262174001860a976704e40cb80c917653d3e2dc9160976708b402284ad1e9e04ec87d8139021e5604086819722161fb489f90d1045e083c45e8bb30441434631c85d922c210ac6bb4f4f8272043c87d9581008a3d3c00182230f5238dc09c813b032e12b411681f903ee004c19a8600899b0f0c2668e3a9e9f04e408790fb2b021ea409c810f21f6560409d810d032e0114256910b0fda08b489f860b045e083c5d9d1711766180400992b51972378e9669306976704e408784ad221604ec89f810323e225441438335010657e42c68cb90a8e428420992be8c170894832860a917b498c2d294ae8c1704ec2ed8639044a450c86592be850b182c62382c717850116022910b11822eca022c5e51bc608ac02291a7042216942d38285117a52b47ba48bd8bca378c11580450422469c2d285a709620a165118a011a2e4294359848718f50116847813b262e1794ac78de3008a0a4c1e185a121a1011609d85e50c72000c9bb88bd1bc608ac05b8221020603ec02292bf0852020c8ac80d3004e43cc489935c808b04ecac788e1227e103c20a9159272a0a142d290910089378e88582251bc623044704f3786920d440f78c2094cb3d3c74282031f710a16a9c90d1050a299479b81d52a813cde7a084711e6d43461e18e7b1e5a434471d515fab0223820f8c1f104412d0e16382b916850aa63d490ab04f60aa28a1c139032e1e9c83287a8969f2d3c0fb48c98c5e428405d93ca918b231454888c9130a27dc54b8a810c37186c0d34d599ab2068288dc42b017248aa776cef91dda122c80251118af21652470c8e11ee9441e43183ad244617041584975812602444ba50ff95ca263c87ec44115c5437631790dca1ef2b6487ac98f087a2b8a876c69707652ece5d98f74a1bb02ec1104d3b931e34ec57147e383ca1f8a664c2111bae08ac16681f7199207d2829d0531401436e110822aa1a301041da50cba62a103a314c22b03de18a26ebc2111bad42fe1c385bd0d4942c600c815700a90aa615486b32afe393a855d58f11da081471381d51ce92a6e1158235015e0882520d4a722c90aa6116825b05522a6c7138e3f1c9e38e40198a409537075488f8f2b15363d02852ce8f21ea3d627f4c2011e89) (q (ReplayFast.packedGroup 6 0x18e407892510ada15ac1fb856f0202152c4b78a8f1bd608b49bb822b226609ec8d1935d0aee13b42748f4f1d7a2d7e3e68b6295ff30e44db81a91a452a3e116959d23a237fc03f815503f525be00189eb1c0234da1fbc63926764b6c099810d07ee27ac38986e9112921668c3924910b1225699d92db15fd15be078856b0a5e492c29e83df24a2000c2b780eb112a1a048a09323196e1f3450a8b7316d62c9c4cf90d516e122562b780f124a218e444a8deb12de468c13d8993a26608aa4b7c63901e249442b788951bd615ac297924b151d2256207896f112915be2b780f124960f7c9288639230e4cec96d81331e9e27ac0868cb707ee1f3436748f3844a0a4a2b7c0f1249614f492886390c6615bc1af92db13d6264c2b792db234609ec479456f81e2492c29e92510c6615bc5af8681132745049918993196f103c6c292cd20c92d7e2b7840f01e215ac297924b24a218e4479896f1bd62a3e115822d2b3a4ddc4a98ce892df040c832915914de3d4a479c0f124a218e48998e93112b103c6c2906522b24d5c9668e2929e63d3a2b7c40f01e215ac297924b24a218e4319918724924cec0998f4f085627ac08693bb13260fde31c8291051a1574689825886c322542b741998a361152078c8f307ee06640788de106c213544318d8b12d22d8a1b0c3f7033203c46f086392a5a1354749800321de35dc489919512a1066647983f70c72000c1b0819909aa218c4b78293140125be001863911e625bc0cc83f706c254b426a8a8f257e43bc48987a700f624ca4b7c04512de011426a80030c720fdc4798361196e011409184bd0b922d7c54792bf0f4e10a421291d109560f8c892436191e63aac08083f711e63aac2e480031d2a12f409184d510c62d7c75a836106ba387c95f4b5f9fce28046c7830b16be10f4aa34eb5a1de3ad44898951114b01ec4524eb580064afa755c639000632de099918724924cec0898cb69d2b18e40018199833244fc8e6910b196f3d3c4bdc42b257d23ce1fb897b01e210546f0850109aa218c5b888f3196d378609c8f750222256a4bdc97b07ee103c547828514012a3e9ab90650bf6456410980451d2a199c14993c7234525ee4bd81012a5925ee02284bd07be0fdc2e48415081e14046f08fe706161354a968a5510c61f344bd84a5151e30f26f0c3f726ae41942fd91590426378474ad2f11ea637fc01e4de18cce37848014e93845637ae6f58220956f2adc5e4497ba3122d7a462c429081e4afa22fca6f01f6040c02d8fa704410fde022896f2b3a117c022822522660d6c31c800307ee1b3c46281231d221ea405b48c58d9e4ddc1ad8133230e49240898f4f26ba10ac30587a91a750fdeace845f044a44cc12d91f115760cd40fb8045097a000c3198e93118a0fdc6bb91a112f53a4e3d48ae715d22b7432e8e408d9f1b3c5a1cb4317ae0b0459047cda85a345c67887a9005e43a43bd87ff0f9a0e22748d46b1c39303e16382b9181d3356046899488bf011422f896f90c6135222fd59d008a0894899835b0c72117c4b4896f25f2395419c87cf03ee33545008fd5165125be112913304b647c455d833503ee25ba22fd59d008a12f411291330b9218cc748870123e20d1419c81f71402117a748d377044a44cc748952d081e10548328175069e151c88091e89d235674112913300062aec19a81f7081e10545008547078a35da72ac969195e3df2729c0db0e8139468f490650d1d25be02284bd000618cc50088c5078639ecac78f4512de38ea700ce011d5538ae1d991610032055a39bcec91d2638ac7668eb50a461cda6e0cdc11d753806700912c999f333c5624993a8d2264a714d3770b4a492c33e4d2f894e1e92691ca4316c630e46308c59064e50ba689d35d05e215da66ac96914022a1a667cab915be15545704a8f9a2e429423d8a64951b29fc54b8a8115162a3c3968a8c8d2b1a548764cc7a26a151a640cc810abd32d638a8804927338d449c4c81a1de187c3108f1094ef43bc53b4b8b8d8e01124c8cc71138e10dc64a483d85f620f24bac975140a02344c84aa5942a0c7c5a348d991b2393241cd0ef1a561d0208dc11b15490e7e41c8b8b073d31460d5961a85174cfc1454aa5817253da3fcc7f91549250e1288942984317b48664c1f80fa0f6a5fad1691a750fee76283fa91eb23d46214939800618cc4b48939131d02160cb808492732fd449c80c31ca649e472849399c523a5401789391d212fd672a80c31d3924e62d88e9d12723a524fcc9f903ca27fa5f1c6f306912dd680f8fdd03b2395a589cb7d16ea10dc4d04993a0423f948028e5712de3a821fbd58f07ee447c71f488d9326348a22fc45f2b1e0f0c1fb888c88bf2a5453e8a911516117c4fb4b0f9ef63fa47b5424b84960a422e9d16d0ba52c2e809901895ff4d742bb49f38e0a118a4f5c6e9088927764ee89eb13d213044f94af99ebe09847cf4af19c9e098471c428b85164d9c14842c580220eca142c28515a22a9c1628ae6959b26ec63b843718c92b0679d818a932f10dc4cb84c5097e33524f5c4c5097e27aa4cbcccf086e130c663466b9fea3fb47f88ff708ee19aa4c9c99315f2265a446d58f078615bc2d0888c9527006c8584a55850e399a301ca93152e180c543472983461ca24bdcb81150e0b0459e44cb983e132c8ac409194aa) (ReplayFast.packedGroup 6 0x143c62d450b8a1631d42898a468a17142c2928a4a9d67070c1704eada28218048a981069bc31c146f04eab84ee131a01ac02f006a38b2123c24705c1360e6c18c7c9d2b41fc60a843b2a9934de783868286232f045e18311144d1d7685390bd2699101e2038d370eb9275e2138425017239724e4c9c91e36275a749c19102ed3a460dd81cb1afe41448a0499985360a74447c2fd0f660682284c509111e2664171831f0a1133861378ee684cb348c1328d131e5607647b249d99f163e1c3578f8e93af33844eb843113b13a0e05a8f009cef01442154e71861a28ba735d08318bd396e06f876c9c173c24705423f847e3e1a466c8cd05c1395e52884c11491395648c819d1972139c3a34e39935611045e94e29826a387e0b881a09beb2f544d5843f179137ae1fc8cea9bc3460c27292dd1409369621f89ba9b1f0c4c9cd43e7a0820f9c7594d858ca64b4217ec1a105fa2c425fac9c7193210e46384b45938e10fc64c4af59bea4412506c0c31cf928163829174901b2034293852515e920365068523140911d623a880c911f2d146244475ac5e11d42468bf488eb58bc23a90548ebb101c447875c9b07141c63a4d67a48a42f417048858226221425b480dabce203482c846f20d134de3ae850b0a4a29ca686ca7b0a1a29ca435d35b10d533666868cd8910b1ccc39d88849a6b1a1c12a810d0269337666e8f8890d707348a7886b0891348e7278fcd03b23d02689ce4f04ca38e2674c253247e1f3a11fcfb31ea23eac11f8f6080f33a0c03c8e7699bb33747e44cb79f0e3f0c1328f60982f1ccc39d873f11090c0e181825498234b3460e90dc97eb11dc8234b079f123b640af8e7c93df389c0ed8e8a9273070c088873d02651f0649981328c1b27bc306472d839a1124379872c8eef15ec2c2858710da4bf2396c1bb1afe07340e5914f0892006400d8d348cd7076c7e2439f86360ccc61942ff82de461a0c1cc1120963c5c23d8f0a81e3060c078804509a60ba6001916912190afe19a84ac851701fc17f42078bf20bec3bb876c830703c42ec90ef0bb60114365822d0aee25cc41086391a560afc26884bd03061144103915905150afe078804509a21b2c1ad85770bb243bc2ed89732c6208943e88821097a1144145cb070f522b745708ab915be2b143968ae8830724e407880450d96134c26884bd0bb233fc2ed845121de18cc11682bf05d218e46958613080225cc4f9818302020d2c33392c7073d060e1a685470cce0a2c96383f5030619aa174c0f1008a0afc2ed822d0d96134c26884bd0bb233fc22890ef095a089431c88210aee34ac30589731402305c4f98a8d2b1e39ec1e18f452a72421c03a82e92632396a15fccb701e208b402286cb0bb233fc2ed845121de1f040999049021a18e46958401057e0d2a3e0c7c1196e03c411680450d9643bc5fa47c1996e03c402284d3097a176467f85db21de199c42c87c0996f4924078822d008a1b2c26885d919fe176c87784ad044a18e404f860b1b56305e5008b6697eb208402286cb21de0d3439bc6391a5518268058da517ad03c607886090e6e57ac1544b79967a2de45a4855516f52dd647b822a8e6f18240788c170e6e04043b7911917e91cde3048c1702021a0439b80f1196e0f7ca348b74996f0fd43408caf16eb2dd48109005203e3f7472b8599005e01049b44c178e6e18245fdd18702f12ade7358e711d5a3ada39bc7370c1244cc0ba890f157603c455b8bf59c6a02da0cec191033a32e25afcd4f104528e626a80448adf15bc801430f861e305c51c460981e218241544a8f949a10dc522460981e2182455b8e3523e21dbc88c80b68ba701042d885d29317151c45349179336262c15d89888c1303c471a8a850c121cde07882a88c1303c455b8e350006245c7009133131e2b9c5748a0315b21d24304852903461cdc6b3924128b2399a48bc41501e22a3c5af92510a5e0aa4899830b122d2d7e0788a8f16b7000c5fa4b4f85822cea57fca3f2bb2330255bc0f1127123f647e8a84951f03c471a496f845a37fa48bca0315ce2b7c56e8ae91ae62b82486ce351a751d160898744912b3e8467f4859922e1c722b7cfb52231117e2dc8cfe857f0a44146833b0ed9062e5218b5b184503c62b780f10ad64944001818b057e117c42c941909d1216631c835b22660ce488a937710da468c9ae47cd9d7a13a2313cb29170226845bc8b571b062dda22fc56f01e2062c92880030d02117c1fb84e888bf117c2b780f10ad6062c15f868124a244cc0ba9141264650645af445f8ade03c42b5818b0d023954928845f1d7a32f406984eb26ae3d3a22fc0f10ada0afc091845f0ade062c56944e99872315c4db8c6118b2360c5e4445f86b60894899959d1d210afe2b780f10ad6494431c90ef267604cc42c82bf08be14c401e8955167e0f542c5889488bf0afc0c5863901e24cec50f9251230e3d3c96d856f1caa1b3c3e683f7a8d235d215fc639267603c42b6925125b621642b784bd0b92000c1fb921119560afc112913306722d3a1fbc63901e2494499d88590ad6189c099810d236e4b6c0c58a1f0ade32ac72a88f3169e1a3c2a5890d156d062e31c84e923e23a4c078856b09d214c48f892510ada0fdc09186390ade43bc069818a857f30e46308aff057e2fea0c5c22d0456117c214818a89d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb64001840d1fce0fb45b18d6f07220e4c2bf801504aa0fe4593440daaee35a416980c9015a072c1b782d9243e448411683df24963f9c206830107f224546f29566881b41dc00180bf19d22a1417195752c9e273c206414d841613e40a6415182a21c1e16c8d68886b3824803431780fe037c17c8f3882a308b409480031ad20b4c16f822306de054418b84351fce41943c091350a8a448460b840e886b000c89080a4862f05446b4836f04460b4c1168129086a0c5c3c0443582a235a41b7822305a608b4097800322423f9c21a83f919d20c5e2fa8cc682a335a41b7822305be1c1c340871f0de61f443838d6905be0dbc34082230e3e191c34185a90de61bc4169815100060c5a383cd6904460b4c116881f1ad20dbc11182df05a608b40948003017e1c1c8328781226a0324a35821d0b0a162c2fc8d3308220e1c20386a5095655e452b47079ad20dbc16f812f224241dc00180bf0e423f9c54488a307be1794abc9567081a593caba8707141e3a5c6704d37843242b23e4c07f05f21f245884555968e2d9c59d8b690aaa2daa60bc5a91a6d2cd626a8fc71657305c25d443596562ccc21a8b3490e30b4c8d191190c9e21c48994bdda9de28da552cbd71e6a2ed45e78aa7174a067c5524915922a29f23f6c7ed15092a967828bdc873f17941498f791ed60c841f6431d954a0e7c529831d145d25164a29118954b2a945b94fe58bca37dc3398b189fab000c05f8a0119d6295c15c951a8d571f7450086ab14453ece0638db097db3c6c0418c10976f000c7d94ba797da2b8a5bec0b714012d26136935e9633400480f900f1dea033c26c4aa99a0e37dc3ee8b62942f0d24115877f0eaf082c27c4619a54e3e2a18bcfe71a0e105430c831716f918665948aa9174e2edc0de88a0862f2c645bf8a1717022cf45a48b7b0c321d5c346831725d93aa618b9566844f13ac113414d829a0b824a7d0a7044243744a74ea39d463aa2660d21f221e33027d9d1211d2905460e6872d180d05361a482f3029a0544177935924b50c8619083109997250419680a4996f1b842bf8137021a044c088825505263dd46658f7b288a18dca5f8cb69f3346441a84f0984862cba77ec35f14e2037c7394b978dc22e5c0cf944525d21adc9334b978dc22e5c9744ee186de08aa75bc59b1f96167c7e6459b8b3616647e74ded9bda202a739c07f2115046e259811a99c333846914d699ad203226c8c5cd192135a6057822a860f0c1c69a4b9b840a3a2a5c3cfe71bae4e123c3cee70f0e3d92451d59711462e1c5cd43858e721c72071c38528d6038a665cf35033e40523bfc1510efd32de5818bedaab632425f2c147211a39cc79440e9832e03a47414b8384ca24525a0d0651fcd131e879829d098d23be59c8455168123ae5c18a17134223ac4778b490c362df25f0d575081a0804ab3400ba556002a5efccb70d0e3caa5bccf991db52ace32e92e095573adc6b44a7b924e08ba4c4c989155610dc5594a73964a11545994a5985b208d24ffcb7916ed24d6080854c922b2a0454b8a7f04e62a5218ac32d062a27fa27fc9150e6613fa289c699010914462378ee08393072449a405f8a26017c52c8a7b0a2229ca104c1a9041203124f0c1cd2b3e44e46c849d593aa27842198cca93ab10bc21e89d48a2f145c5f28bed0a462f7a28bc51717b614645f045178a2e14745f443e7a06e40bc23f8efc87c30f841f34e498cd63922781c07d1bf922ee135886d21090dae2ed836a8a2b48d428a440388e6100a240c4bd0901144e45d85129b9f12f47844d65866e456a0f8c0b303e117d619c93a8843b17d410e4d6181023592250c1b90941114e00c84529a9304ac9de4b6192e62d82082c2dd020920fe1ef883e9a870dd46a444f38e6613ca5fbcf032755145699d92708467145411947f389121fca044c73501112b565fb8ad49a1b01ec6a148799b9e21e202bc73f00ad018e6b080631a193eb6972962d143915c643d8570847f07fc11f4fab84d644048424fa78a422e3259bcfb5010928b618b8a8092db25b40be4321865a0c8418a8a2c941f2cdc507852116653e8682b838681c7095407182529ea3036c7a84f61a10e40127a8d1011b0a094279dd1f104690c3e1879526810b021415749a5811e2692543c08f150d2a8e103838693f73eb486e431b93f629f418d8aa2911f54f423184692362085c070462f8c5e02ec447421d843a51aa6d6c86d220204442ad426f8b0e1a74a53426b84de09ac6d68ed884d709ac1348eea84df3dac7be826f1dad25de0d58976928b1cec4a2413992aa04e279bc0df04a13cae7c3947f1dc5144ea69851284cb0994ab34a5b802a00ec52d4ca38872328a78dc7a7084e18ac1d94e399c722f52785c04d2b91339e60e909893eb08a4a66912693af10a43f089d693b7276c21f843319cd276e4fa843113b53c06239848b20613bbe78e907108fe418a766c25507f13b160b7804a9a8335047cf859b1f35356625484a71ab116c62d88ec49d9306442158d529d8b16748aa4ebb9d0610aa75bc35d04a13ad60138e832351399663c85cd18f537a63b081769a13005401b8eee998337a48694bbb8d1a2eea4b8c9712551144e66085131a1107f69aa81fc860f094432983069cbf399423d8e5e9cd739ac840843f0876270235ec7530d79142e2858a4318ae) (q (ReplayFast.packedGroup 6 0x2d3c7bc42278616133c1c9924b16ce2dc45b58a1516d235cc5b941b5897a00bc0ad84cf0152000c1f6806d00d6031c46d88cb036a08ac116812712921d1c6d885e5025a04c420691e1044e1eec25081830d022d4c6b7828922f62d8c784840e89434c6c250826b06223e2a113c00307da1794925856b2522089a206c4bd005e056c26780a900060fb4036806b018e236c46581b5045608b409389490e8e36c42f2812d026210343dd865503061a0414480df1ce6192c4a282588cab00bc11680c71b6201ac05488db00da056c0938949045610343dd88cb025a04c484f8b35094215fc58882aa881b000c1f685e5249615ac94889fb044f089c1f08b62836b2e3c5a58a8b16b22864aaf8b88815300bc11680c702b6049c098806d00d602a40da88cb1292103411191330ad648cc57a871708911036054802f000658f4036806b018e06d41168db1081a1eec7f3440d800600bc03585e502b608b40638db1015258f43ee84cf214e3964677924b0ad64a44477439f844e3af2054c02f045a031c0ad84cf0006179409381310152088c8998e1d06160e7c45b8871129247c432a89f915be2b84573840d14050e7e877839f02b602a42b58501005e04c4899822d024e031c1118e1d099e000c2f2806d00d612f4465894913f2333a1cfc02f026202a4899822d024e031c1118e1d15110c567328adc815300bc11680c7024e04c4036822b041613e44a48315055602a477e8944862b000c25e802f026201b403580c70456082c27c88cb02b6133c5b08b35062a08b409389490e8e36c4096839f1282492c2b582270e323af4339866692831eec801866691df089c75e8df6873f36ac1498291051a438c72d431595ba54cc7328a2c82b7000c0178131024e13541cf831507da12f409688a300da01ac87780c71196056c1118b67150a08b43c089490bca23bc4a08aa91f5a151c7e2494193162d0c79b807291df36c4036800307da04c409384d5073e228c2f2812d2636427c2bf891116863de20adc3ed0bca08ac4ad8b611d3a3bd4a8c894125d2056c0af815d29f223ba1cfc0c7261a06d40358949073e074460e85870b86218425d439fa61a06d48648a2101be2cbc6d74315a1de00bc1cf8223018e08b46d881311146000c2f2812d024e01b403584bd11961e0455f831526362aa44fc8ad49553000c2f291330e3210545544ad58cb2390218ac2230f02000c2f2831513f328043ee81d70b1d0c5600182230f02252409e85e515aa262c18a87dc93170a348f8953d13150c5679b83151e6a0fcc4fc8ae3284e2b9a56ac06d213e28042bf8911016d2afe017822d024e088c036806b018e232c3c08a89800619562f28add1cca1f721cfc02f018e04c4451806d00d612f4001822b041613e44658b61073e1964aae92e92a3225040d291bb15aa542c9c18d910d1a2afa1cfc02f045601b403580c7041613e44658b61045a36c426a812d0262000c54485870d364fc493b8655051a0e7a5b0d02518212a260018a88966b00bc036806b018e08ac10584f9119608b46d8812d0262000c98d909f0afe2a26488839f942e0e7a430c94910c128866d090c886370c6c28d8519144128b661e8bff148e54bc63d4a1da006096c14684671b563f9463c843118c927dea728fce92a3511c148494ba512447240fd567103d20b67f68ff708f63faa31acc110455128614882890b5235b218dcb9f0a4e287218ac31b062a28b44fb41e583ca30620a8cccb19d502665138b2717862f4c8dd8bcc805f12f40a88ff90192487c8908133015602b405780eb01324944269802f036e078ca35906512a216142be858b16c24c548658cab148631646308bc91752315462b8c5b0cc24984287844d105900be04c84d300061794017440d9ae62ba2017c0991ff205449288cc109a6032405780ad015604cc05f822b226615ac52a840d020625442c188db213e00ba206c0c901563fe40568cc1015e04cc887921f000602fc206802f07da2a145b88b2716ce0b1c330901e881b00ec98a84a10af603f471a82ab16fa2a1204cc1511ff204cc04c9317019202bc0559121221e000c2068bb72046103c7938612881b32fc04cc1511ff204cc06480af013251ac832857d21962eda04cc151013210345db80c9015e02ac890910f243e000c81186431c6a5612206cff909a2330406480af015a02ac0999121221e487c00180bf262a10344a58e3514ad103601d9315094215ec8e1863481332edc26a8499019202bc05680ab02a23fe40999121221e487c04c857b0b0a161c2c490cb262a408c20a93951669026600180bf013203f42068e35151132fe00185e4982f048c0db80d71bfe349c3c04b39840a38f2507c08107b1273e0dd8d7f25b6461c31a40719c923dda017d05300e250b40178d1680e33504500942d1a2e1f740388cf126ea445c35886071f9d245627a83da881b414c20648a390c6114426a481f954e2b745738ae3284e280a124c2c305722ce20edc00323e2092454d406382be018a038ca010fba50b40ed807080cb15ec03247d192be32d22eaccbf219101c63ee942d19e2166c03885d4881b1f74a168cf11bda4caa0a8c003025e08b40a89121099e134ca1480c91ad255dc16c82d30ad61f44206946b043a16142c585f91c651f463408f070d061c4c2bd894b1c6510366b482d306de) (ReplayFast.packedGroup 6 0xbc11581050dc20a1c2564105881a0544017822b23e215b42c680c70bde03ec08f800321de24fc4a480810a8e10441f781048b1b10340a68151005e04dc757810d0b1a0e5c98d857f05220a3412c8335045516360a8840d005e3abc985814d026e044c0868197031e01b4035800321de206c30b856d281e453437086770cb24db411582bf095a32e453087d10ce216346e7955c8b1b4ecc2c687308c2f3abc98581370226043430b87b726da1954326856d23e2230477b87ed19bd1ede43f828c8c2f2b7463d8bff0582185a206c151029a01b4035802f00061edc09b840d031e065c089811125220e5c98d857b0afe160c8b0830310364e742b68b968f6f054403680c70c0110360a88003029a01b4035802f026e063c0cb810d02260444877930b10361edc2b6940f229a1b849b68f3d045612b465c8a610fa2103400187d121de207c6e793b31d2a39442c683cc903f000c05f8ef714ad1f46326955c8f6f00bc09b81112616044c08680030eb315b455288c10eb227349b6944c8eb32b7460786168e63151c1e6854c8ce33bdc7204655826e3abc089930b20064db430b864d989a342a30bcadd175a0c547ec8bfe8aab0aac7219246831730e4630850b031501ce0398f35062a3dd477c948888174b0c110414d800605440a682dd059e0b64092867114d601b4035820b09f2102c3bf8b610c2e00bc05787070c9a4e64a9982b50fa20a0c2b686551182155481a461796ce291c63c8c7b17fe30f463a8c2718ca1edc3ac80f506ae1a3437586170e611f46017815100d601b4095814d024a19c4535820b09f20b3c3bf8b61015e1c1c205864d27320b748709291072e15ec2be857f0d4a354c208856d00060294460881f11c63ac2326c12510c21d1c2c3864d280105360a88671029a00bc057812514d6082c27c877f05ae2d8416f83491e6e15b409580031bd602947f3807f1d8e07ea0a6c151024a19c4535820b09f21dfc036813d015e00bc0018223029a0b84a9987d10ada22147f38eb10f9258f48d888c0910b28545938b71284e2db23e8c3151f1519c633882df045519c60a88125005e000c3388ee121de15b43bf87811fce1f4240fc54701aa3bbc78a8fc88e0f4fc42bd92e727e2448c2c2858710c22212338c151024a347a0a8c02f008a1c1c0a8465594062b74571954b18a619520a8c8ef005e000c6b4912101923fe490f82d305be15b411180ad0ce2072c46d830102a2559c40f8a03027e2b12477c36f1ad1236ea3593270f0123460898861255d07ce0c7835106920f3c33a86df036e25ac0f9881a9197179410786c50b4a425ca578f4a916f552c758484f8ff245cc18847d187da12c47df47bba7ca03949cc477d8b7a0eca191c8ff1a690c461888bdd064639c2339c3190b562162338d2371a6a036c2c5946b060d19568dc8ad08aab018c80b8199174d151604089150f6512865ff82bd1879101e2bd931482b70ebc1d68011274904162038df71f8902a600a8dc480c7280c52885cd149d00be01780c700c602a4268802f025a049c098806d00d612f4001822d11b636c4465894902b64c4c368820f1c6e0ef42508223095a48d42288911069e151453081051a8d151626984d1097a354c20785450ca91286017806311b602a4269806d00d6000c11592cd06e1056e017822d0152049c03188db1292134c098815b094212b42aa93b3082a341c5b14655882a341c20389fe8aab000c68c86db297633bc05244a1805e01b4035806311b6232c05484d309a204c4001822b09424b3405244a1a5ce58dc5b0415b805e08b405484d1024e018c46d894900da01ac4658db1026212f498d8393213e056c68c857b0afa227c9a08ec908220416280855480c700bc063802f045a36c405484d1025a049c0988003109e25243a38063044612b470e810526261b44107923508a224445008d9d081b2f3456e82b917fd0dc66a98321881e3a52082c0a900c612b4017822d024e088c70e884f06421f72031c02f045a02a4268812709a6213c4a4874700da01ac4658db1025a04c4001822b00c64c4c36886cb1c6e0ef49668d53020a0dc43dd4105820a09ac6754371a1c644540e0c8a7036b0fbc2098c5680c700bc05484d3109e0c84093822d129201b403588cb1b6204b40ad81b50a8e1eec0e090391d4e018c77f43218b9200bc11680a909a613440968127026201b40358003119625241908223095a387420683710a8e0d3c57a8faf08a212843388679082a37f474a44a19a32396c1464371805e01ac09880a909a61724111840d095a08b400183710e321f4420a8e9486e30dc42e48d190efa227ca5d8cef1fa9103600180bf26360fc468c922f297627e452b4321805e08b40548127129201b403588cb0b9236c4096813102b606d43dd83210512037c73988d0864308b4269812d026212f41138e1911a234340fd422784d602620dac02f045a36c4054812d0262000c0da951d09a604c41908fe72c7a45642eb840f2a5106d61168a1721c619dc14690c31cb5056e01780a909a61344096813100da01ac98d8393213e374c68c857b0afa15fc9a08ec90822151c308871d1222285a054c15b000600bc093813100da01ac063822d0152236c4658949036a088c899856b16ce133c3a383ed0bca04b409884bd044e060c38c868115ea09f48d18a8d16e2))) (q (ReplayFast.packedGroup 6 0x4a1401748e3926208c2036c06d0341235698891830dda1c6a468cdd30e35232e26692e28dab4ad410e838682d31b549a840c1831203040b448b192ba1b62447c9a516ed221601b813685d73ddc1758fc490ff0cd40ab4869a2e211d2205c1910292102a430c11f0e79213e4cc8302908f3bc47918f1f0dc24d7a288c84709121442423cf9508e63b6a41ed0f125f64aca40fd0ef0d9a21cc97a40ab8ab602aa40dc3f9033d1fb65888257003e16323e8c02504691f06652871a8f6f324422a8c448eff020c7f3475986e20e1a003cb15000e29f2398d2b51f411cae1158ee12bd51c1e1b1822a8d574b14913467184f6204a31ec1b7121618f232ac12301fe03e40db863d003201ec39e8c168c7b07ec0fc88f70ab5185e4e2808d14a1180e1408eaa83a74d3473b81d28b97317c4db843918a9171e5b7899f08822db22c9cc65087226ea2c8c015003601ba2c6c049017912a61d384b881d3064407444a185420732237ccc9140d114e4f88602881b17e496143718bf207e2190cbd3144e2f0ca318bd085331c0c63e427396da211c5aa423f8e5640a2111ca51188e32346ef8c9a83e718dc6db41f185320c0a0d8c29b0f920682056cba1198a181466140ab96220aca039cb2716e62cec1398b4680db12a4736406b8aba20f41c3402fa262357c38d4025845a01cc0178003004a083c71b85e5296202b40359313127606c411f80ab0bde209c0d08a7102ee0ef408691fd00da4b541a0834704b208ac14692cd0b4a455ca578579153618f47528c1480db00bc05680730006009449d806b036208fc05585ef02ee209c03685e5296207ca055c02f032e02ac0edc933026d06c6017800300e60094056893b1f6502b60018073004a00bc7fc80c9243e164405580ad28521f02082c16f074102b601780ab015a24cc91b40c79e0e425a039c1db00da01ac0178073023e03e408288b102de031c2f74073847e076c036806b005e000c434807325aa0d04063822b041613e449d8e111b6229c4413801f17da15b4973822326364db420681b103e258f40528a231a2e28049d684a108de2992111c6e1081a543c1cb407383b601ac017806d047e000c039839726364a442bf85830a7a24ec8398409018e36c453888271e360c0c5cb407383b601ac017806d10d208fc00180c700e6088c49d90731b6229c40d088271cce1c642b6940f021a37649b681d126822984aae87d119be207c42e93ad212a431c20782b927763f5459d42238b06164c27c8685041657ac115407383b6031c035802f00da21a411f8003064204dc370810d02260444039822326161d62039c13702221b841158293041613e4039881a8643076c036806b005e049c6d88fa512762fac45388d4847f076c0178125018e0684877893a83bf3acc11541db805e03247fc80ab015a076c87787c083b700bc06480ab243e02b44778c4a831708ac16981cc820b05d45ca8e1e815f15ec4e7402f845a062c05781df00da01ac017820b09f2076c2f781050006179410788d1077a4b3471b856d26260dc20edc18b020a077c01780af041613e400185e5041e23441de92cd1cda15b4989806d00d6576c8fe81db103608fc2d294af0442020c190423fa59a4384aae41db820a077c01780030bca576c0c580af041613e410788d1077a4b342b68125283a42ec3698a6b06061dfc1a48dea83170414017800303be01ac0369313246a083c01285e50ada062c11f811f045612b40638e1d11a225240d086011036076c2a380811a0e105478d8c14847f04140ef818b005e04dc08983bd00060094036890b021a065c91a85e508a215b471b820f262601ac11584ad03e647c415f81f704b21cc41468d07082a16946fe8c1483e70ef41078e6d0bca4c4c465926321c22984aae418b820a000c0c541df805e01140828003283a35a20c5d41d0455054663b8bad17fe077c61e414d8e561aea082c02f02a201ac036814d020a082c05784f91036062c98d81f3023e17bc3e1807f08521b84001856d047d07ce08280af02a201ac036802f029a082c27c881b03164a44111931b0dc20e5c2bf801f000604dc089811117da07cc148824b1b0e114c2048569047f1aac05241f3805e000c2b68cb6831705440358105015e01b4017814d041613e440d81f30446163408f85ef12921dfc03f9533031615b43708677050e1cc406a8f88831700bc0a8858d023e0414057806b00da053410584f910361f0c21487070bde01fc3bf894901d607cc111825b031623c444792e30b8e0a1c13f856d118208fa2e3c02f000615b4aae95851fc22c2a0c5d00319ea103c0c5458d820a07cc111815100d602bc036802f029a082c27c881b003e000c09b8eaf02262fb4973840d0ada503c8a686e10cee4db40f8963d1fb625543988d81082a0f520f8c20b09f2171c0f89156881b400c206936d0c9a0c547bc440da006096c14687b7143a119c18a83df163107ce0a8806b020a02bc036802f029a082c27c881b0006180409b818f022604445f68223081a15b48a686e12b0a3cf40f9884f0b96175a206c02f026e0444089801f00060a4c039936d0ada1f42039c1370222044c00f807304a221fc0f683150fba2d9a082c15100da00bc206858d023e03ec0829291072e15ec2c19233126e24fc4a485ef010201fc20881db2bf904162c6840d029a) (q (ReplayFast.packedGroup 6 0x46da2d0c5a10c1902fe05f89968c1716a493a435b86b6182a1e6c01907991cfe39f915096eb1bc47094b4baa82397a17ec65305f91dde2c48776958316e456042078e6a081a42cc31910b119ae3358f7691c316944704b41887e10cc6364b1ba2d2188c50f44cd899a4aaa589c6f12a012bfe5e98bcb19d610dc8224af5914a07e24b6c31912d92a1e58d8aa692eb25d450a8a871309269e1ed8f0307a91d2e3a8874b193523b64768f6a93472d04207487f868221fa4acc4b7096a17041d8431b942a0c6c7d38b9080bf1404208805e8ea725643a9875518852566649875b188d230e57f8cd8875718ac21283a7075616e446184291e1a08ba4abc2f10521206646f8eee89872f5c1608bbc8887169c8d3439d8b5e200c3b18819073a173c2618442929f0134037491b807201ba3efc61308b601123d8c22505a64c2a3cec191211a3c6a37dc3b308551b6602d8cda8d5b06440bc465b82fe2852029d0a721ba014c4a74655844a2bd2172c2e51fa5046608c82aa88f711ec7b0901a88f71954806847b1ffd195684384771ff501ce0398b70880349ac8f984008a2308d4115862504410dae116855886bb1ab44ab8b9e864732c46548c3518121f7c65343098a225132063c4ad04690036012835d029200340638323061204d42ad813700960b7c36687d121de34ac3118625017b431405e43098646003406390ef061204ec53380c7001a0c24210813a8613003432d80c70caa576c0a481252bf2498c1b58db906110dae00680c70caa049436c833724c60c8c01290ef046a41841b546d9824a582232dc655018e0cec16e82908cab031c96a8323018e003436981370276576c0cb85a502920d7401290ef1e7a1e3470c8dd90d0a1bec723820f218a18940fc4323801a0c8ca07863b018e220c3e84323801a052419181250ab6195432d86d906120c1436ac2131dc1196e32a80c7064604942ad814906ba1b240bb865b06121084877906a8cb701ec36a4655801a43bc32a858b0afe192c926442f9626196c4d3842f1345196e219843d170919560638323004a0034aed82dd0b220952191c2dd001a031caed865506461e3232ac00d018e04d4086810f246e0b7c16e95db029219540c6865b06121cd46ec81d121b5196e21082df0456085431d465585be009411a800d0f39108616f87d0818f03e407f80c705be04845ba855a877701ec10e837108b5031e07f80f9001a05241ae90ef0a8600643d88861018e114434c92350dbd031e1ae81490f6217bc210800d01f203fc2a190891aca43bc741801910c219548ae81010cb60eecafc9631018d0eee1dd93df0c96193c36e47b1801a011232dc6e1229a45241dd465586ba052400680f901fe150c210807b0f6201122a1d0ef0ab22562210c10101f200340a490ef02ea12b42a18421060208c40ba80ff020203e40a4835d21de23dc0f68de912b108c60128230860305247a883008a8703fc07c800d02920d7401290ef08a2423c538805511ee3a0c7079235229a4b42210c421060a424432d4421ac624532006c65509a60094877800d01f205241ae8dff01fe3a0c95f400d8caa1344269814906ba246c5a5800d16b210843c685430dfa1a3c72883d32c864b344028e1b00ae1b6a210c65509a62d645a58b7d1712150c37e84d1001a1a3c22b92cd123605241ae8421171e0b5c08892db1aba1842210d0ef0afe192c2ae8e05084211725c7c35d0caa134c5ac8b4b16fa2e242a186fd09a200343478cbd29ae115c48d90ef060609542108015100a386c1c985ab1c092e260a4833f02ed2df65ac865509a2134c0a4835d16fa150c3798cb896fb2d2c268814906ba45843158587214e11442698655001a1bf468088051c360c0c19d829096b305240bc400d82920d74233878d001a24dc23291710dfa47a4912858722c232f2006c46706ba00342a184e3061210a45a7916100021614a358f1a969f109410e8426969719542698b19804a4afa48dc025163243bc39b82348cab195419b90ef0fa20aa439bc6cb0e6d19568eb814906ba43bc07c80ff1bfe3a0c5a785370caa2d3c2a084d101fe05241ae8dff01f223dc8778e831236040409795ff1ea211445a580fc8cab4eec32a857d21952d3e26880ff02920d746ff80f911ee43bc741915b123705d4208807d20ca246c1ee84150afa4c525a5cdd923952d0e862858c966b075c799452d8a5a3db2597c2df004a11448e1890f009a1454917864b0b22095a58cc2df2c31064e0c781931c392c561b7804495ab409c797484f8aba213a55fc6371ef12aa61358bd6848b091413744a18e6611242504aa5853a2aaa24fc4bf089a140c24f91c095374534a078ef29513065c4424a6b9376315c2198c6494c326ec62b843d18ed074e85392cd03a5295e2b688c08ae3430413685710ff51fce12f80cd0fe528b62f291a701e128760128c0a943347447a981fa942f169c2f149ff8d321b6a4f8c025045d01be012806e83e7030c0f949cd810236c24d2c0552b0126662d286d1128211124c5cf29003e1e3a48ec387100a4a1448e495590c61f847114949926253721c2c721070a387a4a2c0f927d5250638986e9222124fe5e281d101e103160d480c49277452c4604937a1de005400d9072922b1bcca1b42c587220e4c2bd82c491ff169c42148ef8b0a15f49428d9e805f) (ReplayFast.packedGroup 6 0x234527424d96ce2da46f38b6a818f0094063961f0db5031e012961f018d089e00990a8818f08b401286df018e43bc33a866f126227c2063ccb5018d07060e082d70d32089c36d86752386192c87784510dbe1344853835f053612b41154227845a43bc0e0829b08a21a642dd82d501ee13240f341c1844e470c12681c12772005400d801f053612b47f78237022211448778dd91c3207ec34f84df1f1a554c5a38a1516aa1aac5b942d5853609de25687d0844f0b5c34c86db045a070414d84ad049a09dc22891c305ae009487782d5097a0f8c8cb822b1ca624e411343e3845a164412b8741089e083a16ac2d70d321b72126c24d05ae1a6436d8451053612b434c802521de465c16a424da38609340e083e30d09103601b881287c70f8c2be857b03820a6c256800d0ff209dc8e1869921de184487982fb1e4a3f9c20643e3853612b4228821904550b566958234853708b40e0811108a2470c16b82d50c9650d414d83e314e2085c27a90e70c8513d68e1886d165d0f8e8e1864b038213d436882d70d3200940068771190208d214dc2d70d321b7c11681c123860b543259435004a43bc1f1829b21f6036c862855887c7470c16a864b03820f8c27ac34b0692095c4368719126d0f8e34c82d508a216ec8e1864b004a43bc2d2859507c608d216ac2d505ae27fa250c00d06950b5622881c10222470c16b8699004a0b5406d84a10776086411744a1845a477c72942d583820a6e22885bb0222470c16b85150d3e086417e86108383044422891c305ae0094121829b095a231c13e827b08ce227c8e592d70a2a1a7c6e88f0b218a08642a7861110fe13d427681c085370b540888ccd05361f4422882d51c961b4487788f10cf228c2206c31b1f110b56116869905ae1f44319829b2386090c3b388f11e42096c228802521de4cb408181010db61b748e589290bb6257498b84bd1bfe249c26485f70f66142475189730bf2151c7f3841311d50a6e11691c304fa1a643b38f2108a20b5c01290ef046a1b6c41088a904560d3485392cd14364c4c3fe92be84ef470c16b86991e42134c48186dd1b6a093484b41c9820258220dbc5c3039106c611687de816708b41158213036e00940908235034202cc22d8a67081902ce11680250456084c0908211025e04ac13b81b105c223348d887330d3a0a6c059855b1c52456438f841107de189c940883904090a6e11691fb1a9102ce17091b1025e15b40128d572b3a169405993a90ff23e1c4ee8ce5141a2ce213bc22d06de0a0436a82771ad604147108a7084ef08b4140836f103e1f420d8c22d01b609dc55281b105aa1284551845b1ca62ccc14d913a85ab06c410a82d4966708b413b845b1ca61bcc116827701b62a9447c8e53098e01aa0d8c27701b62a940d88b3290733af42078cae836308b414d81b1114a084c5f543bb845a18e441c42d5845a09dc0db822b07760b540128f3714ce08ba599c68711f218e42ee40b3845a07ec0fb92c301660e82598c483047926ce0d181a5004a26ca26fc22d09bd2cb6948940286f704441bd4539965a2ccc28d8503142a14e459849e580722872244c9e519f6110467b4487890e12247754c098b162e749bb47fd8bb2009486281112c661ff42074bffa59a08aa5a7d2cd20ca2d3a5f9c623259a446a3fec5db0ff91d6638189c6894308b40438211003212843ac4a1f845a287a5c8c48d1dd52bd62d38a3a93cf0094857488f804a3802199c22d0422474c0c98642840b3a3c7c782051f9d09a61168af484bb09741348ed48467009492594b10ad6140429782330666223c6278cfd13ce33cc3aa8b90911f0ccc119856b0a5e140401289bb187a31d43a781411af22d9a3c8c62315825792199c53d148d08ce29e8a47111e08942b5852f0a0252c4925802518fa2eb44dd8c7b18ea2d9c0d1874902820ccc046955904661e44a3487db12a649646134b91828235e45c84593804a164a447c789249614f463e8a4718f235f463a8bf316cd1e2601289ba8c2f0fe45e643ed80761052031c3ed00c6023447e87890c2d0246048888f14292fb63cb883097d708b410e8758900f126c403439988120e622cec59d253127a665989e908663342403c807265129062dd8a4097bb09eca1a420184023e72565ce83084d24ae0208cad0d5e45ac495498d931a000c565492b83b224aa5e2c4e301a52f0ea5a863a977b307411585111822532a46fcb61045522ce459918c9033206446f849108f2419a072c0251816039430e4bb7834a4e025d4ccf91b7e1204247907082c305840ae8eca974f37cc245848520752e7e012856d257d2e5e098856c8f1317344e1478389324d82030c0c300561dec3c1878900c1106620c85eb1a850a7e14f914e84033d241008f7e8f7f2ba45628adb0f7e280a5cad4b706b524161f990a5120a080ca724b399c4e2ce47264723ab720aca168c2d12c390536391814c971f161c47881d0971300e44a74b85872e15ec9a143999b2e0e6400980151e990f6603e8e8307b10f3649687dc804300841e6473f8e761cfa47cc8f91c49064e0c88192929306dc4a447bb899e1eea39cc1011b590bf639c82fc954b1cec5524945821a251234fc0511bf512a634f84a881131ce40444977835a00944bb4b7d8b4a391a1afc35f1ec5265e17a93a6810b5264042460d9a5e)))) (q (q (ReplayFast.packedGroup 6 0xbf41574279ab3a4ddc18c84450b4a4a0413c8940833701cc29982b50c560ef443183d70336136a315c025218a18ac0258c4b0a660094117863909b60f5c2c882b504560cdc1a086e92346066a315c0250a660644117863912f5136e012862b07ae08ac26d83370b1e43140fa44db856a08ac1a084da87af0f5ca0c462b856a264a299c2b513260f5c15a8405056a08ac19b834107ee07d44fc84db96520ae41638b3d1a362e021fbc02521890f9e0fb8b950eda16142c5811126f10f5e0128d9326665724039857d0092012c846842716310c8e1f48a1e84633b6478083e683172e9c76c41838766107c342414385521f42039c3d7046215b40c181310a7a01cc1eb84cf09a64844012818b064613a42b588832266316c62f8c5718b2318c5b18c23109a1404185844d0e96050c4f143238a7a15b40c192912422134c0c5868107ed060e039856d09a617941eb8183046314cca3c41838ada133c03983d703061c14924802509b63a4a0c1c56d2422134c0c1868103172aec03987d0830714f4908856d09a6133c1eb807303060564012885d03162aec11a418b9a8251a4118906d16ba417a0c1c3930f420054232885d1f7101ce03982a9263a14f42b684d30306062c267863913e6484427a933707ae00946ce8a6a80e74c740c1856d09a614f4039818b8c4657948b4842b2b3a307a039c56d2422134c55d8681044a4c741eb84cf0a7a0094877862b0cca18e40c5832300e616445968465128501ce2b683d7044a2aec90884d3099e4c74315866503160c8ca5b86390f3a3b847f380728f3b38d4543418b8c42113c0c589ce8ccb089431d959d26ee1bfc1c38d210d4a243c91983228c570f5c4414323804a243c5a18870830715b426792110f3a14cc3328183146220e4315863b0ada14f4267879d242214cc853866513f627c2118d4691dd5060e2b6879d099e429c299853d242219944fd83d709a600940c88149165e013c0c18d4f17ca10742be890f1aae4dca0c1c3d7031e15b43ce84cf242214cc0a48b2f009e04cc15a853d00220e4c853866513f6064460b84d310463af4118890f2c962aeca0e8df703060c8a332ccb7075a19940a491388f3b15b4267853d0f3a24cc8e295dd07260e440c88147029600442be83db1e351e761eb856d099e14f43e6804f26824b9c2c2879d02f124ce1eb856d099e134c908853d02fe05e4a3c8d0703221c1462b9391114d1f365fd83d78ada04bc1eb816f226600940b8853d268e040426784d31a0e13a21ebc53d0ada4d1c07f80f9025e040426784d3004a43bc4b78e830ad614cc0ba913307ae24cc03e87cc87af00641eb87cc997f099c83a9445181e566a65cceeb08e63eea0edc45b2b3902d68778197009202d40ed4cb780020eba202c4050a5932d634986dc910b044c26f8885221510b608984b52c4a10b2659c04f1d752f6e50f863a88c3009c2308d8086470c8c5ed4cb180aa20821bec75506fa2eda656d15908212f8e3908be30e35329e65388191e2a3baa655ce6904063b4a654c0111e35329e40c8eef1dd611dc7894c6598ca39ea58dc3df02622c6c948852d8a5a3e6a58dc131080b2c6c632840519033f2c0eb8f3e98cb3a2c0eb8e7496373dec2028e7a845b08b458d40e5845a039214fc22d053d31561168dbc913b08b444e4a5d845a29722a1c22d0a851006116840098a708b476249cd845a2732452c22d11492476116891c928308b44a04c4f845a347a055c22d015526661168998953708b454d421b845a086a40fc22d103d1fb611687ec934b08b44d2498b845a262a398c22d0e6127d611689f48efb08b43be484f845a213a46dc22d11b504161168104862f08b418b47c9845a1f2204ec22d013901ae116806a989b08b469b4c35845a3cda071c22d01c503f611680fc97cb08b45f2462f845a18ba4f0c22d13c130661168d58982f08b472a4a05845a281260ac22d1d312fae1168de0972308b470f4b7d845a3ab25bac22d1cb51836116860c967308b47294745845a1d124f9c22d13e52256116889493d708b44f54b33845a38aa103c22d040d182e116860a8c8708b43214b2f845a3eba588c22d217d2a961168b7c954708b48db4a93845a2c42518c22d1e9d286e1168a9291c308b447049ff845a427249cc22d1e51037e11680de926f08b47d24903845a39b22fbc22d0bed23ae1168f5691a708b47794873845a21ca466c22d1c3917c611685f0918f08b4469486d845a445241cc22d22c1027e116809e904f08b46d84821845a42d2402c22d1cc11ff6116914e8fbf08b46e34055845a01523e7c22d16e9000611680008b7b08b42de47b3845a20823d2c22d10091e3e11687ce8f1708b43d24781845a1e3a3b8c22d0f15184e116861288bb08b422e476d845a1e023b0c22d0ed91d1e1168e0c8e8308b43b04705845a1d1a374c22d0e811aae11687048d3b08b43744665845a199230ec22d0c39180611686008d0b08b441345ef845a17ba2bcc22d0af115de11685768abb08b42ae40e1845a0382025c22d0095132611684c888b708b422d43e9845a0fa21d0c22d0741035e11680d6870f08b41c341a1845a068233cc2192595189e1168e6e80db08b40364559845a1bc42bc44f5a6ee111213fc27f1025123e01290fe87c7123c5c8435f8cc23baa14dc29b16dd0b560cb94fe8537) (q (ReplayFast.packedGroup 6 0x4374a6549e3a592325a4f0cd4f0341273e4bb89b514792736115893193f6084460841b9a1de24c40dc49c9a59a27c24c5c5911a9525eea58930683e700ac2cc81f28ed33e5c7ca8f911ebe1da4798496d8bc225ae89c857892cf184c299494d99563ba24a4cc3b086626c24a0c34d1fcd24e61288d8504a924ae1c382f10dd118ae12d862b04d5148ea498b0d0a462bf2162c2c512561e847dc42c5894a0b12495c39107261e8499b92910af600441d984a51d0a39147db83ff018618dc62f8003136d22d612d903e86bb0d7445a8b8c80bf4eec02f4357834609c20fed2cd03f90d562db857686a70d5c1a9835517dd249e3fe814b13c1241e268917083d3435c48381e8914f0ccc1088992908f01142d286d114591036206854c8903229c4238480923b4924481d31701e11f3636487cd0cde19d4498449d839a1ff4a05849c91df1b142fb85a2917b38ec92e8e2c802f361c00b4847a64a129400d8aa2822b18e48778d2b0f1e04541dd40f5a51603d2277c4ef131520668538bf28f5b03dc30941f183ae3d0202bc42900a6020c398915905e6015a086c895009a20fc09b91fd22f604342c381f123e2254454d8b5283e3225409b8197107e44ac8bd8587120616fc2e191fd044a01740dd83030dbe01943d6819f03e229a465f47ad8dbe019483a8bd7108e2eec89988bd10322ee45f38aad05821eb245ec86d117a151a44ac04d006e01ba40dc1011aca1dda0f8c4bd107e4c2c8bd8587042e47f4895889505b20dbc0f8881a912b240c25e883f026e04344a8819f060632e465f483f822234c2403c5af100d20ee0ec892a81bb009487781132216452c09b804f218a03723cec6db1ba61a6424e4729a6361b8235ac623107519ee77184931f8516f6a4584b7032e208a27cd0ef1d6910be1c38973127110368f5854687df0a3419d8760854f15ac26a4253a71a04c400186d10b4a04b467f93770b2213d431085b700ca34fc44a855f04b20a22126c011212506e64a6858c836b1c540da824d0c2220fc32586750372249c498822b295e36ea126c1b50cea1c6438a864b04fa095400a909f265e006c41f90f127ea4abc3be833905da20f484881c7004a15a41268dcf16ce33c435a8e0913763b04523424d803e0fec511824d27d2104c3ce424d804a201421741b5907e09f438c864b037209349978255107a0cfc19c801f036a1a0c47785a907f613e492f8948836b09f4325868304fa09343258255003e1c6441e90f1212215f42d48dcf23ea06d2126c83f0c9609f4a1a87190b7a094c3e6829d054e19ec23390b307de01140a2840d049a15a4460424d88ce15f427c8a1516ce2c9c076824c89f3288c17691d1152510be2c8813a87df313c02242538b7a00941298145107e192c13e94350e32119c85983ef05da0ce4217823487df192c12b801f09f2104c1f78c23136e31645218bc918b61ca462b442f8c46295c2b48415144610ba2dec0250d461f3441f92ab04fa42f48a387190c96039c2349213083a1c54ad685bd2996510c4b38510907f009441f48e392de209c01e483f828a20fc13e864b11c64cb412b8349002a006c037890e91c70ce444a8fd6907f0094471883e8f3b28545ab8b7b16522ddc3ce80ee907f192c13e94350e32095400f90f104a6250441f8715037225ac48e83810b9525ae13e932f067225ac312822a92d71c644a0856b139125266c58a1516ae2dec59480ef16ed250e2558b109283250438c856a928309f438a81b91cd6188c1c0891c91c7094c38c84148cf7192c13e868284a709f438c864b037216a4471825704a6578400a801f0d06426c33d841091c7238c00a925491c7192c13e82550b521c540dc88e3124e18ec3088a1e91c7192c19c85a90372238c38c864b04fa09542d48715037218444778eb892672a3c4bc49158b4a15e42f048d38892441233dc7150c22257c65044f98c9606e49f4917d0b522532200c21303e905160a2833f265a192c1a3871904ae005400d81b920e5051632584010cf613e412b8145265a05da27cc14922ba100433d857d23a229c479e4401838e4aec7498dc90ab6071c325840109f21a0c0dc89270e260e1c9a892bb10ce4b7c12c921111463aba433c2a50b86074400d876089f32454996817e8803071c9a8907a838f19bc33a81c7080213e2427d0ef124d13e60e383450e2a13e43e6463d80024c0a27cc67706461dbc3e844018e56082e10584f91261071e006884f0cee19d433795eb038e18f40bf87131d260c6401281772092582454981470d8e2474157894908da14420e3c84f063219bc33a8867004a03fc0e38713070e24c453d41c7abd60c6438f840112da05f437792c3038e08aa433c84f063219d4399873b0d8e25ac935817101f203fc2a19411109a2e4242fc8610455213e36486d314ee031a426c121023e048c022479982421cf207ac0f50f3120e607a885e8f9b1c541c34539969a14e231ecdc90e32461215bc8a50c79092650987cd0382092454182b714fd087e10f864280ab01540e847cd94fa2c9450982bd03822c823cecb57056e2cf2240c48119f22ea41f18f1c8e0b374c46940a59aee000c0524329865223d2332c36f095918ae42783f88b47169434e85948ae701cc8a045338af2178a036c4e700d9136e2d193b523021fdc2b9886680fb01f44e643d78e66) (ReplayFast.packedGroup 6 0x7c44e5c1d7092614b2152caab054a24aa4d4c26104da3b524cbc3c513ad07c67be81f11f99075e76b8ee703ae3b424c0ceeb1ed2097c133467d803a469a2b0c4651b5514763d2867c88772afc7bd4381804a10ec2b08b190a0243bc73586230a3a1bc495083d10e361a741c085950ab218ea28ec51d087a318c28c8c568a3b260428e89c69303274c28c89ca8a0b4d0485380f0887710ec62d850318ad10ee21e843b0a0a26fc0018c8a920b583450048e186de3a6a462c36f079739ec1e58e8e90d31cb424e478da8a626a404989808f173da49568eea815b02b45c047759e3218dc78b47698de2376a3a0c21503f61bbc1c346c597da1252314ca752c0611fc49245738bea4a0c38e45578f1a000c0a293a8884719742114391a862489a057d347015e0e4228fd291266e48b431d862107262b6400891051c69132e09d93130dc1126e1b7877488af169c31c89668047008c95a44518e660c8caf941698b5205a2217c51f1a1e33621f9ce8f1b9a1f121e5c2611cf10abe39990e7055e09ec59c43bd8bea42442ab41fda99e2df2034ceed1ee9007603486cb004a134c86293130aee0ef4012859100d213442ed8d63154643bc39b85d926821b5c36586d1003a4314989863317e63f8c0fe879108a200a4217876107be0a340e49489120a27dc1f98a9d184107266ce8bcc80d3009486285912626176c03486cd05be358c2bb94b103920ef681192be83931b345ff81c9077a1e2c92241c9ac52208a034c025003a48c42c885db0bb243bc0e091fd1ac652c403481c90a221c449a0842b154a32d46bb91710935072601285db1ac652c498985d921de238454a80a3297617ec7408a8e80d3176c6b18025038201a400e92310b2217648778c09039223844cb87610519072601294b10bb6358c0e091fd003a164498985d921de14443888951268223bc2078a8e80d301a4012801d2c0e4c4c2ed85d91ac6264c26594b1118901a601284ad003a48c40e091fd0a210076095812d003a00942c880370392176c87780a300de013403482bf0c5101a60128591218a04ac0968037181601bc025811f00d20f2c00e85db21de028c0e48101196a45c40ab845729624afa0e4c12b025a007465a802507964c4c01b806f0092302c08f80690b221d042b9886914c1007601b806f009604b409585db0bb21b143b4858b13fe17dc2648b1f003a314c0e48e188ed3176487785b18c72168a1e5c03700de009402590c52626176487785b107961b1447785f70c46338a1e5c3cb025600dc03785b1009a1144024812d0bb643bc05185fb1fb6264a1e5c3cb004a164401b806f18a6041a24dca2319e2280469d8aff0572299424d8c00879700942c890c5025600dc037804b0b620134024812d21de04045ce85fb0796055c15f85108b634c4c20740338ed200cc74585b11ce9120e241829888b318fc238849b08b1160e8778aca8923345421543ab8172107c1d583b2884b00a483b853f15762af45948df12636160c1c98409213e4c4c2bd8d19165a12442124b2d957a41dc29f8abb165237c4989931b1a3218ec5a145838a7e2aec83b8b291be24c6c55e8029072e4c4c948857b0afa160c68c8dd30f822cb4208863b167a0f145a1c4d30bad2cf61cb858309a603542eb9073003632ca596ce8900623b92594c4bd157a14fc55d90770e5214fc55d931320ed2c960128fe2957b2af4210420b804a082c6814b218b52192c4274abda0ee14fc55d8abd262600a409892552be92af683b853f17322aee73f80311db5167668b87dd19e227e42d7859c9553325422a8c4886fb1a243b785c906f9183630692a2847748ac11d4aa18352108a040d2ff0102068254ac387229a238436e49d593aa3272547ce6b2bca4afa543c6250c4651424d0cb7f00062682541c0150f01108e3a784232c01282e5508ac30cc62af24cdc7e12b3e10aa32dc0eb0a02057c32d4739800634e22ebc025260d0c6665e8fe685f3335c04241e78522079a118c4391a09079e6fc86e11551062e1e39032801700940f385d70072427c2bf931b026201bc30e804900160a3c167889d05f250f41188fe716cd002e4f281e702620c642eb931b1336062c50583f900161ce2505c72117d23e3c7c487031f19266e01c89e503ce04c409283190bae4c6c07284b504622f3439cca571e550c664f285d72636079c16e82d70072427c2bf859104aa0fe41c983190e72102456594b115fd1ce60f38039213e0b5c2eb931b05ba15fc2c8825507f20b74098818b1799079e7c68039213e15ec39c931326361b84248839303ce1024989931b1a32175c148826b1b8610945e54491970a49149a041e78bae3b6498d826b05224c4c39c8dd30072427c2be857b03ce3e3c7c4870309222fa239cd31b2626175c148826b17ae1ce410286670d623e2a39cc29104d62c9a2ebd31b26261ce4012812d025637e4370812b1e16175c505899b152a023473e4739a63600e484f857f262601bc024812b025a040439c8df90dc2381a17ec2fd0aed29fe76c8f6b04be3d7253ecf8b17363f2a2e3c0250b8d037608980dd097129ee3688cff09ea156432446518b72129499283ad003645c42bf865126ee34543094a778da24cdc67f85b90b6e2d4c925927694d316e4a0444db8d62136a51ec0251bc627c2516c11127e9284e090826893f7))) (q (ReplayFast.packedGroup 6 0x24603980a1044a000c89980bd249614c438c8717068603d40be81f118ca02442b6812d2522272a0bec003003a15dc2b684cf024e16449bb811b26b902f603980a1044a44cc1a780bd0a5e05f498992350c7200742b689eb025a0a344808d9d2832315a0bec00300e602f429780a10c7619e47008c64817b01cc899834f02fa02f40c7c18f014215b4096854b0c7645a430f96332986103c98d83970afe24420bec07322660d3c05093130ada04b4129854b051a54f46ce8232817b02840258225000615b48b480bd104d028603980a081eb286c46940af889a03fa050d133162a134c05080af249635f407a80f102fa38d42d39377262e424c69f84f5002a2544ad586cf1ef9042e5b98b6916e22d9c6b98b6a81eb44cc0ef833514361952057c0a122662c5426984cf044a000c05780f120fa077c1a1888f01ea17249bb8bf30a2a469c27a917507e629aa07ad1330616000c58a84d3044a028405780f103be0d0c19a888f01ea0ccc82940f5942a2dcc5b8899f16ce2d1c29387490cba0d5a057c0af266e38d2050d133044a07f41a183350142243c08180fb04f642dc8d186a120fa24a48c58a850f7e2a62050c22522662c5426981fd066a0d0c57384cf097a000c319830b043a08bc50180a1132a2eb45808ac70fc62bb2050c975101a079432e899d153e2b0c5828acf03460d64050810b027e03d2117d133162a12f426781fd066a35f42b5850111ad07964ba880d045e261c4ce81e5131908be57481a30e9209c4562421d800628544c28a8b152e2a0454681a30a4e1d2432e8d7d12ea09c20fec22522662c540ef80f103fa243c2698ae7154e280c55c82bb1dae03b456e41fd8006027498b916903f9077e899822510d2243c08891411cba0abc469417d81e238d42d3845702df008c3d4416582ca05bc012921121e905be93f852282cb05942928adc82cb059493f8a0882cb0f7c3a141018a42186c0468ece81ff1b140b240fd80e6310a07cc349154a0d42059cd190c750256ace91a70add016e003834702fd00ce2ad8c34800f03e407f884d000e00cc2ad88f72c3208aa019c05b000e213408080f901fe009404a81a111ee02cc1a580fd045e00cc30e93c501e100ce01980b302ea213407c80ff012a068447b876d02de0404676805b06960094117830b120a001c07e811b255a01cc0b8817d17ae077c16084c3177e14645dc41df959241e455a417d804a1b6c30e891c82e30f2c8528261221100ce080805b01660d2c42680f901fe02540d088f70eda0c2c0b78905000e03f408d80330d0205f40b890a515ce0ae4607945f182505f639d8733016605d442680f901fe02540d088f70eda05bc0808ced00b6001c03994df0a2e183427e417185760b1c50590a480671cec39980b302ea213407c80ff012a068447b876d02de0404676805b06960094117830b120a001c07e811b255a43bc74180730d4e1c4431e8a052546537c532817d0d8e0c8c92a817113f245fc291803282fb0f2c852826108ee18fc7a188e71ecd05c6353873b0e660c8c92a89f90a4616720b7c10101f2213400380b301fe02540d088f700b60d2c07e8025045e187454280f1262e38d208dd2b1223102ce42680f901fe02540d088f7000e264a04ac00702de44cc0a5816f02e2016c003810100e63fbc04a824906ba3fc204ac14b02de05c402d8007109a040407c80ff00e63f9c15b858b1c3222d4a6f8f8880b7001c426810101f203fc039802521de57ac115823511ee1cf4312833f03422e4400c8e1502de052c390871f11aa49ac0e38a1f07ae1d042888fe7009a0b9c3b5853900e1001e05982d3000e016c0a483bc80b702cc1b7800722060b7c097884d020203e407f807300b62e4446a926b2856452c15b8fe716d22dac5a38b6d16e2251c5b3405b81660dbc00380f901fe01cc877807b1d0606440be8fe70129001e05982d305be0dbc095884d020203e407f80eb0d02016c0c888f70ffa041449c8fe7060256ac3c58f8f1d1e001c6898f5911563f3a003cb23000e0b92082c191043a2aac46d405b81660b7c080868105a60dbc097884d01f201cc1d0855b1722052c956805b1bae249c7f3821906ba56ac3c08cdd20e212cc0cf405b8742052c4268b91020202cc16f868106de01cc02d8fe706ba56ac7e4405b8256213407f802521de137c02d80b305a6156c1d0814b028e0b7c09780f900e60adc3b690570b1617e411287811622046c98340b3820203e407f802521de08ac11a88f70f32189408281df0165041607c80ff045623dc082884d1036071c1c2481b909a03e407f822b11ee156c08081c10742052c5c8810500e63fbc40d8dd71fce0d747c4481b820203e407f822b11ee009411a862501671444059922c81fb05bc0ba81011d22206c07e4abb8d0256ac1ae903a8a873254647850318f9145e07c80ff020201cc28094df0a2e052c9528542954b46442af4557aa263f5a2a2d513045513e631184f8816b02d48e6429f831e0a7a10dc211043514fe2fb85448043004c010433f867e155a200c53f157501ee03d84008d8716a4361431783220c5a3e4c1910f912a1e0018a8691b7236c0d0416397be058a54ecc811ef515c6249857094af12f452b40c183460302430d0ef10c115560888554952b096c7d549ff9832189a4fbc0391a110aae12082aa93a7) (q (ReplayFast.packedGroup 6 0x2dcc19889d881b30b6411680e302420dbc0828fe7026a0b7c16982250256036409790ef164e058434392ad01b623e487886f70bce0c1c3118a5f0db105861328a84826b038c09782d906de0b4c16f93770ada2c9c258816281b316142be858b039a21643438b2701b22e0a082c0e3000e048416c822d044a0dbc1698a130eda162c2fc8687060a064430040e3844a0dbc16c82d301c605842e482010396041431d820d0c3e5294a5b410584020584082822506de08e409a820503fd08e610081610b920414116836f05be00940928c0b0472295c0ff42398ede12e2102c5c905be044c092829f17c227b2100c161020a038c116822506de0b4c098812924aa172431993ef0c76187c1df826911422f8446c8201006a174a0e5c025031a3cf42c8923682c3072c07182d906de0b7c0b084a30c31072e16c8aa705be0b645eb80e30cb2089416982b5176a2e9434681bd03961aec44987af03b9072e16982d9176a08945d281bd004a26ac15a872711361ef43d581dc820b04142b680e3020a0b6411682d305be133c9c4925500ca1cfc925920b16c615ac389853122d23af4ac4838682c3089416c82d305be00940c68f3d150e514450f9168820b009416f82d901c62f6c3118d7681c70b64112836f05a60b7c0718105164e115c1fc81a723ae285489a842f2b562aec0b08eea820b0414094813101c60b641b782d305be0ad40e5822507f221ac7f3820508ae09a4304959d2709072e112802517ae3f9c6eb8269114a56749c28573047105760e580511335041607182d906de0b7c26180e305b208941b782d305be0094758815d024a43142c8810482bb3ac491b9301033e2c0c3158639170d038e5cb83f302ba0b641b782d305be038c5c38aa682bb08941b782df2b3a3f9c2b6812904d1038e11283f9034e0574ace93771fce0bec071415d844a0fe44359385044a0fe4435815d00e6280a0aec025065a057476c8e7d01da33521f9c2d907e62c9a0aed5672c9e33840ae8ad503b238b21f9c36f05b2089416983f9034e44d4171807308ae15ac2a5823301fe2daa116c36f05b20b4c16f8013002a0fcc0958125026211dc116856d09872c9c2588f2a894718e450f422d802a0b4c0c6802505be0b641b78013044a00441f9812b024a11dc0988065045a533c1d88c55164e2d44a4787bb096111de09882251d6204149438fe6820b3f9c102905703f20414ace862b17ae1abc53e43f3844a0b4c1b782d905be0fcc01d84a308ee2c9a251cfe714261614ace92850ce62e1c304820488ef0b7c1b7822505a600440e583f305b204bc2b684b108ee4ddc31c8a1f02c511de5038a8487e70b7c16982d906de005401e84a309fa188c11284c308ee3f9c28b818d12722f0c1f94517804a0fe4412964b249635da27ecaab0c160fe2261c0150026415c0fc8aab250a0fe2251c2250026128c5938fe70967415c31d44a3802656740fc8fe7164d11de9bb92811d99115e1fc85f5034d10be340854707f244d40d344238f2245a21f9ca150d0256ac7758f8f02ba3a3a1ebc22505a61ec414f828b0e590f2e1998a22877b278c4e243af89ca15da1d6c369073f52c42f24391800e352a1b4c0251cd50a9e34c82a68647231473e41a786461e3a080c1a3034e443408040d1800e034218ec6930cad0696623832b14a1042e31c9631036103fea58810b24fe03fa085d4b1004a042c4e38c491936294c3aa81410a1e061e6bc8b7282175444a5880250a1a042ca6c8e570656061c4de8c850cba2a820c3c3912405042e372810b146e2944524868b06fe21e41b4410b804a042c90181871092311c4e287f10e9e0cac9cb4187a406211441b961110822264417844d0cba35cc492849506161fe42848bf101d609047fe410b987e32140d2832b084503fe012856d2a2212f407f86e5021626f46148c851492068c4a98749028236345e7410b8dca113418e81870282294451787490cba1a2c4a9837f0946289c38488330216222449e8a28863b113437291f7108a210441b88992c220c745288a290e9219740858708863b11348fb884510921e5c41780251b960e7c4a98c31063a35ca1cfc9ab2ab22c9a07fc4bd004a271c6438c3314a611344a981a3028251a45ec80ed01fe02345b9410b89ae0b4c93e809106160da464b8a510c0a042a1c2c52704e10d666c3829086af0e7c683433f92324d741c3432384a22a1c61a43018fc22fca173d0ef14690a2e0038134846317e414540bf804a277405f823119a10b968fe8a9a856f001c012898a84cf15549854261a1fe34e469d42539c5a124c727422f875a0ebc2c395cc843b036c003810683fb1b9c6c741e58cee22a2074c03d01d1077e13389a91301063e51f842f118502b65d080ac82fb44cc02bc057259902863308c608123000c050809102fa4c4c31c856d025a094c4b080730b222a8c56e88fd156d05f62b680a122d20244112800322660c2c03984cf09a604b409390c515ce1634413856b0c76187cb198a0302fa492c6be8afb031e4c6c30494cd13022ad45588aad1ae62aba0bec003218a4a447f987d2812315ac050800321de44cc0488335067205f498986390ada04b41298737099e16445518d9d046651a46ba8c5682fb44cc0488339066a0284112856d0c76187c33c88c709a627e434095ab03e102f698582a50aa9) (ReplayFast.packedGroup 6 0x192c1f182dd031a3cf49978d35003e06e46d1880487c70f8c1f7c4cb2bb6083c16e90f1194e0bee012845681131c8438d808925b6471a0aed2cd02b9083e04f8375004a0b7c7eb409f8b4e358c1ba86d72626169c98a923705ae0b7c16e802521de116c04f8aab0f1e006c17d906b2b02407204fc37521de083c43983750b4e1b5c9899315246e451404f83af8d0a28c204fc02521de0dd422d85a7041e17644b996310dae4c4c98a92370ada016c36682d705ba0ad4457842b013e2bfc83a8c731322198c65c420f86ea1b5c98985a7262a48dc01290ef041e2bd46fe897a86eb0ebc1ba86e1278a0f8e2d4839702750dd61d785a7262a0dd21d7c3af0d960f8c39a85772b490f8e26883af26264c5c924909300224cdc2048f1b002a004c2d3802512f6184c924918708be134c87787ad2c6217644b9854718964b6c5ba83ef07af077c57f43af89a20f8c1d78407249210641eb842b08120b1220ccd19104a49542048ca8875f4c6c68c83ae880f4c549a393c50af6102468c926887c7134c01290ef12f648b431d876f01662c8430f83f124aa16a497e8011298224321ebc7a724d2101c92443afa5220e5c204926e86eb04ec9898728867f230426a8f7484a711cc2388eea81cf22cc76c40cb90da24dc2a34035875e0f0c098825303b201044a58d9d035e06ec01a8f9b1f3e2de47ce865128521b5c31c8f9126ee0dd42d980e70932129c99485771016202427287cb2a7a11a4a448f5f01964a7432082e30f3610642f68f9322b23d22073c46709aa118c19f936129120f5c29793f9179100d61e1813104a636740dd83e3006a039c6918fcf1f92194436b8fa926ee44bc2d987f50ebe17fc99487831f61039e1e18131006a094c0ec8041129636740d784932b223b9c774865128521b5c76e848726ee16cc073912f1daa1fd4320875f08324ca43c18ede875f479476b41d583aa03c400189d31b3a0f0c2c88487075e2de2243c3e3090e0ebc7e44487ab220ebe31c8aa30f02129c1d743c3890e19ec7cb41d593a6367430d83c303aa18b4129c2531c7d18b610780250b2218ac91896070d0a45c20eac1d527a90f0e4e98d9d0c36083c76b8069004a0f0c315c591120d186e2f289d28787478c1e1461987024622306c7f902923fba0f6c1ed0e61182e3588ae68c132a443028b0c8bf356748fd8b2a85eb169c4b6406b8dfe01ac17a828e80db01b423445e78b861a7a10ec03b0439093612691fa8bc31a7c30045df81b250722eec6391255147689c851c8b630ccc256963c8b130b9c8b4456f818650b2126c24d0d2a1b72243c4871db6122c7cf423f847e25922acc62d1ef514ee4f78e7a856f009479d82b689fb00942c844778bee103a213d0ef00b6117c2d284270b72178c23b813b239a4f1427e863901e223bc99044fd8b4a28ec21344778b7200742f0442780b6117c2d28427027611dc33e8842884f109c02d856e892300947f18a89085511de012805b08be169423b93131ac643142139231085612442f185e50b6e15b42bb90231631109e01290c50b2216946b1931321de117c01b806f1d76187402484912b3a178c27a85b70ab2109c67188ea8923009400e897a88ef009402d845f0b4a04ec8e693c501e211dc248930688ef117c2b64427a196109c5cf405b8da6016c01285dd14b24a0202dc05b21de14ea13cd35d0aed016e2d886d304f211dc02d42798b620b3c14180d9004a43bc36982b508be169432c85c92b3a178c13c85330b7215642b486f312e2230421a859d09fa162446b89b1014e27022d8c6d30b4a4d442d280d90da60b840888af28a771b4c2d28b5326fa16c42ef445f8a76117a2dac96f01f6055a22fc45f0da213d423b84148b3b324c6238c31237e29422c4c6bf257a22446208c43146e215c42544fd93be1afc44987f109fa4af45db897889fb28cc621445f99fe1b445a9845f19fe1b442da85892b3a161c4cc84fc88bf33fc2c485870da2567422f85a5206615644d34573902e49222b7c045108e14ee92a8a77002a29ea29cc69922c902c629d80b0849716e4001822b13f614420e4c00301e21644862924b22621054207886d08d20f747f180370a72228c125825503be072229cd23121c210acadc824b04aa077c5e645238b4a148438a85328a4343bc07b83e88a2f353c60f845c89fb15ac58c44ef994a482a058c0b110d9130e19e93a88947161c2c5857f0fbe4dda23bc71904f1115ea588c7718f211044dd442f865a2dba104c1a306ca1fbc3ca808f018208220c4d27b02d60624075922900ba4c021f9c05d25b50f5e167891e86630094afb4307800e04ca14fc2d718225882134c0070ce102fe26080be845f129411742659682172a122cdc12ace280c5708ad115d223f46ef4239a17a0a842778c4c846b2ff4601422da1ee000ca94420583fe366411a41ffa1de07fc3d986cb0d9a080600e804483ff071c31d86250e562f0a0e6c00702fd072e06c80908307001ca464163899e4c020b0cadb131e10e45724135a34e4594122884f0c21048625e9236820b085c5388054800300040c140d981c6001c09582d906de0b4c16f810501b2048425190911fce2854593868123562a147548b468243038c097822505b20b4c16f81cd07ae301a06cc0e3000e0b641b781051fce285409782df026a03641eb8b2716e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c64311830503ee000c2158049017657243338a0123a201ec11590650afa162c19c833519ea153433f903d18ad039618280e4849f0c1412780e5825a03947ba424f850a2c6431181f7049e00e43338a01064e0c340898685026e233497882f309560894264834c861b0c1414285050b0a4bc44b4831e849f000c60541f783ee4a440fb830d1402199c1999635050a2c643118305000e0c9c194831f104e1a141d784051606093a194c14b1262064a193d23101760eac255835b04550c7e4138685088e3dd20fbca010cce07dc2be8397063d07de14291d125e2209c342804b1eea230400681f703f6004c43a431f9d022802186c28516322d3c50040e5800600dc6058037000618742c8811f097a0a1487788c1255212d439d869b01ca11a4278842d287a2c642099315140215f49614305803a0aca16bc3e107d62d2475f42b3850a0aae8b48b18850b52c4142428b94022d8a142c2b305560a2c001829f26ee16442b6812d099e117c76b9171050a38c462b42b3812252c404a42ab8072427c2d3829f81220aa2145c3df25220244a58809512d10a166be823312c21582121c29d0bb9090612d95aa8047169c011909f0c26004c6ee4237864e2dba111c025296239aa09fc13f0dce0c7c293874d097e159c2a8872f10aa2144429808d106e1f6c3c992f3236a08dc23f91c30d222cea0eec74b03ba1d246238091192d07766248091193106de2e482cf05ae0ad408881a906da1fbc42b879503ba06dc5eb8c9318623234491850314a2088c22a41b7836e32245e980ef0cc2293495e8223897a0a2a0eec7e70fb61fac3d585c918ea2b745e68c27061a43e411b82b3037607720dbc1a9098a428c95e85030cc22f420d2c61918b9032e1558b32818b1f4404ac28521de400c15a8017188e0aa404a822b0af6169c00180c500e615b42678a37187a141461f92cd129230e46be924b188231246e08d72818b18942bd85a70b4a000c4d8811121de310c47a843d259a02ec2148c390a0a0f141e489130d46205c14880cb090230f2060c1110006332488c82ab0d421dbcace8a1703f6431407840b9a1de188c9ce842b017215ca00fcbf30bc9005e80182b5002e00948778285053e03040d28c93258210f43118c61003e004400d891301723aec64291eb0736323424f8c7a803f00949608623018a005400f859101f6242412181b72492432437d40c5804a4b043118c9309f2040c0628223085613549184223a14e0ecc2e09118818b031461888f10222218c351899713ae32341db8c7b08d2140c25b923b097a210442891c0834b005c01280c120060a14478829f0ea60ad41648ae31a7608b406281a52192218c4898243132e13e451089d7078e0edc4cb8ae1158a43bc1d38595071e1054280923b10921fc4aa78a84834b2b7c0d29637214e03c488c91fb0edd06960628ac52bca0f14570894715b903160888767289e0aac40c876e81830ef416490fe802f01cc012832920060ad4142829f002e0b245748a031726489c3f787950f0a069456c8529011e03040b580c501d60fca0d2c0731406489c3f488810466149c4b288e90dca2b145708767289e14bc1538568802f06a40398c9b034a29443a78bf90fde1fa43ca87e51102005c63082330a4e35f43148c8c802f326c3a781a900e606945fc87ef0f2a294421f85290866023c8678c97260a31bc111816b186245a409e86fd01d60904213801706090ca680182b524220094088953f0ad6492c298829f0652318421f8433192e31bc8b484232b3a307c4f043298eaa0b2456c8a0315c2380c542429f931e0b244e2427f8a922302131c00717f5097600394788453068c0d48a36837326441948d76831b3a7c62b417b816a22120b4cafd15ee10dc4ca410f94fe097476b82631eb502262108089041e043c0088013002a00ec01c8133230a06348e1813b2492461c0bd84d1041e520401281690856429c71a90fe82f713441079481004a1cd468c877d104a4db427d817b22fa10420bdcd1921de4b344af94c101aa05ea0c6c10f0076083c01c813b01125204012845f051a077c71c410fa12602248e1810f213e49542bd86e109a234641079481004a25ec0e9817b85d643fa087c089041e520484f839324aa15ec2bf88d11a321b84268810f02d249a41e28463128a03520b4c02512f5043e268909f0af60e4c1079481004a25ec8778e831d6a3aec60d810f26820c1c06a4089841e520401280890076001c06d8169102609fc9a39315262e05ec2bf95c71ba6234448380d509ee0f144bd417b8112001c01d881302d2083ca408025262a4c5cae3812d037105a604480db000e00ec16e81068113083ca40818d02d2022416e82df05ae1b5c0988129107a0a7c11480d5001a05ec01942298e3608a4390429f841e5204012897b21fe55e4b108211053d02260b4818d09a200940448039072e15ec9a0861d262634640128191085625ea17ac0250c390226107918702f2083c0c684d108ce49248c392db07c6037c0b49481004a0fbc04481b90b4e0bd4a57840712ae2aaa203c5a7295e259a044d24901be05a4107808887df037c0b4820f2902022406a43e389f64bec329889c82d306342688467041e5204012845f02d24954325931b02664b6c00a9185145a096433b92fb01aa06e603890fe831b0094aed83ef0b52) (q (ReplayFast.packedGroup 6 0x4cdc1ef845f1f1e4c5c0058e3d1f1a01042048a0d1f1205fc58387210e0600944c1404188be3e3c7c6859f262e3b642d3800b1c7a00ac7c1804106ee01dc2f58f850086178c22191fb0b5a3cbcab981af2741010e22f8f8f0d4e1b5c08b8f6a80833e347c185eb1cfa01041dc8417045e1dca020c0411cfa3e0c03b8f8d00562054407880110221ed4401886f023e03347ae8467093212947c0932b1f16169c22f90931f1e00442cf804321d63cba021cf8d1cfa021c4218f47000607a2020c04100863cbcb208f80823f3e0c1bb8765035e06cc2ba8f2f1eba59042338f810932370c1d2411b9fce196a068c12f0ed502de001835a800b02dc00283df050a000c58c86231fc600e44b440b7800a0f7c18280d1000e02dc04d818081a302dc00180d10236099c91992350b0e45a43f6411b844a02dc04d824881a302dc001811b01a257ac3958293234644640a295f2823702dc001822502360a4a068c00507be02dc14280030336034408dc1110b22046a068c003159210f448b403380660a4c00681a6806758640d34005800a001c05b800301361644019818104a20444b1980030b2200cc05b86e8806700cc04d8005016e0a14001811f001a08148e18249044a1c4413380d104ba007425e8a8d06ba0baa08fc09b03260012019c09b000a00cc08f8193816e1b3c12482250aa9047e05b8007000a026c08f81819106092208fc0030b2202dc1288257022258cc2ae4033860a000c00e90c506ea14dc5364005800603948628005023e06042a08537032600cc00e837514d900ce09380030b22001c05b82850d020cfc0ef953d1196095401985870c9e0b520c9c003023e00140938591000e02dc31181ef04d6064c49b83372c4d07be22f863a8327188c37481de8303039400181810c463f8c01c84148303000c04d82851aed047e04d80b7164d00160018591218a001c76b8159050a43bcb039231026e3dd46ca804b14e222148c2803911824eb42a08537003a00343708a9b0c924fbc296864d18e60012072c09b16c502de001809b050a35dc31180b7023e10acb1a80e4823f000c04d82851aee02ec2a240e5850a047c04d84b101ca3dd409380031aee544c2ad88de81cb039408fc003003a155a05bd513000643bc02686790456085c5c780b7024e209c26f855b029600e408f81c1003a0814a2e87050a3a074208fd0ef009a544c1158217016e049c26f809b007212f414280e516da2d5422a8501082a0e02072d513018902dea89822b21de013442f813706f648348e485c30dbe02dc0fb895a816f43bc026951310be04dc90691c90b861b7c1158cc9042e22147ba82851402339204dc09b000202dc3ee818122d20c340018007025a00dc08f86e10aa60e2c19481ef044a0d2204dc0b700023b9c0c084250fba1a9c04d830d0006431495a90570e621a4c072831f0c561e947db8fcd288a3adc6bd40e58006164405b80011dce1f740c082b307be0c3407286e11f7e4c6c1bc8f9b0fe63d920c0c0b70002060409387dd114a12ca0c0c09b000202dc0018591218a0c348778181044a1f740c9836b246207e20c0c09501c902de14281f7061a02dc1d383170006164486282d7071e039404d8180862f000c2c890c5000e00dc605861d03260bcc0ab822511920c9a0c0d2312c0e07e4149828d03023ce20fcc22507ce07e43428c0c85af02dc16b90a5025a0c5c16b8d17129a03941c7826d0d6207dc05b831705ae00046a0863309260eac86085710ff61fdc43d87630cd227e42e843ab96362b9a16bc317025a0e3c05b830d000203941d588270426474403d906505da060474081df05ae2f221d5c38f016e0c34072819325e208942c5809b12220a4a18bc12d071e02dc18680e5000600e41d3809b0c3a0c5c0c9828d11e50e9e000838f016e07dc072839b93f20e4e30590a4871f02dc00080b28717229450c8329914a163446640b7a6360e2c05b8001056645a41ef8425008e1a9c0fb80e50c660ca400182851a750ca62968b350b5e1f1a05bc30d0cb207dc00080e5050a02dc19489f915ce1adc0f0822b2a260d0c19a8e4086530c3405b8003218a0ca407240b780064314186809b01ca0a4c11280b707ce07e419c8b08816f026c07281f7000227e405b438b80061644186828707210d6e10284a086530784336822a864f0d348988b18863f049c18b82ed00f6068204dc00103ee026a186d13301ca0254000876f05660fc491689a2837f013410890c5037d07de00086790c750006072801d000248d40f0c225012907560ea81e1163107562dd91c917e602ec1d78937029647d2000d31301ca075420781f70002117c18640018c46000c7f180372c0e12442dc8000861b4c4c4a580e503aa07dc31180031fc600dc20783c5003a164404a822520ca1e044a68d17214a2994136956c83ef4c4c20a840f003a4ddcace80030b22431414290ef19c634ec96083dd06d60b1c164853515fe23d42228951114620fa0eac2851632188c20b801d2b3a4c4c0018fe3045a00a401b81f7169e124422f8cf11a2e163c4a581d51aaa0e2a0fbc2851632188c0018fe3006e08b498990ef0b72168c0ea8a6081cb280400190c5096603940fb8003003a56749bb9313218a199c500905706664bc48e8842703f207242f782251b0d093e8c58b1881cb039476b824f050a) (ReplayFast.packedGroup 6 0x13ba043c09f192202d462291ed0fd222043f787e50f2a215c3f5882f004a005c9838e6b138631e421e875b00ee43bc28c8c51097a12fc64188af248a0ea4225817b149e021c0498bd501da198c385816b0e1e125c2f4808d0116168205acc91004a270c0d5801700ee31e425680cd019203441858c83149e146c05a8c9918a204fc4298c2f0f260afc5ea829b02d902d66488c7901a2293c28d8077002e032464180251386027caf691f1185e2dbc0e0829b17aa301490487d5298d027e648801700ee31e4012809f001a001c1028c2f193214640688c4506264c1c8c484bd097e02d4b0386851905034663c8017004a081464c8519001a30bc37389c3035612b416d80cd061653b45ea409f992200944e181ab002e01dc63c8a4f013e032464180d117aa47c415f8c99027e30ba068c01715ca0ae40e08c048193134406440cd802e01dc63c84bd097e320c064c69701b9027e6488c79149e146c01289c3035631143ad8e6b260e021c8c48bf9097a12fc3f78c830fca024c5ea82c315c9024e8778077002e4914b12844b03ca469464c8c1b14ea322a043cc45046e293a00bc09f192e021c00b809317a9005e00b8a4f019200944e1829b034601dc899830b06c6325c63c91f112a632640ee8c2f0cba0e12064cc79192e005c5278c91098a021c0648bd523e2326432e8887185e0b3406640c9992e021c049c2c715c9021e00b8a4f192e01dc63c80871932024c6488da910a61e4c89991f106722f544918c2e8127021c64c8017149e325c03b8c792266492c1a18b6f18be2f54292809301da198476b8ea114aa2382043c017149e325c03b8c790e021d2432e852722660c2c01289c303460a6c1388c2f066a1a047504017992e01dc63c802500e6001c4e18c912a5a06ac262843718da005c06480d12bd6021c64c940d180903466488c790f6e146428183811932493c64540c998f201cc648802513860c2c6ad8cbb1931005e03b80c9193257ac00b8c44819331e464b80731922131401289c30a3203241858def23121b9c6228337185d032664b80c9019b30141608ae4819301dc00380732a5a021e0398077000e044409b88a3004a2dbc0df8fe680ef31e415a80c91922033462291ed035a1fbc42b8077149e021c64b88b92146326428183811916493c2eb4087810e0b745ea408780ee293c15a80c91922033462291ed0fd222043f78857004a021c1028c9880ef0ad40648c91019a31148f687ef0f2a215c0d68077061631e40ac851b033236a425e84bf192e320c01282dd0446359c9838bd501de248c89b8c8b185e04f490a9219041e416a064c07301920b74527807701920dbc62282b518f243bc5ea8351069203bc64585311626055490981b50f9a41941e740c980ee03240688073240103469088a4f01922f5415a8c79019a311407791ad191503361b78076819301dc63c828305b23114a6d80c9068e0cf45898a4f191630ac5b7850f1af200944e140c980e601dc64b8c791932197415a830b05b2311443b87e911021fbc3ca87eb1116536c5278527047e259401284bd098205344e180630312320a03bc07705b2027e1988c4480ef01dc5278bd5056a31e40128073138632440d587d1095a0b4c64b8c050cc21314a06868d19321af4448910310ae57c46454087804a270c0398c91035631e419282ad11721b9c64b800d185d01de5ea842f02b200944e1829b1cf901867c990651e91010e06a85472af1010651287a4805b3f046c1402b9f1a01847c2802b084e3e2c016809f0f4100b67c4802b084e3e2c2cc93c51db201847c280411f0e002c71e86370ac6100c7c0802d0eba084408d8e7c805b002c71e802d1f163cbcab385d28057010c7c58077010e00aa03bc04100ee3e1a021c0611f0a01047c3804300ee027c9a340438b923e3c31f80411f0e11c40058e3d1db2010c06788071f01027e31b80610082002c71e84091cfa28347c181f31f463cbc6968f8080c301047c3800b1c7a018476c803b278a424c4ec8077004a083c50689c480ef3e3c0668f8880c301047c380771f1e122c0308f890e420a62030c06100ee03ac0218087813e47ea03bc5a9104a495400a864900ee3e2429a820f267101de73e80eb00823e1c280808680c301840648ed880c33e0403b8f8b00c23e240208f87278a3e3c066c7210905032673e8f8100ee3e2c0308f8900823e1c0758087890a057c0bf8a4680ef169c21393151f1e3b6473e807700563e2203bc5010e06057c390817f14a501860058e3d07323e0c73e8a0d0c6e3e8a021cf8f1f1601047c3800b1c7a3b640f3883b21b23cbc8898f5c80573e042d380411f0e002c71e8e7d141a00ac204839906320e547c28ed9019e109c7c7806110521162015c02b1f023e0c6e18fa302120a543198f2f2b1a16c48cd40419cfa3e3402180411f16002c71e81f31e5e01dc76c80871f0610247c4892d0235021e0208f8b001638f40f98f2f0c6e283402183df1f463e04ad684170a5501de0208f8b001638f40f98f2f0c6e2834021807708123e0c7d18daf1f0101de0208f8b001638f40f98f2f141a010c7c48411010e3e042e28d89019201da043c0411f16002c71e86370b32283401580d126e901de7c5863713864f145e187591f1d010e1628041001638f45068f8b1f023e341ff86371f463e0c18c89a08083))) (q (ReplayFast.packedGroup 6 0x5ae01289b882d300944de4159804a27420a9c02513890536012899c828b00944bf413f804a25e208dc90b0eae08aa084c0d50a8e33b207ac4270dbd03be3038c56816b08cc63c8da518ad029e452928f169e0dc40ce40978a722902001c001000602543338b5516e2267c3aa8034800303648998225000203640da80970aaa089400081b501b2025c137834306721c54aef95eb24da03c407a864311a6054c00886832282160204bc001084e1dbc06c95eb044a1cb4000871506720d0c38c84270122000c87784c9070e2e5431186211e2235dc0018a0113f233b448b809715ce05a44c484370a360aec5154001814e18e411285f501b244cc8f895eb061602d41f380ef02122414852811b129a09b400087a9154d046e8528b3902e22f5c3598a23025a240a077c86901de1452084c0d9226602d48f881cb014e18e42fa80031aee042448e80f123f610aa084d0ef094635dc59385911fc6095c01b81de816b029c31c90ef003a1eb458a40a781b202cc06c9133061608942fa83e7014e24143ee839b23e2036489982250bea0f9c05387dd06162414af5886901de25345a490a4814f029c06c95eb23e244cc0e582250bea02d4434895509a903be8a08777220902d600188a3034e2c9c0ef812d01e200ec05a40a781b257ac8f88225014e011401b80dd800602d68b48b7c814f03642fa804523e220fc0d381df01362c9a04fc5a521de1c5429185790a66187c652409381b20b8200fd59d003e0f72047c111000a0c1a016c02d138d01a60d4836d0fde1f9426092e10cb22c4c261850b00d2308c4568c5a80d31f940348a451496138451740698866023ca988c24806b0d8c154806903520d8c049809506da1fac44580b52a22024c1b1809500d2172400192c1163234ec566803518d613140538503257a31a432c9130806b01a4001809303520d8c04a836d0fce1fac44580b516322b3469d811326ee1ee421b80dd0e761894310884f013e482c50b954323fe44c460181bb006a4fec09782b081bb01a400190ef012606a41b1809506da1fac44580b51632044c2139131261e03bc20a85010a8224cc0a080dc81df169c8498a830bf102d62e48003016a492c53580ef163a31842198c6e81df319c2198c58816b4b045668b1d274501a60d48363012602541b687eb1116000c311916900d21bcc05a879122b203bc21590a70a2103be1b196268183067c19040b5812606a41b1809506da1fac44580690de21bcc3999169084e1724877862309461fbc3f2811301de1c842808109018222ec5e88bc124761c941db844b13ae1e9c8a582b1123a001405a40c1a2d2109c03480ef0e42140408986f30e660d8c04a88df056203047258b0f01d6001c50a823d168d042604981a906c602541b687eb111601a4379811b027d02d61b184bd099e045c084859d08aa02d209fd169084e024c0d48363012a0db43f5888b00d203bc39086f10de61b8c39986230fde1f9400182e1045610a405d92cd076e45642888cd3027e42f42678131036d04fe280844b17d613741fc8bd081df044c379873322d243bc31184a306c603bc08d82e1023f188c436856b22d2109cace8be3045610a405d92cd01561f0c8fd81d482370b3c46f4117897a10d2077c7330c4621b4378856b22d2188c1b1809521de03bc25e8117262e4c4c8fd92490855045e18583f5082a0692077c6232296589452e4069a2d2109cace85c921de188c2518363012a000c29983870e3a1c6c2d386890a0203bc48986a31042042408b82e101e23f8c01b8969039201a462b4117a2d2109c38e833d11bd042625e84cf021103be8b484270e36140431183870d1214cc2d3871d0af256742e490ef09460d8c04a86a50f2203bc08b84bd016204245898516822f0d8c8b48623084e1c6c28083870d12172404a856d1182042622a86c1192503be2828bfe812743bc049862322d214843d688730bb6176407b8d9f1152184410781d30a0a12440784093812652c400181ff06c643bc499930f1a76050415485d901ee03bc30983e90c22116c251871b046a22a42318acd041e0af458540ef800607fc49990ef0c3e1f0428080dd9af235da049d4b10de2024c58c85350e3619bc33a884f0f9e18ea049c6f10c461da48b483e90c22116c99b85d9060a22a40e980f0805b000c06e94b1012626448b48427005a47ac1e2962911521e42016c0dd000652c44c891690bb20d8c016800d0e0e10a4966915903822ef2016c0dd296200b40778c8e81bb06a41b1809506da1fbc42b80dd0212046c08b8a5282370d8c001853d1322485c1154117993635f464a8da918f904260d48363012a0db43f788571936323c0848c95022e428c63e4117991e150c084c0dd0a7a294c084850f18f9042606e853d01df294c0a0818681bb000c06e8073012503766318a5301ba149463e40dd8352318c1b1809506da1fbc529843318e2023c3ca8c9b000621e4104816b00ba024c075916902c61724643829718f9034632e868b09824e4a066cc6318c226dc62c8c5709822aca05ac68d1805027e5d58bae8127271c631843d1929022e43b836503522712043c30b1ab630f2016c02d191231dc2868c9480ef09540ef4017802e52c400b807718f243bc648809f004a02d46229307010e32641028a4f033212f425f8c83022622fc25488a91c6e) (q (ReplayFast.packedGroup 6 0x16c27e800d26ee04c401780870a02001c07182b522f2438409e807f217a23045e3824320e904f6025805b02624c4c00384fd001a4ddc017917921c21724043817318aa0174071807303ba2b7405d8150809700bc043817318aa001c071807300960496b138b188097021c09e8283005e05cc025891b05ea13f4098800d0a02001c07182b500e614dc0a3802f010e05cc02581250262001c0a595d7029256fa0a5d16912b10526017808702e6315400395d70b0e3624207413d805e021c0b982f518aa0494098800d0a02001c07182b500e6024c09e85410a6e052435184b9217a20d4a9e872282931a040a3c8c113ee401a09ec08700e6047e58c80fd81763b82006c087000e038c00682dd040a0d2a043c02f010e083c039800701fa00741fb81770556052c53640fd810e0b7401782050a02001c07182b500e603f458c8aff05720c5c29b8325034e1b949cd866303b903f600396290c4645a421586d7228a0eba043c07301fa2c6404382cf000e038c0bb814b139903f6043802f000e01cc8eb8541059e140407182b50456039e5b0830d05720c5c0ee80ab863e19740fe4087805e001c0718073010e150429b80ab23ae3a4c7f78501056a462c05bcaff061a0ae40d3865f062d02ae049802f010e1504340800701c605dc96f91d71d261834015802f0a82001c071860d0a6e140415a8073016e039c05584bd200d02ae0888007228a013cadc80aa816f451c23284a51df6185a055cd67209e0ecc2c380aa810f001c749817700e62c640178b5f00e62c6431186a8805f001c0bf811f00e60aac08f8073010e06bc8b4800702f2038c05b80fd0e560b843128e15005e13548d895ad273d00be003811f010e06bc0bc814701c602dc395862522d209740c1802f08262e24a15840a805f00bca61408780e6021a08fc073023e021e1a38086823f016c07e800701c601cc05b834b26ee0b8438d91910222047c0bc8d6108222c6207ec00716b1021e0e6800701c605fc0bc814906960b743a982cf06a6097415a81e3027a03f46238199010e312209ec17f05060c2c0a4813d0d5a0ad41b3802d0fde1f9c3f488570fca06fc44091c123ee48743868253076e0f942088c5683c7237c0d341cd800e038c0bf817902920d2c16e8753059e0d4c185825d0d5a0ad48048367005a1f9c0df83810a0e10440d391590c6906fe3ed8c9316da30dc6168c89180618945b086e7247a1a34635883903c6106c1108c1d19e106be00380e3039a2d641a54145835e25dc0a282d4816b02d400b41a984320a920cad4b10d01059e16b8a43170202340ac415d983a0572082c74103e903463238f5480ff0b3c04740598656034200fd20d1721004e0969317025e048c07885bb0026275c5f983010176141402c8c1d0f861a8c864829505f9004e0d4812d262e04bc07885bb0246001c075845f002603ec08189292b3a4ddc4b7813d003e0d5c58c8a0f148615ac2678091136614048ba807f020a1a3c18781670f261fa404a8a4313660d9461c4105800e16d4261854a80ff01fc062828a803f103c0408ce2802706a40969317025e03c42dd8007228207448829167044a04142ea801306ae0792009c0072282459c0969317025e03c42dd81bf220a04140ca8155002606a400f840e832b4c5c096812f01e216ec00381bf22824414082801500260654207918f08290656097812d262e03c42dd800722824414082812d262e04bc07885bb000e45040e891671c46441411281bf002a004c0d480eb08be172409e815706ae2b4c62b8a43061e06542b58b1309ce0d444164195832a516c42d8297056106fe2dd85e0835304b498b812f01e216ec09194b10d9613442ed90a717e62c6420785f7010206fc671821e82d7353c159896e829b0dbc0d48337068a01cc0b58dd91c320fdc0a681fb13e2109c08289f8829b2b943048605088205320b5c17302d506a606c800483473d0c1018e7882d74c6c20a807306d105062458b30815f290c5e48c5902da316c07681a3028202ba0a2c1a9028902d613282ad086205aa012c025016900b6012802c819b0094066408b804a022a190c02512650c7e0128d3c837300940dc427fa1de09fa18cc025077908d60128234862f00944c84265804a0992085d0ef021504e68778138848b00941224161804a0582102c02504090986012826081d343bc0744313804a2a3a17cd0ef05f10c3601292c085af00943c6418ba1de062a16ac025139d0b4e0129450814743bc05142c3a1de1eb2160d0ef08c10afe0128488857b00944ba4063804a018a15cc02511e90ace87783d8856300944f442ad804a172a14dd0ef0e6d0a660128510852b43bc40b4271a1de22c2137c02514c1099e01289d484af43bc27f423da1de2cda11bd0ef0a2508be01289da8447009471c4209a1de3aea0ffc02517e907e68778e8283ef00946fa41ef804a2d120f4c02511f9079e012891683cb009427441dd804a2b320eac0251a750656012819483a7009444641c9a1de21ca0dfd0ef1b3506ee8778a66836f43bc7da41b3a1de34aa0d7c025136906b6877897281ef43bc07b41aba1de25720d3c025261d069601292ce833f00944d54027a1de009a0cec025135d066e8778594833300944d84193804a271a0c4c025131d061e01289ac830300944cf417b804a26fa0b6c025136d) (ReplayFast.packedGroup 6 0x3dc1d080d30dfa183c0a38083007a046c08589130582009c5e290bd048e053a085ca5707662e8c00d818c81ef055422e40e5801a011400980e50106183c65e915920ca0b142dc80f1007a14140ae892f21910396022801308be2804852894d04da039407b822d0f522fcc16296411a2e252cab68a6481ef03940228013012208ac96d8c1081cb18e40228a011fce2c640488073012a03dc085834c801b003401c813101ca25a409882851632188c182809b001a00dc27e819d023e028436783350ec20a34213863a833b04c4182809481cb0394098cb971632188c098801d0c7504c6098819d0352318406c813118720ad422a84c518ad06a65cb813118b906765cb813107023172098c00d00723af45cb8131001a00e401b83f7033a0074ace805b07b6341c6ba826f09c646f20cecb97055500360378049143a06741274005801a00120cec17f0ad9062e57f81b9059e061e0a2818385720c34a7c823482d71d4c0168c4882b302942598be082470c3415c8235112e0c8208cc30d03aa0b2415c411185e61172081c00d04c503ae006830681c7166c50090a5285a33c4358916e817f18cc7bd90df1ee100260048f6c811302242e3801d09610226142839e80db2dbc5b284390301002671d8f7b00da0024353808913ca4c4c3b792a9050a0cfa044c9e51eea00e42b68089022612e439d8b250bad022635380eb017e5572004cf7b1c7600247b8803901121ce4989876f0dbe0a14186408981d60224204820f045e038a044c56901124ba2075c9e5139100267ba93130bd60f9421d8f790b3227941db96231ede16bc1ce85cf101e21941e0875f001221f2071c51f1986328c0ac406d80da4c4c7bc8039262618dc5c4812d1dae005c1429291000a1ce41308409064231940af82ea80db4c6c7be80e3252210441cb857f09fa246c024806c81c704b476b93130072038c9488127041e10ec7b9847f046631e419f876f143a12ea071d31b025a038c01c929113ca13f4119858303b9038e3cf8ed6819b2a7457340b5822201a409940a1816a0da405a80a1022204cc04d80cb96c62db421e8180816b021c89980cb0122015c05a40cb81422582057d0c9023a1a8c05782f10ca634743178954815f432408e86a3070e087c0e782ef1c45028605086a3023a432443180db2266038c13d821f03520bbc4aa40a180d2070426a90fb226600dc1fb806f05ea253c1fe81190c9e2f72034c03f025e15b201fc18324a200fc03481cb296207940349347037e25a2034c56d0ad600fc9a38123097a52c40c1925101d601cc28080b5004a01a429880a1014e005c0fb843f0cc2054a053c01703ee10fc09f816902f6113424a882b106220cc42087972c2222b446e8187033a58540cc40a1814e02840fb40a7911e02ba034d4b1004a49443408069195e0794899805716c6029c85240699aea517c0f7403f83064944039810301f615b426981230316071c01f816b0be616142c585f70c761a9405a85850be608241e890a7019500fe0e3856d09a64d1c0c1925100e600fc8b481cb1d7a30e462b81bf02da316463080cd0eaa01a201fd3471d7a071c2b6812301f6040c9a3818324a24fbc05a8b6303f210a4053942d1a2e414c78d803f2b85071e2b684d3002617920d7d0a519da123468b418b8ada134c0c581af14c603120d7c56d09a6062c0df818324a201cc0d741bf839602520d7c27b035e400c15390b6835f0d0c42e888f1d19062e2b684d301f64d1c0c1925100e60fd45218c57031611949b68b1318c631842938d5083174d1c1fa8c5700e611ec1438a631fa20c3c97d850b1eed060e096856c82ff04c414241778a3e03c20b9c1730722035c5438bda82e70114340800108be0aa203fc07f1a2d054606394b502a203dc13b4151895a031c38e86ef0dda09c43e840f7858618ea063c42702ee060c0bb80f71716031a07bc0f708be05cc31d815082e719d4337884f02a303dc22f86c7018d03de07b817f01ee19bc33a884f041503de33a8397084e05cc40286f30e2a071c095815101ee13f416f8a111c16373c1fd8415061d060e36480c682e718ec33a8397117e05cc07b8183006e0c220c1c151082a0544a408b251d2905ce27e936c82a319bc33a817302a105fe213940e82a31c4c48a8719095a050a07bc15101ee05fc1f4814282ff19bc33a884f05f505de337867502e7213c290863a82a3000417d40f785f603dc106414b80e654b20a4c73b08a1051e3118588827b001c82440c985be0322055c57d0155049639d8866823f036489940fd92860e1a071c735055d02de5788e3a8157162c0c54087812227c203fc94d0926429203dc62705a62a8a017c7d1001b021c006833b059e01cc0258b19000e038c46f400d80e6012c006802f010e05cc049811f14e1012e03d804b001a00bc0438173012603f4538407b8096021c167833b16c23b82025c02f0a6e1504025800d010e140400380e300e601fc167833b03ba01ecace93770dfe02ac980827881570ad425e8aa9061a02ac15c407b800e038c039808700fe00bc28080a506760b3c29b804b001a05cc05b845d03aa01eca1687dd0456076410b858e816f01cc00393011182235c2378a2280ff00bc29b8541001a021c1858501000e038c15a8073016d012e017808702e6315400380e300e60494039804b2626)))) (q (q (ReplayFast.packedGroup 6 0x47ec98b842b00b1011e011802f003a006401a809506a2001417f891d0d0a0cfa011c02f003a011c04880192626285c8fd891d0c4216dc2af80228123007404f8001003200bc9bb8035001a03c48fc84fd0136352c25880770131011e00c8001012a00d4431833e805f007402380a3005e025c1a480910de615da051c36f0039025e06c802f06a10246023805b001a44c400c8093006a00bcace82b5003a0c2c39d85b70d460a748c881b7142e0304058859713e6295c83a8e871f2e10d4095914116964c8c7ef83b481170d5450b404781b20aa200ec11f0286006402385b92416007440e8fe7164e022c1fc911304d5022e006801923f61054207937700264e54827401d808e16e4006801923f6103c6c48415006a022c00e8005081a4fc200ec08b001a006402391fb082a103c31c801d006a03c408f824b22b200bc26385468117003400c804723f6103c31c80010292157c8ac824a808f00640458a170b6e18842d3844326ee0074023855f0152427a045c0470c72003420a8501081e006401a8001029247e42af8095062245647f384b104e5011e213811f003200d40b5822b20224b3418695ef15fd007600c8093006a007404d80470149007600e808b077e18ea045c01d0032024c01a82e8808f45a400ec03500324ddc0498427152a2bfc0ae8b2701363f9c07891fb169d006600c86650032011c00e808b095a011422f8225012203c498b8097066a0a340518639004701140788035004610ac0ea87a90149028e2568335001a065c16886390ec2157416980ab0355025e00e804501160244078931700321b2c22f84ad008e000401a800d0c7206cc1a7811500b2579421584090d59024600c801d0116089402286cb012e48ac00d83bb01160064112922b22ca176c2ec82db059a04d40d68a1a81170064112801d01161e74048811f03821ff44348287230d024600c822501160004b0c81c1124d022e8b4801d006a022a00ec035003a026c041d1690149014e18d82ea808f014c00e804680a7020c01a805305d1022e71a81d480a7020c07886b500a5020e83e801880a703c42138019095a176c0418001049a29a436593152c3a06cc1a7828d0aba014c12c4083800a01140418a69060d020e002801920fa03c416d800122d22fdc826815b290e1a7203dccc91fcd006600c82a8807f0014081403d800a04f200cc6390032080416e803f0032007401e8035001a01140d8881f2046103c3bf80a4807f006410082dd007a006401a820103920b9c15c831715fe0c941a5802a803300742ed803d05861b5c3098019007d016614683d6807f00d40ea80f1037202940b788ec80331b2c0d982c3003a176c01e801900b2084401f920d01d501669b7823a807f00d44a080a4803317642ed8613035a1b2c0d986d70586007401e800d007e385c8118019241a24fa01fc6cb08ee003201ec62322d217642ed803d08b606b401f805917fe00f401f91690bb2176c311845b035a07240dd909300224914597403f97fe188c0069169081e0f1c0d586ab007a06ec8ac86d7209e092a01ec00d22d200742ed85d90c4600fc1618613053606b401e840f01e20f1c5f9815d1c2e29a4692403d807a00fa029c015212500fe0069169084e176c89480a3078e1e4201ed1690bb2176c3118613035a0a6c00982c3084e0074849801111524924597842a806b00342b585011afa52c401a93770ada133c231817f249613d411981cb0a7a06fc016803d007e01ec32e8c4700a6323203dce6301863b0a02cca83212500b664d8c490eaa00b2029c0ff05c61c9428488490fe2022a01fc03f1882113461f403f807a08a401f8c8d18fe292c02c8c8e807f03fc22682e30dd6321464385091a8900f60cc813f032605ec6d98168806b072c154400d807e0364154803500d2003431c803f00b600f402993371d7a315c03d89ff1c5e2adc061816c80f700f499b8ebd006a315c31c800d02c61e4401f805b00f6084c03f8b6280f7315c03d8d9c80a715b401ac639007e00f40298013010600d42ec86cd06262b045f585bc806b020c02980130c7200fc01e803501220c4c5608beb1acd024606c803e806b00fc06c8053007a0e5475e8c39012205b43a980348123014c49a808380a60e5401e8b1910460c4c0418053002600fc31c805b04de11d435584af230615dc90986f915ae06bc065408380a6004c31c803f00b600f43c88267140a11d2029d3370c7200fc02d803d1d7a0c4c5608c57078612946ce403f807a014c4eb8b190122003401f80b5230e26940a14053801a011401e800d02ee2ec40788825058a0c4c99b80910166025201ec00d01a603a402980d3001a00f40418c1d016a032a041c0e917e6020a074d1690105039610784d481a7020c8b4803d01a652c406540d3807a032c04193772b3a0034311856d00d215ac09484cf0a2e4cdc6a7936103420f4c60a935d053a03a2041c03d16c606042198b6480a74cdc078403d807a014c0418ff280a700f48b4803d001a014c829829f03a5014e01e8fe706de0aa201ec0e500b600f47f3863900a62c6406983d5167e076a069d31d1626126a029c03d01ca3f9c7708639259a304405d80530d4614fc22e803d01ca3f9c31c8ee121ba3044966823900a500f6072805b001a183c65e915920ca034c20f85b902aa051c1128a1726ee) (q (ReplayFast.packedGroup 6 0x2400c84c311be54cc0c1401b8456000c005802b1eea004c21385c90012006401a829106b20c2c60881868007002c001809b0045000e001801b001600d4006802d003a2a140178dd701e2102421481d4805f08940058019012a280200ec00b0036002401a800d1c6a30746eb80b9003900b60058009003200d4022822b09aa047ca96833502261db414380231402414c1c987dc804700d404140038036002c01a802d005e000c0118b5a800700640f08002805b002c04d80050006006c00c8035150a256c000822506364c2c1754003801600c40058019006a00fc0198a15005a011471d833f0036002471a866b0a760efc60e831b02be00040018ed70e8a08ac14380fb14de25bc279871a806700b400d800b005e008c6a68e34805b002c01a803f150a00240068a011eee199c467833d1959008e9b88e348037002401a80230016006c4518cc922d2002c01a8a010149008e00d800b003200d4006833f2192218c35184cd2296265ca9e401b803200d400d800122d2046200dc00b011e002c0048019006a006c011802b044a047c2aa827b09aa20fa015c0190129008e00d800b003200d451c401b8036002c08e90c910c61a8c01192e32a7a1394273821e8047002c431801920fa031200dc01b001a1054005809b150a00d45c480528037006c01a8b5a803700d400d80d522d2002c01a800d041a4a94259801da0a6029200dc0710017003406c804b00460024115801b07ee13f45c4891b0072012414c82f500160a0c00e8f5300be055a005c0d900360034025802300863704005401b805a003406c804b001200cc03d802b0086016400d828f00b6091200dc033005a006400d8023006a4c5c0978b87116d016601980430056036401680091fce01ec006801b0096008c10380590489010e00480d904561894011801b003218ec849937700b6130c52d402b8066003401585350de21c7a015c03300860364006804b00461424015404381b200b4115800900663f9c109800d23d601ec01180350dfa25f402c815903a900ce00680d900960024141803300be0d3424d804300b9017e898800c80bb006c6eb8033001a00241408019246e47ac83b82750506008c01a82e3067a1bf418b81d5061a01642378d230cba1abc3c340598032022a021c6d5022100ce0048033067a0c2c06c802d0456003400c801b00960ad401a804300b210a460880bb0bf64bc422e4059897a0c5c15c830d12421fac3f483211116220411f811680870164106800900660cf4140830b01b200d400680190096051415a91452472017402183170572075418681a700be1b940c286af08dd010e00d8dd701b208ac00680190096008c01a842908120354021954b1f79017601980d9001a006400d804b00120cf402c820d0502451491c8dd7006a3efc021954a80b30024019833d05020a0c06c822b0c4a003400c804b0046096c01a85c92b3a4ddc2218a1723f616dc2bc92cd00d6062c090829880670c2c06c822b0c4a00d400680190036012c0a280230c762d8415c830d0b9256742d391fb046a00cca7c402d81b200b2019c4bd04fd00b611586250032008c01a80a5259a47ec31d402381b2006400d8033025208ac3128009001a10542078081004618ec29a959d00b60f742618b60804700d400684150a0200cc25e82b5200e006400d804b0046048c0164033801a1054280840f0456006400d804b056a002401a803301ce00b48d0854720b6180c15c830d064208d40ee91bd06fa24ec44b4033806a00643a9822b0c4a003400d804b00120ad431d805b0986237c18f91590572029419081dd144605048524023801a012c01a91a0803b3d4c1a6401b859e002600680090096036400c809300460a8400e801b0c4a344200dc0091dc20072004c023003a006401a803300120004112849d015e1352004c22b003a002402c803300460064312833306920d4402e801b01f101763798173036a475200dc023003a0d441a486f3089212f400c8035001a140473380b109aa0a4c0e88747140229cc00d914100ed016600c803f02ea052a004c01d004613f402c8b890066001409684010136113c02e82a5003a00341ef8633142a09241a880091dae2c9c38080ed06c2156202cc44f044a02f2019c023003a00cc0008225008a253c24e8037107d00ce011801d003200d40228005089e026c1a8834904921bcc2af8f7508da1a8c672403180ba00241c1802f882a0032011c02f003200d40118033013600c454284b111f500c600c801d005e008c019809b164e001450a805d025a2a1400683df0c66319454e81d70062057c07682eb1cce07c40ef826d001202fc61087a31e8900ce011802f1c6a2a9c011802f01e2011402c801d0066001c10e803b262a02742be819123a20f3c11280dc80b3006401a926d24aa1b0c2c3864524ee00448b483b0806700bc9248019004603c471a8ae7008a007401a81df00b20aec6d3803310c64464047887101ca3e62019c6cf03ce00cc04689fc80b300bc45e80231ef23cb47bd81f31cf5011e989809b081e10548cc80a4804700bc00c80350046011c02c88712ae2023c48e809b16e22a145938b6d16e6285467282c728d90166023801926ee008c8f3802f044a016404d95ab150a2cec58b81bd0d9e3f7202cc02f00324ddc01191e70c7200d448e80f10606) (ReplayFast.packedGroup 6 0x44006803700890036008804900120dbc006801d008e0014017805100ca01040104051803a0124006800901120dbc015826902e101069428a5504d250e411e402f86de018c224806d00430dbc8bd813880230124004836f001a00740028011004200bc134823703a215ec22480d1239500be0238005005d0086024800d0012011c002836f003a00840178269010a179c3b84011802201443b840218092003401090e503a200443b840218012003400e85bf00ca0102006c009009209ec140801d008e00141a18341001a43240058219042e070c50281090042095c017c03b081d003602483410686007414390a5011209ec1408047000a002c10c8217082201644ff812d0a8e003437a857f063a014a006c04906820d0c002804705021044143800b00b2151c0968219003a00348e5805509da083c0d8802e80b30434022400d8092007414390a501120a04096800d00a7469c026d0530c161f72006c049003a04b4a168341068600142a38c1d19e2002c10c8ce7050e4294044857b0afa015427683870d4a12640068f0f0fb9012600e8fe6808f00144eb8b18807f0a24087802a805f17f42d5819a80330a340ef802a800b24b404482b5000a00648c380090016243c4d28c1120a6012a00cc92d01120ad4002800900160064511856d009a04dc41f811305ca304402440198016085c4968fe7001219e4026802f129e13f403e8b89082a209c17b84eb2ba22084308887f06721a040454005805e24b400280191fce002402384270b76002c34f8219259a035c045803f000e0d0c8d04047800e00bc00283c9125a00647f3800900d6035c44a83c5008e0cd41a18a1b004e00ec8d04047925a0014017801901120ad48298fe7001201ac06b87dd078a041c01483ed2766038c20e8040803347740408005925a006c00f800529623f9c5d98019214a19742c9805880833f9c1b780890056022c06d8170805f014c004836f005e011c020800b042e0864213892d00de414c03a8bb314aa007c676816515de001c3a1407580120dbc0058219121e04cc8c391c9196215ec38a85f080df0dbc026931b014201bc41088e30e6614fa023c0410016085c10c8009005e109c496805306de011434e804d079602243ee86b70106011c0b3801f0e323a347448a7900e9020e004836f001658641a0886100562a4c0a6855880a724b47f34041805e109c496804100a60ad40444053808a013454d4041a96200bc063800b043224b436380410a7e33b4041818e805f00244968053010e3f9c85280890fba1ac415a800b0432085c06b808b06820d0c023889f239600ba023c167008e3a32017c089056a45ec82982bd005e3a32045c089056a3f9c01582a502e1021e4968089056a42947f3894d04da00ac14680870b760024005869f066a086406f8761024a14fc2a74087925a42944a6808904da00ac15a8087129e013400a8b8f001202844a84087925a1f74852894d011209b415a907720a6021c07182c5027502267f3830b120a0022043d077125a0f348528d1700fe136a006c5bb00260034309406b842e002a030c2d9005700ac030801680c7453421395f880c30184a588bd680c3067c015843f0ea21a9c00f9511179201c45e78d7d0d162f442b6853d097a289c5e6946924060dfc4228709111618dc35c400d8432003200fd24b0ada52c4031801f002e10fc0a9401f8ad614c42809511010e018c25e806b2422005c21f801f027e19840768060810f0164031843f0f11018e2b5853100d64844a58951100d2004c62b808700c62f241af8c60810f417462b801700c6316c62c844d0ee9020e003817881034b34005407b80e2181400b407581de0162038c009002e2ba403d82df193617342ef808117b201c464a807314a60dbc03a8f8a80f701c403d8c94810301c464a82d900f7021c0028077aa2205f203ac32d16e501c600b8441032501b634c80f51a5101ae8f8800880c7290c62b80ed17910006000806c80c3000405340258002009200bc001002d017e00082b680bb000418c405b80020e7a02cc00118f1014e00083ac809700040b040498002569a023c0010159010e0008a3c807f000457a403d80020afa01ac0010b8d00ce00080628063000447f402f8002114a016c001062900ae0008222804700041b4401f800207da00ec00113cd006e00085d6803300040d2401380021792006c0010c61002e00089f0801300043e84005800207fa001c48f00030034004800b0006109c00080050026105407885bb0d3e483449b801f0521004e00680090006109c0008dd50016006450b801312d60cec01e40138002003429b825c8003000c00c800b006a0074009952d00460024005801b013628540018427003a004c1488335097a000412d80350c660dcc5b988e516da06040808b468047007400680032626103c004800b003600d404d80a5078a109c00c8013051a54f41db937709fa25441129235024e5714ace8963129610042e48edb00c23cc47ca91ef0f8a3e447cf80750c7e033c575401d8036002c0008003006a003402380448037002c00c801d003603147ba401b801a000c00c80090016006c01184150c72109c0098c9f01620a42011c5a7088635c200ec4bd0016006401a8045013612c200dc0030016006c25e80450136022200dc01b000600d40a284270b92))) (q (q (ReplayFast.packedGroup 5 0x1454e8f7900f60b1c1a1802a8033002493e8009042a084c00686a70cce117416c812f04621f2401583f90d3a003c07e804280232be47b6400d801a0044a58801f00f6001400980cc8023003400f807100f600241b78f8d05b20082006c05d001a081403d800905b600ac16f9619002213f400381c104a21562008c205001201ec00b801d21fa0622006c05d002200240a8836f0686031c2fa801b008a00ac1858005038200649568227064600340f481050d9638d200cc019249230d200dc0c709fa017c0e082510031004603d800b0012006c00192cd00220072010c32f0055007600295750bbe563a008c009000a0b7c02780c926462a72006c1711401001600e80890042003400880052962004c0264021801a19640088005114e52c45c4894f00b600dc3ee807f00590036008800d000a007c03d8e8c80230ad4005821101110036002800d003a42947f38287003e0652006c00d002242947f3864b04fa50d40058219042e153c79e40118422264c176821a801b003401f83330022253412f8088801f007c2698680801b006401f802b00120d0400294b11992109c01987dc800b011c002800d1712103a006c00f0d4e0124004836f001a54b2007c04900120dbc007800b0432085c01089ff008900860078005008e00240058219042e27fc070800d171220fc895841308d611b2007c06b005e0074006894d011200241b1802104b6003c01382cb0fb244f401883f720dd00c607980cf14c9009e00e800d129a0124004836f0042096c02383df14ca033c1fb9053084e00c485284d91a2d003e017801d001a0104532800f084a00f2007c01d001a2534010825b019e4dec0058219003a00344a680210092002419a836f008e0f7c02881c3038a00e400c90a501be04942a790c1004e0e1c43f8d17001e06b201cc01d001a2534024800906de008402383df000a109c13e87dd20a60e3468b85a900720be2028c00b04320074006894d00420124004833506de011c1ef8b750032109c3ee9053071a0e8a020c02f003a00344a6808900120d8c010825b00820b2c3ec861514c90106006842515cd00be00e800d129a00bc68b847d14c900be00e802f214a0104006894d01120124010800906820d0c1b1825b008e0f7c00282cb0fae1f64400877914ca11e467685472636135ca1680790ade019a020c01d084e00344a6804900120dbc8298a6508fa0e8a017c01d001a253423f8a6480430024015800d009200741b780210112253412f826d002242944fa82171e790086024836f0056003400e8089129a097c1368011214a192c151943500d60682008c1a30ab10036024800906de) (ReplayFast.packedGroup 3 0x2dc0088d4107121ffc3bd801d16e219847be82c721d23ea2013c00f00690056011800516ce001c8a0800d002a04bc0138009005a4cb4b098680805b00ac0028b710cc200b41638f7c805b00145424027838207ac12a4013ab0207040094023800604bc0968023003b134c01a400d803a1a9c269800d0069007600e812d025e008e00980218006159200ec00700d6180200dc0690045006601a80038016006400d8009000a012c00190dd08524b342b6913322b2015c25581ec8033006c0048005056a0dbc025800321ba00642b6401b8012006c00686a70026005c2e6836f14f9006e0049133002e00342e686a70026)) (q (ReplayFast.packedGroup 2 0x2c50a82411dd603b401240018012018400180190012001c000400584b60012005c25b001d001e03b800a800b00340039141025a04bc00280030302005c0109323088249445b64005801a04bc00290a716ce1344013802c801b001c8a0801b07be04b4097802b001a00a401d8023000a004c5b38015004e) (ReplayFast.packedGroup 0 0x600d42b6803500020014a58801f00e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40192 : (runProg 6 (evenMask 217) (s40192,get4 s40192 0) p40192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h40 h70 h76 h80 h82 h84 h86 h88 h100 h104 h106 h118 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s40192 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7649,(R u1 Z3 1)⟩,⟨Z1085,(R Z5062 u84 84),Z1085,Z1085⟩,⟨Z1941,(R (R Z5611 u36 36) u100 100),Z1941,Z1941⟩,⟨Z2757,Z6628,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z238 65),Z3847,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1326,(R (R Z5196 u84 84) u86 86),Z1326,Z1326⟩,⟨Z2147,(R (R Z5775 u36 36) u100 100),Z2147,Z2147⟩,⟨(R Z3014 u106 106),(R (R (R Z6908 u18 18) u70 70) u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4310 u86 86),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1494,(R (R Z5297 u84 84) u106 106),Z1494,Z1494⟩,⟨Z2348,Z5855,Z2348,Z2348⟩,⟨Z3177,Z7127,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z726 15),Z4766,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5388 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),(R (R Z6172 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,(R (R Z7239 u18 18) u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3697,(R Z7687 u118 118),(R u65 Z29 65)⟩,⟨Z1181,(R Z5087 u86 86),Z1181,Z1181⟩,⟨Z2019,Z5662,Z2019,Z2019⟩,⟨(R u127 Z2837 127),(R Z6696 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3878,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1376,(R Z5222 u84 84),Z1376,Z1376⟩,⟨Z2211,Z5793,Z2211,Z2211⟩,⟨(R u127 Z3062 127),(R Z6981 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4474 u36 36) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1511,(R Z5327 u86 86),Z1511,Z1511⟩,⟨Z2364,Z5960,Z2364,Z2364⟩,⟨(R (R Z3229 u118 118) u128 128),(R Z7165 u118 118),(R (R Z3229 u118 118) u128 128),(R (R Z3229 u118 118) u128 128)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z4790 u86 86),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R Z1788 u36 36),(R Z5415 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2547 49),(R (R Z6203 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3500,(R (R Z7257 u18 18) u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,Z7745,(R u1 Z91 1)⟩,⟨Z1262,Z5147,Z1262,Z1262⟩,⟨(R u40 Z2050 40),(R (R Z5712 u36 36) u100 100),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u49 Z2921 49),(R (R Z6755 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u40 Z357 40),Z4154,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1403,(R Z5245 u84 84),Z1403,Z1403⟩,⟨Z2245,Z5813,Z2245,Z2245⟩,⟨Z3096,(R Z7023 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4561 u36 36) u100 100) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1538,(R Z5348 u86 86),Z1538,Z1538⟩,⟨Z2394,(R Z6063 u70 70),Z2394,Z2394⟩,⟨(R u127 Z3260 127),(R (R Z7187 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z941,(R (R Z4864 u36 36) u100 100),Z941,Z941⟩,⟨Z1894,(R (R Z5522 u36 36) u100 100),Z1894,Z1894⟩,⟨(R u113 Z2634 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3543,(R (R (R Z7285 u18 18) u82 82) u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3773,(R Z7817 u118 118),(R (R Z163 u12 12) u36 36)⟩,⟨Z1292,Z5166,Z1292,Z1292⟩,⟨Z2122,(R (R Z5759 u36 36) u100 100),Z2122,Z2122⟩,⟨Z2981,Z6870,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z447 65),(R Z4266 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1442 u84 84),(R (R (R Z5272 u36 36) u84 84) u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2319,Z5832,Z2319,Z2319⟩,⟨(R Z3123 u128 128),(R (R Z7047 u18 18) u82 82),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z690,Z4637,Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5372 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2454,Z6108,Z2454,Z2454⟩,⟨Z3319,(R (R Z7222 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R Z4885 u106 106),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u40 Z1925 40),Z5558,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6559,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3594,Z7431,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R Z7665 u118 118),(R u1 Z8 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5069 u84 84),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z1955,(R Z5618 u106 106),Z1955,Z1955⟩,⟨Z2773,Z6660,Z2773,Z2773⟩⟩,⟨⟨Z255,Z3858,Z255,Z255⟩,⟨(R Z1335 u82 82),(R (R Z5200 u84 84) u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2151,(R (R Z5779 u36 36) u100 100),Z2151,Z2151⟩,⟨Z3018,(R (R (R Z6913 u18 18) u70 70) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z524 15),Z4378,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1499,(R Z5307 u84 84),Z1499,Z1499⟩,⟨Z2352,Z5865,Z2352,Z2352⟩,⟨Z3198,Z7133,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z732 15),(R Z4770 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1735 u36 36),(R (R Z5397 u86 86) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2533 113),(R (R Z6183 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3413,(R (R Z7244 u18 18) u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3706,(R Z7695 u118 118),Z35⟩,⟨(R u88 Z1228 88),(R (R Z5117 u36 36) u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2027 u104 104),(R (R Z5666 u36 36) u100 100),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6719 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3882,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1387,(R Z5226 u84 84),Z1387,Z1387⟩,⟨Z2219,(R Z5797 u106 106),Z2219,Z2219⟩,⟨Z3073,(R (R Z6990 u70 70) u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z601 76),Z4498,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1515,(R Z5331 u86 86),Z1515,Z1515⟩,⟨Z2368,Z6000,Z2368,Z2368⟩,⟨(R u63 Z3235 63),(R (R Z7173 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4797 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,(R (R Z5464 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2575 113),(R (R Z6214 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3508,(R (R Z7264 u18 18) u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,Z7755,(R u65 Z115 65)⟩,⟨Z1268,(R (R Z5151 u36 36) u100 100),Z1268,Z1268⟩,⟨(R u40 (R Z2056 u36 36) 40),(R (R Z5716 u36 36) u100 100),(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R u113 Z2946 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),(R (R Z4191 u84 84) u86 86),(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨Z1412,(R Z5254 u84 84),Z1412,Z1412⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5818 u106 106),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3101,(R (R Z7032 u70 70) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4574 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1547 u86 86),(R Z5354 u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2398,(R Z6079 u70 70),Z2398,Z2398⟩,⟨(R u63 Z3265 63),(R (R Z7192 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z963,Z4868,Z963,Z963⟩,⟨Z1901,(R (R Z5542 u36 36) u100 100),Z1901,Z1901⟩,⟨Z2647,Z6348,Z2647,Z2647⟩,⟨Z3560,(R (R Z7289 u18 18) u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3795,Z7839,(R (R Z167 u12 12) u36 36)⟩,⟨Z1300,(R Z5174 u106 106),Z1300,Z1300⟩,⟨(R Z2134 u106 106),(R (R Z5763 u36 36) u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2989,(R (R (R Z6884 u18 18) u70 70) u82 82),Z2989,Z2989⟩⟩,⟨⟨Z455,(R (R (R Z4276 u36 36) u86 86) u100 100),Z455,Z455⟩,⟨Z1470,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1470,Z1470⟩,⟨Z2329,(R Z5838 u106 106),Z2329,Z2329⟩,⟨(R u63 Z3136 63),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z695,(R Z4650 u106 106),Z695,Z695⟩,⟨Z1629,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1629,Z1629⟩,⟨(R (R Z2501 u104 104) u128 128),Z6132,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3324,(R (R Z7226 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨Z1046,Z4890,Z1046,Z1046⟩,⟨Z1929,(R Z5571 u106 106),Z1929,Z1929⟩,⟨(R u49 Z2705 49),Z6572,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3615,Z7575,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R Z7676 u118 118),(R u65 Z19 65)⟩,⟨(R u88 Z1156 88),(R Z5076 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5648,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2778,Z6672,Z2778,Z2778⟩⟩,⟨⟨Z263,Z3863,Z263,Z263⟩,⟨(R Z1340 u82 82),(R (R Z5204 u84 84) u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2155,(R (R Z5783 u36 36) u100 100),Z2155,Z2155⟩,⟨(R u63 Z3037 63),(R Z6920 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4418,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1503,(R Z5311 u84 84),Z1503,Z1503⟩,⟨Z2356,(R (R Z5886 u18 18) u82 82),Z2356,Z2356⟩,⟨Z3203,(R Z7150 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z748 79),(R Z4775 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5402 u86 86) u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2537 113),(R (R Z6190 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,(R (R Z7248 u18 18) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,Z7722,(R u1 Z40 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5129,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u40 Z2033 40),(R (R Z5670 u36 36) u100 100),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2855,Z6742,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z335 79),Z4018,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1392,(R Z5230 u84 84),Z1392,Z1392⟩,⟨Z2235,(R Z5801 u106 106),Z2235,Z2235⟩,⟨Z3086,(R Z6997 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z611 76),(R Z4526 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1519,(R Z5335 u86 86),Z1519,Z1519⟩,⟨Z2377,(R Z6024 u118 118),Z2377,Z2377⟩,⟨(R u63 Z3247 63),(R (R Z7178 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4849 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1814 u100 100),(R (R Z5471 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2598 49),(R (R Z6220 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,(R (R Z7271 u18 18) u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,Z7759,(R u65 Z126 65)⟩,⟨Z1282,(R (R Z5155 u36 36) u100 100),Z1282,Z1282⟩,⟨Z2090,Z5743,Z2090,Z2090⟩,⟨(R u113 Z2955 113),Z6767,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1424,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1424,Z1424⟩,⟨(R u76 Z2278 76),Z5824,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3111,(R (R Z7037 u18 18) u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z658 79),Z4590,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1552 u86 86),(R Z5361 u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6087 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z7197 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z967 u84 84),Z4874,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1911,(R (R Z5546 u36 36) u100 100),Z1911,Z1911⟩,⟨Z2669,Z6464,Z2669,Z2669⟩,⟨Z3572,Z7295,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z194,Z3811,Z7845,Z194⟩,⟨(R Z1309 u18 18),Z5180,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2139,(R (R Z5767 u36 36) u100 100),Z2139,Z2139⟩,⟨Z2995,(R (R Z6899 u70 70) u118 118),Z2995,Z2995⟩⟩,⟨⟨(R Z482 u12 12),(R Z4280 u86 86),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1480,(R Z5282 u84 84),Z1480,Z1480⟩,⟨Z2339,(R Z5845 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z7113,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z704,Z4710,Z704,Z704⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z5380 u36 36) u86 86) u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2511 49),Z6148,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,(R (R Z7230 u18 18) u82 82),Z3351,Z3351⟩⟩,⟨⟨Z1065,Z4898,Z1065,Z1065⟩,⟨Z1933,(R (R Z5598 u36 36) u100 100),Z1933,Z1933⟩,⟨(R u49 Z2719 49),Z6600,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,Z7639,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,Z7681,(R u65 Z24 65)⟩,⟨(R u88 Z1162 88),(R (R Z5081 u86 86) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z1978 40),(R Z5656 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2815 63),(R Z6683 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z270,Z3873,Z270,Z270⟩,⟨Z1369,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1369,Z1369⟩,⟨Z2189,(R (R Z5787 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R Z6977 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4438,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1507,(R Z5318 u86 86),Z1507,Z1507⟩,⟨Z2360,Z5943,Z2360,Z2360⟩,⟨Z3222,(R Z7161 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z752 79),(R Z4781 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1763 u106 106),(R Z5411 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2542 49),(R (R Z6195 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3462,(R (R Z7253 u18 18) u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,Z7727,(R u65 Z65 65)⟩,⟨Z1236,Z5139,Z1236,Z1236⟩,⟨(R u40 Z2040 40),(R (R Z5708 u36 36) u100 100),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u88 Z2892 88),(R (R Z6751 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4126 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1396,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1396,Z1396⟩,⟨Z2240,Z5808,Z2240,Z2240⟩,⟨Z3092,(R Z7012 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z4553 u36 36) u100 100),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1530,(R Z5341 u86 86),Z1530,Z1530⟩,⟨Z2384,(R (R (R Z6035 u18 18) u70 70) u82 82),Z2384,Z2384⟩,⟨(R u127 Z3256 127),(R (R Z7183 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4860 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,(R Z5514 u106 106),Z1873,Z1873⟩,⟨(R u113 Z2623 113),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7765,(R u65 Z130 65)⟩,⟨Z1287,Z5161,Z1287,Z1287⟩,⟨Z2107,(R (R Z5755 u36 36) u100 100),Z2107,Z2107⟩,⟨Z2965,Z6842,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),(R Z4246 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1432 76),(R (R (R Z5268 u36 36) u84 84) u100 100),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2300,Z5828,Z2300,Z2300⟩,⟨(R Z3118 u128 128),(R (R Z7042 u18 18) u82 82),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z671,Z4610,Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5366 u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6100 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),(R (R Z7201 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z980,Z4880,Z980,Z980⟩,⟨Z1920,(R (R Z5550 u36 36) u100 100),Z1920,Z1920⟩,⟨Z2678,Z6539,Z2678,Z2678⟩,⟨Z3586,Z7340,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3817,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1318,Z5188,Z1318,Z1318⟩,⟨Z2143,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2143,Z2143⟩,⟨Z3006,(R (R (R Z6904 u18 18) u70 70) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u76 Z486 76),(R Z4298 u86 86),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1490,(R Z5288 u84 84),Z1490,Z1490⟩,⟨Z2343,(R Z5849 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z7117,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R Z4758 u36 36) u100 100),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5384 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6164 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R (R Z7235 u18 18) u82 82),Z3357,Z3357⟩⟩,⟨⟨(R Z1072 u86 86),(R Z5058 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1937 40),Z5606,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2744 113),Z6616,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3635,Z7644,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z7650 u118 118),(R u1 Z4 1)⟩,⟨Z1086,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1086,Z1086⟩,⟨Z1942,(R (R Z5613 u36 36) u100 100),Z1942,Z1942⟩,⟨Z2767,Z6655,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1327,(R (R Z5197 u84 84) u86 86),Z1327,Z1327⟩,⟨Z2148,(R (R Z5776 u36 36) u100 100),Z2148,Z2148⟩,⟨(R Z3015 u106 106),(R (R (R Z6909 u18 18) u70 70) u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4330 u36 36) u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1495,(R Z5299 u84 84),Z1495,Z1495⟩,⟨Z2349,Z5856,Z2349,Z2349⟩,⟨Z3194,Z7129,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z727 15),Z4767,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1712,(R Z5389 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2529 113),(R (R Z6174 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,(R (R Z7240 u18 18) u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3699,Z7689,(R u65 Z30 65)⟩,⟨(R u88 Z1216 88),(R (R Z5092 u36 36) u100 100),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2022,(R (R Z5663 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u127 Z2840 127),(R Z6703 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1381,(R Z5223 u84 84),Z1381,Z1381⟩,⟨Z2212,Z5794,Z2212,Z2212⟩,⟨(R u127 Z3063 127),(R Z6982 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4478,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1512,(R Z5328 u86 86),Z1512,Z1512⟩,⟨Z2365,(R (R Z5962 u18 18) u82 82),Z2365,Z2365⟩,⟨(R u63 Z3232 63),Z7166,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4791 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),(R Z5417 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2549 49),(R (R Z6204 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3503,(R (R Z7261 u18 18) u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R Z7746 u118 118),(R u1 Z92 1)⟩,⟨Z1264,(R (R Z5148 u36 36) u100 100),Z1264,Z1264⟩,⟨(R u40 (R Z2051 u36 36) 40),(R (R Z5713 u36 36) u100 100),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨(R u49 Z2932 49),(R (R Z6756 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u40 Z366 40),Z4186,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1405,(R Z5246 u84 84),Z1405,Z1405⟩,⟨Z2248,Z5814,Z2248,Z2248⟩,⟨Z3097,(R Z7026 u70 70),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1539,(R Z5350 u86 86),Z1539,Z1539⟩,⟨(R Z2395 u106 106),(R Z6064 u70 70),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3261 127),(R (R Z7189 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z960,(R (R Z4865 u36 36) u100 100),Z960,Z960⟩,⟨Z1896,(R (R Z5532 u36 36) u100 100),Z1896,Z1896⟩,⟨(R u113 Z2635 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R (R Z7286 u18 18) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3774,Z7833,(R Z164 u36 36)⟩,⟨Z1294,Z5170,Z1294,Z1294⟩,⟨(R Z2130 u106 106),(R (R Z5760 u36 36) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2984,Z6873,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z449 65),(R Z4270 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1447,Z1447⟩,⟨Z2326,Z5833,Z2326,Z2326⟩,⟨Z3124,(R (R Z7048 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨Z692,Z4638,Z692,Z692⟩,⟨Z1606,(R (R (R Z5373 u36 36) u86 86) u100 100),Z1606,Z1606⟩,⟨(R u40 Z2465 40),Z6120,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3320,(R (R Z7223 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨Z1023,(R Z4886 u106 106),Z1023,Z1023⟩,⟨(R u40 Z1926 40),Z5562,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6563 u118 118),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3595,(R Z7432 u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,Z7673,(R u1 Z9 1)⟩,⟨Z1129,(R Z5071 u84 84),Z1129,Z1129⟩,⟨(R (R Z1971 u104 104) u118 118),Z5623,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2774,Z6663,Z2774,Z2774⟩⟩,⟨⟨Z258,Z3860,Z258,Z258⟩,⟨(R Z1336 u82 82),(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2152,(R (R Z5780 u36 36) u100 100),Z2152,Z2152⟩,⟨(R u63 Z3024 63),(R (R (R Z6914 u18 18) u70 70) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4382 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,(R Z5308 u84 84),Z1500,Z1500⟩,⟨Z2353,Z5872,Z2353,Z2353⟩,⟨Z3200,Z7134,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z734 15),(R Z4771 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1736 u36 36),(R (R Z5398 u86 86) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2534 113),(R (R Z6184 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,(R (R Z7245 u18 18) u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,Z7696,(R u1 Z36 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5119,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2028 u104 104),(R (R Z5667 u36 36) u100 100),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z6729 u70 70) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3885,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1388,(R Z5227 u84 84),Z1388,Z1388⟩,⟨Z2223,(R Z5798 u106 106),Z2223,Z2223⟩,⟨Z3079,(R Z6993 u70 70),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z605 76),Z4510,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1516,(R Z5332 u86 86),Z1516,Z1516⟩,⟨Z2369,Z6008,Z2369,Z2369⟩,⟨(R u63 Z3237 63),(R (R Z7175 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4816 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1810,(R (R Z5465 u36 36) u100 100),Z1810,Z1810⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6215 u18 18) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3510,(R (R Z7267 u18 18) u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3745,Z7756,(R u65 Z116 65)⟩,⟨Z1273,(R (R Z5152 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2083,Z5723,Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,(R Z4202 u84 84),Z406,Z406⟩,⟨(R Z1420 u12 12),(R Z5255 u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5819 u106 106),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3105,(R Z7033 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4576 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1548 u86 86),(R (R Z5356 u86 86) u106 106),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2399 u106 106),(R Z6080 u70 70),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3266 63),(R (R Z7193 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z964 u84 84),(R Z4869 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1905,(R (R Z5543 u36 36) u100 100),Z1905,Z1905⟩,⟨Z2656,Z6420,Z2656,Z2656⟩,⟨Z3561,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3799,Z7841,(R u76 Z172 76)⟩,⟨Z1301,(R Z5175 u106 106),Z1301,Z1301⟩,⟨Z2135,(R (R Z5764 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2990,(R Z6891 u70 70),Z2990,Z2990⟩⟩,⟨⟨Z459,(R Z4277 u86 86),Z459,Z459⟩,⟨Z1471,(R Z5277 u84 84),Z1471,Z1471⟩,⟨Z2330,(R Z5839 u106 106),Z2330,Z2330⟩,⟨(R u63 Z3140 63),(R (R Z7052 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z696,(R Z4654 u106 106),Z696,Z696⟩,⟨(R Z1630 u24 24),(R (R (R Z5377 u36 36) u86 86) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6136,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3325,(R (R Z7227 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨Z1048,Z4892,Z1048,Z1048⟩,⟨Z1930,Z5577,Z1930,Z1930⟩,⟨(R u49 Z2706 49),Z6580,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3616,Z7633,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,Z7677,(R u65 Z20 65)⟩,⟨(R u88 Z1158 88),(R Z5077 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5652,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2779,Z6675,Z2779,Z2779⟩⟩,⟨⟨Z267,Z3864,Z267,Z267⟩,⟨Z1341,(R (R Z5205 u84 84) u86 86),Z1341,Z1341⟩,⟨Z2156,(R (R Z5784 u36 36) u100 100),Z2156,Z2156⟩,⟨(R u127 Z3045 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4422,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1504,(R Z5312 u84 84),Z1504,Z1504⟩,⟨Z2357,Z5915,Z2357,Z2357⟩,⟨Z3209,Z7158,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z749 79),(R Z4776 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5406 u86 86),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2538 113),(R (R Z6191 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R (R Z7249 u18 18) u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,Z7723,(R u1 Z42 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5136,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u40 Z2034 40),(R (R Z5671 u36 36) u100 100),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2859,Z6747,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),Z4034,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1393,(R Z5231 u84 84),Z1393,Z1393⟩,⟨Z2236,Z5803,Z2236,Z2236⟩,⟨Z3087,(R Z6998 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4530,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1520,(R Z5336 u86 86),Z1520,Z1520⟩,⟨Z2378,(R Z6031 u70 70),Z2378,Z2378⟩,⟨(R u127 Z3253 127),(R (R Z7179 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4850,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1815 u100 100),Z5510,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2610 49),(R (R Z6222 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,(R (R Z7278 u18 18) u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R Z7761 u118 118),(R u65 Z127 65)⟩,⟨Z1283,(R (R Z5156 u36 36) u100 100),Z1283,Z1283⟩,⟨Z2095,Z5748,Z2095,Z2095⟩,⟨(R u113 Z2956 113),Z6819,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4218 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u76 Z1426 76),(R Z5259 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2287 76),Z5825,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3112,(R (R Z7038 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z659 79),(R Z4593 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5362 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6094 u70 70) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7198 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z969,Z4875,Z969,Z969⟩,⟨Z1912,(R (R Z5547 u36 36) u100 100),Z1912,Z1912⟩,⟨(R Z2670 u36 36),Z6472,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3575,Z7306,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3813,(R Z7852 u118 118),(R u1 Z199 1)⟩,⟨(R Z1310 u18 18),Z5183,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2140,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2140,Z2140⟩,⟨Z2998,(R Z6900 u70 70),Z2998,Z2998⟩⟩,⟨⟨(R Z483 u12 12),(R Z4282 u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1481,(R Z5283 u84 84),Z1481,Z1481⟩,⟨Z2340,(R Z5846 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3154 127),Z7114,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z707,Z4718,Z707,Z707⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2515 49),Z6152,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R (R Z7232 u18 18) u82 82),Z3352,Z3352⟩⟩,⟨⟨Z1069,Z4899,Z1069,Z1069⟩,⟨Z1934,Z5599,Z1934,Z1934⟩,⟨(R u113 Z2738 113),Z6608,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,Z7640,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,Z7684,(R u65 Z25 65)⟩,⟨Z1167,(R Z5083 u86 86),Z1167,Z1167⟩,⟨(R u40 Z1983 40),Z5658,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z2824 63),(R Z6684 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z271,Z3874,Z271,Z271⟩,⟨Z1370,(R Z5213 u84 84),Z1370,Z1370⟩,⟨Z2191,(R (R Z5788 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R Z6978 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4454,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1508,(R (R Z5320 u86 86) u106 106),Z1508,Z1508⟩,⟨Z2361,(R Z5947 u118 118),Z2361,Z2361⟩,⟨(R (R Z3224 u118 118) u128 128),Z7162,(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4782 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R Z5412 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2543 49),(R (R Z6196 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3463,(R (R Z7254 u18 18) u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,Z7729,(R u65 Z70 65)⟩,⟨Z1238,Z5143,Z1238,Z1238⟩,⟨(R u40 Z2044 40),(R (R Z5709 u36 36) u100 100),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R Z6752 u18 18) u82 82),(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z2906 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z346 79),Z4138,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1398,(R Z5238 u84 84),Z1398,Z1398⟩,⟨Z2241,Z5810,Z2241,Z2241⟩,⟨Z3093,(R Z7013 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z4554 u36 36) u100 100),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1532,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1532,Z1532⟩,⟨Z2388,(R (R (R Z6036 u18 18) u70 70) u82 82),Z2388,Z2388⟩,⟨(R u127 Z3257 127),(R (R Z7184 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z917,(R (R (R Z4861 u36 36) u100 100) u106 106),Z917,Z917⟩,⟨Z1885,Z5515,Z1885,Z1885⟩,⟨(R u113 Z2624 113),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3538,(R (R Z7282 u18 18) u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z139,Z3764,(R Z7766 u118 118),Z139⟩,⟨Z1288,Z5163,Z1288,Z1288⟩,⟨Z2108,(R (R Z5756 u36 36) u100 100),Z2108,Z2108⟩,⟨Z2966,Z6844,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z440 65),(R Z4250 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1433,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1433,Z1433⟩,⟨Z2303,Z5829,Z2303,Z2303⟩,⟨(R Z3119 u128 128),(R (R Z7043 u18 18) u82 82),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z682,Z4612,Z682,Z682⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5368 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6102 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R (R Z7215 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z990,Z4881,Z990,Z990⟩,⟨Z1922,(R Z5552 u106 106),Z1922,Z1922⟩,⟨Z2684,Z6547,Z2684,Z2684⟩,⟨Z3589,(R Z7341 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1320,Z5189,Z1320,Z1320⟩,⟨Z2144,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2144,Z2144⟩,⟨Z3009,(R (R (R Z6905 u18 18) u70 70) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u76 Z488 76),(R Z4302 u86 86),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1491,(R Z5289 u84 84),Z1491,Z1491⟩,⟨Z2344,(R Z5850 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3165 127),Z7118,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4761 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5385 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),Z6166,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R Z1074 u86 86),(R Z5059 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1938 40),(R (R Z5608 u36 36) u100 100),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2745 113),Z6619,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3637,Z7646,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7651,(R u1 Z5 1)⟩,⟨Z1096,(R Z5064 u84 84),Z1096,Z1096⟩,⟨Z1943,(R (R Z5614 u36 36) u100 100),Z1943,Z1943⟩,⟨Z2768,Z6656,Z2768,Z2768⟩⟩,⟨⟨(R Z244 u70 70),Z3849,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1330,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),Z1330,Z1330⟩,⟨Z2149,(R (R Z5777 u36 36) u100 100),Z2149,Z2149⟩,⟨(R Z3016 u106 106),(R (R (R Z6911 u18 18) u70 70) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z502,Z4370,Z502,Z502⟩,⟨Z1496,(R Z5302 u84 84),Z1496,Z1496⟩,⟨Z2350,Z5857,Z2350,Z2350⟩,⟨Z3195,Z7131,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4768 u84 84) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1733 u36 36),(R Z5393 u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2530 113),(R (R Z6175 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R (R Z7242 u18 18) u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3701,Z7691,(R u65 Z31 65)⟩,⟨(R u88 Z1217 88),Z5103,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2024 u104 104),(R (R Z5664 u36 36) u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),(R Z6712 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3880,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1382,(R Z5224 u84 84),Z1382,Z1382⟩,⟨Z2217,Z5795,Z2217,Z2217⟩,⟨Z3068,(R Z6984 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z599 76),Z4482,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1513,(R Z5329 u86 86),Z1513,Z1513⟩,⟨Z2366,(R (R Z5963 u18 18) u82 82),Z2366,Z2366⟩,⟨(R u63 Z3233 63),Z7169,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4792 u86 86) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,(R (R Z5421 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2569 113),(R (R Z6211 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3505,(R (R Z7262 u18 18) u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,Z7747,(R u1 Z103 1)⟩,⟨Z1265,(R (R Z5149 u36 36) u100 100),Z1265,Z1265⟩,⟨(R u40 (R Z2052 u36 36) 40),(R (R Z5714 u36 36) u100 100),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R u113 Z2940 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4189 u84 84) u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1407,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1407,Z1407⟩,⟨Z2254,Z5816,Z2254,Z2254⟩,⟨Z3099,(R Z7027 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4565 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1542,(R Z5352 u86 86),Z1542,Z1542⟩,⟨(R Z2396 u106 106),(R Z6067 u70 70),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3262 127),(R (R Z7190 u18 18) u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z961,(R (R Z4866 u36 36) u100 100),Z961,Z961⟩,⟨Z1899,Z5533,Z1899,Z1899⟩,⟨(R u113 Z2636 113),Z6272,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3557,(R (R Z7287 u18 18) u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3793,(R Z7835 u118 118),(R (R Z165 u12 12) u36 36)⟩,⟨Z1295,(R Z5172 u106 106),Z1295,Z1295⟩,⟨(R Z2131 u106 106),(R (R (R Z5761 u36 36) u100 100) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2986,Z6877,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4273 u36 36) u86 86) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1452,Z1452⟩,⟨Z2327,Z5834,Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R (R Z7049 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z693,Z4646,Z693,Z693⟩,⟨(R Z1627 u24 24),(R (R (R Z5374 u36 36) u86 86) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u40 Z2469 40),Z6124,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3321,(R (R Z7224 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨Z1025,(R Z4887 u106 106),Z1025,Z1025⟩,⟨(R u40 Z1927 40),(R Z5568 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6564 u118 118),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3613,Z7433,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z7674,(R u1 Z12 1)⟩,⟨(R Z1153 u24 24),(R Z5072 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5632 u106 106),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2776,(R Z6667 u118 118),Z2776,Z2776⟩⟩,⟨⟨Z261,Z3861,Z261,Z261⟩,⟨(R Z1338 u82 82),(R (R Z5202 u84 84) u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2153,(R (R Z5781 u36 36) u100 100),Z2153,Z2153⟩,⟨(R u63 Z3025 63),(R (R (R (R Z6915 u18 18) u70 70) u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4390,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1501,(R Z5309 u84 84),Z1501,Z1501⟩,⟨Z2354,Z5875,Z2354,Z2354⟩,⟨Z3201,(R Z7135 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z741 15),(R Z4772 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1737,(R (R Z5399 u86 86) u106 106),Z1737,Z1737⟩,⟨(R u113 Z2535 113),(R (R Z6186 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3418,(R (R (R Z7246 u18 18) u82 82) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R Z7710 u118 118),(R u1 Z37 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5127,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2029,(R (R Z5668 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u127 Z2850 127),(R (R Z6731 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3886,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1389,(R (R Z5228 u84 84) u106 106),Z1389,Z1389⟩,⟨Z2224,(R Z5799 u106 106),Z2224,Z2224⟩,⟨Z3082,(R Z6995 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R u76 Z606 76),Z4518,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1517,(R (R Z5333 u86 86) u106 106),Z1517,Z1517⟩,⟨Z2372,Z6015,Z2372,Z2372⟩,⟨(R u63 Z3239 63),(R (R Z7176 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4828 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1812 u100 100),(R (R (R Z5466 u36 36) u100 100) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2594,(R (R Z6216 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3512,(R (R Z7269 u18 18) u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,(R Z7757 u118 118),(R u65 Z117 65)⟩,⟨Z1274,(R (R Z5153 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2084,(R Z5736 u106 106),Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4206 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1421,(R Z5256 u84 84),Z1421,Z1421⟩,⟨Z2274,(R Z5820 u106 106),Z2274,Z2274⟩,⟨Z3106,(R (R Z7034 u70 70) u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4582 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1550 u86 86),(R Z5358 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2400 u106 106),(R Z6083 u70 70),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3267 63),(R (R Z7194 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z965 u84 84),Z4872,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1906,(R (R (R Z5544 u36 36) u100 100) u106 106),Z1906,Z1906⟩,⟨Z2665,(R Z6444 u118 118),Z2665,Z2665⟩,⟨Z3563,(R (R Z7291 u18 18) u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3800,(R Z7842 u118 118),(R u76 Z178 76)⟩,⟨Z1304,(R Z5176 u106 106),Z1304,Z1304⟩,⟨Z2137,(R (R Z5765 u36 36) u100 100),Z2137,Z2137⟩,⟨Z2991,(R Z6893 u70 70),Z2991,Z2991⟩⟩,⟨⟨Z478,(R Z4278 u86 86),Z478,Z478⟩,⟨Z1478,(R (R Z5278 u84 84) u106 106),Z1478,Z1478⟩,⟨Z2331,(R Z5843 u106 106),Z2331,Z2331⟩,⟨(R u127 Z3151 127),Z7108,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z697,(R Z4658 u106 106),Z697,Z697⟩,⟨(R Z1631 u24 24),(R (R (R Z5378 u36 36) u86 86) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6140,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3326,(R (R Z7228 u18 18) u82 82),Z3326,Z3326⟩⟩,⟨⟨Z1063,Z4894,Z1063,Z1063⟩,⟨Z1931,Z5583,Z1931,Z1931⟩,⟨(R u49 Z2707 49),Z6584,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3617,Z7637,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,Z7679,(R u65 Z21 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z5653 u36 36) u100 100),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z2806,Z6676,Z2806,Z2806⟩⟩,⟨⟨Z268,Z3866,Z268,Z268⟩,⟨Z1364,(R (R Z5206 u84 84) u86 86),Z1364,Z1364⟩,⟨Z2159,(R (R Z5785 u36 36) u100 100),Z2159,Z2159⟩,⟨(R u127 Z3049 127),(R Z6972 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4426,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1505,(R Z5313 u86 86),Z1505,Z1505⟩,⟨Z2358,Z5931,Z2358,Z2358⟩,⟨Z3210,Z7159,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4777 u84 84) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1761 u100 100),(R Z5408 u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2540 113),(R (R Z6192 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R (R Z7251 u18 18) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,Z7724,(R u1 Z44 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5137,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u40 Z2038 40),(R Z5673 u106 106),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u40 Z2865 40),(R (R Z6748 u18 18) u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u79 Z341 79),Z4038,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1394,(R Z5234 u84 84),Z1394,Z1394⟩,⟨Z2237,Z5804,Z2237,Z2237⟩,⟨Z3088,(R (R Z6999 u70 70) u118 118),Z3088,Z3088⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4538,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1527,(R Z5337 u86 86),Z1527,Z1527⟩,⟨Z2382,(R Z6032 u70 70),Z2382,Z2382⟩,⟨(R u127 Z3254 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4855,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R (R Z5511 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2621 113),(R (R Z6223 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3525,(R (R Z7279 u18 18) u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,Z7762,(R u65 Z128 65)⟩,⟨Z1285,(R Z5158 u106 106),Z1285,Z1285⟩,⟨Z2102,(R (R Z5753 u36 36) u100 100),Z2102,Z2102⟩,⟨(R u113 Z2958 113),Z6826,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4226 u84 84) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1427,(R Z5264 u84 84),Z1427,Z1427⟩,⟨(R (R Z2289 u100 100) u106 106),Z5826,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3113,(R (R Z7040 u18 18) u82 82),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z660 79),(R Z4594 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6095 u70 70) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z7199 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z978,(R Z4876 u106 106),Z978,Z978⟩,⟨Z1918,(R (R Z5548 u36 36) u100 100),Z1918,Z1918⟩,⟨(R Z2671 u36 36),Z6495,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3578,Z7320,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3814,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1315,Z5185,Z1315,Z1315⟩,⟨Z2141,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2141,Z2141⟩,⟨Z3002,(R (R (R Z6901 u18 18) u70 70) u82 82),Z3002,Z3002⟩⟩,⟨⟨Z484,(R (R Z4286 u86 86) u106 106),Z484,Z484⟩,⟨Z1482,(R Z5284 u84 84),Z1482,Z1482⟩,⟨Z2341,(R Z5847 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3162 127),Z7115,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z716,(R Z4751 u84 84),Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5382 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2517 49),Z6155,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3353,(R (R Z7233 u18 18) u82 82),Z3353,Z3353⟩⟩,⟨⟨(R Z1070 u86 86),Z4901,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1935 40),(R Z5601 u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2739 113),Z6611,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,(R Z7641 u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3692,(R Z7685 u118 118),(R u65 Z26 65)⟩,⟨Z1171,(R Z5084 u86 86),Z1171,Z1171⟩,⟨Z2015,Z5659,Z2015,Z2015⟩,⟨(R u63 Z2826 63),Z6688,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z272,Z3875,Z272,Z272⟩,⟨Z1371,(R Z5218 u84 84),Z1371,Z1371⟩,⟨Z2203,(R Z5789 u106 106),Z2203,Z2203⟩,⟨(R u127 Z3057 127),(R Z6979 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4466,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1509,(R Z5323 u86 86),Z1509,Z1509⟩,⟨Z2362,(R Z5955 u70 70),Z2362,Z2362⟩,⟨(R (R Z3225 u118 118) u128 128),Z7163,(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4783 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1786 u36 36),(R Z5413 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2544 49),(R (R Z6199 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3726,Z7731,(R (R Z87 u70 70) u82 82)⟩,⟨Z1259,Z5144,Z1259,Z1259⟩,⟨(R u40 Z2045 40),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2912,(R (R Z6753 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨Z349,Z4142,Z349,Z349⟩,⟨Z1399,(R (R Z5240 u84 84) u106 106),Z1399,Z1399⟩,⟨Z2242,Z5811,Z2242,Z2242⟩,⟨Z3094,(R (R Z7014 u70 70) u118 118),Z3094,Z3094⟩⟩,⟨⟨Z618,(R (R Z4556 u36 36) u100 100),Z618,Z618⟩,⟨Z1533,(R Z5343 u86 86),Z1533,Z1533⟩,⟨Z2389,(R Z6052 u70 70),Z2389,Z2389⟩,⟨(R u127 Z3258 127),(R (R Z7185 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z922,(R (R Z4862 u36 36) u100 100),Z922,Z922⟩,⟨Z1892,Z5517,Z1892,Z1892⟩,⟨(R u113 Z2632 113),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3539,(R (R Z7283 u18 18) u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z7767,Z141⟩,⟨Z1289,Z5164,Z1289,Z1289⟩,⟨Z2109,(R (R Z5757 u36 36) u100 100),Z2109,Z2109⟩,⟨Z2977,Z6847,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z441 65),(R Z4258 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1436 76),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2316,Z5830,Z2316,Z2316⟩,⟨(R Z3120 u128 128),(R (R Z7044 u18 18) u82 82),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z688,Z4630,Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5369 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6103 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R (R Z7216 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R Z4883 u106 106),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1923,Z5554,Z1923,Z1923⟩,⟨(R Z2694 u100 100),Z6548,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3591,Z7342,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1321,(R (R Z5194 u84 84) u86 86),Z1321,Z1321⟩,⟨Z2145,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2145,Z2145⟩,⟨(R Z3012 u106 106),(R (R (R Z6906 u18 18) u70 70) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z491,(R Z4306 u86 86),Z491,Z491⟩,⟨Z1492,(R (R Z5294 u84 84) u106 106),Z1492,Z1492⟩,⟨Z2345,(R Z5852 u106 106),Z2345,Z2345⟩,⟨(R u127 Z3166 127),Z7123,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4763,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5386 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z6168,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,(R (R Z7237 u18 18) u82 82),Z3372,Z3372⟩⟩,⟨⟨Z1075,(R Z5060 u84 84),Z1075,Z1075⟩,⟨(R u40 Z1939 40),(R (R Z5609 u36 36) u100 100),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R Z2750 u118 118),(R Z6623 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3639,Z7647,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R Z7658 u118 118),(R u1 Z7 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5066 u84 84) u106 106),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z1944,(R (R Z5615 u36 36) u100 100),Z1944,Z1944⟩,⟨Z2769,Z6659,Z2769,Z2769⟩⟩,⟨⟨Z250,Z3854,Z250,Z250⟩,⟨Z1333,(R (R Z5199 u84 84) u86 86),Z1333,Z1333⟩,⟨Z2150,(R (R Z5778 u36 36) u100 100),Z2150,Z2150⟩,⟨(R Z3017 u106 106),(R (R (R Z6912 u18 18) u70 70) u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z510 u106 106),Z4374,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1497,(R Z5303 u84 84),Z1497,Z1497⟩,⟨Z2351,Z5864,Z2351,Z2351⟩,⟨Z3197,Z7132,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z731 15),(R Z4769 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1734 u36 36),(R Z5394 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2531 113),(R (R Z6176 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R (R Z7243 u18 18) u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,Z7692,(R u65 Z34 65)⟩,⟨(R u88 Z1218 88),(R (R Z5105 u36 36) u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2025 u104 104),(R (R (R Z5665 u36 36) u100 100) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),(R (R (R Z6714 u18 18) u70 70) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3881,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1383,(R (R (R Z5225 u36 36) u84 84) u100 100),Z1383,Z1383⟩,⟨Z2218,(R Z5796 u106 106),Z2218,Z2218⟩,⟨Z3071,(R Z6989 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z600 76),(R Z4486 u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1514,(R (R (R Z5330 u36 36) u86 86) u100 100),Z1514,Z1514⟩,⟨Z2367,(R (R Z5964 u18 18) u82 82),Z2367,Z2367⟩,⟨(R u63 Z3234 63),Z7171,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4795 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,Z5422,Z1808,Z1808⟩,⟨(R u113 Z2570 113),(R (R Z6212 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3506,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,Z7754,(R u1 Z104 1)⟩,⟨Z1267,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1267,Z1267⟩,⟨(R u40 (R Z2053 u36 36) 40),(R (R Z5715 u36 36) u100 100),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u113 Z2943 113),(R (R Z6759 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4190 u84 84) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1409,(R (R Z5251 u84 84) u106 106),Z1409,Z1409⟩,⟨(R Z2263 u36 36),(R Z5817 u106 106),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3100,(R (R Z7029 u70 70) u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4568 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1545,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1545,Z1545⟩,⟨(R Z2397 u106 106),(R Z6072 u70 70),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R (R u127 Z3263 127) u128 128),(R (R Z7191 u18 18) u82 82),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z962,(R (R Z4867 u36 36) u100 100),Z962,Z962⟩,⟨Z1900,(R Z5535 u106 106),Z1900,Z1900⟩,⟨Z2645,Z6292,Z2645,Z2645⟩,⟨Z3559,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3794,Z7836,(R (R Z166 u12 12) u36 36)⟩,⟨Z1298,(R Z5173 u106 106),Z1298,Z1298⟩,⟨(R Z2133 u106 106),(R (R Z5762 u36 36) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2988,Z6880,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1468,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1468,Z1468⟩,⟨Z2328,Z5835,Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R (R Z7050 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,(R Z4649 u106 106),Z694,Z694⟩,⟨(R Z1628 u24 24),(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2477,Z6131,Z2477,Z2477⟩,⟨Z3323,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z1032,(R Z4888 u106 106),Z1032,Z1032⟩,⟨(R u40 Z1928 40),(R Z5569 u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6568,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3614,Z7567,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,Z7675,(R u1 Z18 1)⟩,⟨(R Z1154 u24 24),(R Z5074 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5636 u106 106),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z2777,(R Z6668 u118 118),Z2777,Z2777⟩⟩,⟨⟨Z262,Z3862,Z262,Z262⟩,⟨(R Z1339 u82 82),(R (R Z5203 u84 84) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2154,(R (R Z5782 u36 36) u100 100),Z2154,Z2154⟩,⟨(R u63 Z3036 63),(R (R (R Z6916 u18 18) u70 70) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4406,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1502,(R Z5310 u84 84),Z1502,Z1502⟩,⟨Z2355,Z5882,Z2355,Z2355⟩,⟨Z3202,Z7136,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1757,(R (R Z5401 u86 86) u106 106),Z1757,Z1757⟩,⟨(R u113 Z2536 113),(R (R Z6188 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,(R (R Z7247 u18 18) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,Z7718,(R u1 Z39 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5128 u36 36) u100 100),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u40 Z2032 40),(R (R Z5669 u36 36) u100 100),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u127 Z2852 127),Z6738,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4010 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1390,(R Z5229 u84 84),Z1390,Z1390⟩,⟨Z2229,(R Z5800 u106 106),Z2229,Z2229⟩,⟨Z3085,(R Z6996 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z607 76),Z4522,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1518,(R Z5334 u86 86),Z1518,Z1518⟩,⟨Z2376,(R Z6023 u118 118),Z2376,Z2376⟩,⟨(R u63 Z3242 63),(R (R Z7177 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4839 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1813 u100 100),(R (R Z5469 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2597 49),(R (R Z6219 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3515,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,Z7758,(R u65 Z118 65)⟩,⟨Z1280,(R (R Z5154 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2086,(R Z5737 u106 106),Z2086,Z2086⟩,⟨(R u113 Z2953 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4210 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1423 76),(R Z5257 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2275 76),(R Z5821 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3107,(R (R Z7036 u70 70) u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4584 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1551 u86 86),(R Z5359 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2401,(R Z6084 u70 70),Z2401,Z2401⟩,⟨(R u63 Z3268 63),(R (R Z7196 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z966 u84 84),Z4873,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1907,(R (R Z5545 u36 36) u100 100),Z1907,Z1907⟩,⟨(R Z2668 u36 36),Z6448,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3569,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3810,(R Z7844 u118 118),(R (R Z190 u84 84) u100 100)⟩,⟨Z1307,(R Z5177 u106 106),Z1307,Z1307⟩,⟨Z2138,(R (R Z5766 u36 36) u100 100),Z2138,Z2138⟩,⟨Z2992,(R Z6895 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R Z481 u12 12),(R Z4279 u86 86),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1479,(R Z5281 u84 84),Z1479,Z1479⟩,⟨Z2338,(R Z5844 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3152 127),Z7112,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z703,(R Z4666 u106 106),Z703,Z703⟩,⟨(R u88 Z1643 88),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2510 49),Z6147,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,(R (R Z7229 u18 18) u82 82),Z3328,Z3328⟩⟩,⟨⟨Z1064,Z4895,Z1064,Z1064⟩,⟨Z1932,Z5587,Z1932,Z1932⟩,⟨(R u49 Z2712 49),(R Z6595 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3618,Z7638,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R Z7680 u118 118),(R u65 Z22 65)⟩,⟨(R u88 Z1161 88),(R Z5079 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1977,Z5654,Z1977,Z1977⟩,⟨(R u63 Z2814 63),Z6679,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z269,Z3868,Z269,Z269⟩,⟨Z1366,(R (R Z5207 u84 84) u86 86),Z1366,Z1366⟩,⟨Z2161,(R (R Z5786 u36 36) u100 100),Z2161,Z2161⟩,⟨(R u127 Z3050 127),(R Z6974 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4430 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1506,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1506,Z1506⟩,⟨Z2359,Z5939,Z2359,Z2359⟩,⟨Z3213,Z7160,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z751 79),(R Z4780 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5410 u86 86),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2541,(R (R Z6194 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3458,(R (R Z7252 u18 18) u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,Z7726,(R u65 Z63 65)⟩,⟨Z1235,(R (R Z5138 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u40 Z2039 40),Z5700,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u40 Z2871 40),(R (R Z6749 u18 18) u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4122 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1395,(R Z5236 u84 84),Z1395,Z1395⟩,⟨Z2238,Z5807,Z2238,Z2238⟩,⟨Z3091,(R Z7000 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4550,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1529,(R Z5339 u86 86),Z1529,Z1529⟩,⟨Z2383,(R (R (R Z6034 u18 18) u70 70) u82 82),Z2383,Z2383⟩,⟨(R u127 Z3255 127),(R (R Z7182 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4859 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5512,Z1871,Z1871⟩,⟨(R u113 Z2622 113),(R (R Z6224 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3528,(R (R Z7280 u18 18) u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R Z7764 u118 118),(R u65 Z129 65)⟩,⟨Z1286,Z5160,Z1286,Z1286⟩,⟨Z2104,(R (R (R Z5754 u36 36) u100 100) u106 106),Z2104,Z2104⟩,⟨Z2961,Z6828,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),(R Z4238 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1430 76),(R Z5266 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨Z3117,(R (R Z7041 u18 18) u82 82),Z3117,Z3117⟩⟩,⟨⟨Z669,Z4606,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5364 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6096 u70 70) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z979,Z4879,Z979,Z979⟩,⟨Z1919,(R (R Z5549 u36 36) u100 100),Z1919,Z1919⟩,⟨(R Z2673 u36 36),Z6511,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3581,Z7333,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3816,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1317,Z5186,Z1317,Z1317⟩,⟨Z2142,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2142,Z2142⟩,⟨Z3004,(R (R (R Z6902 u18 18) u70 70) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R Z485 u12 12),(R Z4290 u86 86),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1483,(R (R Z5285 u84 84) u106 106),Z1483,Z1483⟩,⟨Z2342,(R Z5848 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R Z7116 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4757,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5383 u86 86) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),Z6156,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3355,(R (R Z7234 u18 18) u82 82),Z3355,Z3355⟩⟩,⟨⟨(R Z1071 u86 86),(R (R Z5057 u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1936 40),Z5604,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2743 113),Z6612,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,Z7642,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3694,Z7686,(R u65 Z28 65)⟩,⟨Z1174,(R Z5086 u86 86),Z1174,Z1174⟩,⟨Z2016,Z5661,Z2016,Z2016⟩,⟨(R u127 Z2834 127),(R Z6695 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z273,Z3876,Z273,Z273⟩,⟨Z1375,(R Z5221 u84 84),Z1375,Z1375⟩,⟨Z2210,Z5792,Z2210,Z2210⟩,⟨(R u127 Z3061 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4470,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1510,(R Z5325 u86 86),Z1510,Z1510⟩,⟨Z2363,(R Z5956 u70 70),Z2363,Z2363⟩,⟨(R (R Z3227 u118 118) u128 128),Z7164,(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),(R Z5414 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2546 49),(R (R Z6200 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,(R (R Z7256 u18 18) u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z7744,Z88⟩,⟨Z1260,Z5146,Z1260,Z1260⟩,⟨(R u40 Z2046 40),(R (R Z5711 u36 36) u100 100),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u49 Z2920 49),(R (R Z6754 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,⟨Z1401,(R Z5243 u84 84),Z1401,Z1401⟩,⟨Z2243,Z5812,Z2243,Z2243⟩,⟨Z3095,(R Z7015 u70 70),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4558 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,(R (R Z5345 u86 86) u106 106),Z1536,Z1536⟩,⟨Z2390,(R Z6056 u70 70),Z2390,Z2390⟩,⟨(R u127 Z3259 127),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z940,(R (R Z4863 u36 36) u100 100),Z940,Z940⟩,⟨Z1893,Z5520,Z1893,Z1893⟩,⟨(R u113 Z2633 113),(R (R Z6230 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,(R (R Z7284 u18 18) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3767,(R Z7768 u118 118),(R Z162 u12 12)⟩,⟨Z1291,(R Z5165 u106 106),Z1291,Z1291⟩,⟨Z2121,(R (R Z5758 u36 36) u100 100),Z2121,Z2121⟩,⟨Z2978,Z6869,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),(R Z4262 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1439 76),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2318,Z5831,Z2318,Z2318⟩,⟨(R Z3122 u128 128),(R (R Z7045 u18 18) u82 82),(R Z3122 u128 128),(R Z3122 u128 128)⟩⟩,⟨⟨Z689,Z4634,Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5371 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6104 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,(R (R Z7217 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R Z995 u24 24),(R Z4884 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1924,Z5555,Z1924,Z1924⟩,⟨(R Z2695 u84 84),Z6555,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3593,Z7365,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3842,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1324,(R (R Z5195 u84 84) u86 86),Z1324,Z1324⟩,⟨Z2146,(R (R Z5774 u36 36) u100 100),Z2146,Z2146⟩,⟨Z3013,(R (R (R Z6907 u18 18) u70 70) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u76 Z496 76),(R Z4308 u86 86),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1493,(R (R Z5296 u84 84) u106 106),Z1493,Z1493⟩,⟨Z2347,Z5853,Z2347,Z2347⟩,⟨Z3175,Z7125,Z3175,Z3175⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4764,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5387 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),(R (R Z6170 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3373,(R (R Z7238 u18 18) u82 82),Z3373,Z3373⟩⟩,⟨⟨Z1084,(R Z5061 u84 84),Z1084,Z1084⟩,⟨(R u40 Z1940 40),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2756,(R Z6624 u118 118),Z2756,Z2756⟩,⟨Z3641,Z7648,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40192 ok40192)
