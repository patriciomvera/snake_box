import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s35811 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473693) (lf 936830093601931284) (lf 90117)) (node (lf 8117414157133615939732) (lf 9150404794865009737744) (lf 115462680232016) (lf 8117414157133615939732)) (node (lf 103916399648939) (lf 981886979388538938) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 14966931530) (lf 794719) (lf 794719))) (node (node (lf 40134926082057) (lf 3391821) (lf 11006738468) (lf 40134926082057)) (node (lf 30239724199943) (lf 1008923970718318616) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575865442498) (lf 1004406080123928584) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 7231862342004387381256) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 3383707) (lf 101162317971504) (lf 1187857)) (node (lf 33538393350187) (lf 116559507521576) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 122605479493652) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 9127690248) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838675991) (lf 14228414548) (lf 7674755362948341383224) (lf 5838675991)) (node (lf 31339638579221) (lf 11677368366) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653250196) (lf 12819251250) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153060609204125884) (lf 7674755338759085572108) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1335443) (lf 3227943) (lf 7674611236765148987428) (lf 1335443)) (node (lf 1564833) (lf 7896134284241535614992) (lf 1564833) (lf 1564833)) (node (lf 68723570860085) (lf 119861129461846) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564942032) (lf 1098993770618060882) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5033287691) (lf 3424599) (lf 828753598149492774) (lf 5033287691)) (node (lf 8486322021408760414342) (lf 10469408796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385788735498) (lf 860277698176778252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958063) (lf 93467615510536) (lf 1958063) (lf 1958063))) (node (node (lf 114908697043081) (lf 981874338628845584) (lf 990900775847247920) (lf 114908697043081)) (node (lf 59927477723173) (lf 95669054717996) (lf 59927477723173) (lf 59927477723173)) (node (lf 50033618231379) (lf 945860936114782244) (lf 50033618231379) (lf 50033618231379)) (node (lf 1693419988264583224) (lf 6789140486433576091660) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10330428900450345598984) (lf 981901277938794580) (lf 8117450201319434911804) (lf 10330428900450345598984)) (node (lf 64325524299797) (lf 138550143057966) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 12348809272) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 6567779561946705330196) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221568645) (lf 3195187) (lf 7305712384087305895972) (lf 13221568645)) (node (lf 2214797329) (lf 963862685005709336) (lf 2214797329) (lf 2214797329)) (node (lf 138551150198940) (lf 1117009263874179144) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925283) (lf 6051162634893771505672) (lf 1925283) (lf 1925283))) (node (node (lf 1946296333) (lf 3539297) (lf 891806189405732906) (lf 1946296333)) (node (lf 11342766245) (lf 981870486714122268) (lf 11342766245) (lf 11342766245)) (node (lf 6241738765) (lf 9396019212) (lf 6241738765) (lf 6241738765)) (node (lf 16846332147) (lf 97865662087176) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 954852741669879836) (lf 134148204101680) (lf 10403094675)) (node (lf 91277957943849737030778894) (lf 819749695013699628) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929188018558074372242) (lf 14966636582) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980599003) (lf 828739301008605196) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 6198808649475800924176) (lf 7674755369545411149892) (lf 14698111115)) (node (lf 135801968418983) (lf 15033172020) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294557) (lf 990895278490615868) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105593) (lf 882786895388868628) (lf 2105593) (lf 2105593)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 7453367401470543560740) (lf 10134560903)) (node (lf 29140078370853) (lf 100060390408216) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 9150593986731289870426) (lf 1663171) (lf 1663171)) (node (lf 1958119) (lf 6936642379230459625480) (lf 1958119) (lf 1958119))) (node (node (lf 774704907479523460) (lf 3252619) (lf 11409391658) (lf 774704907479523460)) (node (lf 90068884532266470469812234) (lf 7822203205952626606120) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028197556295) (lf 860290892853379092) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329169461) (lf 107761266884616) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 1135014320024813612) (lf 120958225186866) (lf 46732801187861)) (node (lf 32439284441139) (lf 981879282807144492) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544308438262509764628) (lf 105015977410608) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 114852675792889672658419772) (lf 828739304498331660) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86322065875085) (lf 774698305577123856) (lf 8117477228414757322822) (lf 86322065875085)) (node (lf 66524279119897) (lf 12214403126) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218715) (lf 990899682979577924) (lf 139103322218715) (lf 139103322218715)) (node (lf 3408145) (lf 7453331363877431509012) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 9932996628) (lf 1106053)) (node (lf 270363) (lf 113259361976336) (lf 990906274479308880) (lf 270363)) (node (lf 138001394393259) (lf 14630469704) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 122609103372362) (lf 1843423) (lf 1843423))) (node (node (lf 92918464454791) (lf 3440975) (lf 801731996492890150) (lf 92918464454791)) (node (lf 88859811120685952419553314) (lf 92369446043676) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8486466157489704943750) (lf 945860934235734024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 90169080578056) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361882121) (lf 89619861536784) (lf 936852081955274800) (lf 44531361882121)) (node (lf 24741897609229) (lf 136350717116456) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 105014366699556) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130791) (lf 6051198665889813790732) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 14631067738) (lf 114361557975096) (lf 14429642899)) (node (lf 64325524299827) (lf 6863008546213539004462) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164807) (lf 105015306715186) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056863) (lf 9002920912068589207564) (lf 1056863) (lf 1056863)))) (node (node (node (lf 872488965) (lf 3195179) (lf 828752495148138532) (lf 872488965)) (node (lf 1564827) (lf 8265096187314162008080) (lf 1564827) (lf 1564827)) (node (lf 33538661785629) (lf 123159932829786) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564843680) (lf 14967079004) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 9597722763) (lf 3440987) (lf 7674728331454972461094) (lf 9597722763)) (node (lf 31338833174565) (lf 100066027552796) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173398212802) (lf 1004400582834143244) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911023) (lf 846751500763267080) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674566190327676371080) (lf 107212852920344) (lf 990902974870536240) (lf 7674566190327676371080)) (node (lf 95119232770189) (lf 9150368781461153497132) (lf 95119232770189) (lf 95119232770189)) (node (lf 102158438020455122562727954) (lf 14966620196) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130745) (lf 7674584201973245181964) (lf 16712130745) (lf 16712130745))) (node (node (lf 1946378251) (lf 702640708586242064) (lf 8117477222917199183932) (lf 1946378251)) (node (lf 31339772796967) (lf 9150539919346505515054) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 122607895412792) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023647) (lf 7305649324896429572116) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 9002812838871671652388) (lf 11074183301)) (node (lf 15100813469) (lf 94561490010136) (lf 15100813469) (lf 15100813469)) (node (lf 516155) (lf 1008926169741606984) (lf 516155) (lf 516155)) (node (lf 1089999768120737954) (lf 6789032397843495747592) (lf 1089999768120737954) (lf 1089999768120737954))) (node (node (lf 86321394720907) (lf 3342691) (lf 93465736511530) (lf 86321394720907)) (node (lf 101716168319113) (lf 8265105201110486532124) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436383245) (lf 1098983321835044876) (lf 5436383245) (lf 5436383245)) (node (lf 16577880243) (lf 7453313342881852227592) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 11275624488) (lf 103366038880306) (lf 14161207443)) (node (lf 855780147877691534) (lf 102266124582956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995625029) (lf 1004403883382341674) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846250203) (lf 909804095509233676) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944730714125) (lf 9150287701274697891856) (lf 909834884116725828) (lf 15944730714125)) (node (lf 9076653869361651925142) (lf 116553870278708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 891820491177246788) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 1098959680723877908) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 108862657576996) (lf 13355835527)) (node (lf 88255274414891845003001860) (lf 14227767320) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899512325) (lf 1564767) (lf 4899512325) (lf 4899512325)) (node (lf 16040911047) (lf 7674512142180183867400) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154239495) (lf 3449251) (lf 882803388063301680) (lf 3154239495)) (node (lf 102815948431499) (lf 92363808997416) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912858300615) (lf 891817739512496148) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905641320661) (lf 108860778528776) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 83418980840616371454885892) (lf 426019) (lf 7453331383668640809016) (lf 83418980840616371454885892)) (node (lf 92487031319405306755432466) (lf 7896134299634698403884) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470319301) (lf 115461539381296) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792886373586534460) (lf 7453331359479384997900) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730843) (lf 8043555114444149587984) (lf 120959567364166) (lf 121508719730843)) (node (lf 136351858475176) (lf 123157516910646) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766813) (lf 122608700719172) (lf 139103053766813) (lf 139103053766813)) (node (lf 3277077) (lf 7674728321559367811092) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 747687701318516772) (lf 1597573)) (node (lf 221207) (lf 123154966773776) (lf 14093746258) (lf 221207)) (node (lf 7010609527555859234970) (lf 116562057658446) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 14966980688) (lf 1843297) (lf 1843297))) (node (node (lf 756683911430455428) (lf 3195219) (lf 11140464678) (lf 756683911430455428)) (node (lf 96218610196615) (lf 8264898035527627112476) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120437257) (lf 9127583752) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389500973) (lf 747672308155727880) (lf 8389500973) (lf 8389500973))) (node (node (lf 82209907429028706310520840) (lf 756694357259911184) (lf 1098981670956531760) (lf 82209907429028706310520840)) (node (lf 59926403964941) (lf 1008898681950765096) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436416017) (lf 860290893927120932) (lf 5436416017) (lf 5436416017)) (node (lf 16577880247) (lf 7231790286609372577804) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870385950048390) (lf 15033172035) (lf 115461069619256) (lf 963870385950048390)) (node (lf 33538930286629) (lf 7822257252446690033710) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951430) (lf 860290895269298232) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974943) (lf 115458116829196) (lf 974943) (lf 974943)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 936838887815643172) (lf 1409392645)) (node (lf 1826967) (lf 8265105194513416765456) (lf 1826967) (lf 1826967)) (node (lf 95509714816837451367415836) (lf 138553498501216) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 942187) (lf 16376127604) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3277149) (lf 114360350015526) (lf 11476787339)) (node (lf 31338833174537) (lf 116558702215196) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 1004406080392364044) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17181819088) (lf 936823494652854280) (lf 17181819088) (lf 17181819088))) (node (node (lf 936836693155217544) (lf 756694358065217564) (lf 114356457701424) (lf 936836693155217544)) (node (lf 103365704237220) (lf 94562832252972) (lf 103365704237220) (lf 103365704237220)) (node (lf 133605361361107) (lf 1098983323445657636) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153058410315284664) (lf 6936723446222775697420) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85232590957988797898440714) (lf 79168327057424) (lf 936852083834486844) (lf 85232590957988797898440714)) (node (lf 93696104730989123407855638) (lf 102259413696564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 882808887433527356) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 747678905225494548) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1105927) (lf 3391803) (lf 7674674287159932289060) (lf 1105927)) (node (lf 319523) (lf 1008900880973791256) (lf 319523) (lf 319523)) (node (lf 1564855) (lf 8043744299713359953998) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 630578721870413832) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743109) (lf 3309933) (lf 101166478721066) (lf 95117487743109)) (node (lf 828755251310133384) (lf 7822194198753371848744) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7315628101) (lf 747678908379611156) (lf 7315628101) (lf 7315628101)) (node (lf 9224480056519836713138) (lf 828737105475076104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 107213926858796) (lf 9002893911361545863218) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 116559775957036) (lf 26941189365801) (lf 26941189365801)) (node (lf 46734814781461) (lf 882798991828877354) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 76973062094860) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569877) (lf 756683907067609104) (lf 9002947964452679057476) (lf 51131384569877)) (node (lf 31339772813353) (lf 981901273039798324) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321693) (lf 1004413780731969604) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 7305712375291212873748) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3260743) (lf 909817291930681380) (lf 7305658333200028598407)) (node (lf 774711505958748292) (lf 16643981336) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 116561454579844) (lf 666607518017028104) (lf 116561454579844) (lf 116561454579844)) (node (lf 15503777959) (lf 666607518889443336) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745239183) (lf 3219847) (lf 846777889042399280) (lf 11745239183)) (node (lf 129205167022219) (lf 981877083783725096) (lf 129205167022219) (lf 129205167022219)) (node (lf 114912858267791) (lf 936853735786283028) (lf 114912858267791) (lf 114912858267791)) (node (lf 138555110105330) (lf 8117477194329896861704) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 85771907383428) (lf 12215148598) (lf 7453367412465659838520) (lf 85771907383428)) (node (lf 133603213598867) (lf 9150539918246993887276) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330671253) (lf 134153237332016) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304224719069) (lf 7453367388276404027404) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682637) (lf 95667175669776) (lf 8117504252211544850506) (lf 121506840682637)) (node (lf 16644513960) (lf 963870381587365942) (lf 16644513960) (lf 16644513960)) (node (lf 139103053717661) (lf 13288333382) (lf 139103053717661) (lf 139103053717661)) (node (lf 3408153) (lf 108861583835156) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 91270471270436) (lf 1597575)) (node (lf 86441664369572614215221262) (lf 954842291477479440) (lf 16375513196) (lf 86441664369572614215221262)) (node (lf 9224227823600260169882) (lf 138552290541646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095471648) (lf 14966997074) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 1138699) (lf 3391829) (lf 97867675353126) (lf 1138699)) (node (lf 127005875364007) (lf 7822194192156302082076) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477224663142137864) (lf 105012488142856) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7449731119) (lf 91268592222216) (lf 7449731119) (lf 7449731119))) (node (node (lf 79724190736521) (lf 13087408144) (lf 990899676335603760) (lf 79724190736521)) (node (lf 33538393350157) (lf 8265096200508301541416) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448465) (lf 891817740586237988) (lf 14027448465) (lf 14027448465)) (node (lf 9150697582724241866934) (lf 666609717912698892) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84626873552489231146975240) (lf 16912769148) (lf 990893080339775544) (lf 84626873552489231146975240)) (node (lf 64325255864357) (lf 117659421818926) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 909832140437930040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105583) (lf 990868891083964428) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630814725) (lf 3211569) (lf 1098968476816900132) (lf 4630814725)) (node (lf 1318945) (lf 774711497837576216) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 1008919572671742024) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 1098999268176199772) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3440993) (lf 120957419880486) (lf 13624500363)) (node (lf 31339370061833) (lf 136349911810076) (lf 31339370061833) (lf 31339370061833)) (node (lf 6241738821) (lf 909804096918732812) (lf 6241738821) (lf 6241738821)) (node (lf 7852679219) (lf 74774038839304) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 10940022812) (lf 884784) (lf 5570207763)) (node (lf 1433647) (lf 981879282806980652) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 1004406082137194534) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615675) (lf 765688905688498188) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 927820693310210064) (lf 134153036005436) (lf 14698127515)) (node (lf 135802102669491) (lf 13825065012) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321755) (lf 945860937725395004) (lf 6510321755) (lf 6510321755)) (node (lf 8658034785) (lf 93468420816916) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764852231) (lf 3277117) (lf 7674692301558441803812) (lf 4764852231)) (node (lf 1368227) (lf 116553870114840) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 8265123246295321624660) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 6272559592575707807752) (lf 7449927719) (lf 7449927719))) (node (node (lf 702640716170477700) (lf 3178869) (lf 909820590465564714) (lf 702640716170477700)) (node (lf 58827831877675) (lf 6715398561528040243240) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249052440094292082700) (lf 860285395295158292) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 68727597867093) (lf 846751503984590856) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 927836092177694764) (lf 111062620389426) (lf 46731190542357)) (node (lf 1369121227842879528) (lf 136350985551916) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 64327672045589) (lf 1098983323848310826) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329366077) (lf 7453313345080875483148) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 6420241635954756255760) (lf 134153572876356) (lf 85837127663781805736280084)) (node (lf 66524279136297) (lf 1008926169741606964) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556701) (lf 1004418178778546244) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293449) (lf 7453313349478921994260) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852209157) (lf 3424585) (lf 936838889694953508) (lf 40133852209157)) (node (lf 30239724216359) (lf 117653516124184) (lf 30239724216359) (lf 30239724216359)) (node (lf 98530627489893313900199942) (lf 860285394489851912) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16644882600) (lf 738665108900970504) (lf 16644882600) (lf 16644882600))) (node (node (lf 11745222791) (lf 3441021) (lf 936849882931986480) (lf 11745222791)) (node (lf 8633913990596238000266) (lf 7822239234749645635624) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8191291231262545068174) (lf 9932890132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 9002947931467330224136) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 1335368) (lf 882806689282687032) (lf 954848892909928580)) (node (lf 1089973376418857106) (lf 9298167914032467279916) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 990909030104334484) (lf 882810542271004722) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153060609606975708) (lf 882782500026875916) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121508719730837) (lf 954842291477315600) (lf 13556875338) (lf 121508719730837)) (node (lf 67623924949035) (lf 116560715481146) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135030266232520860) (lf 1098987173548294214) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3244315) (lf 9002920916466635718676) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 9002947938064399990804) (lf 155653)) (node (lf 8117414157133615939724) (lf 102264245534736) (lf 120960238452816) (lf 8117414157133615939724)) (node (lf 103916399648923) (lf 13825065032) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 990902975072010314) (lf 778331) (lf 778331))) (node (node (lf 79790579942186610048679940) (lf 3457357) (lf 134151425392676) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 1008926169741606936) (lf 56628540203047) (lf 56628540203047)) (node (lf 963883583311200390) (lf 882810539452432392) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 7305649318299359805448) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854093) (lf 3408255) (lf 1098979471933243440) (lf 26939175854093)) (node (lf 26941055131661) (lf 117659019165736) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465225) (lf 1098983322371915796) (lf 5436465225) (lf 5436465225)) (node (lf 7986798647) (lf 134149546344456) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838659591) (lf 14228676692) (lf 111063023042616) (lf 5838659591)) (node (lf 64325255864371) (lf 95662343880750) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 11946156082) (lf 1761367) (lf 1761367)) (node (lf 1056891) (lf 111060070252556) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597587) (lf 3309863) (lf 93469494558756) (lf 1597587)) (node (lf 1826977) (lf 8043708236831480463376) (lf 1826977) (lf 1826977)) (node (lf 33539064438813) (lf 123159664394326) (lf 33539064438813) (lf 33539064438813)) (node (lf 1013431976714698912) (lf 1099000918718709842) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 2885902347) (lf 3473751) (lf 103365233573926) (lf 2885902347)) (node (lf 8486322024707295297670) (lf 927827290380206108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 860280996711710732) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 765686710691774472) (lf 16040943823) (lf 16040943823))) (node (node (lf 114909770817677) (lf 1008895936393117712) (lf 108858899480624) (lf 114909770817677)) (node (lf 59926403915789) (lf 783720897994670124) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222141603906) (lf 945846088077295652) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1693423836756623416) (lf 6936714439023520940044) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10330428900450345582600) (lf 1008922875703066708) (lf 882808888305942588) (lf 10330428900450345582600)) (node (lf 64324987297813) (lf 954858784151896110) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439179) (lf 14966784056) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 6789140490831622602772) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000375941) (lf 3326259) (lf 7453286336677250744356) (lf 10000375941)) (node (lf 6509830169) (lf 1008898681950502936) (lf 6509830169) (lf 6509830169)) (node (lf 1135011022429847708) (lf 1135023662652096584) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990851) (lf 6124949611188743929864) (lf 1990851) (lf 1990851))) (node (node (lf 3020038157) (lf 3162467) (lf 936842186350526506) (lf 3020038157)) (node (lf 101716168335497) (lf 1008892084880998428) (lf 101716168335497) (lf 101716168335497)) (node (lf 7315480589) (lf 14966423564) (lf 7315480589) (lf 7315480589)) (node (lf 16443662547) (lf 801715507710803976) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 981874339434151964) (lf 6936804531906789441586) (lf 12013707411)) (node (lf 96218744414351) (lf 7822239236948668891180) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206032956583854226) (lf 1099000915765919782) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980598971) (lf 846753699786522636) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 702640710196887568) (lf 7748542345840383574084) (lf 14698373275)) (node (lf 135801968320663) (lf 16643981364) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369947) (lf 122608163848252) (lf 8389369947) (lf 8389369947)) (node (lf 17249018081) (lf 9932505108) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 107763145932836) (lf 11208302727)) (node (lf 88253503491431971867082756) (lf 12482723864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 9298167939321234718810) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 7231790284410349322248) (lf 2023655) (lf 2023655))) (node (node (lf 1171471) (lf 3375481) (lf 134151828045866) (lf 1171471)) (node (lf 102816082665643) (lf 819747494782468136) (lf 102816082665643) (lf 102816082665643)) (node (lf 100948774286038799349235726) (lf 1004406080929234964) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 112434528969722038816768052) (lf 8117450172732132589576) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83417800140907063963435012) (lf 11678277678) (lf 11946262578) (lf 83417800140907063963435012)) (node (lf 32439284424723) (lf 1008900880974020652) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510330785989) (lf 107764957872176) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672658288700) (lf 9002839847275296391180) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230805) (lf 7600833256674315042832) (lf 909835983628353606) (lf 121506572230805)) (node (lf 66524279021593) (lf 113261912113206) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890977949) (lf 990899676537126980) (lf 123709890977949) (lf 123709890977949)) (node (lf 3440913) (lf 7674692292762348781588) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 134150351650836) (lf 1138821)) (node (lf 270359) (lf 116557896908816) (lf 9003002014245277368400) (lf 270359)) (node (lf 102816351084699) (lf 15033172040) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 1099000918181838922) (lf 1827035) (lf 1827035))) (node (node (lf 92918464454789) (lf 3457359) (lf 828753594659766310) (lf 92918464454789)) (node (lf 88859811084653856798556166) (lf 756690504137375772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 945830694914506760) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772246187) (lf 8117306057544056471560) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398541) (lf 107212047581200) (lf 12616958000) (lf 44533509398541)) (node (lf 59926403964965) (lf 138549740404776) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523123217) (lf 1004400584444756004) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130775) (lf 666609713886167052) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 14631329882) (lf 8117504242315940200504) (lf 12282159239)) (node (lf 29140480991253) (lf 100067235512366) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 122607492759602) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007735) (lf 114358605185036) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 846766893926055972) (lf 1409359877)) (node (lf 1826971) (lf 9150539902853831098384) (lf 1826971) (lf 1826971)) (node (lf 68723570810925) (lf 136354072559706) (lf 68723570810925) (lf 68723570810925)) (node (lf 843877) (lf 1564780) (lf 843877) (lf 843877))) (node (node (lf 10403029131) (lf 3473755) (lf 7748515307749944885286) (lf 10403029131)) (node (lf 22542605918217) (lf 102265050841116) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 860288693293219852) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040714415) (lf 882780298319101960) (lf 16040714415) (lf 16040714415))) (node (node (lf 936828446616682632) (lf 94568939094040) (lf 111057922768944) (lf 936828446616682632)) (node (lf 103915460059277) (lf 819749693805723692) (lf 103915460059277) (lf 103915460059277)) (node (lf 102158438020456222074355730) (lf 990896932388569124) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17249018101) (lf 90169349013516) (lf 17249018101) (lf 17249018101))) (node (node (lf 3959660571) (lf 756683904919994384) (lf 909830486070214716) (lf 3959660571)) (node (lf 30239992635415) (lf 12214255668) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 1098983324787834936) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023615) (lf 7674584206371291693076) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 6936804524210208047140) (lf 13221666949)) (node (lf 15100813457) (lf 819749693805658136) (lf 15100813457) (lf 15100813457)) (node (lf 516151) (lf 1117015860944044104) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 6936606350433440595976) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743115) (lf 3178861) (lf 7231952432688632627242) (lf 95117487743115)) (node (lf 12416524453) (lf 774711498374479912) (lf 12416524453) (lf 12416524453)) (node (lf 7315628113) (lf 1099000914021089292) (lf 7315628113) (lf 7315628113)) (node (lf 16846315731) (lf 7674674271766769500168) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 13087604776) (lf 9002857882564526833714) (lf 12013756563)) (node (lf 1071961176664260774) (lf 7822257251347178405932) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045651) (lf 860290894329774122) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846250171) (lf 936825693676109836) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143888187405) (lf 6346436645261274316816) (lf 9002920942854914785348) (lf 18143888187405)) (node (lf 9076653869361651826838) (lf 119852807815220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057749) (lf 891820484734795844) (lf 68725987057749) (lf 68725987057749)) (node (lf 3219847) (lf 6789203541226405904404) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 9002902910864219226148) (lf 11208417415)) (node (lf 88255274414894044026257412) (lf 14362001432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 134153237332063) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 7748299118475156291592) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301985295) (lf 3506553) (lf 11945787440) (lf 5301985295)) (node (lf 129205167038635) (lf 927833887449972776) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405666967755) (lf 891794096455729172) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104664576213) (lf 891787500258377736) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83418980840616371656237060) (lf 1335348) (lf 103366441533496) (lf 83418980840616371656237060)) (node (lf 102816619585683) (lf 8043708252224643252268) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112149942421) (lf 1564720) (lf 117112149942421) (lf 117112149942421)) (node (lf 139105067245789) (lf 7674692288364302270476) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 88521223348365) (lf 8264916043329066860560) (lf 13288439878) (lf 88521223348365)) (node (lf 16644513974) (lf 136351656640566) (lf 16644513974) (lf 16644513974)) (node (lf 139103322218709) (lf 1098986074036666436) (lf 139103322218709) (lf 139103322218709)) (node (lf 3293461) (lf 107762072190996) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 6567788577942053109796) (lf 1138823)) (node (lf 221199) (lf 136349106503696) (lf 134154512400466) (lf 221199)) (node (lf 9224227824150620029098) (lf 119860592590926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695248) (lf 1098992671106433104) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 92368171745412) (lf 3277139) (lf 990883183661023270) (lf 92368171745412)) (node (lf 127005338443943) (lf 774704901304713244) (lf 127005338443943) (lf 127005338443943)) (node (lf 1477224663142154308) (lf 14966390792) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 13429788191944845590572) (lf 6789149491433807593480) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 82209907429036952849072140) (lf 774708755769425936) (lf 909834881834975280) (lf 82209907429036952849072140)) (node (lf 33538393350181) (lf 7822347321140702724136) (lf 33538393350181) (lf 33538393350181)) (node (lf 6510223377) (lf 1004406082002976804) (lf 6510223377) (lf 6510223377)) (node (lf 16577781975) (lf 7453151215494289850380) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 15033983072) (lf 120958627840056) (lf 13745439023113)) (node (lf 33538930286613) (lf 11677532206) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917328870719638) (lf 1004406083345154104) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 115457138689183988937637950) (lf 120955675049996) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483134469) (lf 3408175) (lf 11006246948) (lf 2483134469)) (node (lf 1564815) (lf 8265123208911926280208) (lf 1564815) (lf 1564815)) (node (lf 11658900734476825231388) (lf 138555109113976) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 106994141370981130044981282) (lf 16375513183) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624270987) (lf 3318163) (lf 936839989206581286) (lf 13624270987)) (node (lf 31339370061861) (lf 117658213859356) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436432453) (lf 882810539720867852) (lf 5436432453) (lf 5436432453)) (node (lf 1990771) (lf 945830694041813000) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 774708756574732316) (lf 14093533232) (lf 1204243)) (node (lf 95119165653132) (lf 927836086473228332) (lf 95119165653132) (lf 95119165653132)) (node (lf 120410819158163) (lf 1099000915631702052) (lf 120410819158163) (lf 120410819158163)) (node (lf 2056315) (lf 7674593209172499939340) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 837748699420622864) (lf 9002947960054632546364) (lf 10537361555)) (node (lf 93696104730989123407757334) (lf 954865381221548084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 1004410481660166204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 7231871355800711905300) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 101166076067876) (lf 1006706695)) (node (lf 352291) (lf 1135001672419213336) (lf 352291) (lf 352291)) (node (lf 1564847) (lf 8265105228598277226574) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 9002641686692668473352) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293082253) (lf 3342701) (lf 7674692304856976687146) (lf 95118293082253)) (node (lf 1400875) (lf 8264916056523206393896) (lf 1400875) (lf 1400875)) (node (lf 6241689613) (lf 1004393986301149204) (lf 6241689613) (lf 6241689613)) (node (lf 2007157) (lf 7305757404690416893960) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 837764099630121004) (lf 108863597101106) (lf 1220629)) (node (lf 26941189365777) (lf 117659287601196) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135158293) (lf 12819185706) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727732084845) (lf 1098955282677366796) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569869) (lf 7600815242275805528080) (lf 115461874925636) (lf 51131384569869)) (node (lf 31339772813337) (lf 1008922871206674484) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057693) (lf 936856487451033668) (lf 68725987057693) (lf 68725987057693)) (node (lf 3408135) (lf 97866467393556) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1122313) (lf 3293511) (lf 7748569349845961801764) (lf 1122313)) (node (lf 92370051022980) (lf 16912449560) (lf 92370051022980) (lf 92370051022980)) (node (lf 1630279) (lf 1004384089891045384) (lf 1630279) (lf 1630279)) (node (lf 2040039) (lf 9002677715489687502856) (lf 2040039) (lf 2040039))) (node (node (lf 13892722831) (lf 3375485) (lf 882806686598234160) (lf 13892722831)) (node (lf 6862972516324592599178) (lf 1008898681950601256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131405532717255) (lf 945860935041040404) (lf 131405532717255) (lf 131405532717255)) (node (lf 136355885498580) (lf 909801898767892488) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 954848892909928580) (lf 13087719478) (lf 7674728341350577111096) (lf 954848892909928580)) (node (lf 837769598262853778) (lf 9298113870836938735660) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206549) (lf 1004403883919212594) (lf 134705007206549) (lf 134705007206549)) (node (lf 141304224719037) (lf 7674728317161321299980) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719763613) (lf 819734300642934800) (lf 936859780415881290) (lf 121508719763613)) (node (lf 1531963) (lf 8265123229802647207990) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520916) (lf 14966898758) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3424537) (lf 9002902902068126203924) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 8117315080136474017828) (lf 1204363)) (node (lf 1319067) (lf 981863889644355600) (lf 1319067) (lf 1319067)) (node (lf 1548349) (lf 123159530176596) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450596896) (lf 990907379560972370) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 2885787659) (lf 3424597) (lf 7231952430489609371686) (lf 2885787659)) (node (lf 6715398561535624495238) (lf 783712100559470620) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 1098983321566609416) (lf 1663051) (lf 1663051)) (node (lf 1958123) (lf 8117315064743311228936) (lf 1958123) (lf 1958123))) (node (node (lf 114908697059469) (lf 927831143100301328) (lf 107759387836464) (lf 114908697059469)) (node (lf 59927477755949) (lf 9298113868637915480104) (lf 59927477755949) (lf 59927477755949)) (node (lf 15101206673) (lf 909832139095752740) (lf 15101206673) (lf 15101206673)) (node (lf 2039929) (lf 9002677717688710758412) (lf 2039929) (lf 2039929))) (node (node (lf 10330320810210796666888) (lf 16913031292) (lf 1098979471933669432) (lf 10330320810210796666888)) (node (lf 64325255864341) (lf 119858445107246) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 945860937456959544) (lf 1794139) (lf 1794139)) (node (lf 2105567) (lf 1098955282677858316) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9463472261) (lf 3244337) (lf 6789203550022498926628) (lf 9463472261)) (node (lf 2214830105) (lf 92362466721816) (lf 2214830105) (lf 2214830105)) (node (lf 139100905906333) (lf 1135020364117164104) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892515) (lf 134153237332076) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3473761) (lf 11140956198) (lf 1155085)) (node (lf 10920724719606218145800) (lf 138548935098396) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7315480645) (lf 1004413776973873164) (lf 7315480645) (lf 7315480645)) (node (lf 8255332403) (lf 1098953083654111240) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570256915) (lf 13087506460) (lf 16375513136) (lf 5570256915)) (node (lf 26941189349415) (lf 1008900880973856812) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605092909203) (lf 882796792805621798) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255135803) (lf 6936741460621285212172) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 981863889643962384) (lf 990895279363031100) (lf 12550627475)) (node (lf 101717107859607) (lf 14227767348) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 1004418178241675324) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050873) (lf 801722100888240148) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3326269) (lf 103365099356196) (lf 4765048839)) (node (lf 1400995) (lf 117653515960344) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 9298167936022699835476) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 666607514862911496) (lf 7986798663) (lf 7986798663))) (node (node (lf 774698310208405636) (lf 3277173) (lf 114360618450986) (lf 774698310208405636)) (node (lf 32438747488267) (lf 6862972514117985091624) (lf 32438747488267) (lf 32438747488267)) (node (lf 12249124504285802479628) (lf 1004400583371014164) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 68727597867061) (lf 9002857859474782650376) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29138736029701) (lf 981879287706239020) (lf 9002920932959310135346) (lf 29138736029701)) (node (lf 11215841098488869093392) (lf 138550008840236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 64327135043605) (lf 105015306240048) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329235005) (lf 7674674273965792755724) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 774698304234946576) (lf 990899677409542212) (lf 85837127663781805736280076)) (node (lf 66524279136281) (lf 1135030259721961524) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369885) (lf 13154902084) (lf 8389369885) (lf 8389369885)) (node (lf 3326217) (lf 7674674278363839266836) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541666230281) (lf 3457353) (lf 9002947946860493013028) (lf 22541666230281)) (node (lf 30239321546759) (lf 123151745351704) (lf 30239321546759) (lf 30239321546759)) (node (lf 98531217785703672605851654) (lf 1004400582565707784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 6567779555349635563528) (lf 1925227) (lf 1925227))) (node (node (lf 13892706439) (lf 3506557) (lf 945857082320945200) (lf 13892706439)) (node (lf 8633913991695749628042) (lf 102265856147496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297806) (lf 14966489108) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147495) (lf 115457848393736) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558702747780) (lf 1597512) (lf 9002893914660080746552) (lf 116558702747780)) (node (lf 8929061901273685835922) (lf 9298276000423524368428) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269653364884) (lf 1004410480989077554) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153060609606975676) (lf 9002893890470824935436) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 121508719730829) (lf 1008885487811067920) (lf 134153975529546) (lf 121508719730829)) (node (lf 94902964506261946789871642) (lf 123157785346106) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1135028616763703452) (lf 945866978798223434) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3375389) (lf 7748569341049868779540) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 115458653700116) (lf 286725)) (node (lf 8117414155484147122316) (lf 837748700360425488) (lf 13959528528) (lf 8117414155484147122316)) (node (lf 138001394393267) (lf 14227767368) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 111063493083210) (lf 778327) (lf 778327))) (node (node (lf 79791760605864921497911300) (lf 3359055) (lf 1098968476817391652) (lf 79791760605864921497911300)) (node (lf 56628003266567) (lf 1135026961187029016) (lf 56628003266567) (lf 56628003266567)) (node (lf 1035941177349128326) (lf 882780300131205128) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 7453223270889304653832) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854089) (lf 3473791) (lf 882808885621522480) (lf 26939175854089)) (node (lf 59926672416811) (lf 119858042454056) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510223439) (lf 1099000914557960212) (lf 6510223439) (lf 6510223439)) (node (lf 7986667575) (lf 990866692060708872) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 14362632278) (lf 909828287046959160) (lf 5838921751)) (node (lf 33538661834789) (lf 954858784151732270) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856248672278) (lf 14966734898) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1056887) (lf 8117477196528920117260) (lf 1056887) (lf 1056887)))) (node (node (node (lf 7158066364012550996100) (lf 3424553) (lf 765702103854563364) (lf 7158066364012550996100)) (node (lf 1269911) (lf 8265069165716397735952) (lf 1269911) (lf 1269911)) (node (lf 68723570860077) (lf 136353804124246) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564941984) (lf 14765514844) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5033385995) (lf 3359067) (lf 846767996659007526) (lf 5033385995)) (node (lf 1384489) (lf 981870486713958428) (lf 1384489) (lf 1384489)) (node (lf 120410416439435) (lf 105012756086796) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 801715503818473480) (lf 16040943791) (lf 16040943791))) (node (node (lf 114909770817673) (lf 1116982327450206224) (lf 936859778536783920) (lf 114909770817673)) (node (lf 59927477723149) (lf 7822203208151649861676) (lf 59927477723149) (lf 59927477723149)) (node (lf 102157552558725185994768402) (lf 12819136548) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1693423836756607032) (lf 7231862344203410636812) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1269787) (lf 1008926174237950042) (lf 108864268189756) (lf 1269787)) (node (lf 93091568025198314593222676) (lf 8265069182209072152622) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 138003542139091) (lf 990896933730746424) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056383) (lf 6936714443421567451156) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 7674647265562168016932) (lf 11074117765)) (node (lf 6509830161) (lf 1134999473395925016) (lf 6509830161) (lf 6509830161)) (node (lf 138551150084252) (lf 981902372551442504) (lf 138551150084252) (lf 138551150084252)) (node (lf 1990819) (lf 630578717843881992) (lf 1990819) (lf 1990819))) (node (node (lf 3020136461) (lf 3228003) (lf 11408900138) (lf 3020136461)) (node (lf 12416524455) (lf 8265096193911231774748) (lf 12416524455) (lf 12416524455)) (node (lf 6241787973) (lf 105012756578316) (lf 6241787973) (lf 6241787973)) (node (lf 16443662515) (lf 9002812823478508863496) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 1008895937198424092) (lf 101167015591986) (lf 14161191059)) (node (lf 131403384971431) (lf 8264961094718503436332) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 105014769352746) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 882782497342357516) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 85771570872336) (lf 111063828348996) (lf 8043618171440365453450)) (node (lf 7010591510958326464662) (lf 16912449588) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 1098983325056270396) (lf 6241869853) (lf 6241869853)) (node (lf 2105569) (lf 990873288056373268) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 882795694166409252) (lf 13355786375)) (node (lf 88255274414894044227608610) (lf 589848) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 105012756471820) (lf 1613893) (lf 1613893)) (node (lf 1892551) (lf 7305577260705321746440) (lf 1892551) (lf 1892551))) (node (node (lf 3154255887) (lf 3408249) (lf 828760191729549360) (lf 3154255887)) (node (lf 96218878664843) (lf 837761893560385576) (lf 96218878664843) (lf 96218878664843)) (node (lf 100949364644900102929465358) (lf 882810540257738772) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676543674628493180980) (lf 7453376393276635529224) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371656237074) (lf 13087653934) (lf 134152364916786) (lf 83418980840616371656237074)) (node (lf 63225878470707) (lf 1116987273641525292) (lf 63225878470707) (lf 63225878470707)) (node (lf 134705007206611) (lf 107758515421232) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792889672121417788) (lf 7231970430594467725324) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386186381) (lf 7822194185559232315408) (lf 114362497499206) (lf 103914386186381)) (node (lf 136901614297257) (lf 116560447045686) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766869) (lf 107764958199876) (lf 139103053766869) (lf 139103053766869)) (node (lf 3457297) (lf 103364025614356) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 9003001981259928535060) (lf 1204357)) (node (lf 270351) (lf 117657408552976) (lf 1098992666073202768) (lf 270351)) (node (lf 138001260109995) (lf 16643981384) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 13960208464) (lf 1827031) (lf 1827031))) (node (node (lf 756683911430455428) (lf 3490127) (lf 882796790993518630) (lf 756683911430455428)) (node (lf 88859811120682653817520134) (lf 7822176177757792567324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 9127321608) (lf 40136939708425) (lf 40136939708425)) (node (lf 1126030764498567338) (lf 738665112927502344) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 44533509398537) (lf 734172510832263184) (lf 990895278289027120) (lf 44533509398537)) (node (lf 33538124898317) (lf 927833887450136616) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412305) (lf 860288694903832612) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130743) (lf 6789068428839538032652) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 15033172003) (lf 936849884811231288) (lf 14429642887)) (node (lf 64324987412517) (lf 7822239238048180518958) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 1098983324385181746) (lf 135804116164759) (lf 135804116164759)) (node (lf 1007727) (lf 8117504218126684389388) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 882795691481890852) (lf 2483101701)) (node (lf 1237135) (lf 9298113855443775946768) (lf 1237135) (lf 1237135)) (node (lf 68723570810909) (lf 138553095848026) (lf 68723570810909) (lf 68723570810909)) (node (lf 942181) (lf 884831) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 3490139) (lf 107763280150566) (lf 11476770955)) (node (lf 31339370061863) (lf 10469572636) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053955576127045770) (lf 1004403881369075724) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1958097) (lf 891787497708060680) (lf 1958097) (lf 1958097))) (node (node (lf 936836693155233932) (lf 1335320) (lf 13959299120) (lf 936836693155233932)) (node (lf 103915460010125) (lf 837764092583641132) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410953392339) (lf 990882084351082532) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114361) (lf 738667311950757900) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107144219) (lf 774698303697911824) (lf 114361826410556) (lf 6107144219)) (node (lf 65424633258023) (lf 954863182198259764) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191345281055680184474) (lf 1099000916973879352) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 90169885884436) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221798021) (lf 3522871) (lf 7231952429390097743908) (lf 13221798021)) (node (lf 123156108116112) (lf 11543085080) (lf 123156108116112) (lf 123156108116112)) (node (lf 516143) (lf 1135030259721961544) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 7674476113383164837896) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049483) (lf 3195245) (lf 7453313361573549899818) (lf 95118293049483)) (node (lf 11342749833) (lf 94569274638376) (lf 11342749833) (lf 11342749833)) (node (lf 6241787917) (lf 860277698713649172) (lf 6241787917) (lf 6241787917)) (node (lf 16846315699) (lf 101164197019656) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 92369916067880) (lf 7674728338052042227762) (lf 14161240211)) (node (lf 1071961176664260750) (lf 11543314476) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995624981) (lf 1004406082405629994) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846119099) (lf 9395634188) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 756683905725431824) (lf 114362363281476) (lf 33537050976269)) (node (lf 9076653868811560468630) (lf 123151745351732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767837) (lf 909834889686761540) (lf 53332555767837) (lf 53332555767837)) (node (lf 3227907) (lf 6936777493816350752788) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 7674755351953225105444) (lf 13355901063)) (node (lf 95119098552453) (lf 14630469656) (lf 95119098552453) (lf 95119098552453)) (node (lf 14228693186) (lf 666607515869544456) (lf 14228693186) (lf 14228693186)) (node (lf 16577781959) (lf 81372987424776) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956875) (lf 3539321) (lf 990889780730806320) (lf 9731956875)) (node (lf 129204227498123) (lf 954855485616848936) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912858300559) (lf 909832138022010900) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028053) (lf 7674755336560062316552) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670547) (lf 548916) (lf 846777892263657528) (lf 117108525670547)) (node (lf 133603213631667) (lf 8265069181109560524844) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319253) (lf 1826864) (lf 134704470319253) (lf 134704470319253)) (node (lf 139105067245757) (lf 103363488743436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506840682645) (lf 9150359758868735950864) (lf 134153707094086) (lf 121506840682645)) (node (lf 136351858475176) (lf 138550679928886) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890928797) (lf 1099000917779185732) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326229) (lf 8117450179329202356244) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 7231871364596804927524) (lf 1204359)) (node (lf 188431) (lf 138548129792016) (lf 14764834908) (lf 188431)) (node (lf 9224227824150620029082) (lf 123159127523406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600452128) (lf 14094426194) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 92368641532038) (lf 3293523) (lf 91266713255974) (lf 92368641532038)) (node (lf 100616656707719) (lf 94568469331996) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101424440460528091144) (lf 990896930509520904) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1957999) (lf 7231871349203642138632) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072136) (lf 774698305241579536) (lf 936856480001851440) (lf 82209907429036952849072136)) (node (lf 26941055082509) (lf 8265069178910537269288) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 882810541331480612) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781943) (lf 81373255860236) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619751945) (lf 16644333688) (lf 12348915768) (lf 18143619751945)) (node (lf 64325524332597) (lf 113261375242286) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 882810542673657912) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105595) (lf 9396125708) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 990882084149395492) (lf 2483200005)) (node (lf 1826959) (lf 756690501989793816) (lf 1826959) (lf 1826959)) (node (lf 103916399599773) (lf 954876376337989704) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925351) (lf 16376389748) (lf 1925351) (lf 1925351))) (node (node (lf 11476885643) (lf 3375457) (lf 9002947947960004640806) (lf 11476885643)) (node (lf 26940786647049) (lf 119857237147676) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315529803) (lf 891817738975625228) (lf 7315529803) (lf 7315529803)) (node (lf 8255348851) (lf 9127198728) (lf 8255348851) (lf 8255348851))) (node (node (lf 1812111379) (lf 89620667072540) (lf 1098993765584617520) (lf 1812111379)) (node (lf 103365704237196) (lf 954857684640104492) (lf 103365704237196) (lf 103365704237196)) (node (lf 133604958691475) (lf 1004400584578973734) (lf 133604958691475) (lf 133604958691475)) (node (lf 8389615723) (lf 91268860657676) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537361547) (lf 9663873040) (lf 120958896275516) (lf 10537361547)) (node (lf 101717107957927) (lf 1008908577555300404) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 1004411581171810364) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 7748380189865518874644) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 828752498637864996) (lf 2617319431)) (node (lf 417827) (lf 11677319192) (lf 417827) (lf 417827)) (node (lf 565315) (lf 9298122896727891165262) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 6051198663690790535176) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 3285391) (lf 846770195682263082) (lf 95118293049477)) (node (lf 32438747504683) (lf 9150359772062875484200) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315431437) (lf 860280997248581652) (lf 7315431437) (lf 7315431437)) (node (lf 68727329415221) (lf 7674692286165279014920) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004465171) (lf 11544059948) (lf 8117459203021131530290) (lf 29139004465171)) (node (lf 26941189333009) (lf 119858310889516) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327672045637) (lf 14966669354) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926889558125) (lf 6936804511016068513804) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85835946946058649289785356) (lf 8264898028930557345808) (lf 120959433146436) (lf 85835946946058649289785356)) (node (lf 66524279136309) (lf 1135023662652096564) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369941) (lf 936856481008582724) (lf 8389369941) (lf 8389369941)) (node (lf 3457287) (lf 9002812830075578630164) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13745036271623) (lf 3342663) (lf 114360215797796) (lf 13745036271623)) (node (lf 94569074278532) (lf 113254932742168) (lf 94569074278532) (lf 94569074278532)) (node (lf 47834058006599) (lf 860277697908342792) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892521) (lf 6125057697579801018376) (lf 1892521) (lf 1892521))) (node (node (lf 11745222795) (lf 3391869) (lf 891813885987192880) (lf 11745222795)) (node (lf 8633913991695816810658) (lf 1134999473396023336) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 113813078204559) (lf 945837291984273428) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554908754132) (lf 114358336749576) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 116558702747794) (lf 12483584058) (lf 107764488110136) (lf 116558702747794)) (node (lf 1089973376620322978) (lf 8265123224305089069100) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470204565) (lf 860290894866645042) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224522429) (lf 107761535320076) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914386137229) (lf 9664102416) (lf 115462277578826) (lf 103914386137229)) (node (lf 33539064487979) (lf 12482838586) (lf 33539064487979) (lf 33539064487979)) (node (lf 1008927827197329564) (lf 990900782491205702) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3473689) (lf 7674755343157132083220) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 765702099828031524) (lf 1335435)) (node (lf 1319063) (lf 1008885487811231760) (lf 1319063) (lf 1319063)) (node (lf 33539064504365) (lf 136353669906516) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345474257) (lf 990907373118521426) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5033271307) (lf 3359063) (lf 7674674288259443916838) (lf 5033271307)) (node (lf 8486322024707362447522) (lf 95667980976156) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6107553867) (lf 860268902083624972) (lf 6107553867) (lf 6107553867)) (node (lf 1958119) (lf 747672312182259720) (lf 1958119) (lf 1958119))) (node (node (lf 114908697059465) (lf 954852740864573456) (lf 1098986069003108400) (lf 114908697059465)) (node (lf 59926672416781) (lf 9298167911833444024360) (lf 59926672416781) (lf 59926672416781)) (node (lf 123159329751184) (lf 909817291058266148) (lf 123159329751184) (lf 123159329751184)) (node (lf 1693423836756623476) (lf 6272631652368769122316) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10330428900450345598996) (lf 123156241842248) (lf 7453367414664683094076) (lf 10330428900450345598996)) (node (lf 33538661720085) (lf 123156980039726) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278219) (lf 1004418177973239864) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 6125057704176870785044) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10000343173) (lf 3309873) (lf 6936777502612443775012) (lf 10000343173)) (node (lf 2214830097) (lf 11274616856) (lf 2214830097) (lf 2214830097)) (node (lf 103916332482716) (lf 963886874261880904) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990891) (lf 134155384815724) (lf 1990891) (lf 1990891))) (node (node (lf 1946263563) (lf 3490145) (lf 846770192460939306) (lf 1946263563)) (node (lf 101716168335525) (lf 927827290380369948) (lf 101716168335525) (lf 101716168335525)) (node (lf 5033730061) (lf 945860934504169484) (lf 5033730061) (lf 5033730061)) (node (lf 7718199347) (lf 6936777487219280986120) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 107212853280796) (lf 120953527566384) (lf 5570453523)) (node (lf 91277957943850287122169870) (lf 1135001672419278892) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206034056162730178) (lf 12819152934) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980599027) (lf 93467883945996) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 1116971880478343184) (lf 108864805060676) (lf 14698111123)) (node (lf 135802102669463) (lf 14362001460) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555816989) (lf 12819333180) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105597) (lf 828743699055116308) (lf 2105597) (lf 2105597)))) (node (node (node (lf 79187223900077411688054791) (lf 3350935) (lf 846766897147379748) (lf 79187223900077411688054791)) (node (lf 1466531) (lf 119852807651352) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 8265123247394833252438) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 6567707497755597504520) (lf 7986798631) (lf 7986798631))) (node (node (lf 774704907479523466) (lf 3309941) (lf 936842188229836842) (lf 774704907479523466)) (node (lf 58827831894059) (lf 95668786282536) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249124504285802430476) (lf 860288693830090772) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 66528305913909) (lf 7674728314962298044424) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801155093) (lf 1008900885470511148) (lf 114361155321906) (lf 46732801155093)) (node (lf 1369121227708629008) (lf 927836086473392172) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12544200348022960848916) (lf 105015708942384) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68726792364093) (lf 101164465455116) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663780156267462668) (lf 6715389541134645952528) (lf 1098986069003436100) (lf 85837127663780156267462668)) (node (lf 31339638497305) (lf 102266795671606) (lf 31339638497305) (lf 31339638497305)) (node (lf 105181121531399715726983196) (lf 13154115652) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3244301) (lf 101165002326036) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852274697) (lf 3244363) (lf 115459727441956) (lf 40133852274697)) (node (lf 56628540153895) (lf 981897974504865816) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768159698950) (lf 860288693024784392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 6789140484234552836104) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892968591) (lf 3539325) (lf 12348489776) (lf 13892968591)) (node (lf 1417261) (lf 11274879016) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 990896931314827284) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147479) (lf 8117513223126915891208) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 13825761358) (lf 7674737348549831868472) (lf 1237015)) (node (lf 33538930286643) (lf 819750793317351470) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098995421161226388) (lf 891817741525762098) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153060609606779068) (lf 108861046964236) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6936696433977169445004) (lf 1134986279256490000) (lf 990902975944425546) (lf 6936696433977169445004)) (node (lf 94905178124558541550665754) (lf 136351925076026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232471708) (lf 13557555274) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3391773) (lf 114359142055956) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 120956211920916) (lf 77978150488493595035746308)) (node (lf 8117414157133615890572) (lf 9664266256) (lf 134154378182736) (lf 8117414157133615890572)) (node (lf 103916399583387) (lf 14362001480) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 111057922941002) (lf 778319) (lf 778319))) (node (node (lf 79791760605869319544422404) (lf 3408207) (lf 765703199339659302) (lf 79791760605869319544422404)) (node (lf 88858040197222780681601030) (lf 756690502795198492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 1004410478170505224) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 7674584199774221926408) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175837705) (lf 1335363) (lf 909830483788398640) (lf 26939175837705)) (node (lf 33538124898341) (lf 123156577386536) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465169) (lf 860280998322323492) (lf 5436465169) (lf 5436465169)) (node (lf 16712130803) (lf 1098953083654602760) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 14362894422) (lf 9002920936257845018680) (lf 12282159251)) (node (lf 33538661834773) (lf 1135002771930906670) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248573974) (lf 990896933328093234) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056879) (lf 909804097791148044) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1089541) (lf 3162411) (lf 801730896981262372) (lf 1089541)) (node (lf 1269903) (lf 7896161305839299887120) (lf 1269903) (lf 1269903)) (node (lf 68723570860061) (lf 138552827412566) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397716005126304) (lf 14764728412) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5033517067) (lf 3391835) (lf 7453367402570055188518) (lf 5033517067)) (node (lf 26940786663461) (lf 1008892084880834588) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768011) (lf 860285394758287372) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 828737101985349640) (lf 16040911055) (lf 16040911055))) (node (node (lf 720655664502898824) (lf 1116999919636250640) (lf 13556596784) (lf 720655664502898824)) (node (lf 103915460059301) (lf 8264925065921484406828) (lf 103915460059301) (lf 103915460059301)) (node (lf 102158438002440724053245970) (lf 11006631972) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130805) (lf 7453223273088327909388) (lf 16712130805) (lf 16712130805))) (node (node (lf 1946378259) (lf 1008926176385433690) (lf 891816087560699964) (lf 1946378259)) (node (lf 1499191) (lf 9150512897748741242926) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 105015709368376) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 7231862348601457147924) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 97867541135396) (lf 13221601413)) (node (lf 10805813393) (lf 783720896249823256) (lf 10805813393) (lf 10805813393)) (node (lf 1564735) (lf 1008923970718318664) (lf 1564735) (lf 1564735)) (node (lf 1597603) (lf 6567671468958578475016) (lf 1597603) (lf 1597603))) (node (node (lf 80999653353768227677749252) (lf 3309923) (lf 990885382684278826) (lf 80999653353768227677749252)) (node (lf 11342766217) (lf 9298113862040845713436) (lf 11342766217) (lf 11342766217)) (node (lf 7315529797) (lf 122604942622732) (lf 7315529797) (lf 7315529797)) (node (lf 16577880275) (lf 7231952413996934955016) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 9002839868166017318962) (lf 12013723795)) (node (lf 131403384971407) (lf 9297978762848117375020) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 860285396771553322) (lf 1744981) (lf 1744981)) (node (lf 16846315707) (lf 891789696731316236) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 702640711539064848) (lf 8117477227315245695044) (lf 1286173)) (node (lf 9076653869361651925158) (lf 113254932742196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 1099000917242314812) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162371) (lf 81371108605972) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 9002893903664964468772) (lf 11208351879)) (node (lf 88255274378863047984037892) (lf 13825064984) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5704851525) (lf 12818571312) (lf 5704851525) (lf 5704851525)) (node (lf 1892519) (lf 7453151213295266594824) (lf 1892519) (lf 1892519))) (node (node (lf 5301739535) (lf 3424633) (lf 846774590507466800) (lf 5301739535)) (node (lf 129204361732267) (lf 11274715176) (lf 129204361732267) (lf 129204361732267)) (node (lf 100949364644900102929432590) (lf 1004410478975811604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028083) (lf 7674737322161552801800) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83418980840614172431630340) (lf 102265520603188) (lf 7231970454783723536440) (lf 83418980840614172431630340)) (node (lf 92487031301390908245950482) (lf 1135001672419442732) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330785941) (lf 108864469516336) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852565098911132447113276) (lf 7305757406889440149516) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506572230797) (lf 7895981161854204739600) (lf 8117513257211776352326) (lf 121506572230797)) (node (lf 12416630952) (lf 119858981978166) (lf 12416630952) (lf 12416630952)) (node (lf 121510733455517) (lf 107759388057668) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178773) (lf 9002857866071852417044) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 1098959680724369428) (lf 1335429)) (node (lf 778273) (lf 119856431841296) (lf 120960372670546) (lf 778273)) (node (lf 138001260109979) (lf 16912449608) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 13959422032) (lf 1827023) (lf 1827023))) (node (node (lf 79174032212100) (lf 3162451) (lf 936839987327270950) (lf 79174032212100)) (node (lf 100617059377319) (lf 8043537106642709839900) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 12818907144) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389501035) (lf 9002749773083725561864) (lf 8389501035) (lf 8389501035))) (node (node (lf 82209907356971112272592904) (lf 878287698908119056) (lf 103361341259824) (lf 82209907356971112272592904)) (node (lf 59927477723179) (lf 954855485617012776) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510223433) (lf 1004403882979688484) (lf 6510223433) (lf 6510223433)) (node (lf 16577880279) (lf 6936642381429482881036) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 15033720928) (lf 9002947957855609290808) (lf 14429905047)) (node (lf 64324987412501) (lf 102266258800686) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 1099000916571226162) (lf 135804116066455) (lf 135804116066455)) (node (lf 974959) (lf 936825695555420172) (lf 974959) (lf 974959)))) (node (node (node (lf 4630585349) (lf 3326251) (lf 891802890870849572) (lf 4630585349)) (node (lf 1564823) (lf 8043744265628499492880) (lf 1564823) (lf 1564823)) (node (lf 68723570745373) (lf 136354475212896) (lf 68723570745373) (lf 68723570745373)) (node (lf 942183) (lf 1826924) (lf 942183) (lf 942183))) (node (node (lf 13624254603) (lf 3539291) (lf 9002893904764476096550) (lf 13624254603)) (node (lf 26940786663433) (lf 113260167282716) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173196812426) (lf 860290892316508172) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2105553) (lf 909801896485978120) (lf 2105553) (lf 2105553))) (node (node (lf 936836693155233928) (lf 1597464) (lf 990906273405468720) (lf 936836693155233928)) (node (lf 846771849111306380) (lf 11543150636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 133605092925651) (lf 105014367191076) (lf 133605092925651) (lf 133605092925651)) (node (lf 17249018041) (lf 9002749775282748817420) (lf 17249018041) (lf 17249018041))) (node (node (lf 6107389979) (lf 783705503086870544) (lf 8117504244514963456060) (lf 6107389979)) (node (lf 65424633258007) (lf 12482723892) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675162) (lf 882810542942093372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 9002749779680795328532) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7231862348606289805445) (lf 3359035) (lf 7453313358275015016484) (lf 7231862348606289805445)) (node (lf 303139) (lf 94562832187416) (lf 303139) (lf 303139)) (node (lf 1564859) (lf 1135043453861691464) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 76974940848136) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321394720901) (lf 3244397) (lf 7674674290458467172394) (lf 86321394720901)) (node (lf 12416524425) (lf 774711499716657192) (lf 12416524425) (lf 12416524425)) (node (lf 7315529741) (lf 738671709124853780) (lf 7315529741) (lf 7315529741)) (node (lf 16309182643) (lf 8117396129536604045320) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 94568939159596) (lf 107764085456946) (lf 14161436819)) (node (lf 1071961176664227982) (lf 113261241024556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 882810541734133802) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298289549712696230074) (lf 990868890009862156) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237020685) (lf 92368640737296) (lf 936856481880997956) (lf 51129237020685)) (node (lf 1515577) (lf 138546787188788) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 909834883244310596) (lf 8389402717) (lf 8389402717)) (node (lf 3285391) (lf 7231925398996240449556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 111061680865316) (lf 13356032135)) (node (lf 94569275629730) (lf 15033171992) (lf 94569275629730) (lf 94569275629730)) (node (lf 13222035588) (lf 860268901815189512) (lf 13222035588) (lf 13222035588)) (node (lf 16577781927) (lf 8117233999950018412552) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956871) (lf 3187075) (lf 1098976173398310960) (lf 9731956871)) (node (lf 129205167055019) (lf 963862685005807656) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405666967751) (lf 909808494965243924) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135043461982863572) (lf 111059801817096) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 117108525670533) (lf 1597492) (lf 9002857885863061717048) (lf 117108525670533)) (node (lf 133602945163411) (lf 8265096202707324796972) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206597) (lf 12818677808) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067049149) (lf 846753703007846412) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914654638221) (lf 9297933711458680799248) (lf 114362765934666) (lf 103914654638221)) (node (lf 136351858475176) (lf 954863182198407222) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218653) (lf 13289119814) (lf 139103322218653) (lf 139103322218653)) (node (lf 3375385) (lf 9002893894868871446548) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 7674593222366639472676) (lf 1335431)) (node (lf 778263) (lf 927820693310603280) (lf 134155183489116) (lf 778263)) (node (lf 9224227824150619963546) (lf 136353267253326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695200) (lf 14093639762) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 92368641532036) (lf 3342675) (lf 1098969576328527910) (lf 92368641532036)) (node (lf 100617059360903) (lf 774704902646890524) (lf 100617059360903) (lf 100617059360903)) (node (lf 1477224663142154248) (lf 990866691188293640) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7449927727) (lf 7674593206973476683784) (lf 7449927727) (lf 7449927727))) (node (node (lf 82209907429036952849055752) (lf 10939924496) (lf 13153894448) (lf 82209907429036952849055752)) (node (lf 59926672416805) (lf 7896161319033439420456) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206735) (lf 882795693293994020) (lf 15101206735) (lf 15101206735)) (node (lf 16577650871) (lf 8117234002149041668108) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 16644595832) (lf 134152767569976) (lf 31337759285257)) (node (lf 31339638464533) (lf 116559910174766) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 882806688410271800) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105591) (lf 134149814779916) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630683653) (lf 3506479) (lf 90167201628196) (lf 4630683653)) (node (lf 8191210140627507527822) (lf 10469212184) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139100906021037) (lf 963883575726948424) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990887) (lf 120953527591004) (lf 1990887) (lf 1990887))) (node (node (lf 13624369291) (lf 3408225) (lf 9002956955159259398182) (lf 13624369291)) (node (lf 31338833158153) (lf 123155772080156) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436432397) (lf 909832137485139980) (lf 5436432397) (lf 5436432397)) (node (lf 7852679251) (lf 990866690986606600) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 837759151358033948) (lf 14764703792) (lf 3422724115)) (node (lf 103365704188044) (lf 963864884029063212) (lf 103365704188044) (lf 103365704188044)) (node (lf 133605361377491) (lf 1004403883113906214) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615707) (lf 747674511205515276) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 79169669234704) (lf 12617351228) (lf 12550643867)) (node (lf 101717107957911) (lf 589876) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817045) (lf 1004413780195098684) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067553) (lf 9002758786880050085908) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 9002839860469435924516) (lf 4764803079)) (node (lf 1351843) (lf 426008) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 8265123242996786741326) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 6124985639985762959368) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 107763548586026) (lf 6346382602072256233604)) (node (lf 32438613270539) (lf 783718697629237288) (lf 32438613270539) (lf 32438613270539)) (node (lf 7315628045) (lf 105013292957716) (lf 7315628045) (lf 7315628045)) (node (lf 68727597867109) (lf 103363220307976) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 29139004497941) (lf 13087637548) (lf 9002902918560800620594) (lf 29139004497941)) (node (lf 26941055115281) (lf 123156845821996) (lf 26941055115281) (lf 26941055115281)) (node (lf 51132995510293) (lf 105014769844266) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366109) (lf 7231952416195958210572) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127537679366701088780) (lf 9150341744470226436112) (lf 13154222148) (lf 85837127537679366701088780)) (node (lf 31339772715033) (lf 1008923970718318644) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241820701) (lf 945863686705791044) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 6936804515414115024916) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133852209159) (lf 3408201) (lf 8117504231320823922724) (lf 40133852209159)) (node (lf 1368103) (lf 116553870278680) (lf 1368103) (lf 1368103)) (node (lf 56630687883271) (lf 105012487651336) (lf 56630687883271) (lf 56630687883271)) (node (lf 2039977) (lf 6272631650169745866760) (lf 2039977) (lf 2039977))) (node (node (lf 13892706443) (lf 3416479) (lf 909828284765110320) (lf 13892706443)) (node (lf 8633859947400709554314) (lf 100066832859176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125297862) (lf 12819005460) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 138555110105300) (lf 936823496532164616) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 116558232961156) (lf 13087752250) (lf 8117450199120411656248) (lf 116558232961156)) (node (lf 1089971177395601554) (lf 9150593961442522431532) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098999269653364932) (lf 1004406082942500914) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664395965) (lf 8117450174931155845132) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572181645) (lf 79169669464080) (lf 120959835799626) (lf 121506572181645)) (node (lf 32439015923739) (lf 113262180548666) (lf 32439015923739) (lf 32439015923739)) (node (lf 9298167940976811344028) (lf 108864469827654) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3490073) (lf 111060607123476) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597579) (lf 3211559) (lf 6936741473815424745508) (lf 1597579)) (node (lf 1319055) (lf 1116971880478736400) (lf 1319055) (lf 1319055)) (node (lf 33539064504349) (lf 138552693194836) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890896033) (lf 115461539594322) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 2885804043) (lf 3408215) (lf 101166210285606) (lf 2885804043)) (node (lf 8486285992611741450374) (lf 837755296490618908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033081278475) (lf 1004384090159480844) (lf 50033081278475) (lf 50033081278475)) (node (lf 1958095) (lf 765686706665242632) (lf 1958095) (lf 1958095))) (node (node (lf 88520417976457) (lf 954870333050617872) (lf 13288128560) (lf 88520417976457)) (node (lf 33538124849165) (lf 783720896652492844) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 1004413778584485924) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515448) (lf 738667307924226060) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428896601853558792) (lf 1008919577168183374) (lf 107764756545596) (lf 10330428896601853558792)) (node (lf 64325524299813) (lf 136351119769646) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961242) (lf 12819300408) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 738671705970737172) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074084997) (lf 3162419) (lf 7231925407792333471780) (lf 11074084997)) (node (lf 6509830173) (lf 954855485616750616) (lf 6509830173) (lf 6509830173)) (node (lf 138551150198956) (lf 1008922871206674504) (lf 138551150198956) (lf 138551150198956)) (node (lf 1925315) (lf 5460866824533992112136) (lf 1925315) (lf 1925315))) (node (node (lf 24740957921293) (lf 3514795) (lf 882798990016774186) (lf 24740957921293)) (node (lf 92919941079177) (lf 963856087936204828) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315628107) (lf 12818939916) (lf 7315628107) (lf 7315628107)) (node (lf 16577896691) (lf 7674647250169005228040) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 927831143905607708) (lf 1098999263142838320) (lf 10134659219)) (node (lf 91277957943850287122137102) (lf 100067101294636) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8043744303020015894674) (lf 11140849702) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599019) (lf 765688909715030028) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 1134986279256260624) (lf 9002902928456405270596) (lf 12550627467)) (node (lf 100617327796375) (lf 14630469684) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869909) (lf 14966816828) (lf 6241869909) (lf 6241869909)) (node (lf 17249050849) (lf 846758097833033748) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9002857874867945439268) (lf 9597689991)) (node (lf 1351717) (lf 12214255640) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 9298167937122211463254) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 6789068426640514777096) (lf 6912794663) (lf 6912794663))) (node (node (lf 774704907278172292) (lf 3342709) (lf 120957688315946) (lf 774704907278172292)) (node (lf 90068884478223274941366282) (lf 783718698971414568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 828743701672427540) (lf 1695823) (lf 1695823)) (node (lf 68727329300533) (lf 7748515291257270468616) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 29139004465157) (lf 1135001675037114412) (lf 115460666966066) (lf 29139004465157)) (node (lf 1466419) (lf 954857684640268332) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 122607894986800) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 114852675792889672658419804) (lf 8117396131735627300876) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736230924) (lf 94567664025616) (lf 7674755370644922777670) (lf 85837127663781805736230924)) (node (lf 66524279119913) (lf 7822257256844736544822) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890978005) (lf 14966882372) (lf 123709890978005) (lf 123709890978005)) (node (lf 3375377) (lf 9002839851673342902292) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926016521) (lf 3375437) (lf 120957285662756) (lf 40134926016521)) (node (lf 56627600613383) (lf 1008919572671741976) (lf 56627600613383) (lf 56627600613383)) (node (lf 127008023109831) (lf 1004403881100640264) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 6936714436824497684488) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 990893079265738800) (lf 7600842263877932630150)) (node (lf 26941055131685) (lf 113260972589096) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092016033906830) (lf 105013293449236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 120955406614536) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 13826023502) (lf 108863999754296) (lf 3691192343)) (node (lf 31339638579237) (lf 837765192095268910) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 909832140035276850) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1139548161054572732) (lf 891789699281633292) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8117288054694580748428) (lf 100065222246416) (lf 1098989367538319434) (lf 8117288054694580748428)) (node (lf 94905178124558541550600218) (lf 138550948364346) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 13556768842) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 8117504222524730900500) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p35811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b5c72781cd1cd94ca634e869b0c914c9e45c88e791d2239a992c601047e173430b43d987b228f41ed8af687b30f8c1ec8a5e9f1312ec26a8f88a6471e5c3cf8778a643115401b81670fda11aa2a0c6cf0a814c6698c8a70a16f118c22e857ca15f1ef43bd4fb79f6e42dc2a890ae9c47341471185511bd944d688e8fc90aa244d22a0c14f0a814c7e3de92b3261e192298ec4610d16192298dc63900320a8220ac44f082920be42e882ea6332c241eb8beaa62f01342385315828a150a989c06305414c46305860d0a794c3e337866b0f610d9e12a83669e3f0c6c1928f1ea61b1d0c20a52b38f7a4aca985c4630a811f6645987d8a6130964333829ca60f039419f4417889e105a982c44f0e86105a981c68b01720be2980c7b50db61d8a97fc24701a604b21a7c453069d0c3e1878f3f1e760c147b74f3fa43a0c0479f430f9e723d0c1878f50a46f0c6491b4f9986961aa635486a50c910b86129809b05c13e167ae81971e293dde7c292ff1eee12ec7cc52ff9f0a4bfc25c8f78a5ff12fc7c2cf871f0a13447b852fda4824bf45d583db17854bf69208a56a5f701240b852f9889e1b043628418a3b7130425e91daa5ef094c05382e0a5eb095c1968274a5e71bdc361857890cf22cc4334273809a09ca978c139006a0e8c2a9927525df49bc0b347eb91661faa449c653049e224c44788d511de205c46c826907c61b8a13ac04504e91fb6434885d0fd94bb602680e0a5d713442698e50a24b19c489252e982c207623c0c0d3019a1e040338024a5cf193c33f825301364a3c16f92e5800a2042971c1310fcd4b8696287bb0f614b7e394872f0f6120fe05382de826323bc41f412b8262087c09552dd84ae0124139520da41a194c32791dca41b41943259066a02b0ad41579014a3a340b4155908ca39f47448e7865124194746325864d23a1218e0a785448763112c1d847d78fae218a96dc45f00d203f424452d9a39a134490152d7804a492c1b783c8a5ab473426a8f8aa5a70ca4968c04501c14b3e05784aaa59b06e40da84aa906324044184fb19f3e0aac7d852cb8c0218640eb92c9916e4b1e47b87fca58b1cfc39e864884e340c484782ab1d61038612b827081bb037400580e0853f096414f5247815e12b2892c259248d3e0689884bb22493dce7c091cf1ee647027c0cf81097a12ec7c74f81a3e613547c04eed8d0e12b4254801d0e8a192276ecedd1dee12ec77652c38e8217a43be52c1835a16827b9c4c309763dca27dc60f01fa13ea95fc0af095d4af63a285310b5d393676e8ef709aa393295dc6870c9122f645f88bca573010c92d8024a56f1cec0d783fca56b113c3a592b38d361ec2958c6090bda1892237c04b08dd081e367814f06ed0816102821b040d4abe1c7855b026e05a2956c2ab2557099c954c085254f204c3ebc8f10fad4a960908090a5471a8435852a1873e0c84135529f808605c294ec12101b14a660a19298a537071c2cd87510bf54a6602181f502e14a5e3a187b0a52b1ef43bc5293913a24043f752918eae1564372528f849e00cc191826aa51b071c0b4528b880e08da467c8e1119d4a260f7811f01ad4a1e868833b21f94a1692e9182a5070e7c940c7590dc91f3e3e788db0dc949fe38b818f079149f6009800b011d49ee00f800b08dd49e6009800b0242023a93bc553027205a293ac653074609aa939c717031e1652938c16924df205c3f4c8d50fd149b6393872b0f6149ae0c086fd24d30684933c72324cb1fdc45f88eaa4c71a7c358417b8d420d3a0bac44b02fe1bfc1d9872310922404471409782f600340ba4095812e002404a46298c1218a292ec46124b9498633382c5077601ac150525fa4b605c292ec68b017212b292dc141027e08da92cc83f11de236227dc6ab09f5495e229834ca447183c35584fe8f0307840f580cd046e04fc911477f8efe1e543c0522384b2036401281e103d6488a91ac25d246921ce30784fa90d7208c45988728f931f24435488384ae09ca413c8d7110515d622e8574800b23bc4134001800a000433f82de90db12fc88c48418f9e224a3e5c7cb10d9207e40f88f110814956478881e8aeb15d4238434988a60d22929c45d08dd2076477881c90572384415525184ae09d2927c8bb0fcb235c3f2524d83120634012524b8316061c01252498e8206e42d7524780de0a82922c84f120223ca921c08901160092920d24107c20f5452f524197d60f4c538523fa47a3ce419190c8a47b0c5c18a82ff1e7d48ee12c834305e548e68409033063a3caa797d08520720c747974f5386460c5c7a95237863a0c0c86a523582861b141bb5233836a06e42575231a462461426a9170a463130c25e9178a45f118422e922f235613548ce522f898612f48d15229843e089c1015147876a0faa133c24f04cd450e8a391432452417c1bf914aa45b1e743ca82e9082d451e8a3839506fa0e44824522b8f3a1e540db8414a4530e0c1cc903ca287451c8a15227828600943218378a28f451c1c4839f2075451e82b8385228d450e8259143071a45ba512c50f0a22140c512522580ce488e0358236a443011c2384f09808605e271fd21f1c7e00a40168f089c7f487c72a80331c7d487e0158031006a390290ec32506360c3c79c501d861e0c6c190901ca437486c7ca84d32429486e26a84d11f25) (ReplayFast.packedGroup 6 0x1f408b924f0c354e3641887dea717178431253898e7612742d0538785ce1a329c2d24b07954e0e07584e6a7031d342d9537f81a2032c012537d8b6616c429685fca6f706142c35379808603629bbc2e324ad4dd60e185b090134b1c40448fd8eca201640288fca6e706bc39d83fea6e306bc2d0536f85f60cca9b6c0f125fd4dae031829ea6d30a7c1e652ada55a18629b3c667053d4d9612485ef0c4d4d8e1248628a6c306e42d8535f8ce2121a9aec7a70b2d4d6e1ff82d324ad4d662f79306a6af4b240ed535581e24b5a9a9c1ab03b54d4605780dea69f131c7a2534383b64b2430c533d8496189298fc03f11054c661258628a60f092431251df8a06127423a91dea5e322143ef52e781e20b8c96bc6a124ad4b2e3559256a583199433c5135a00a44d2959c7e510014abe4208864a55b1d94952c8c7116d20be417880aa523203c45a528980be018411b4807800e201a941c69f09f949d6328933ca44f1cdc46a51db8d420d2a8e8c14f0d9e0de280ac259263d1e0602187809f33114496b429b84b20a6a79fc25926853c7e2298f9891270e644494eed847e4b2a482c02d2559240e18c8f3e920340548e846178f72185a47fc64b252123de329928282eb0f6c0ba48f584ba489a2cfc6030b3d23c626191da91df1cfc95948e986423c7a470c44d260d0f661ec931891b7093c97848d786464b9a41fc681107d235630192c0919300d493a48bf80764a22459c4611dd922b601b92ae90bf00ec9524263849e098a19ec44d06790b7e12982de8943116425046198c0218621d9c44b07650a36128828c85130944144428b84a20a2a143c251050d0cfe226833e868311341a04269849e09a2132c24f04c909ae127826a86d309541b4452788b6149a23cc45708f111ee22b847a88fb115c23e452388b6148a295c45b0a55149622d85248b43180c2d044e58c0e13923fcc85f0ff1213642f884c843322fc10c4803917e200a446c8bf1119217645f88ac8fef22fc3fb485b90ba216a40dc85d10351f6e42e87da9087217442140079166001a44ac8b311291f4646b87d09117235c445487b91ae21ea41ac8d71069226e474889a908f23a442348a191d2228243cc8e910f1231e47b88f4914f23dc453489991ee2262440c8f71101214647b8850908b23dc422480f9202203a3e9c9010fa5229648088a4913b240444e488592022212427c901109d21264808848918b235446d48b191aa22c242cc8d510b106c647081b090fb238443e483b91c220ea3eec8e10fb920e64788838901b23bc40647c791de1f1a447c8ef111d1e4e48287929187240c3c9480f91fe1e4a319c8c50c6520364618632901723243194807918e18ca10cc80d04311fe640782188fab202c10c47d3900e08620d8c7f9036101763e9805c8fa31f5402e40078fa2001a3e6c7cd000d1f1e3e380068ffb08fc3008619116e23dc3fe81ab03b223d439c8763116a2404427838f07f94a86127864b25414d36025857108e10fee22483fa87fb11241fe43ff88920ffa2c2c6050b09161e302858689c7181c27144e78c0e139a294c45b0a514d2e30086168c27180430946158c021852999c2c126654cbe227932ea6270964989522188ba488298bc45d262d4c7612d931ca61b113c986531588c64c5213ac25704e94bde34092f6a59b118496652cf88c24b3a431c6cf10c54afe23092bea51f193c94752b184924ac295bc449256d491e230924688df117423752bd8c164af20bdc45302f549262f492488697114c1a5426f84ae09ba27fc60f09fd0bce12d82f285ef096c17b42f584b60bd299cc461244116ae30585aa88e31174238446d88ba11b2258c461096112ae23084aa8953118425444f98c1e13e227bc60f09ed13f630784fc878f11441e343cb88a20f2a1e6c451079914f6231853c8833113c20c4413889e104a208c44f08210a8612c82a0853b096414e42a384b20a8a17cc25b05f148ee058923a86e709741b9437784ba0dda2a2c4630a8914fe231853e890f117c24345998c1a16622cbc60d0b2d16563068594878b11441e243c988a20f221bdc25d06f50dd612e837486f309741bc42fb84b60bea244c45f0911121622f84848903117c240448388be120a256c461095912be23084ae8a87118c2a145918c1a16422c9c60d0b25189630486248b67182c2d945af8c1616ba2d6c60b0b5916c630585b0a467118491946238c12188a310c6090c41189e3048626a637117c99c531188c64c42981c25b2605191e323931a84e7095c13952738c1a49ca103c25d040d49fe228927ea693011c929526184b249822bac04b0ae94b8e09b836725c605a29a3c12f00ce0a7a9a2c19d0fe722e41a6c8e90fe50a6e14d82a10cd60d329a1c667054105e60a281789013202410c5341806e11aa412c8e91049212e474884aa67f06dc0fe533d8dc611ac43388dc9f6f04dc9904fb39f663eda99dc7eb11b94ce6037867109114cde07c80f5004911ae22a846aa45b0044070510d9f8a44340e68f4ea15706fc9165005a00a154c2a78feaa00b40142ad91d29f6b29945f083d715f9150623185409f673ecc7da855b21553ece2a9854f1f654cd622980f102f54cce12b866701c200241505331847e23040ec880590be20122cfc1af0e7614842cf532f8e86104a30dc6010c354cb63338678a657)) (q (ReplayFast.packedGroup 6 0x325664a84d11931540e328845108a6199c1518015002601440049309054a0b1c16094cd1ace540c0fb80d90202323ca809505805e5412a81c6512a0634646848c75194200bc24681072a0b11ac3eb8084aa0719441cc803904d22064433846b191e54062468dee9acf151c0bb4cb5810e020c2468d67020e32d297bc45108a64c241628d9e905f1a0441792f6a9ff02f43e354fd87b62cfaa7dc45125f95326227845108a60bd4a6482f2a9f30604a2294f7a4ca0672a7ac5a30a79524ea498ae29f6f156c7db54f380ae021a953c035032e0adc95354f18c7a1bc2a77c6c3028a15b498554ed801200540bb54eba7b209a2a74c057032e021aa73c44f08a2114c1ba83730c6e00541514d7d889e11446be4deb889e11446f594a91af137e617d83309afb35f4a548df8a9cb02b417d54e383f60cc2a70c44f08a6537e34580b905f5533ea678d3ca9bb0af496e54db8f8e204413454cf88a2114ca679252a9b318d425654d7889e1144a5454d5820e0c5495554d387fa4bdaa68c44f08a20dd2a67c0090cce0a8aa10c81110321f1c3f580bd02d12876a108a251872141c50e54cd88a2114ca65c67100de0a8aa64c63500260a8aa63c08f298b004c06c54c38662037aa60c4e924b952fe2d192bea97b019424354bb8d861bbaa5cc56f244152de2278451029e1b3c1bd54b5919e1a4aa59c5a30bf552c628c812ea95f284c1a98b9ea95b113c22994a6a9574cec37154a98d8a0dd23eec7dd10293c260fb8f08a94f02b417954a5806a059c9378268a947199424354a18d7a04f4293549f8f3a1eac398549d84d61b8ca4dc8c5102d5266227845106e6525e0068882a92b01049295459a49e5162a49cae707ae295aa48c45107cd523e28b93d6a5071464941548d88921ce4407548b976e10845fa5391a722099aa43c637090a521aa44c25b04b20d2aa43c53b0b314eee36693baa90b1ce43b24fdb9fb6463c1d19050a7eb009499b93f4a90700d41315481818208f40ed547f8f8a4cf2149d257069e0b9c1498648a8fb1bf438e547b8496146c9eb5479844a16ca9dfc0eb277d51de26a8feaa8eb1bf40c08586a8e722f442e861904121682952c5bb0e6e1edc11f93ad085a4a92a38c24501ce504430d52a7810e4a9c134546f83861d342d7546d8f761bb439854098f6e5022a35c7c30e6151a6121807d0a2a4f32a33c0ed01de0092a32c5ed28c71f0c98341a9817a06a40ed546183561ce41fe545f8e2a0f32a2ec7b70b761862a2dc5b9093a14148f853db848a14349ed5459848a145430d5457885e0b549d454558ba6076a47ec1810dfa1612460c42711f9213630d944f109a2302a29d24d0b2d4ae6056825b25714d5e11f81ad0b7a4d5c9a5544387b6510aa28c84f2751513e1ed817f0dfe0eca790d44f1e820c5c790544f86460c74814544d9ec20c5482a544b83a2074c78a5239a472512c19183171e99512e89c83151f2951260c78598a55b1cdc956544784860682a22c6fd0e3d510e0bf9438a8833ddc47891c709aa47f20a4c14d029208daa1fd1f91f2a12f48eb543d8a5a1642a1dc52d0af9486e90d91d4958f173c2e885c9158d50e63dc939b84864e6aa1bc0090026037aa1ac44f036e08daa19c5e30c4d50c60db8416a85f1d1c3a58648a7a701f49e9542d9426143460b542b8d5603f427e5429a0563d0c18490bca84f0b549b95425a81a450aa11c2f7016202b4096530588724c12a10c5050a26143c50b530d836e4c323eac6c50de5066607c8297069d04162968594820706ac224823d020a075408181070faa0d340cc41058ffe1fec1a687d3020a0662a0bd417037a0dca146c0550519507e11683cca82f081ca0b8374a83b1a2417c541b8e6e1d92a0cc38d1d75505e36685aea82b00f40475413830e0f12a08c4e5281f222c45d540d82860dcaa05c18f0b2d50269a592a5a54a1d8a5d3c0e701ca2e9a956c7b72559501e9528618a80b4cdc1a7540388c611842d65401842a045227dc4fb26064b2a9ffc01502e14036370816120194e7e9cf8888a7fb3e6432453fb837a08da9fcc5b1044e21ca47ec1ab0e7223f40ed53f78086035a3fec5d30ff94fd61729256a7e7112442787d307fa05f41af83c8a7e30a3c1a583490f4e08b41e553ef8a5a49ca9f6c27907a2422a965c0fd25954fae003882ca7d3092431153e78e960bac20b53bd889e4ef2046d28901194f96952934aa7c7089c09753cb8cda121a992c23f02b24f2c99253e1828605da7c0cf8122294dd617b82f30d164dd29efc03f24a14f7645388b6a7b7039c08953d9a72211aa9b2c7bf26c94f5e3e28628a7ab1ef495153a7913a22d430d53598f7e4d620dac1ab274d06ce0d981b500494e9e21393a6a7a705fc0d053d1914e221a982c1b726094f3e0d9816d04014f3630d93cb8fe6068a9e4c0fd02f54f1e16092dca78b12f488d53c38e1e1ec29e0c49d277f1a6427253bd8e8e10549ddc6c90f610cf634c833ca773012492853ab836e4eaa9dbc68905f54ed63a58416a7671d042f0877ca7631f4c9d7c8b50c294eb62e987b70c314eae17193770f42105a9d4c1ab274f1ce41ff53a590f622ea9d1c28f079608b40bd53a185aa0ffa9cfc8a10b0d4e76122807d2737186c3f981a0a7330d241a786a505f14e5e0d5939583b64e4e96388b70c294e4640d8868a71f) (q (ReplayFast.packedGroup 6 0x58c35a8ca1296e348468a844f08a2114c1b9940d06ea04cc00d8ccd0d6618f436282fb1a62341c5c3879d088210fc0fd88d11a561d5c697479d9a42345466687a5089e1e743a888d1087a07ec3bc48d185fa34bc33f8c6511a21a4a632c551112a14a42cd84bb257e346a5c3c44f0c7a114c17d8d071a6233340438d11074231a419d8d088d6b021c227845108a63464a6b837306ea526400d863d05f61ad46818cc91ab24bd46e28d7106762e1c1658daa970f114c1c98b808d6b113c228837306ea18f4229801b05f61ad4a6b8d19010e319c5c38c6525ea328c652833b1911319668c94d70d6a114422783750c7a114c1b9801b05f6319c5c387a50f3a1dec64a8c651a9532561cd8087178a1d64644833b1ac132261cd8c6988a62e025c3c0870f4a1e742298c9d19aa4bd43bd8ce119ae0e545c34c67a932346463382cb19b9319ea4c86b529ae319a5c3c75906762e1a633cc6925ea319a634c2cb1955319e3d2879d0ef631941658d9098cb0e843ac8bc48d6b535c71d8d1919fe33146328da70736021c227845108a60dd431e8cb51aae1ad46b74c65859652623adc81d05151ad619d8b8082c7058c328864b1bc9058e22784511a7a1934a548e3a81430d7c05086550ca637aa050cd191bb61d6c0b192811bb634643ad8163193a52dc65e85510272319401c844f08a20e8c35b8c6704d2028440c88170fd623140b381690dc61b9411d86b498cf021c1538ca482c733dc0438c690e36319c6448163054e35f2644c44f08a20e741b994d71b7237140fd8c951c75058ea5b92f702c600e4227845104d220643f58169038e36e41bd86c51c61319e01c94b7089e11442ad83a318ce09a440c88170fd6231437186b306f604cc9468db898cf0e8c2ad8039010e094415382a919120bf463388c8991303746b481c70d6e52ac93b4c69a96e31a42a8855b29ae3882634c039296e11446348cb719120e8c13488190fd635d40e3927725fa366a709c01301b535d622784511b720dca644ccb70072097c0438277089e11440b18d7504d220643f58169038e36e41bd8637191237de01d94c69b73003400d80d89aeb113c22883971bed32de65b808698d3384c227845118d21acc1ba4c6988a20fa41d183cf007252dc22782a504d238e440b88c50dca1d4470f88f711fe36e470d8bdd83f611023adcddb00723464a5b808718d20f3c1548bdd19e6535c681875b0a9e1adc1348817118a35d25eec08718d20aa46ed8039072e09a440b88c5197e4a9c5ee52f78aa238525eec08700720aa41cb8269102a20ec5ee41638266058a5eec0870552534408080870c7a1b1465a8d711ab20cec17f835a8d6b0f6c35a842717b94a9e2ad94d10d6635d6371871b29f51ad636994b706be113c22883db17ba2f940d5857f0b6a076c3fd884f07fa518435a86e498d3376c68c8d7518d14a06a6b8cc89c730e8c1348811111e04e405086b70c0a149a709d4d71c6131a66348cf69bef52a46d54c69a96e535c01c8e3118d23854050c3a3014209a26fac4912a0935f62278451295235c2633cd6918ce02826bac087054e0a9422883e71ab9028635b85530272116c0438251088e204440c8817111e1fac46285270a5249dc0b386e30dca1bf40c087370b8e06b411d87b50e4649ac475805510ba08643e380a10b41359e2a986b7250134f61af8dea9a33113c228940c85bb0a0c16e880c99cb09a465bc2a70552357265ac44f08a6539264ac4d11c713226168867898f318f41ba4c6f9936048470948698646099a433c3170616351242dcca329c232da3ebc6c326151d6e1cc83a319b9021e69e845108a6533c98482c1058e4bdc04380831bb61d6c01c802f18e91d6e228845326120b1c16094cd0fae346463a8d31091a1d6c228845326120b0433382a3002a0024433885b0ae605ca433c1f710b734ac2688d2e8eb731d41198221024e1d6c50347d788a2114c33382a3002a01440049309054a0b1ca6686550fae0e441bf94e71aea35f463c8d5b091a05c40fa94d5194d1f5e32a845108a64c2415282691032219c228845326120b1c64794cd2a0211442298667054600540048d6708d510ce5f083db1819020e04392f70106376a0b1c1390fad020e228845326120b1c33382a3002a004c0288009054a53340b18cf7007219541cb826910321fac3ec843310b6059c0b581370272071c3eb808318f1216e0cb8c8e8faf113c22894b706f61b1471044338caa0e5c6478467254d020e65a8083020203620b1c45108a64c241608d24810f4bdc22884530cce0a8c009805100124c2415282c70582533421981630ca2021c68c8c75199a123401781970ab653cc3eb846a810f021c647819719ed021e3288039073209a440c87d90fd6021c080808318de156c0b38137027231e4a5b8c88810f194401c839904d220643ec87eb191e021c65a848d01b233a40e3855b02d5058e68a8c831ac633943298399005a065c13488190fd61f640418101020e32cc06d80d905fa071c46d81631bae04dca5b8d7888674bdc6ed845108a6199c1518015002601440049309054a0b1416382c1299a540c6b38651192a00bc6fa846b2a0a21a4080881b10b610cc3ad839904d11d6e6848107194110ce369844f08a2036c06c82fd038e07d413394251a2234ac3ad84329beb12346fa84d11bed) (ReplayFast.packedGroup 6 0x39ea315c68b0c7a18d435b845b06f20ddc1f9844f17be39547468e7702720e6c129809b0c5639f441683b5112a001c73a852700b6160c634c4871d052f7e34586870d0618d41d18653073231cc7388e591cbe0c8c31580051022099c1528bde98cb0b841f9837897bf4b7c33c4bb38cca1212404c31f10112ec6938928e9723121c732459d8b3a2e36020804b1cd92e1e3a085aa90130e740e6927104d51676020802700162d0c2ce87e980820134744459d8ca60e8c2a986b7027220242ce8f050fd2204440c8817111e1fac462852924ee4a6c37247e9849e232418a8eb88b3b0e8c12785530d6e04e40e792770fce1fa444788170a5223242cd859d06123bcc7518b4b8d1612ba404c6530746154c4044b4380823c0a592c28906d123762f981b90bf9219e2f985fd10b706e42d9482188020de240fc5f30bea10e41bc48098d6e04e494788111032205c44787eb118a14a493b86e511fe166c0e387510bf63bfa317c3a11ace073446e87eb24ed18ae33f831105c1111e1da82a0875b064c1334365876a0dda1b1d2ef251d0b6e38b944885af00e4135427d827a0e141b4828904d509ee145835b107620820d4c01b01bd064e92a881282cf113c0fc8bb282c7168c98a40a39a4a028413d8ddb0146058c6c08167070a0e2c67041679b02021c228862f0752367c39683ea82c7151c59281671b02195401c84550a8e113c0b18d031b8a04dc632881110362ebc31783f5191235620b1c087089e114c0b18ce1170e33541fa8bb116fd058e35c86550072021c228813702c632544088817026223141b386e307521c6c1f58d9082c704dc35c86550072058c6324167964a195401c8ca7193a32bc6348cc9026e09ac35c81639022206440b81310fd623141b488ad084e1b92051cddb04f6151c69280a10146058c0c98ca7193a059c664419382c62c9420d86550072151c0438281032636040d48d5719fe0b6c71d41a9810e18bc1d48cdd05ae36aa0b1ccbf02c6328440f416382c632841d641638502058c6c041938caa00e4672808682c700e40438d9f07520aa409b808702c6021c6338d52814734946ed8655007209ec2a380a10146329c64e81370716059c664836324de0d920b3c38b0836195401c8087198a0b5c135830b0976216a051cd251bb609ec05082810caa00e422a808704a208bc3d5862b164a028c66c8cd519fe340c185867f0d7209ac408880d0cae197c67484c7097633c467680af09d212ac0828480814718ac59282810836195401c84550a8e021c12884471b0204dc4338d5918d638ec185826b102220643f5816902ce071c11d84d1098e09f402a81930f8e027c05188090351219e71582810836195401c808705ae219c13542d7826e204440c881702621fac46288ad05b60b5a592cb8d19b20e8c6c6462b994218ac40fc81f19fe0e2c6c4481f875a0e2c655462b8caa00e41b288190fd60eb41b18137195636221d6ccfd09a233fa1b2c44f08a209ac13482fd054a10fc37683e886c7151c227845102d2071c22086ed07d509ee13d8dda85bb006c06d42d98ca61ae41348367051304c4408416382c62044134862d0c560d9c40f828882c72074098816284f70d9469280a1197e360413d82d90aae33da16cc27b19ee38942ad838b05b2195401c82dd04d220440028e3103f6021c128844f0eee110c17e8d6b067620fc97b94b31bf90b7604382a7194235c216cc2811aa509ee140827b19aa0a046a3838b17750b5e35c836706d21b9437183a9075a4ea43aa872311ce214a140c32b295909ee13d82dd19b236341d18d5b010e114c19d8b8484fb326c6378df684f70b741408b8d083609ec16e8b8d0caa00e422a8cb505fe35c213dc1370caa00e422a808704a2113c22986b905b6232413482fd168609ec13e827917220b5c16c880685b71ae409b88111032205c09887eb118a0d9c1b488ad02ce1b9437183a9075a0fdc11d85db0f6a076c39188e70ffd0a065c686550072115465b828105fe335a140cb43010e113c2298b4b164a0d8c16d8280971b0e341c58d0285bb0b745c68ca1097233f25c6c0a7010e114c25d8d89071604dc65e8b43170a0a0632a803908aa094413c828129b52d0e227845108a62f7c5c682d516850b7616e8655007211546bf8ced071638141858cb485bb328c67f8d890caa00e41c582dd04d60bfc6b742dd88aa0b7265ec6550072115465bc2fd1969328e1858cb719b2328c408888f09a233f40fd87770bf6166c2d18cf311a304f44684ca38caa00e4228826b04ce0dfc1528ca319b932de1858655007211546508cab071632d613582dd85ba2042655c4d11b0d328e39683e89943113c0fd8bb38eee11023cec6650f39234635e852886cb23446de42dd810e0944227845108a62eb45d98b8506ca0b7264ac08704d20a9c6b04099810e09442278453013132260438251089e114c1b28b8101330a0c140880b0f8e19ec04c82fa98d30c8466248d19a4a02844688dda98cf0cec6b54c65810e09a413582a705fa0c1ca568d4497630cec66b48d1889e23446328cd9070a2ecc1fa8bb098cb0e745dd48d19b02234463284bb1c5531966a994e11bf92ec666a8b87a9c233b425d8cfe91a30e141fa844f08ce2ec2421c3691086202a3cec4e909011ad631e86ee8c5f11445d54163851218bc1b340a18142)))) (q (q (ReplayFast.packedGroup 6 0x35f614a83ca9aeb30542858c0a9ae7039c28684e29ad335a46b8cd71021204347a64d719c9e042c75a4d69a25a358677a81071f15356e6ad8fd3070a3eb26adc39d070e411a6acc24701de08da6abcd57071a0e2c7f94d579fa20e8c8ab4d4b859a4c7a6a3c22b045234f69dd83789a63183c07982369a5f16f49a54d2b9a56134425d91a89a57468425f919c9a4334846958bbb02ae29a2695c16102b2295a690ca37154205745584d1b9d123b041c28ed69a231a2c05c85e9095d341e35186489a0702dc2d484ae99ff02b417c4cfd8f321e843bc4cf38c164fea678c1a5044e4d6a674c1ad19d133b611f81d899d308fc0ed4ce58f725112670c0350746225266ec6b906cd23f63dc8243274e23f266cd2cf1c01335e361854499ab1b143784ccd806a49c41344cc982421472662c32724ad32f644e88e2996f1ee49ab4cb580164942164c2c9012520fe12788c925ca20fa657c02b29d132ae304860f0a39329e0fa93f6994700ec056929c993b526c1344c9b83ee17d264ac03929d5323605682f698df31bc1bf83911aed31be6c983851ae531b61da837498d70ddc20c4c69854a09ca315c5650c55319619d827a9723006c0b8490580aa24125c6c14302e117de0fc86090c1615cc2fb453f8ace14fa5a1c60d0c1e350498d8df291e7050c1bc48df85924c7a16bc65505ad235e305860f259d11ee02d865f08f5225635b86fb24ed2196093851c90c7090c42ec7b9269620be99387228fd3071c3f4482d8302090c3db9345269520ae0fd877a8f9f1f3c43248218c16183c05c868b096117de3bb85f690131b141bc47e98ea217e23e8c7870c311cee306860b0b051c061e683ea8df74cec372433d81d60cf235dc3cb06e91a5e21d877c8c67082c30d453f8c1a182c29f462f82864bea315c6c3262116760fe85f48a7f051429f458388c6218a23bc3a304d10d8e3db876885c3239c39142858e9a070c20b41cb884e298a0e4c6bb0e720da205ec5cf0e3e4c9c9a5409d80de4d7a02ec6010b961b6430b8059a64e1c7a020c7bd252d001e020804d1d1201745a186b70b3a151c013824f0ca602f45c683a310120a141af8059000e0c2446488111032205c002888f0fd6231429492770dca1b8c0e481cf0f6a1cdc3b288fb11e6217442794d30b4101661d186b70a8e0104005928f1022223c294859b095e130c7774007804e02f45a186530b3a151c5c688090746093c35b804108b60b8446488db1022206440b888f0fd62314294852724ee1b9437186030302072c0e481cf0f6a1cdc37e876511f223ec450885d0b0e168404e800700b2323410c42e1850a009c05e8b430ca616742a38b8d10120174020800b05fa3a8417c84011dad0a1605e8b430b3a2e34020828505170c8c7804285804e194c2a383a3049e1adc02088c911b6204440c88170262223c3f588c50a4e49dc37286e303961ed4760836707b649aa13fc05b0515060e33c869f25bd04ee3338446817b012c02080bc80bb0104025805d017b04e4736405d8b3a2d0c09d863d0cf61adc2a38041009a012c013800d0012116c02e8e551cce093c329809d0306204405e8bdf073e0e641bc83771cc2397c1f98401076a396472b830905c2099c417882d04fe001a0c1c6350cf6116c447880d0f8e149c2c18477172102f69478e7080bb1fa45a1859d00ba0e3c12a867b0d6e151c013845b0ca6202405e928f17620d8c4088817039604c4447880d118a0da41b385290a4e1b94371873b030a0f6c301875503421c04a2887ee817b2d0c329859d00ba0e3c12a86b70a8e009c0c188c911b6204440c88170262223c3f588c506ce149c93b86e50dc60f6c0e587b524d5017614287e90ca60e8c026804100ba02f431a867b0d6e151c013845b112e237c40585270dc61c6c3158477284209a415286788c57002431a8583090e010477442858fd20134020805d017a206c4648183862a010475c40bd849e3a3202ec041009a01741278e8880bb192c33d86b708b6017405e880c80bb0174013864b0c5e18f4020804d001a20440748e771cf6208473f40e98646232205ec027027618d435b854700820134004845b111e149c2c18487017a03a43e340bd813a3a141d180bd176103a623b84c31dc90176013864b0c5e19ec35b854708b6094c18880e900ba2032074c3110136094c013864b0c7a19ec35b8547008201340068009102223240748e7a80bb026c129800505c2017416f413b8c7a19ec35b8547008201340258027001a00243458895027639547468e770272192c1888253013603a63198c6480bb116c44787c70a52149c0c180e9050a11dc95b885100b904ee44a835f00120034013804b009a01042a3862b0d1619ec35b845b049e194c3e8882b027204ec408881718e231b47388e59000a2034462832311ee235c17086e50dc61a5c39c87b50df6230c42883fc912b010402587e90fa204f409c8e5c8fa3151c3298009001a009c025804d008218ac35b868b1056205c46286e30dca1ed4127867b08b62044406888f0c6a14a429386030b061cdc24388951d421c06380824f0136235c3e3844d0d2e060c074828508ee1f443c948959d463bac04d84770f8d20ae947826b06123a8a319c6350cf6116c416882b112a001c31985270b0611dc634462b8c562f7e5ef838d071e39525efce5d0746) (ReplayFast.packedGroup 6 0xd8a9a3d36b268d0d8e2e7824306c554de41c8812aa1f1ed436c950eaa57031421781592a5554d691e8f1c9133175423384dc8feb01f41f0850701ce09040ae86dd08ce067c3f787f10fea221444c87e5277e1584260810eaa6705742ea8467033e158444c87f0aa631414504552f82ba157a9b0c5e926c1068603e81a09f533ea43b454f7a9ee1c7aa96c6ff291954ae34885db2a53077440287689f1b055c7c6526f87c21ee493755278f72186a54bc0c1152d549600d801501fd501e2e7940726014c962e6824107c21ee4a8d81072649546e0ab83e10f72546c9a254db8d424f969f294db13be0d444f854db939e4f969f2835706aa2c829f2cacd06a62b72676c18f0799066e0ab842d1d06174c45c88b7069a4b1c0cd821119d93e3621694da86c74f941b14a998ba203047c64585830a1612549d52515322a4aa92c15702b22cd2937c42903ab090c30d88b7258e055c9a2926f0422041c0ea5331a6621862964d2c926953a3e7d682ff1f712f7e5ef8e8e8ec31d843c5871eaa471f94087539f843616ba949d39f09cd06860c0858725260682a90c1890a85547e2338f74aa3b11cc72a45878302161aa8dc2111dd94d4e11f842326a521363dc884c8b0f11d437e85869f53231c472484d848621326abcd571f513fb623385d702b23fb2a8cc5e10b61545e0ab81dc826b04d411b5515a4b60642a89c40b046d544637f83db0e45543e2ea876896e7173c5b94f59a4623d847ab84bb1eb154368f2848d239911f632f847c875b0eb413f550b8f720684932871eaa13063c1e55507800a0b7a3adc75b1021540e00a808ea96b14543dc950091a710e43be48cba96a2052000c8cb11a6001440d800104cd5406122861b249f493c087427f8cbe09faa7dc50b29e701f477a54cd82965332a75c8391026099aa74c46723ad539e7808ec5a3ae12348f54b258d722c925efc25f17be39cc1c58ec48413229477441dd83ba08240ef420b806a099a0d1c72511d61fdc0cfc1a30416067aa70c21103b1536e2e98e832592077a3fec7b70ff9535ea30806f0d56361a500c1bb248527ce50089b507b60f844f94a0194022f0c1e989bca0d70f844e6502580d60a8278ecf1d20493ea68358fa9071e4102a28c0ab28a1535605780daa0cb47441e64f2da0ca3cb425e90709e5341e418e8f28a9a73a2483a849120c553466469238a99f070c20c546180de0a7aa24c06b28914eaea308e88a73342041829022a4cf4e9c98380dca33b1bfc933919ca04b40941818f2c9e3b0c741828f1c9d1f2f7c74747cda0f20c1481041b18f421e649d5415b8dba057480540598db6016430d4135844e4e641a440a5913a4f3203ac6db0f6a039c30382410e3e23ac47187f7111a0864a46880f033a06842728135014a1cdc0ab815b00ea06c43e654cd88060de2a63c2430dfe05fc3dc861b11720d3442588e7076206741c7871ea96f1ed436d871ea967002c0098092a957498411b549b80c601841e654998f72090c30d54878b6a1de2a38c3dd159951861579018a0270e3c8095455911a23aaa28c1e501ad4ea602193a8a84b0024a12544987760a82a19c3cd07cd509605581e501bd50867449063091a41a2a06c475169d4e969d2861aa8170f5c5664df5821a37d29ccc407016a4e629fdc40705f14fde3dc935ea7eb07e404b53d3847e4d7a9a2d3450c354f3623a8586a783067410881d4a75b08b409353ab8bd61de25b8cb3516e61b6c5b853a983ea05c400d80d6a74f07ec06e539d829215129c7c5c3271312748fe535f905e186a9adcb2f07c2293254cc15d15310b86170861aa6af1bfc39142e191721bfc170533b838616ca98dc06517654c56993861aa62303c41a452f7970210ac5d052e5965e41865a4842116b53da67b484bb1ec93c9e0788247025d3c96793906109863c92793c4d509763c9a7b7c4bd1edd4ade05680daa3ff086c1138126a3bb47748ff84bd1f354ab6090803b01b54a9e12381fca53b06049cd529b80ca121294bc6b9026e0da2947d28f06360c64796528f9e460c7482e528d80920382941c0f12503091c0934cdd826e33728d8c0b505ed434e869831b06024372869d1b1060a434a3c0c2590f0122562a9889484fb1af413e4bb180662ec2938d48927e90a4e3548292a4df090c9e6526b84824e3a7ccc6431f31359e1d08d6685b30e3416c405d8f6a0172924c5bb255946a62869470a34308fca2a519d84824f4a806c5d920193fce28a939c8ffb10843fe4d478296351a697c23f1a5d33a62de8ce890d300cc4344041889e0102074c24f01d13f4607593c09dd710d49d54ee9835e4e2230bc6010c2d3b963dc817485bf0c4416f4d7d831635f2746c42728c13a1612494329d0708fc9d648c9849e232273ec0f3250539ee30592489cef086c113812c9ceb25f428189789ccb0c4c17f90d29cbf25241a889549cbb003c008932899c3154c67042df813619fc16f4e598b4612ba72bd39905e5395638b940a9c77198433187b09c3f179c70f43b18dfe0ec271cc0ad0152495a710c619281e139a70fc52d1bd5386e00d800d024607c406c4deb837216ba6edce6d091e3fc26e2c08107ae511a6d5c7a70f421b449944d9b80da120a6c9cd930922123c8de4d939dd2122c7704d8d844a08740ff4d89802a0624a434d878cd212126bfc069046d)) (q (ReplayFast.packedGroup 6 0x55c11d87b50db653da0ecc7370b8e06b40ec50e3814a1bdc87182ff0606420c13a8f96a8371b6c3dc9564996f174c3dc8cb7063a506a9a1c5d1268556e69a383cca59305fc37f82430db6531c086950aa343174c96491a0ab3f1a1417a559b81ba3e52acac1810dfa0f84acd5575885627d2ab8c0610321556e3da823b02b21b64a7b552b8db254aaa6dc6c32b2151c691b830ea89b3c84a26540d8bce567a417c3db26ad0a0ea9386fd105d029614186770149502e12187b7289d45f63d38d7d24fe063c6c387f3ab161662052c0a52aea536a052c7f3149a1a7434f869b0f4e0294ab89595169a564c5a984810d5a45f4a388b2ea2fb50348be40a58f4e1a6c34f869d079e55c4aca8b4d2b262d4c0c08acd01024e6ca2387850fde02945a747f3949a1a7434d82830d421e643d387f32b2a556cadc940b167d56e6350869d053a2c845668b3f04f2427aad7d075054e42c23f9c3cf16a21a7cab88b4d04862b340408b2f02ba17240cf87f30c29556ead195c6a89f142423a861b281e4e0a7fcc01709093f86075850925253f6612c825705a12546122850d0c35201615a8e98850729345ac955b0f320a0c958955b28f62542141d55b05064d6c54a880512aa255c549d32912bf1bac0d8480596b61ed411d869d0d3e1e9c4aa8957165e4ca40ab86db29f2564c5a94283952a2a4c04b935b0506556c34f869b100a0fac4a8947f0bc212a44af8fd8967b2ccc24e8b3892bf2d3c24e8b54900b556c14180970d42257c5a8869f1009257e549947f0bc22d4434d869f09521e844aa8957169e2cbc5aa93290dba1274ae48ff92afa3f824a8cb510d3e1a84402cb21169e2cbc4ef87f516990a0e34e869b0d421e849ad8445012e2a4c37b8b3d1fce3f7c97283eb23622544ad0895e834f1bfc0bf844d0f6a08ec42487d3101e513c1d881a7050507660ec8805260153de0bf86ff29ed556e5268b5916ae56bcadc935b0d422c844aa8957165e1a7c9948b4f2ba22d44ae28e7b2ab557463dc82430dba0574a7c8b532b9e2d542db95a72695573e29b8e7aab9b4b44070803f0255571634f8b4f0a62556e282955aab5f4d6cae2935b0f721a84ae650158f5e1e843d687a72652405412d825d2b5d57363d0895512ae2cbc54a869b2652055cae495cb8ba20672ae4c41b083e46c45a455b996ae4d6cadc95c58d3e2d3c5978b3f0a0a531aadccb5b2b8a1a8459795b920c22582adcd5b908362582ae3c3c9078e062c14f55c596b6090cae251b186da104c8d88414ab8b1ee459794e1152956b63db81572b59570e116812eab8308b409655bf8f421e9c1b695afab5e0f324b0c6db0179257e4af89610c914d5e1219527264e4d5aadec6dd0e4156e634d87a1036e50c420a825b05ee0db4adc53578f724d5aaddc52f0b2956e600f93288337041c0cd55538bb2554aadbc0971fb956ce3da95b2ab6b0a8c16855b3847e5382ad8c15908ce3faa974c1ab083e4ba2ad7c225083154e63d087990be22dc63758778967b54e45b88b3cab5b174c0ce55ab84b209741e355a98d0a3232ad3d3270e41538621695a6833b08ec9a588b9116e0d3496394e10339569e2e986db2acb55949a54d07834a16ca353c6a71a0d5696369857cab471b1439841a184820682accc18f2b320b6a7b7d1ab1ede468a7f8cfeb1fe2123473655a1885a2a52acfc5311bd53c6e0b080c11e3556768ca917509aa3d724a8c951129e1922acdc15d0dba53daaccc6cf0799565e1b683ccab2b25544ab8648ab2714bcac8c5950b220634242558f88c6117c2c854fda9fa2d62ac6c18f079a49ccac5c25d08c61b3c324558983ce037aac3c03b012556161d09082ab070e3c8235581aa3a2d4aabfc06d079951de3278266a623096c12c93108e4b4024a3b8f148e431c943c28720aafb1ddc37b47238dfa1c8aabdc52f24e555e65d48ba0aaef2e4c1a98a06a1bb2e5c1a88b008f9b43743e65575a8f62d5aab9ca1106a62e72aa2c6910f421a5445a88b7110a231c9df93831fa2126c23a9545185555a63db9568aae32d342848b4eaadf54ec2848afeaadb173cab3556b81fe08daab3c6db0f72559aab4c5cf0c252dc636e8b70a7a71ee49e955678c26559645c88b711ce231c38f95638f164c02ab0c4d71ee954862cb95210b21557e20d81dcaabb02c417b44dd8a12090c1a885c908ce185445a88b7110a4b1c4408fd1277e2c1424d93611512056406284dd06360772aadcb57169e2d541219559aa4e313ea078fd09887313c62186dd179d555e858833b21b530ee287850518755346a688734a7a33ba49ccd3d11fa1437618b90dc8e6b1cd49cc4dc582fe3712949c1852525554e3b1880503b1477e5ca8b931732477c5cd4ba9aaa62ea4aaac6e11785437686e82ff20f13ea63da8fa90e49554e36d86d917095546463888694eb14142878a74aa9f0024009824701bd55365ce8351160d552e282850f18055516aa28c24aa93141471055479c3e30a2aa2c42b0ed252143708bfd183a14b499d5543893a1cdca39d41b28e623eaa8bc0c52a2d1d8636d8760aa8328f41a88a54a52711d43829292aa7f03147c6553d96120d445cf553b95fa0d445c9473585fe0c5c87042838e6a0a0c4214b6daa76143c2818b6caa772d8c2828b5caa731b6c36c8b34817b1ed42e7824328121e2c05e43638f6a) (q (ReplayFast.packedGroup 6 0x1a7c53a869b1cc90d8e2818a6686a308fca27430184364f8a0d3c301034e0d444cb8995265254e40d3869b014a1a8460e846d181a119c4b690d286a3069c5e187e106021a7c0528363182e30cc60688990bb20d4461787b70b9e5514ab44899834e2f0c0528c3308561bdc60e86e102ba30ec61785cb2372402c9fa92168603069c05286a12a7a069c5e19021014a1f8418088990d3e2ae41a88c2f047610a42e893932a2d0c060d38bc30d361a7c05287e10d422ae42228c33173208ec1a883010a3654fc6174301996e0c0482c8c8d062a3daa26ed58b0af90d4660b85031819069e0d38ab506a225a4a9c8e5c86a302941b187e1034e2ad4515869f0d421e84747835121ba2bfcaa684dd15f93a3e34f81a7156a1f8451580a51cea1a6c35086ad1ccb32dc7324ab58d5a1f840d3902111321a7c052836306a21a8455a8a892a9a08ecab780c50ba2546c5734ab58fc232dc55a4e75aa9630542818c0a956b1f840d390210d42029434d869f1cca39d444c8f1d156a055c74791b102e2022c021812aa363008c0a2814326521bac6d551a1932614144bf50e387d60b0c16d818f2b160f3286cc3e115cd408634d80a50d424082869d0d7060a475a810d4d11a42025c928902100160bda810d009060a3ee2732d075062a0bfc7c58c8d21b50c0673290590602408278ecaaf0a0a2ada747ce8f1f5a323418a8f14996f494413a808b025530eea3d87e097372abc2818aac92c3230436e8bb90a062eda460cc110a0630120d3c69f06c61f843d081a7118225844cd899918322aec99485d9281a30c46168243187655624b4c69b0d422e6a4b0c7e1118202940d38961048e1a6c34e86a10f4225a478e896d196e51c278ec69b0d42434c0524cb7887e06dc20c8cb72b163c740ff93b92a69434e13a94d09e3b07d49a4857e996f4be437849698fc2230405281a712c21a84356869b048e0294a118969246e0c3c13a869b173753440524ab5aa962f024b0c69b0d3e2ad455b8aa108560f844b04ab5955e146ca3f85df155a2ad42548691093a140c8f948c1834e1a6c34f80a506c61f8435088c11336266460c8abb2652091c6078b9b0a3651fca11850312d2434a5cdcc0f0d3e306434e86950f4e30c43dc8243289e142461395272b2222d429b8885172b3f4461648c18fc251ec460496983f648f40958d4b1e3923060d3869b014a1a843d088c1083610942158aa1175e25b4a1848c1814a1a6c350896d12d2306c2e788c092db0bdc005925129a125a636c90e29183306c5dd824307c2506a42bc243289d069e3f0947b034d1b5e0ab81d8834f08ec0e3869b0d3e02943d08b95034e30c44c789930f6a176c99480c50d2223045fd86d70a62070c2d9925d088a105a36bcc150bf230a42549388834f029411d869f034e306428280c50ba2546c5e241a78f72180405286a106c62e6411d81c70d361a7c3d0869510ae174c9a588b5116e231c65b8d0721b24ca43598b9b2b5a25b4222896917722ebc05e80eb23621b5c0d38baa97371e8468390d926521a6c1f08b9aa1b3118c230898b267625da5cac0a521b230c45ca8c1aa1b3071c2fe80a51732174422291b49a0f096c12e8989299e25d25cdc44525fa46c45d74b99885210bc5e24b958f6a54aa4afc5050c2917662f6947e86c71a845cf83630fc21a842ec8a9d12be2e74515c5ef28fd257e4b289632652257ca9c8b9692bf090c34f8b950a0a549c45c88e717020f84ade48998bd651fa2ecc0a51132031434f8b95047614142e8951b17010d8e3508363173d136e10e95c086c71a845d0869b0bb21a7c3f086a1014a1e641b18b95173a2a74125851b28fe1a44742942309522e6c24e90d906020c0c8d581fb1f0d0d8e2ec86a1014a0d8c121869f014a1e844b18965172a2a7499485050b9e1a44a069527173622dc24e924911020c6426d4363aaf21a4497b83628bb31f8435085d9113351ec5ce45d98d422e843dc823b0d3e02943d0842f0ba64d2c45b8881118e32dc5cd896312ca2e5499485050d22031426d85d92342126c2988d068fc31a8405287e112bd215e2e994571132215c18e880326a5257e4da835314a91f86350895f0fc122662179457248a52123f0c0a5295e1f841a98a2b1422245c48c9329142a1a7c34d87a10d22281c44c89c51732282c23694e897332824a0685ed141e12a49c74a2b814a0d4c48b891926521a7c3d08243142a2824a9886912a4e22d445b8885118e3f445078899138a5034aba950f1415226634881c7018a566a3f0c9f1014a1a7434f94af0f4e258c4b287e1265117665d09579172e05642ec95288fc32e540738ba10482141c34880c3172601f408787e30fc22284440858711322e64ac98b9692bf1a8405294af145655944af957317021ee434a869f172a46a424d850d0f4249bc54e9361093a2e6a4afcb8112c62594994895f26b22a724afc0c3038e10a40ab80dd12be025c5cb8f0f0dba3c6c2eb87771e2d559651586a113e128ae05286a1295e0d4c5158a1113ea245c48c93292aca4d644e2556592be055c0e38097038e03740628f14945702941a9891712324ca44fa8a2b138a5594a9c8a0aaacb0f8412187b90dba565450695cf141e16dc30bd5a70c2d28ae1f087b90852055cae549f7939228acad88a1e9387270c4fc95b113ed397672e9250a9ef) (ReplayFast.packedGroup 6 0x305a13dc0ed136a1e6479e86ad0c4218a410e869b0d3e0b2c16282cf0cc203b40d387a704f60fac9a98701090209744928331124e11042f5877727ea48844e18d9302b62862493d5bf12324ca2492cb71015a004406c427b8f323cf43568629043a1a7c34d82cb058a0b3c33080ed034e0bf415287a7124a27244938a1f26520fac9a9870116e22f0c1b7848102ae4a7c6ed827aa71f200c0ee4f3d81da1ab434d869f1e7946c6744848f20d13cf69a48ea1a48e35c650e93889ac305142bb4c25801e007406c4b7187d61e643d787ad0f4238ec3d3825b0d0a02b4a57864906da5534112870088631d742184a8194fe041c750833b1d3129fe79a833b1e7928961f08bb6851b0fac3d394af24960db47d941938d3e508c07681a70d5a29fc1468a250326281c6b88b7083270a9417e82c50596281c1f58d71074e064a512c28d01da1ab434f869b1502281a146c6ad0d3e508c0d38d932a1e0a32409cef528ae4622146c69f0d5a29fc07681a710260a345128b7192c21a6c34f86951dea462442b8197086e3ff49b78097236205c2146c69f28461ab415282fd058a0fac1d38a2503273e2c9028ef520ea479485880290c9e197c13381930519204e34f94230d5a204a13dcef523ca42c4aab807d00ee197c13d4a7f8d5a1a7c07681a71ac229fc1608a0716e20ca450e9557172529fe0d38331066e02b4a57825b1ac21ab434f869b01da1a543d38a0714fe1174023932908e24e4c61288571cef3b3408691889ac31ab434f94230d2a364c22e8e7704ae09b4165932908e24e4c42b8d609cef1a7ca1186ad1b264d2419b4d619d9a4624247917e984b0b141f5924b2b2d2dc66b88d6095034d2453fd2472a7e04349c44a7ba0ea555c86d91ef1ffa20fc9034813a692364a29ac00929890b0e3d0879916e103b60d3881301a64e3c29a82c328f603b2161c7a704b6096412b825d2b92136c1e640ed8f4e069c9c788130a6a034c34f808b0d5a4bfc076949511423dcc8d0932924860dbc161933a90af29ec1f08bc517722f045c08bb7177a1ed442b4a7b982e30bc5cf8c0d184a502c619453581a62584a3d853501a61a7c04586ad08e24bfc07688a11ee60fac97e91750966460a29ac0d30d3e022c35692ff09b639dc0769495114214d48d08f728a6b1a6c34e932928ce14d40b684dd02a1204ea3d938f01121a7c6c3869b0d3a51dc40986ad2b9e29d48f294d114f629fc23a8a80a9a3204c532938f0d3e1a7434d80891b0e51dc40995cf29a129d653a8a7b0a0629faa68c69506a1204e0d3938f0d3e040415282fd29a21ab4a4a95d107c20d7473a8839239a204c16b8d4b20e95746a4a82cf2b8746548c484c722e953469c7869f28ee53443d395c3079e56ac0458ab9132e4ca499d801b178605c40ab8e751ff953469c79495024a0474090808b15722f0ca6881570e49570e044869f1b0e1ab4ae155cf8f4e438c8be55c3a92a0b3cae155c982420ccaa3bd2fd034e4e3cae48101054a0bf41ae8839102651daae5c7b5186151de15282cf059a3d748299195006651daae4d349059e1a6c34f95c5a48e54e2ae1cc0d231245d4245917eab83016c13d559b8f421e6421d877d0ef617c437946978f421e642f78696940306fc50055958f421e643bd877d0bd61bca161c2c307d6492c1e64ff5aa5228dc5398ff50db6174c38e878b28114e9605a94ae892f4e9424b550b8486542aac4c039006a3faaabad27307d555be1e792f8aab355642d955658d8a0dda27cc0f309f155662d885330bf955363d0832b082a52baaa2c057255700b4955553f9dde3c04a9ec4bb1dc154e68c191952a6312ec8ba552b87c256caa94c23f048628daa8dd1d51dfe47a624691e8aa2f1104198550f84da494aa86d0bb06764382a74d0df067642e26abd4211aae2f7c24691d9071a453a380c2c50e0153463d787ad24bd52be34282fa9897312c62686db1799364e6c9950d1de9515e0cb8ffca6df002c136936ea8a715f42fa54238cd212029d6c21d27594ff6077818b00e14f8e00b801300120a5492580709feb295c51b842d14e53fa67fa900109763fa29c9c7a10f321bac3bd46d7978230c455b8a6f0dae30a29c7d47b21ba1a7c34d92470d5a4d2473a9389a40a47bc25d91cca6a71e9cac885972b16361c037870105a10d465388a5514ce28dc53587b906a12fc60c0817f17e14cee6be8f98a5f34bf494592f79afa4ff2949d58f28a54a2e4b7899707c224ba937c97b0a0625fa922c25d0c920dbc9bf523d92de265c36d899a86c70d8c5325237843a570a8efc333066e10d417d518194de08ec55b50dd8d5a04aa869c4c320dd3ece1f582bd0799137636284dc97ef2a749c18aae97372ee49c18b8092c3096c12b8332918347bc8e684b924050fee28088c117362fdc8ef89611f6606ac390833b11c6213c1fd4bf797ee140c5fa5021897646027b5cc1b18622f048068ab69d1f30346128c1725262faa732c4190881228634184ac8c671bf423a84e71112221445088b50c664f3272ec0ab015208da09ac7af0f5a0d141a38134996f1ebc3d6959f2aba4a2a61dc009001603fa4e9c9d50a12274a5ccc06909092ad6055958892db1a1417b4969816a08da44cc4a91f1117660f080de834f029435081a70bb255023f0c46714d1176635680a5034e1a8461d8a6f0fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x192419a8a7314c61ce42248a6701ce181c3da8a370d2a1e9c16994af036a004c42a88511b0e20d446186fd0dfe29545358a5f068209dcacc46d78336161c5388a730f6a24bc34f8a670d3a1a6c13d81a70d2a258432486ad10020db452a8a6514ae142c36d870114d611d436b947c8e031e9c5b8818f0e0120065388a730f6a1a7c533869d0d2a1e9c1f592fd14aa299452b850b0db6463c3b086f72b2629aa3b0c4750dae51122c3c0ed033626d21d2c69d0d3609ec0d387a7066e0cd4170826d05d24bda170c69d0d3609ec0d38337066a09b4174828d0c91066e0cd80ed138a2ae434f869d0d3609ec0d387a712c22aec49d8aaf15422ab41f086db00fa068455986492b26025c37b8d211fbe39cc94d90e283b3239c36d8720834725ac0ec419b935e200434f869d0d3609ec0d3869512c2066c22081a3079e4a2c1f092fd144a19245dc836d24fe142c5de858708ea228c4458b9a834720044d789bb0f6a1a740cd841b0f4e1a6c34f81a704f625840ec86db02ae068c390807d020e23acab1938e83b325bc3b089c90c92564c236419b81da1a740cd89af1002069c13d896113761a7c34d87a7066e0cd413681d9079e0f8497e8a2525f22ee48be807d05d249f45de9423175e11d42138ed283b309b412f87b50476497492989c90db6055c21683a529f2076417085df13163084ac98648939325bc5db87610c92564c04b95b1177526ee40089af1336266434e869b0d3e19245e2815729a230643d38c0f00fa06840cf8c270fee564c47595bd183d26be400823b0d3e1a7434d80ed0f4e3a8442b89bb0f6a245c48c89f50c921b6c0ab81d929f2283c50685372b26272437b89af1b560db42204a2d84b6095c19749bb81da28524d7ca2d05c1215e50a842d13e9200642b869f1866305c2838bc302ae10b45d3823b0182176c0ef8c0d100201f4a91485781da284a36bd4552705174e66a927e80eb0f8437e818100e90b8604b86f71fcd066e0cd8a6f01da1a7c3d089bb033630bcae58bc118621b6c12083e1156e055ca7c8c23049a1ebc3d694f717d2063cacb80c10dae228405b80b3046d066e076869f1376066c3dc82e114e6299c51b8a570a1a3a0c45c88e71fe90b8634a80ed0d3e26ec0cd87b90f4e26bc1708a9d155e2a84072850d12a20f8436d92c9117222d455488e7110a5114273951d15650b8617092fd079e1a7c34a8b7110ad0b8634a80ed0d3e26ec0cd95290f4e26bc2e987b928ee53840728bb90a1a388423982e09f1b2edc06082149a5f1ee410a81cd28d130b69ab8baa85c31a7c34a82e11e7a063c9ae49af8f7254a4a688bc518322aec2868157264a4d144d78c1f02fa06046168105184d066ea948bc314e22ae4619942d03363e324ddca111d42271450a8a132b6627d24d9c07d033d26be12085bd035a34bc45c88b7069a4b1c0cf810703ad239620f84211575211e4df89af137226ec4d988458b864f423b0cbb9176e06845de43a58db61ed41d28847108a23e44728d2b0ec12e5660c8ba10a0e2e528b3d16722da12ec8b44ba581ce03945d255c580760362adac42d03b1565e2ed8c308daf30c45e087b50db610b40ab86d703be53e44018c2311f64df498081c30e722feaab1c5db181d556e72a8bbcaaaf282c50395b1138954feab194b6aa5b07ec983550f873a400aa80c23b138953ee1229526a9a329cc1f08bc4a98b2eaca968bae972b2e5460c4be7910a2e6c5e28baf08e6523416d86fd17792e3e5d08b8108422e3a5f1c18f2496261c91e8ce497172e2c5f18fd117cd51de3dc8a9d174253845c040bd8db6108405e540b93e228247e88a0e8abf090c3db85cf173e305c30c88b9116a226c4428fd1185606e42d985b10a3e179c60e815d0dc2157a927d24f0c310a0e3dc82829d0b36e494f4e7783de093213dc27b01da1e9c7428d7d28161ab473b9477144b30345128a64a8ef1a7c3d3827b1d0a35f435680ed0cc24d246ed9457890a364a73bcddb1ced502e13d80ed1d421a7c34d93c1a69257129afca070a0628229a9c14f0a8547b62f087789e7b2f045db8b81177a2ee43dc8245289d18ce5098a0713e228245088a0d01d614243dc86329d4327d450983e113690b865dc8bc117561ee4286824505c13a16742869f0d361ab497e827b01da3a840d3827b0cc203b43d087991e7a0cb43be92470bd64884a9c4ea18d3e4bf48f64e858d5a4bf413d8e8526be198413d86ad26a603b43cc93631d414d7e1668e769d0b4d4c34f86ad25fa03b43cc8695142627fc4da8a15141227d422586ff0f6a53dc30394b7138a238c742880f0e6e283a9a9c69f0d5a4bf413d80ed23db28748c44f3d8d2e3a8629a8df72b6911f602d847c9bb700ec0474b718cc21a6c34f917c94f71edc7104a2d8db61b745164a1f848a1ee428a935e939327fc50a8a0b2ab62712493c5350909249611d8157278108563dc807d0a2a3fcc10a950084f703b40d3879904f60354356869b0d3e494c9b18ea087f712348f6427b87f609ec356869f058a069c4978a5514ca299c5b8850b2aad0fee33082cf1e7a1ab413d89250f3218a410e821b0d36188434f924705960b141e781a705fa1e843d383eb26a61c04240825d06be562c2d9892726522dc41b6836f0d8a0cc4220929f083617ac53d922107f5249e22e8d9312f5249634f8c0d29f6) (ReplayFast.packedGroup 6 0x3fba0eac799036b178c98341a380ea069c0c9827b12c2092434f87a1036e10d4a1882e103fa49742378f5880eb1e640d3819304f61e843d38075087642bc3be8337066a566c2f88d1104da1b14238930d274a52bc00d817703fa08747d983c903374bf47ac40bd9fa2503c4af40758d3e03b40cd8075136a29cc5388a5714c6108439c8a750f6a295c5378245280d01d634f8e75034e064c13d80bd034606d45e08c310db6572c34d819b26de1a7c3d0869517f62e744c68991182a1124210873900ea308c0ea8887118e1d8c2ea85c32a8e306a0eac69f182a1e849df8fd1093630a40dc85b31c3e14e437b8c1b02ee056a0dac0bd0a2602f40d187b90c0209040cd869f0d2a549c45a81b5079e0f84a6892fd175e52345f386fd23a249fc5de41b5832602f40d182412a4e22d444288b911361a7c0da81d50482549c0ec88b883ab1ee43d08695172a30640dc91a9093616cc2d8851f0b6a179c60f86dd2a5d06d60cd80bd03460904a9388b5110a1ee4300869f0d2a2ebc5e294c51736523423986fd2ab5068e12081930d3e1e8434a8c2f0a2630cc60b8ba7036a1edc2e7849b2822186205ec19b01da3a8450989f5142a284405e8a028337069c0c9827b12c21a7c34e869b0f421e9c0db843528620ba420a833724ba3354136819b14e629c44978a570db60b8497c8f63230e130c8cd419b8d3e39d43d081a70d3e064c13d8435286249740d181b50d361a740db84152b16216c66a896103360f840ea8993182a30a461882e1093a1b6c8c341d587c209043d081930d3e069c21a943124ba1a6c34e827b036e1054ac5885b066e09b417489610f4e549ca6388b9116a239c4428b9517161b6c1d28be319ca117c2cc89868337069c13d8193086a0cdc13687a128620ba44b0869d0d361e9c0cd41b5985e144c619855f1785068e34f80ed143a03b434f81a703261e8421a943124ba1a6c34e81b7082a562c42d8a131422090ca9388b5110a502a0cec0c12685066e5e0896f05c20e9497c8c2c8327069c13d819b12c21a6c0ce8193034628dc4978a93012e06d49b7847114ca34843f080c11e21068e0c9819d034e09ec0cd89610d3e1a6c0da936f03aa068c0ef893b15262a745578aad0fea2ac20efc27b0336069c0ce81930d3606d49b781d5034625840768157051a025c13d815703be30145fa86dd0182175c20f8f1b1e2e1ddc78741df84f6069c0ab83e1048203b43d0879900fa26cc3f887f7258e23ac1a0841b0dae16d406081de86830cd4a57927d26550a36549846108ba0064011897b011e05c403e8e671ce212ec73141a3834e258434f869d0d361e9c4b78a93012e11c40d18a25177656c455041d5834e066c34d827b036a4dbc0c9819d12c21a7c4cb8ab917862a4c0ab809708e2030478c8f1109a212ec78b8f130bc212a20dac193034e09ec0cd89610d3a1a6c3d38437066e0cd4aca939304da0ba43218097051a4be46908fdc8347068c5504193833a069c13d819b12c21a7c34e869b032629c45338a37125e06d453181ab0c92295c20f869f0d3a1e843cc86950f4e299453783510f722544a6d88b70ef24b1c2da9480836b06740c98a37047a24bc53881a704f6066c4b0869d0d361e8421b82e1074a42bc97e86490d8a45141a08587070e45aa0c9c19d0d3e1a7434d8695036a064c1e783e125fa45f479e4193836a0674120869f0d2a064c78e8ab7155e2ab4a9387b9034222d47f98ab3110a05f43808bf6832706740da86170c66064c20d869f0d2a055c0ea8bfb174a30546058d750c0e06844d9810318461fbc0be888509ce1c06239935c83ab055c3dc81d528d214346014193834e09ec0cd89610d3e1a7434d80ed0f421e9c8578335295e007c93e864929b6064a319caa11f1a2f0230bc1a704f6066c4b0869d0d361e9c21b8337066a09b4174956f036a069c13d819b086e067412089610d3e0d0430b8f1d156e24eca6383a51551185e0cd819d048206d41a0869f02ae161c4c9954b0f720754697897a8b0f069c13d819b086e258434e869b05c219249c995b68683069c3cc87a1086e1df42da90af0da6185c5e041b5833a069c13d869f0d3603b43d38c2f15722e9c0da936f06820f3c97e8d7d1b0e023c72a819286832f0c0ab8601048230345fe807d28d2107c08181ab033e1e0c0be817f0fde2fac42793f307fa0ffc1af82d31f660cca0dac19d0d3e2e9c0d38c2f0a26265c13d819b12c21a7434d87a10d2a1e9c21b83a5215e06d4747419d81da26d40ce858701da069c13d819b13ea0d044e2869b26de258434f81570c66281c48c8a93012e11c450586dd1fda1ddc2f08fef1132403a36bc7790da61c82319c7a10f321df419b85eb262e025caab4341833a069c0cd869b04f6161c9b7896101da265c549809708e227da0cec0ed136a03b44e280ed0d3e069c13d819b1d4227d450989610d3a1a6c3d0879902ae18cc20d8a1106821ee4a43819c8c6703b40d3827b12c21a7c34e869b0f420d04857458781da069c13d819b1d42258434f87a10f3210dc3be8337066a09b42c395950bd649749298643012e0b844da87990f421df42f589c3138a055c9188f0c8b0f069c0cd87a1086e42bc13d80ed12c21a7c34e869b06831a543d38633123206d6a6d86488337161c0cd869f0d3a1a6c13d81a714e224bc36b8441145a)) (q (ReplayFast.packedGroup 6 0x1a0602288828943156467c40a78c0e180c053868109410b2601f82c8a687133c66041658ab60e8c0b241638ace058a957c54f08d64abc995c6030c0a1adc2915325898e38b2986c0a9015e21ca980c6030c0a04e429252f9828a009297bc7c50c414b2602b847886cf1af41b352c389d219c2954c04d24a149d63ac864b0d250cfe075833ea4df114438687b0969702e45a5523f8a3203c40bd867180de19c2918c6730c91189e3e2869f0c4e087c27e42dd801a0b72912c00f003a036a7e7d22505453e9e7d383a3071a3f3a54bc0c3152d19c633884849363020403f89b0a43b1c4c2cb503f881250727d3cfa7071e40fa8d4c6a102f6438e871834aa2fb18d433c4c43a7760dd2620cc4322fa2f2436d8c40a337194ca4e5187a95605ea8c0c01301ea0a840bd517d8db2555287fd25d21fe12b28b8c32b01b91b1e36586c70f6145a638787b10d96166287fc0f524ad438e07a82f8a1870c9c85f50c1976619945cc806f02f50d66a758358a17f0b2c13750a38d821afc3d85065858a4cb2817c743083140b695f874b0d16105a6d1c7c12545367e6d18d9f046d408e3e2851b2545238634c827911c1407638487070c91403e38b818e9ff308b427e44a5894a13fa7fac7bb0ef13fb628c8fb38d3e3e363de86b09f0f162c7bbc06d090d3dce38585969ec718d431e8543002a12127adc66d0f613cf6a458c0e87f747641fd8f029e5339ec3a094ef0ef13c7604e834f0d56508a78dd489004a4cdc031834e9b57003c00b809099af160466b857897f310845fc433f8d324efc6d5833e937726ec88b4f178c763fe2789c6371731228e4519119227e156c7e24f118122017c03284fc9e1b01940484edd809611c2769c68709513a5e2f8877e9d1f3adc25f8eae831f063c72a927318364192739d0f321fe13448804e678f421e543584e218ce64b1270fc33d277e36ae44688369b1319d4962416b8caa154409c94a482cb05ac00181649b0f0ad443441d3839e074c7df4bf788be2fda57dca891616109c57d4d758ab629aa670c65319c1359e3258d6682f307dc0bc48c38f7e230a698c7b92b9534be120950099cb1c3cadd4c898e825462434c64f10d130b63a2940c984f1d049b04c238e2e542260dc67128c1300621c930c97f7107c644484384aa210a0c1c60f030519ae33594d689df13bc6c34bf78cd219225d2cf73174a131c26784b51ee12fae5f58bf7098e133c7ab4bf79eb613548b94beba31a45e42648f6097cf12d48b84be38496189a5d4c00d002a024a5d3c68309512e965d284b7099247225d2cf7909663e1a5cdc00f002e024a5cac0651b0d2e2e03189f696e308942d74ab3806e00e47d548a391463f242aa8fc0914715642ab911c8613228c1844ab181e2049a557c66b05392a4e8518ed70556416a451c8a320460c447954309a1c23e541849080900f133c25a8f8280b7016c4034a7584b6095c1984a6b85ae195401c93d8945b0adc7484a158ca64502504cedd0966131c77949f78cd60a7a4e4c6b90dc9270e862830b227126ee89d855b1f8505e6021856702f106a600681a893731adc37249b79cf20c2c74f49b39d6a42441559032935f447c88b848d1d69226644c912c932344c418590c2931b174411f939492bf48dc180812f1a622e624a8cecd20a60aac84f490b9dea41d415590b091e3242c4a888f11d0d254615882b7202d242e84e905105563b2a478c2a91d2d230e2f5862691470c2c91f4345868a25b244cceb50922445a443cfad032e414a42ac02d255209a2423d1d72432153c9084845806e156c93a46cf8d9e4d4a3eec7dd04c52006326920c8fef43cc87a848d1d4d1fd688d9123091a3ae23f8cf29062e3e3c18a8f288daf40c41918f4a860f0c1c36b47e1896a131c88947afa17e0c2c8164761a05e0c2c8604307a03a432418390368e0342f4188910e861b0c3490e90c88daf42f4887830b20551a5ea7e8a4c8d2b503c9df4633835a06ac6004617aa5246022c3c00f003a037a2afc7a70cd25644a114539826e0b62298c21d045a04a2281c14f0af90ff617181b7086a105a1d8c2e3086e0cc21d2c1050bf10d8e0de955885c3197cae0428d8a6217f213dc43b258501663dc805884231ee498a8ce483bf12347ba41d98d0613ac25441d58f5e1eb434282fb274a02c411b41a3876208441fe419d8bca1de20c9c245033903b636c85cb281101d60d3819301da24bc34f8a6714e201d434b8a7314ae29541b181a314c6108439c81d514da170c7e89551260103b634f827b01da118422e926f0d5a3dca076c7990d3e064c0d380750d2e03b413d81d903be1a6c0d1936f24a60754254828d0a0e0d042f686f7287e0d4436d82e117510d467cb84c323f50d067bb944111e2135c26991c885c32ebc4228bbe851b2ee46018c1307c21b6c03e85c32a6651042f68c108347069c0d1819283bf2f1460c8ba1181e1fd49588c1e83b301d40d380ed03261a5c34f8c33182e141c5cf81d917fa07544228c2a83b3069c0c98997034709ec4b0843503460e9497e40ed81da076434f89b91216069c0c980750d2e3a844db81a30a06075442341d98f32069c0c980ed142601d434b8a150f6a245c48c869f141227c434e869b04f61a543d38ea113ea281c0d186db0a061d849b78a0d24a619249588d8914161bdc0bb815d08ce) (q (ReplayFast.packedGroup 6 0x40fa84410ea21a4a140c2811ac60264519844f08a60a1c22c82cf06c22b6a22ccd15013209f40508d791ac628cc043845108a636541d4837f16f90d8604c827d014235e46b18a3308a2114c56c836115ad0a1e140827d014235e46598d63013228cc6a78305089e114c19682cd1b5e0fd456d42819ac6021c153828084fb02641828d63010e02ec199827d055e352c641427d8132353c6f28d6314660b7c4148839060a0bf413e8c83020e0d6a13ec0991a9e37946b18a3305be20a492a808704fe372413e8dcd099e374c274931a8503352c68a427d8986379204cc453089e537c6e68de517223794229844f29be373422c830505fa358c04380bb05020ca40508daf1a2a028c6bc82a70c9e0e141328811103604c413e84bf096a37846e981f71946320c01681791bae1af404c427d9ac6021c18283291a2a0a9c1408daf017602846bc838505fa379432782651022207440d80a308a6113ca6f8dcd08b212fc25a8de11ba607dc6518c8300aa00b414381791bae04f413e8bfb15350c166f2844f060a4c0ca568b911b990c166f28d631a9e28cc18284531641026609e809906cd2f5e27484ac90e714644394b91898632ca519c0870676353a511c7c10d61288601f82cd0125074e80491d70aa248420e8c1d31e1607447a14921809a494a48fc25301361f1a02dc25100b5238e304860f1991229e3298c9d1371227e02380d8837b06f40a8475b8eb6099a0d1c3d506c21bfc39c81a311c652da0d1c849109e068a311c70b0b211886453889e89eb1ba43244203848e034c10144f39c8e394c1c68e40899b1994240421789e6085c2808a23099a13d449086230c42086c3e1891f0d8615a437744f59446085ca5c84f4899b180c30384cd182524863df85e10c41247e2d787950c4107060e08b9089eb4d0c71644f38c0e180460a84cd89e61ef427984cd0f821bc410b44cd89e61f1430084cd0c0614042798799042e1b0c3028c5d189218f42888a3301e621cc95f87970a02136c2ca44cd842e1b0c27987990f2a140427a891f28de16bc6f5821b044a13342808623042e1bac302860119ca317c5648bd70bb610b42208dc0923f085c48f856f144513d627b84f510e5247e27982170ee21f0437b491d8e8a192425185b08f23520c01a813725dd1b8e36086c31bd517fe0e1874d082914de33294bc899b389c26284cd1bba4ce466044f38a02498a250d0a30d861afc1178594842f140471986e309e6315c314821f0f22085c2508c3c842f1e44279850118ae18a4110821f043a1b8c31085df2632085c2ff8a21123e24744908c110f4e1a9c29b859498231d143d888730e1e128c3244a2189e6140462b86e30c42177c2888c048f2313cc371850118ae18842ef8607182213cc2808c570dc618842ef846d1c661b8c279850118ae188462985a30f224d3461049218c6e18ec23f8920842f13cc3e2850109e6181c3029319042e28842888c36842f13cc37185010c42177c98c8605042e13cc2808629043e1b8c31085df1c6611b43c88c3c98a7314c65c8dce98af1f1427944a189421e42625c69f09ed12862a384710096128471385a3184333e42a98e16972306f401247919bba153c2aa8e170b46389a298c00b172113ce303860109e630e42988791292a37c42478c908a631994300860709e630e4242929b0a61248635384f709fa128c116921d0c911e466ee848b1be113ce3c884f30dc614b42368a228f231814300879089e7181430084f30f23311c3c88665090e52f4298c00924a637742488c9089e71b8c2808c210a621e9c3d084f328f21652298c501184211fc22f86e30c02248411688730a62169c3a2800f133a494c2bb89a308ce3772298c501184224842c785ff045e1ec471986010a621f043de8c4a8a6318042808a232692525429885111421288e9928ddc9243140461086e30b2a1e7c27a88730a0230842ca86e30946117c9a98601131d13d611384f50b651b8e37186011446180c9b046e38c02288c30185011242181462e860718ae30843718c630b2a1e5c3584c638c0618044d389a50c0a31743038c5708fe4b142ff822f0b1e1ef43d84c218b26164411687a709f91b8e71989211446180c3008c6318421b8c63086db17b131661ed919c8dc7180451186030c0a3174490870b0b2a1b8c0a9857d0c02180c624850126925254288853114651b8e51186030c0224843028c5d0e162a0c2ca818d0e3631242a3927317e638cc70b8cf90d6e4cac44788d908de377432884910dc632441e9803d01260b3c6d04c218c06180462c8e170a9e154c6ee8edd19f1288e5118501124230842ca821d27ad30862808a2f8f2e1e9c3584a238c0a180c6104921a7021f149c093830a024c643148221271e288c34f887309fa14442ff86c708c6180c3028921145e162423f92bb0f614e3e3018c089447181c301851114454e0e280821f27ad4e063018601189214042888a33264a37749b7d349292a04aa9b0c6070d3e315a9abc2270b654abe3a085b2a4d3070c9c04cb9896a379a629c4c50a9e1324259855b1c0632e467781791bf51d163a287490c9130f634f8872841f02041f1820e944f194495747918c0e18143008c53188e144473e8a30842f30f42888a26841f1e4410782170f1249a297fc0f325fd4d4e331870f0c914d1602380af01b1) (ReplayFast.packedGroup 6 0x3b7e21394849cc7090449746ab8d56398a737c9770e6e39ae934898a9cc7117c23080fd09fd24a60b98983121e24a24d3c70b2b1d24f690791d50a9e485a487c93d121d251e16692dc927b3f342e485bf134d24a60b98983128e1724487c45d08ce47520b9c9830046006422e801128fe38ac487893d011e24a40b9807d1cd6398c77185511cdd398e2a685491cc539ae22e84631cd63bf42ab8ede9f9b06e4a014fa79232255c1a989649f43117423083409e5b117c230869f09fd3c969ed938d06793c2e07e92229ca73c947964e47a0ce45ec1cb8fee9c8339041cf880c9c8339047d783891f4139061c383a120910e961d285fc972b2e5404a4e318d8e150a715c7c5260d389621a933e9c2b4734903855b1ff9383611f85bd266104b6079851902592e565ca92c09bfb10dc6fe4e05a9660bea6fec435080e4df42fc4def8146000426a84bd1c093796344840905f52e565ca851926352c6e2e785c9163512562338494972b1f04358869f172911667d384589bc30194ac34af78486374a1e9c3d315ed375e0bf83db288d374e07586992a91373672e956a9ad719546b54dc98e2e56326e0d00b1f5a0e347e94dbd87320e448dc43bf877e544a6d7c7950da136860fb93e89b034f244508d809b2b318c0a7c14f24e5360692e834a9af3110419b46e78dce19226b5c039272211aa6b3c63d06f1358e3cb85949aa74f2492e4d4f885a2ffa692c44106693456804855b243133de7c8854f1f2d33b638683cc99cb168c2fc4cc9972e0d545054cbf8bfa17e465cc5a30af932ce1b185f898a718f46294ca19c72036a64ed09f067643421b4c6b906d132563508074991f0cdc05683309907195464a4c6781e20d3a439c0f30d3e21ca481c51724c50c3620d830f12060c32474c41b11d20c4c94748e991d240dc18f8f509473319c51c89cb010226b251cc07f00fa28e2633cacf13c201ec5274c638e2e33b262fd0ef07163f2222cc45920cd315e175874b0831314e1738f1e952f2a5c4f04829905220e41ad45a78d0e169c2574bd796964b2c25540b3816613b42554bb186762b825bfc5a71da52366150930900ce495a018c4d5229e135c0188fd31dba15c48b048d189d2494c004800b29b21212018d27b08da135c5bf88d922be2ec44688057124211b42a384d722c2411c2b7803122c923468a988d109ae130c2368c571762314c5eb4c578c6a315c9298009090a13a48ac4c57a2aa15bc8ab4bd78c6a2484929904300122aae274848491a32aac23688d10ac6457a555c4d7155645825d8d4951d812aae267915d08da151c2b7892124a6001c55584c31762314c8ad8bd722ad314e2368547098600c402a909922b24b0c8a94bb1a0862f5c8204aab80ae2aac8b24b7f8ac64582555d047006304e422d8031049e0e8c0748bb129fe204246cc4cf22b9234626b916090b3168c2a14843871a0e7c1d18fcc901b20341c5839d229520367f383851fa910c6147834e83b706ac21381da84bf4bcc37840a184be32fc05093490001097e12f8d6a87eb15bcabe425f9c560fd46928087089e114c1538869102200141b3825f1aa50fd6050892100010d9e19d82de84bf537c2618dfc84a32a844728aaa8143028471541678afa2eea050c44f08a202847188167295236020b3c22f0466088411483671aa620340b38d25008a4bd46de825f06fa094212fd2f51b7a0fd4043844f08a6319c5bf4167901a02ec1b38d530c9a119412f80390616028c421826b102e21640b381c703ea07dc6de8e2507ea10c20b3c367101a02ec232825f0146010c0508e31097613446fe8e25015e059ca614843901a028471883851b7a32842688e24901b135465f465d8676541a1b3c44f08a60d9a1fcc44f08810286050854f1c2a156c67b81450aaa38942a384d51e1232fa050c44f08a602846a98367a9be12ec6fe425191060b2c6cf40a18c9a021c11787ab0142314c2ca84d5098e12ec2688cbf1c1a37f47128043015e07dc06c81010242323c6b58055055e5414246879d1bdd028626a8cf70cfe19342328455010e32fc05180a1008a360435c8137071e12ec26888431bfa385412887e711b222b46b381c71b7a0cb49a8425184a204c4447880d06ce0da446894a10cbe19741fc93710c424dea421c38f026e1ae4022867f0c9a11540438251098e12ec2688e0d1bfa389405785a3095613a46f7865f101a210c3f383f5115a36f40e3832d01bd314e0a284d50976134465f8dfd1c4a168c2b394bf0c7a150a61bc6370cf1308630693c29827146492e4c11a7760dea106c22d0b25045e01e92f882230444106811697f7112c0bf87f897230fc41e54b898c324f742d0486d897621b25bec35301ca044a0c9c51303252b6e1c79038834710840d1496985e602c44b44ad985520aac7534a2d945a422a519c5a50a79201e31a863d06f2571a25bd515046d116612f8fa722a20e2c7f743a9a2ea46442a88fdc86c34b5426784c71ee90c16182880723de130c7c54305a40a3e5425b91f8850f395460d8c228503114c3e286a10f6109f638683c88133145c9f44001810e113c22884531ac60c1404c8d4f146609f465980a11af20a0464182af00020cb46d783f517122b6c1d482cb1b2900066b180870502320c157827d1966379404c8d4f0cfe28cc18282fd089e345405183310c9e)))) (q (q (ReplayFast.packedGroup 6 0x259422f84f71f9a262c35588b5116e22144638fd10eca25fc20d8e7d1e5a24644bd80e32452091436cc0bb249e191e03e892e8b8f117c2308c4a89ef1d440b985c70b3617cc4c985cf0f6e0ec435588b70c8e231c0a987650ebe24bc4b784f724791aae0b995691325191e0b989930b9e1edc1d8845d08c622dc46395a50ebd171e4c581731326173c3db83b10c2622dc463876508c61184210d269084225da27bc395105a269a0b9c2bf12763b8c4c581730bda260c0b0897f093312743234173857e05ca1d8c46108c61ce473742bf88be0afc1d88e7d132608fc3db85db02b22594230846312fe468430c88b5116e221496388c71fa24efc4c5926912ee076c2618ede87630afc4c9823f0f6e176c0e38751003e1174008846108c6246406c8513068218642fc88b724d24b1c7738976857f071c00f845d0022118415f8ba528f6036215fc16112fe071c00f845d0022118428d891901b225ec06083410db212744c585df2a3e260a0b0c45f08c21a7c28b84f682b325bc355897f02b2264c0b0850912f5058615f83b11276118c230849924d2262c0d6899b0e6e05644c987b7085a08fc0b089830b8e4cc495281530da642da24cc49902b3408c0ac4499857e0ec44bb899b12761aac4c991a10ff90ec615f893b0d5625fc0ac83b10f7e12544c5849d0b8a12642f589830c8f1174230897b08ce471224cc45d08be11847d08be3238e47840908a991de112562f081ae8763118400f8011057e0ec406f893b12ae03144c985d10d56468411f81590c7e118c99a93550c2a0be445b9269258e262c67488e9058248b21d8c993057e24ec2e8823f02b20ec44bb86ab12fe141430a88b7258e22d44528ee9131606bc2f283bf93064ba44b743b181e2190c011801105c610dc1d88349265e220c1478376857f056415f80f11dd625dc23083bf184e262c355897f01a63e842da8ee9115221e42f88983048e2ac4039936d0a0225ec2338498877f266c0ac82bf01e23bac4bb824701a62ac4039936d0a021aac4bf846108c6408c4c9897b0b9e55a445c88b510f22294774898b1f9a216c2f3879f1306125423a958f130d0afe355815912fe03c400f863f08c2118c4ab82bf077e266c35093550862408c17c922d132646849348691101a173c3db898b0836550a1dfc15901e21184613898b057e255c355897f048e114c00f863f093a1a8499a935508620be44a5922d180225bc1df82611a3d0afe0ac89570d5625fc00f863f08ba117c23084630f0e4cd49aa864705f249a44c5849d104e266c348880d23c647244bd82bf091a3bca413c159003e18fc9aa82f90c86008c1bb8c00901b255c00f863f08c2118c421880d20ba46ac17f882721a92036230846306261094838880d12ed210e4ab801f0c7e118423183072256209e17c880da4d212744c54787883605644ab86ab12fe007c31f846108c61e1c17c92690872262c4cd87372046264c8d086910b8612743db94728f0f4d540ac44e1908620321fed2b319d10cbe25d91f0835f11842318b8682b31a84355897f1232190c011801108c2118c0ac8993035e25dc934898b093a138436c80c1018624ec4ab824907fa10d40db82e31c4a1e7c208834b065e537444193a306ed1386355897f02b2264c0d7897709c2118c23092691316127400f845d0022117c06d80d926ee17b41fe822d13061e7c2cc89870a42470c233897a8db311847c144e3803e004471580d8835f05644c981af09c313840b9c93b0f8a4ac40b944e1803e11740088461038e03641a041af82b2264c48c86ab12fe08244cd8e63035d082648c801f08ba004423085ef0bc217ac49d80d91316260c4bd80c1093a119c7b841af8b6a1124355897f01ce181c22f846108c61ce40d7893b0356109c77387fb109e22943e98ee902fa262c67885b30f3e16644c38181125d06be2da84490d5625fc28380e70c0e117c2318ee31316127477481af115622bc3fc888b02fa138c4bd859308ea261a0acc9190d5625fc283864308ba117c2308463048a23342da8209131649a44bb878702b2266c3db87390c3222dc96388c7104e13846b989971dce24ec2f389830dde1b643af84bb237d3b9e06081da9ae71e1c355897f104e138430889190a0e0064008845f0cee25ec28e894b012201fc7734827919a16d448c86ab12fe141c122815913361edc30c88b508c61184104898b24d225dc073860714f65234413898708ea25ea210c42112dd209e37c958e8fa3117c23186ff0dfa25cc16d898682b3118c2308209131649a44bb84490c1623342da8919048a1aac4bf850701ce181c22987bd1cf61d042f2893b0f62260c06081ab0fa2265c3dc8eed02b224ba3e8d26f0e1625cc4c3818527611e1e46685b512320914355897f0a0e039c3e8878709ca22149d747d192321aac4bf8507119a16d407382450fa2209c26c8619249e22d44428d73153312344bd48278d56184422e846101762a623e8c87f104e221445d87d109c90826355861108ba11841048a998a3a2e92104c919048a1844355897f0a0e007c00880db01b2082428e92a2919b1844355897f0a3a2332104c5b90d5625fc3d987950c320ff445a820912ed233648c8507003e0044230945b13163f3449d80d9153120e641c88cc9dfb3f344c5416182c21b84aa94ee38bc63f324d3c9a7130d) (ReplayFast.packedGroup 6 0x11764cc85cd05fa097412d842f1086117449c47338e661cdc39c8d0691371f14958488b84ba09641f284609113068c4b54879931e090c49645cd84ae096c198895488470ac480c441f8846107c4a98429126d107e20e841f1265108e4a78967084624d22e0c5450af516de2db89a5128a17044d145b78b9a250c2db89408b9b16f42e689a090b701fc0408908908725544cc842512e920b64b1862184b2096c8ed459f8c42167a17fc25704b620b417f8f230606407a17fc2ff062a3cea416c25704b650a20cfc15700f6067a3c7cc2512c11e1e12e825b086e4cba0e1c1c30f0d1da62a3847107511d9e3b487830ecd139e23a8885113a139c3c793cc904f0dac20c481f8cce0b1c989480d882a10443448c8c81e703cca5847238e4632f4a3a480583ee02bc9bc465f80ae197c1578c648e9700443a3874b24611ff632f805a8fbf0e348cd41d183a244323e8c42717891e1e12e825b0e9a10623b1c23f0ba2144c060924e8ebf3d2488984d522551c160cb8eb48dc3194423546d98d323f82355c32b207d161638285848c9702fc16a8f388c8f2b6451646438e1a0f2a31fc7b72695184e3dc86128c731d0c21b90ae8c2b44f443691288bdf47747c491cb09863dea2e3cd2b2356468c25c91ba8b3b144c12294fb018622ec3f28b7c8b0b14842c241618a0a05822ccc24701a62ac22b0c3dd07c62f0a2aec699289d043e3ef810e8a57127491344f98e6a270c81944f78e6a0c1a271c22b0f61126667b8f74892b1cd487e446388c60acc156901888c740cc154909088c31c341e3445f8ca2192c8eb445d836e1042210d287213d0efe30286030a550ec61cf839d2015080ea1f8203238a130c7ba43ab8bf249a422042bf8e5a3352104c65f0eb5080e25d84d51f0506be16082a082e715f43bb857882b34eac153880481d7195413340bda22e12ec89340238f3e1e54398401fa00a47648058551242500663cf877a8023004422f80bd1326007c49d823f003214042e88615116a22140ac89650046262c7e8875e804702f44c9801f127608fc00c85010ba2185445b92c702e6266c230846324d206bc2f283bf12ed007e008845f0ebe11840b9899b184e262c00882470032140405e815912ca007c31f820312ee1d0c9828439036e03ac17b85f100463f4406990af1306222444d8208840705644b2846102e6266c613898b0032140405e899302c316e49e840eb803e18fc9828439036e080c17b402392f605cc011899a803325ec05e8993002205cc4cd845d08be118427c897f0a12006449d8c2713161274a2d91c1004717c42338982803302f44c9897b08be004423084f912fe14240ac896501d61a6430081731336113432180230032117431c8463047e174430a88b5110a139c7e884751316261c93481af0bca13dc16d837b13060694151897308ce1f4c85483ab229902f60b9899b092a262c008824b08be118405e851b002102f627c88c312fe12644c1401182e6266c0ac89651232039415f84e30b6a05844c98245084202f44bf8f2d044e087c116897b0c2a22ec3f284f70022260c2f8893b01820ec227bc46108c64aba008c1731336264c2da8421048a185445c889b08ce08242a3845f08c6262c2fa801103fa13dc0a9879f0aba16642908986802317d40b9899b0c86008c22e8011087607e440f896f24a2116227bc173215e266a104c5470b6a118423186d30ed61ddc2b085b302a6167205ec91902c2264c210824509c616d415f815912ca082427b80bd131513de0b9899b084209142da8159003e18fc230846324d239ec17d89771276030419a841b272d082648c8421048a05644b2846108c6255c7d380c316fa3c943ef82d5110a25dc7e88e6a82c3138c0b9899b02c208244bf44e39f420afe0b9899b1232007c00880d901b610ec15f89830be21dfc36986ed09c6264c21089970fa205cc4cd8461184e262c12285b90f72186445c88e725161c7a15fc0bb12f605644b280e508c205cc4cd8c271316071c15f85ef1326091421085bf0c2a22ec3f283b18c8e043a15fc547125225ea0b9c2bf1276171c35583b10db205cc2f389830dc225ba0b9c45f02e613dc3afce7d12fd13de4c585c702b21ff44b241738ebe1b6427b85c70d560ec43ac86d302e60afc49d875108ba118c2f987630ecb07e42be4763a45e3db23afc5c70d5605cc4c987b71232091430c88bb0fca05644b280e507621d4405d811306aa252c33b923c8db3171c3c386ab82e6264c15f893b0b6a16ec77e45c782e61d7a210c5010a1a171c4bf43b182e60afc49d86d913060ec4487897a87631b640b989930f6e0ec43a8846108c61aac48c82450c3222dc4638763084217ca355c7650db213dc0b989930f6e0ec43a88159003e18fc23084630be61a4493489570d560bec45b8335118e106c3b146d9857e24ec0ac896508c21e1c2f3898b0db22464439897f0ffb313c35546d989ee0afc49d87870bce262c0b989930f6e0ec40ac896508c2091430c88b5116e22144638fd10ec625fc20d8f2d044e087c36c81fd0ae60d4236cc173132605644b287b7048a25ec07286d88f0f05cc4c987b702b2259422e845f1f4202ec3b2891901ca091492780732a3625ea3b2c4f7057e24ec069869112ad13de0b984f70ebf14042e391a089ef05cc4c985cf0f6e0afc49d83b102b2)) (q (ReplayFast.packedGroup 6 0x7633b801c811f135c88d401d803a0fac00b800f0431007612c825d18c60b5400b800f011e25e40aa801d122e026403e892c81330bfc12e802104ae003c5ef815f02e207e40fa8099132a26142798879131e042c14142d5802e003c1e78219811e3f620d1c3a31f95057e12e825702bd055648b81a302aa19dc67841558432091400e869f04ae09640aa85010c7633b416883cf05a9086600e898f0387145c10c41a3803a1a7c0e1867702aa068c28b898e8347070c33b81a304ae096467682d1079e245c12282d5932a0a0c12e8259130a4fdc63186ff12e1070e12e8259129218ec3968461038625c2089c2450225068e28081a3003a08663e292628347140400e81a30d3e19dc0aa41c3905a09649f641a38a02007412b8259001e1a7c0aa872d1e22263c41a89110a2a25320aac6451f1a1bc200ec01d02aa245a0afce7928323a920aac50712f9035e2968592817f097412b815700b73f247dd838d1f3d007667481a3003a245c05f898f12720914300882d01ca0bfc20d844d120e25f44ba869903861e1c4c4899912d606b42de8e830f6e1ccc02d9248817f245c00e81a319d2263c49c8245105a035c0aa80bf16fa1f9445d8e83133225d43a18d0681af035c4aa415592a6070c4ad405b94f64a9445a8b891c1a19f440786df00b5035e12282ff083620b405f83fd16f9016e36a8943093e057c0aa865b00b5007600e81a30f1d00760d18257003a096c00780d704320b54a9a891285ab20b41a98954843308640d18ce905fe106c416890d1236248c489823f03560b5419e8837106622f442893a10f06186a10cc1a319d220b410c899f12ba251416a823d017e0cf49c68b7c843300740d1800f01ae0fcc41683f7043224d4208894f017e3c921fbc82d04b624fc3258958843308644998021001e05c449581571f85086641682d501863c920d1c1a319d2245c10c82ff083620b44be8999087210ec4ba895505aa387c19e849b1066309c428942713110866416825d04b208644c782450f6e25f44b88c63130a15744bc4219931e091417f841b105a25f410c8975086a070c4aa898928ba492445a88bb10621f9419e831127b5086641686990e661edc122860101ca113412e825904b622244ca8677129209e4466908721120fdc10c41a399d20bfc416845d122e33c44be8955131e181c34c8435087625d44cc896b0e721edc4458971034619dc4ca488b905a113412e825918c6222c4c289950dfa4a44a7d4ce999d20074320800f0f1e035c2568d1fa4a6080a67bc91719e320b41aa894899db005c007808e8a574e642954ce999d225843e2952d05fd33a612b825b244a0c244aa4cbd80da35fa65bc0b90d160bda632c4af0d0e1df2629d05f071e40f2627c0fb004903b612280ec98970354066896e971306b411f8b8890530b2c96e42df860620a416f4529827214a231dc63b0cf1309678091d7092248125f1c74b0e8a07125c3c043028207840b84aa98e821dea2eccaa9146e2adc4178ab8815702ac2ec44e791de1922087c0e7030201f4273810e95b7177c312821d02092b6621d82048ad7012c0a2856b02ed2ac633382590e5649b4851886b8d121922373c6c510120dd4006828f110519a63348f5a8b3f21ac13f45858b3e1612008c0110dcd2a66008940494eb004462941178022045a27ac01109e92476008891c8e8b00443a24a3380224d4a0e0c011038128b60088f1a836700440d94a0980223622500c0111c41270e008901c934f00449c249a5802248c24d1c0111401268600893e29337004492246a780221a9a4cbc0112029264e008927093230044a33429380220a4a4c5c01125711aa600886a8930f0044a17498380224dfa4c0c011265125fe0088f1e8f0300443c0497b80224b824bbc011258925ce008924a92df004492649678022490a012c01100491926008864892c7258c79745a58d9616942a24965802249b434484f492c70c5418b8f9a92af2b6c813494b806a1f7e35c87de9287097412b82590746404a4a0c4c309aa429a271c22909c524ee12e825919d914ae2e1852a926f106c72048e1854e2b62250c60d094106763a0819c919b0d544704135826a2332463c0ad118d230e32288c291531c3c45448438c8a210a413c1bb104d03ae01c80ea925f1b2c51944318d4210c2140c6090501189e28b86269253397c41646ab815a1aaa10bc2171ba9246610b8e0e921f004419c882d266d137631b84dc9213119450448cd8d0a32da463d54d2b51230e388933a915710b4ad648a98c6e564a44ec51524d5210e3888f988b9b173412b825b09f120d6323901120520ac473c4793932240c22e6c95501a6258220fc41f07891046416896705aa253a17fc82d04b6210c3c985cd05aa42f441687930b9a0bfc208801d0c820d4c48b8835131e3fb4256897d184e05844c448438f2629d44aa841d12d520d620887bd05fe20b400e864126ca145c28084ad12fa309c4c493d10b7e4ac44c0479384ba096c208932f12e90ebe3df93b2843320dc41a8219075e1e4a39bc5d11271107e38683f085ff29d44aa825d04b61044997841f0b0e0bfa22ec82d06a6245a208c82d0b9a104416a845d04b61cdc86a4411882225d239bc25b04ae173422e882d05aa407c18b830688231cdc12e825b082206dc2e682fd0b0d1cde22e82ff0b99) (q (ReplayFast.packedGroup 6 0x28747088235044604a49a48ddf0c16183c2598cd888b70ad46b6422b8456192c1fe867d1be50ff611a86090446183c9a488648463194441a416782ce149c118816707fa4b742d043fd992608c418a8d6d057228ea118c3fd02ce08c43cd87a90e624bf416083ca87fb116c1fe8e290c56059c11887a91c3213cc2d0858525ba0f2433b873289e70c54306860b14b229742908a5a88b70ff4714862b1c32059c1fe8e290ae615bc11586450a8e0c5467d85a102724c843268e2e82cf0b2c0b3437d801612aa115c64b08b5059e441800904e620a41fe8e290f5a08d41be834f045613cc0b3877719aa17da279c72d02cf08c43d481670e7650ca22dc6d51be5059e18a801f02cd08ae1be8883008a09cc41483fd1c5208c4304860d044608ac3d4860b03fa0fc41f3872d0cb60f32208cbbd08ea2ee21bec27304ee0df436a8b4286fb2edc18ac37d09e6116c18a87ad046a430c1659257110600249b38d4086fb35b413b82350f5a0d3c27983150aa60df4165827286fb104415784f308b60c5441485ef06fa18343058d850b0615f486182cb1762355232dc58328a5154e279831511be324a208c4f3062a20a42f7837d0c1a182c2088d8f0b06388a208c4f3062a20a467d837d0aa6156c208431586fa361434c8cfb0286116c1fe8e2903f2196c6498d2909e64fd435d929f0a8e15c46ef878f027637cc6a086d505560c5232dc45b06fa0ff471486991b0a33ec0a181f90cb51a662f78e35074634a218ac3151ad517be22d83fd1c521ddc279837d057e361222dc45b1a5217bc1fe8e290d3215cc6df839d19f51a66279872d06fa1f546c2464587fa38a42b78dde8bdf38d46df845b073e34a209dc2c50275116e22d84f306fa0b2c13988831af6011465484d51b15116e22d84f30f4608ac305860f0bde105c16582731106002c006804506f2202431e8ccb1bda12c425e8e0a8bdf1914410845b09e60b2c13985ef09e6127e39683f088b713cc414860d0c16127c2c1845a8c8b01141949250893f0df46bb83a119b5116e27982cb110600243c780451a9620a41398831093e0e846dd8c811b6632c46da864508b604e42a9865100ae11ac4308dc3123e353441084c31b6d127e27982cb11060114414827319ce327c26a8d0086fb0df411a8231044608ac24f8389070e0e1434c88371b3d1a6634c8d04906f1cb4694853f85960fc224fcdbf06fa08d411882230456127c6cf44f386fa149a24fc53f071e0d7c3d68235093e0b2c86192f504e6220c92b80090bee332c27984d51bd917de1fe8e2904621ea43bb872d0de20fb431b93688a7f36fc67d825506fa0ff4714853f0bee20dc6ce8d0f08b604f46a593b9278e31fc97a83271b5234dc6568d491abe0154014809b27d60d9a41bc5f7105234a235dc00927fd1a666d688291a6517de1fe8e290bee0e3471a437d86fa35b22c2c0490ae64f821bec2230d32352c11a858506fa1aec093885119f61a646a58381106e31ec08381971369214642886990f5a08d442d8667058209bc4418009001a0a7c9bb880890b72144362869904620f3c3d483cb24820ddc006867711051aee4288699079e1e8c118822b0f52011497a82750652220c671841705820e041e594a91aed0df62c288510d32352c1e787a3046208ac3d4841b07260df466d86c510b6011413a83291106105c16086ba90b731cc11183cf046a327c09381070b4226d22c2c223079e214434c8d4b07fa38a43d182350462183411587a90c1601249e385730bee0f2c9f0841510b60df463d8879024e32a40838a0b13fe280c5078585141921e61fe8e290ae618243058c9a90b74f1c1fe8e290ae60f3c3d48231079617dc96e8d4b0c12182c64d8c81044608d40938cb1020e19dc4f9485184620f3c3d4885104ee0f2c3cd87312481214634c885104de4ee41608d430736334a428c69907fa38a4428839b07060e5442d93c71a6a34e40a181f925f5216e3d6823519a6338c1608667064e220c92b8009053d214634c87ad046a350c9e382c10cce341444183930012371c662829e8d33214443c8d2907220f3c3d482310d320f241fe8e2910b61ddc6df485b8d8a0ff471486f50ae633ea34cc85b0d3121e61cb8d2890b70f3c1fe8e29246a17dc6378d0b06fa344a428ce35073234a241bcd7725ea32a241ac38f1f6d20ce01682b7114d20c64188037005e31ca418cce70056321a3c7c60d0c1e120a0d7c667035d1e1e1578df48f070bac2204733846a08c4111822b25fa367a36fcafd07ba29922d0c2350462088c11585a08dab324c2468dde8d3334a41cb8cfa8cfb324c2478e108cb700f40b8464b8c1a183c2664645990212346da45bd8ca60e344e445a19b3e324c0cb8cfa862b330c69483151ad9149e11a8231044608ac6cf450580260242279cd8b071e38f224fc38b1a511176305860f19b111360048e128823376439d8d7a87fb0ff42089349089a382425c8de8889b134425f8dd08823104466384c11c11104626b84bf19750ff6305860f259e38bc26b8cc287ef06b424e84d910fe221445284e50f1a1682087c241021d0d4e4c086b0867b1edc7f941cb839628da16acee90a0a229445a9568843300ec046415fa68e553c14f41559b92042e60d8e54813304e42a88526803b25ac00e8dab02aa026467b815e813300744a4885b12f1) (ReplayFast.packedGroup 6 0x2e0457b8a5697432e845398af7183134f66078d39976e1b6c6064d37844208cc0934d358f7a1112699ccb505e534ae36a86f09a5304a42434d1385720ab474c4d0b8d56101c6854d0f99ce065c18e8f009a1717dc34c4cd98ede3362683c123023608da682c71508b93406229834b24ae019c5d64cfb80ce0a824a6c013129933de82b903b071e3e8a678c1e9068133b63dd867c984306a494f4be98d420ce441684530f82270c22e4bad8bee0a821fbc5c507ed28b63a38648929b0024516476398421c4c324421384261d8a02cc6ff07aa01623c5cdc1129a560c84140ed8ab63e5a02ec24501da1e2c02e43db97d20f6c617484d97862eb44268bd299d3090c4da42d58b9e0b5264fcc9f1e01339e7c28e4e99c7011495b4cdb82924c2a66cc77508b9330e6618f851c91332e7ae8cc3863a4652658c55b0ab24752181cfb906063c52657c66909091c5638a87110c91208e411831703a532ae343845c9953402418b8fac99430c5c6124c9ba5fa5132649c23718420642411d0631f5a155c83f431b829215fa189c91b233d09fe18982fd04fe09ba18cc045194109fe17e827f199651c465b83132552324c665831b06323e5213fcccb05fa0c4c95482a50672330c66c93df05820b2c92893b919624f246558c9b0012009c5d9805519b6123413f88230fb232bc0428ca91e1d330e66582fd06264aa418d83191986326c7bc93df058249449dc8e512792002478c8bb307263dfc2468bb699bb28243be43db87b629ba66dd1a7063a3d9a66cd1a3063a3d92491c06d124504be1108233025d1bee05880fe82d31bec0b44cd392de366a219c43314c9271e06280c3138d332e1898cc785fa09d2662d0cd219612cc8674cc385960c4a65ed1ff254d32ee7808c9f232932c676c831d1c9532b692e8ba499573cc418e90a499530c740838ed89937326c18d83191ec1327e0cb900899373d5418e916c99273dbc18e8f68990f065c7f24c818f761dea0d9c2a1036625cc11b4a2d802a28b2621c2c7188531fe8be82f88403089c10f8200885f10bc556480d83e2079c11b43138626203482d4c7b941a3eaa189c317062646da639c191046d31be8b783a31fad317e0a1897898a704344e84c4380c6561a4c2c9852365309e4e18584930f0bfc4c3442f885e303a608c00d12f12f8e01d92b6977b0e6c82f41bb991a02b431a81bb05e52ec61cb8c82930f261c20b4b898bee0a8a4d1c73301b5203618d90808c5718ac06f41bb85fe009415181bb06d62032178c0ad05e6323417f803b0112268c40682f125f92df62288247019e0324090811b12e601c40d9823693ff050c012495793fe255a5a1c9770ef12c560ab8a9495630e5c1cd903889631d142584a7ba40a41d418b912c85e30dac178802494bb40e47a9914094b728bc1e546d78fe21b5c8984971932a24b41ed89708b571d142d54a0f872e0e6c8414a0d872e0e6c83d4a0b86aa2e02501c333080e0cda4ffc3a318bd1d863b0912293e740d4863830b2279274ea2689d288ef194c01a847693a73c8488049c9aa1a09fa27ac70b2b210ff627a83fc933f0bdc8be896d1445266687e9053054e427a4c5d05121f20a9c84e4989ab5e44b23e6c2ad0566405a3c9c7cd0f2526161d18fe292fb0e8c8dc497b96622cec2848b3292f319141bb4017802a005c009867317c512c634384b092eb1d142d849698cf245f4325844f05f525963a2845a92bb113c3a5845c92b740cc7e1838b21d5256622d857a92a70e741cf8fc8929b37041d18945871645924a1c38b072e451249fcffd20ea0e2c8ae493993a6142c28a8b14926b08d46d1932c9247163c9e5491b9dae12348d249178ad211b2489c65b286d1f867c087e1225612cc88d491192be364a486c51924c51a5634a8e82920f1be49fb48ef89c2314c7d248e394664a4a46fc4a30e924d5c27f47b588024742391c7bf271509a60358067046d02662ad80350ca609a40b588a710221ed444787230d6e026246bc651268123361c78cdc8fdb156c45687ed0dc1222e2b98f08911300f429048878f7254449328dd690ff02d411b4879874635d2432c4ad09561a1c2d7485b846e06cc2904855910e3a22428c6ef0d7e1b0435686af08b920de2b7846c906b193c1324129825232f2046c129011908660948218906304a45584669825219a2273c12909cd208609489648f6304a462147ad825237323d4c1291c6112de09484b68f4704a44b4479b825230423c7c12922d11e060948d3c8e7704a48c3473382523972363c1290d8d1b5609490a28d3304a47e7467d825249ba32dc1291ab1192e0948e3a808304a4020464582524eea315c1292869183e094898a829304a40a4460d82524ef2305c1292511182609488ee8bef04a498745ef82521e022d0c12925bd1616094897a8aa704a4936452782524ad2290c12924bd13ce094925a88bb04a43d84237825208da22dc1290d8e4e721fec9c30e610c5609481e124bd08ae0948cbd0909059e094868512c904a60948315045504a60b388d71c0208ac259812882cf331c0b3822a825308ac708812919860c5626a8e2e8253238c094423580c60b1c9b3422b9bbe5254094422384861bf442e416789aa330c25d845c825308ac64981671a520c543258df300ae04a41fe8ddf0caa32ac080845b10a904a6304860f1c22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18be33a871724fe18bc222927f0192033c012836b087d18be3de8609121a32bc3f9419b833613e2218d21d05450c4612b80490c5e05b44c89280857b066c06f90c522720c447a6419b83360af4078843107d50af60cd933505fa03c421882bd058e037c97e91010fe24a8c7938d348fe314649a4925d21e61e4e25d90f6857b066c99a8793057a48e23c9c19b01e210c499a92fd0582274a1dec64f1429066e17e87f1294e101cad494ad033642fc65b8d43077a1e4c35843bd8d5e341c22e83bd07d51fc60cd82fd217e48e20cdc19b2472066c12d80df05fa02b4a5384010fe20b1c4b3941325fa43f23f8d4a70802101ca56867505a21fc43cb87bd0d5e111491b8247079235d23f8d4c904b656a4a5384070d6228b40918d070786342a3c9c0df0d5e449c53d84b52271066e17e8cb727be0b0413a8d3325524eb420083c503350d5e63d8a0d0732400a18cc71507910c5e00f878b177509fe1169261069d069e3e086730e5216144ae843e82bb0bf413740df82ba0bf4137923902ba0bf496881a70632037c27c827f08a61aac35085a081bf0c6417e815d25a2037c13f83570d42025471c8ca7062d0866a0f817a834f05741f882fd034e057496880df04fe0c642298e39194e086418b8356843322fc10c43578f260d5c51e479381be26d218cc2fd02ba037c9f243038e2a0f320d4d2f505a105760ae82fd27be06a418187c525460b1c0bd80f5255a48e2181c1a902ba0b1c17e93c927be0c0c06f831886070bf48ed80df17c505760d4845305fa19dc0d3815d0f8a09fc18182c523b605ec07a903f08ba037c00e87930e2a0bbc21e9359087d1e4e181831d8cee0faa181c31d0605147e0068780863b0bf406f815d0f8a03746c7827e8633147406f8a1d0fe105760ae8319059648e218cc15d060706a417e867524720b049dc817b27921e4c5cc8a6512420c720aec1a906320b149e4867502f62e6418182fd04fe037c33b81a71c72329c6c481fb2692319c532815d0b0215e4361851f07d61bc472a87bd254614046068c0711fa302a0aeca65180a32a40ae8bb6863319dc0d4830305a209fc06f8e7705fa069c71c8ca7062e29946c481e52692114c13f8c671942430404e86af01fa4b2c11b86ab0b1e1172181c2fd01be19dc0d38319035306a418147939af6330a18ec1df063a539a1f9c68d0c9106a60d48d5f09f106a63c986af05fa19dc0d394ad04fe529c20083f301be02b46538d5f054a36240fd84391a5606a26c7d3a7260d362e6ba82d08f27037c33b957705fa069c35887c52ae61ef41528d5f1b16143c3c94d8b84fe037c17e80ad191a529c653863d07e610046c481fb0de206a26c4c2fd01be03724cfc2fd133d064605a82f881bf064417e80df133f09bc91c42a1856a0abc80d40df8542114c06f86a104fe4d5435585a1133d0a3614685f89b0b4cb4a2f44438ce6161c2214d7f8c16561a150c2a105fa064496884f8933f06441f842a181be064413f82fd0d5652b4ad485a107e1037e06f80f108a6064417e892904fe0a8412380c903ca033c99a866704d206ca150c0df03220bf413f845326aa4cd435086ab015a199ca1b82a1133e1abc22e867d078645f49fd8d06933f34d4951444392ba161422147358142117206fc2fd04fe1cd40fa94370322010c06f80af10e62ecca59953b26924b446334735832235fc064954105fa06449688735133e048418b4d7f832235fc39ac2fd25a21cd26bfc1912a820bf496980ad01be00ec18b4d7b99ce0c7464f48018ca2195440090849aef02bc27f4d758cce1a626b9c6d50d8e15f20efce4f03be3df2055c043015532ee36184f482d7065c0b54c9b897247e218bc855062e32ea4b2c96508b9319ea10831729cd2ec63d387990e61045e08b80a302912c96332921c945b113c22e88c18a4e28b223bce7511810da63d5822f0b2d064664d93491ae60bf433b81a7054a0644163808b18ce11dc27c8369294d11de17e80df015a13e20c8cc9b1ae60bf433b81a7032211dc1628c67294e13e2411c68d146511de0c88c9b269235cc152827f05fa3f641688277010e2c9412380cf019207ec0fa81e501e609a40128bb309f232a4981923b08ee05248eb90811e024654762882317612c9617e827f087a064664d93491ae60bf433b81a70cea0a9413f844f06d2161c22281910f7a010416886b107d60ef427c84071a0d0da61f9827f03f607d421c825f09f210040d4c78b06d1064622782fd034e09fc0d49437088a1ef402086b1164a13e42038d0707860642592ca330e2e0a8c177935488ef0c5c83184bb20dd0da66548369243242048b18477026e2c921b4c317208e420c1b4907e99433284a694d5fa5ea09fa097d3df025e0c0491b8913008a357c4af44198e8e106247fd25911fd35ce13f92f51935357e1238bb3261a037a687c0af078e332e3cf8d5e86d304dc35c88ff24b20da264dc677060603c499a843105820b1464d43039ae648e4160892105fa343c17e90bf0606332a687ccb704050c0e17e90bf1aea4ee41818d0f14a935d6a86831d14fd35ce17e93df247135b6831848b20d1350e3448d429abf1a3438a4d59828e25e23a6c74d299d34160508d04843300eca2882189aab16b43a74d4d877a11726a4c1572b69350e20482f49a831b1c9854c1997821b6c6174af79772) (ReplayFast.packedGroup 6 0x82079c70d08a2182433987c1013252cc5cd8c271402260448684430d4202943568b8b12da56fc21e8a2b025902ae33980bf0e1a1f0448680f30a361ab433e88b304e209e412c8745145a02ac9aa80f10d1233fc17c9281001617e49298340815702fc07986ad04f21f0415286730e1a0964516845126ce002400a925301561e04ae340aba6ce0024070818b01de19cc3e086ad0cfa09643a2890d11661c3422880990e5a0ed40aa82030246341c4b280ab156a1e2c4ac8c3484f309c407987c1017e243433986ad0e1a026499a827905fe28b433987c1054a09bc0aa848102b22a4c5a6911f20c2104213cc7c10d5a19f421f84450b9a1d2a138c0bf01e61f0448686730d5a0484a4a867d049722cc101415f88c62662079c7c1054a19cc951824b0256057c05f87c10d621a6c125923712762694951812b2b520264052890d01e5092e04c82a5017e1f0435880a50d364a8c48694b317362e2c4b689a501e756fc21f947b054a573404c80f316da1aaa079c72d131244ec819910b073e25ea05fd47b013202fc0798a4d167e2d645ab8ee5055e221a0b8cb6d04e103ce15280bf07b202641f78b4d02e22b9428d824b1d4e43e40798cc282e30a945268b3f169a2d645ab8ae5110d02fe05f851b0a020a9404c8a4d167e2d345ab83d702fe2b946e2939b0fde1e1442483b304ee09e499a8b20817f0a94ae68ca7266a02645908b3f169a09e457282a5013251ec4c48e9916ae2e542848c7280430264010894f0132003c49585cd126605c405f4cc3a92a4c6c879848b21e932a6a1b812a994f368c9844371903e0dc2096cb6d225903ce0968e7d1bc203ca652c6d50de5328636990ae98fb02842a94c7b8e8642ba63ac7a10ef931ce73e8b4e98cf12c433e48238f3e208a5f6c08717da0ac41548c74986b007c59a4bef8d8a26025f6c08718fa0aac6864be396b20f8c526426b919609aa5d1c2b705523a625cccba913e517de13b829d010e17da161c2c313012dce60d86652afe121a578cb59165e2d6c5a785092acd2566228810b12b12b96526808115992b8e9668cf08217042c6314ad78b922dca111cb5716a62d641118a4c95770db41f34a8f8b72174454748e98b9e23a2548c541003d2a36a3d85f8942b2e6411581e5024d283658583d717d927ce3058c72936f17442e48a8c933f1b5437748e98bb62a4245fcae515d62bcc56b816115e11ff606f90fc8ac31e3c90e864887bf15843fe83df14e11ff63fe8bc28ecb17e43b285f28ffb0f8c52b47f38d422e2a3d7c9c312b91aae818908f055243e224ac44f046d12264808eaa88870bfc008877a868b308c1e589a700da02bc4398488867f46c483a415d8d1a270a04cc15d0f821ebc04c87f2861725bc4b98428860f037c75a42f59386269436a8730831f1a2417a41558e2e0554293818e85e3115c3fe40cf8d121172064cf01056e420204cc15d05e21c34228809901be0bf4356830b067e4b4418388e90192033c0f28d070b9a25ca19fc2fd04de0c22185c2f102ba1f04356867d01320bf412d86890e9633fc17a91a905f20a5c00580e101260d1416a42f185e21ebc090809905fa4b449a485190246057433980df060e0c2c45f84fb26aa1ab43e08501092a1cb4394844303ea07940fd89bb1a0e27cc2c08bc91ab22e8c5f78c35161e116413c84b9067d125617887af0242026417e92d126921464091815d0ce6037c183830b117e13ec7da849485e31ab404c87af05fa4b440ae825b295a0bc4355899f0b421a243a58cfe933f037c7da8911a1e240a419091008d570bf435694ad0132037c35585a11f6a43f2178c2fd0f5e0bc49a4812101be26ba474c7c1088522fe5d9942504551ebe04c899e8ec32bbc5718ad715e61b64575432381be32946b783231a111c0663186711ca918ae22882f50f461a246a6430fa4f60bca0aec62b01320572186c30d01be1c04187462ba47218ac27c44038806341a315c09922fa0bf464685a5a65a4cd2178c0ad04b6046c0918519247e0bc417b80090c6a121227dc0df0ec21fd43d7848d136d0c2e06f8d451ade0c2c684442f8b4a15f2214c6630e310d1621e928305e9066e8c082f481330264663809903360b3409542f1815a529c669862a8337026466380990a32066c186925d12420d1406f82f0868b037c1a28f5109763d221a2c0df064a12f489542f19e8a0c9488d40998cee02620cdc19b01be442a0ddcfbf0746444204cc2fd01320b1499a819b01be0c1c65b88bf269223a204cc2f10cea0b4445f819b054a037c17e8307015a0d1450686b10f7a285404c8295051e06ec65b80cf008e21cc21786711b25026606f8a1505fa0c1c05683450d621ef47338371085e4d2404c4371860209dc04382471e4e35d204cc30104ee021c06f82fd1222364c12384730ce2532c214887309f61a2c98e84152b160dc436292fd17864a7c881902921e63ef404c90fa942b44248879349098e4412506c19b01be0c1c45f851926924974474c8e911fb44e4190903291d3443c88384bb22090bc633b82c7266a0b3c45f819b01be0bf418382f121f922fe0cd82d4885310a42158aba863f037c8788f41063e40a216ac0df11d240ac7a18323221d0af66018c0f18162fd416a8c08833719dc15e8cc703351fce9b780df121a1fc6358869b248e1f823d7c0df0f5d)) (q (ReplayFast.packedGroup 6 0x4cd46f2864a917f04941ec8760824b19cc010811d02562584357851921ba34dc18e82f5091622fc125812504e20cd2125d3090c7a2584490846d24a611bc1998821001a0bac1bd81590f16524a092c11d02561464138811d02560c7445f8fb50042258486e86af1a6e0bd424586730a324eb48ff833311064b744af80090016315c5d984411ee626bc12381ff024a092c22e4125a6121e7c393868d0956179c2d1801f1a26049458348bf863a008445f8337066a24844c448bf863a008408e812b12c243743578d3705ea122c984863d0ce614648ff8761124211b4929846f12a20ccc410800d05d60dec220824703fe179c40fc78b117d1d8618e959c891700841739354823b047449444638c921cc47b986c5263e118c57e8761091641d41bf915c891735b41bf91530916453a08ec98b023a0f623c1ca2d08811b6605086d4823b352c08e4125962e2c4c57c86d915c10476a4a87c1121a0084199925d068219cc4b0831d023a17f43c183fc823b52543e0890d00420ccc92e8ba5023a04943568341103e4cd421a8ae303f226cc70286891bde11724d9c7ab0e162e624c5d4951a96262a4ccc7c10e6117362e6808693170c74010833313132fac6098f58930f46548c193492a6125b6261918292bf304444141bf803606fc635495995f645aa4abca0d14e525566838a2e929f175c2ed8c5a9267356c7f2905b07164522495d0d31e5524a60108d4b066d244e00b8d0691cb31345618bcd201a30fa18ec31d07cd221e05d934901451f463e88bae8fdf23946a7476392de1652335c0a113e50c6e0e080250bf20c6a1f9c98107e5184630885fd158e485c85c913721be0cecabc458785fe280439690ae897b135425e8ef2816b02d417d42a185423adc84982ab206915762bc814919ad10be21785808a3712ec26191d526923e4a1f7cde5066503ce2e785c9183d008604c8763025e1d8c01087bd01e60264335858708a21574280851b0d5a29341f795ab0f9b282422e43ef8e2e0fba317c28f2669161e04c87630aba146c28089331499157601087bd01e6026435880a521f904be9ad8b5880f318240084021825e4cd401080990ec601e42ae869680f304bc99a8021013201e42aec28f159901e60978763266a408c19c80f300420264080881f266629342c385010aba43f48ca8ecd20a60d6c03c864f29d5161e04c812f20464cd440f8a4d1e4e1fbc095455d949e253c5b144918ce21994611848086bf462429b8ecd025612449a49174825f51ec04c876316ae0d7c0978a4d04862d345ac8b5b16422d3c698855c86bf0264079892b025e11444398e7d0a3232dc332837112be48dc09583010472091c4898587090e308c93f8c1b06be498c3d987950c5e261c5ab861b116a213c5ad8a951d1a2d221b8c235184614da097c763013229340978501126504be097866706e104be04c876301e61a5c4aa80990ec6293409780730f9a24a44438956825f39f4332869f01e6008404c812b025e0b445664887910e2d5a4abcb450a1e2d024aacb6d23110dc611a837119520a8a170c33b05c1253e5b2882f168124ce5ab8b3f105e2d62495cb570a1e2d32494cb650a1e2dda3e6c7cd14992426092811d046d1d8e01080990cee2b32315c76308b903ce07982c50cd5142650085a084470bfc5048ca10e4103cea3d866b0cee0fac22880f30f7a0b3c1e780990a121ab431582ff141211743be87170b6a088a315c3cf0cd60b3c079867707d61424356850108a21ef404c8b5912aa282422e86f90c56185c9fb8b568c571ab428c845101e61ef43358675059e4cd41238439142a18ac5be91ff25021ab422887bd1412117438b8ccb016617a479481fe8a1348dc28482ff14123e343d38981079a238636290ae8a13114433a80990a122d34095867526de50dc7d994568a1302641238fed142a1422079d47b0cd619dc33a83cf0132238428085190d5e1ab45ac8a4d16ae090c079841b05fe4fdc37c8a2d25c9238633588e108a219d416780990256242452687ef965e2d345ab87ef088a30842878b151fc5242604c824712be14269b7850891c30c74335484982a6255a335c02101322b322aec5cf1ba61574ac040f38cd603cc57847efab422d6a335c66b16611f3659f8b5928862d5a3c2c6db16611aae3de877c8cd72d945b1956d16cd191e32388e1056a0acc74945cd9aba0a9c68640b7816e12aa0b8c98b0f9a1aaa096c269053d02fea59949522fa110a010d47b017e1ab40968021013202fc152878502e219ac284cd93169905c609680bf0132029409582a525a21a7c0b840bf854a008409680bf25a2173205fc2a5004202fc8be8519025a1e1428490ff04051e1615292ed0b9b4cb40ac4509804202fc09682a50a32142410182a522fa12b400580e102b114268be93670026110e2568202817f0a9401085a5054a04b40959237017e1144180891325a24d9c0ac441192123b82150c2a11d360a9c745415982b226ca1f7cb5716b22d4c13cc243050509c692e8202825b04b415280212659055656b8b6e825b008415293df08c60fc44cc40f38b9e2d6a055c4050f01008605f8451054a1f0438686730156182407980210f421a8435690dd08860c0491b95a9127600444c0929503f610f41b6902e804302fc38684510156182433982a519da309c17f89290eda) (q (ReplayFast.packedGroup 6 0xc74075811d0112008497e86ad1a6e1ef47ec8a090ea20a9416f82c1066e10dc3d8824b08da494c23785470012009c5c480f105261b5436391970f164644453905284970c7412542df81d6022c18e82d11242092e08e92fd2b39022e075802101121ef4486811d0116032c090936f1f1a325445087e0833b46348b984d12315045e88084c721e502260758021033a4d2408e82a5063a02640808089065a0ca416092fd2b861abc35680a1232a43f4868916b1a56327433f919706b620e493a4089863a03ac0448fd90042067408b93490cea0474152809902020b441258797145e1c3c486811b052619c4151805125fa057a125c0d101961d8c949806f2996260c078853b0525045e04480eb004206749a4811d054a0c7404c8101022e0ca416092fd232a43f48ba909f1d9a434464e802f00aa0b8425d835b22fe460c41e84cd09d21f641af8084822f03ac08e831d01120674168809d1cfa045c92e92fd130d045e0ce8099063a03ac152811d00424d2404482d1022e048c28080a101a2032c06980bb0cea04049aa94c30d320a8c20d81a500a2057c1ed898d0bb1057e8ca91751d9a414c8bf864f091a4aaa08bcd930866570a044c0eb004206749a480d1019602ec08e831d01120b1c1668121023e0464517824b02be259c08b87628497067409080eb058e4d241528099020214dc73e8e752162481489691e5239a12ec17091ef24ba436a0cec08b02561464075811d054a0c74080819d0582248497e82031eba465487e925d193a0b7c868419d811604ac28c831d01d619d401082d1066e0ccc92e820324a6002415192e70b321102045c02101d60b34199896101165254138408b8116022433a88731cfa146498e80b9090e28bc4b3853b0ec5057e12d882d12e21082092c6c70b29047633b80eb824a0f640758673033a03ac092930900421ef4486831d07f2092c06893491106047478b89490c8e50847da411d804203ac12581250ce6034444183f92692034c98487bd121a0c7408e86ad0246046c7da815f29260e04a108399072e105c2d2c0a10b09105e3d587270a42402a1c0c8bf17661aec443424b87f203ac09293090ce600843de890d063a258486e8d371402105c30485531f6a18f4125870b0c7213341ba815d135e4b7468994930e4a0e6c1c0916487f303ac984867300421ef4486831d07f203440908883023a17344a443f981d600843de890d292a352c0aec271066504960ae812501d61ef4486831d0d290576075867302ba067622993110d42122c613415da612008409280d111060c74075812507f219cc4a8894902ba1ab408e415d863a008407587bd121a2524339812501a2034c7c681230236105c0ae946d0c12025c443415d929228043de87ab0e4e4c8c857832b0a420574967819d0b461da45804417984e0044a4f43f9a69219cc3de890d0242047412d8640824b04942d2812522fa0084075831d2b3a248492983370666002c180c43705f504964c590dd1a6e008407589610f7a243418e86731402154c613863909161ec49848761124211b42378951033a207a08ec7bd1f1a28bc34d80110e6103ae08e93350cce03ac33c411d823a03ac1ec411d81d6047418e8783024a171c7338021023a034c18e83f908c60c048b59189232a2bec25a9285082d1ebe84f90fd055e3b32092c021023a034444181248f07146434ad17d27811906320882d248e1eba2e3c021023a0cb4092832b261203ac18e809902024b0484f90fd21a20b848bf44d9a33245dc263918a88c75254ae143f981d64b0473e4125863a04921bdc14b046d0496984815e81d7008408e80d30f8219cc07584530d424cd424586b11e7e40944898be881d724a408e869502461ab42808463024a1f044868021269219cc069831d1f6a2c1c07582ff07f20dec3938a2d15f602842a987450bf2171a1bdc2ff26921f04398802302ba1c1c4e192d305d62bec2e38cb306f6450ca4943f98c2e19cc05d925d259e22cc1428afb161631f43db849b293e22fc4748619116e220448d84d881d724a44a4810101320c7408e802101a61f04486812508c61a5428086ad024624a419680eb065619cc0ae87270f0505763e0873100460572075d3490ce602ec24d88b3161603ac1fc855281d72c1c3db86171f6a527c45f89af284223a430c88b711021364075881510760d72494c021023a034c3e0890d0d2a1ab4091812508c624a445f930926923ed468989ae9253021c15882ad18ed22fe33987c1099a2ecc115870b002e138a34ac463024a1f04486811d26920c7451786b10d361cc47da8d931e2e157c3618bf688c71f0408e81210d621a6c5178125121a00849a4867301a2032c18e8b9b26364c2423188e3175255c22e6ce7502e1049608e802101a2220c2e69309023a0084069831d12a21a5419888bf0d5a04941758958917f1f0417f8a2f0d620c044c095a3118d1a562e687c1121a19cc010811d01a2032c069831d065622fc3568501130e4c249a4849b248e22cc3208b0b11d21a544948481135e327456e49298e1625bc1d28da508b91a5656f8b11161a1a5454548bf823a4d2418e95c28f5f33143f0833b213a4284263909a8b9b047418e81212692570a092c7c105fe1ebc17a8d910b9a2bea08ec021023a04ac69b86af024a22fc4909253066e0ccc99686790016) (ReplayFast.packedGroup 6 0x18c38687c104ba00c422880210d5a1174322895d134a1a24199851f11050586199811905f5053e018814f1106352c022812a829f018c3e086b104ba260401080311b461a6c028836d06de053c069929f121a4d2426e8e751a423ff20a7c12b1c0a0cca024c04911e9018e01880510042018c28c8e7d145e053c0b08c1b25ce06720dec1bd1ea24d3c7a541bd837a445426a9130837b133c264911a833b008403180311cfa014428c8a2f029e058460d848b00de19944cd802100c6146497f869f1f1a026409541618cca0f2c611818b090d053e1da83b71721045e1598eb481d7045c87c40bf9d960ad48284089833a1314265917880c700c40288089017e09740318491265a03aa031c02101960974068897308a204840318a5a817f00c40288089017e4eb412e932d22fa053638a83ca817f00c405f411fa92a52cc221411d80260a7a08cc33308020cda078c0890062014401084db025628bc1e587f3046a3e34973936d0133352c6bc406384ba047c08c8063013208da077c3df0dbe2ba2044c3f1006301440108031023a034406580ef05fe25cc0448519029a28bc078414d804221cc317867505960cc498e836d29bd02260288021023a034406580ef05fe25cc01883e5079e18bc0a6814f0f7a0b141658a09079a0cc4857877d145e1c4438a86f30ae60bac2f285010111053e028803107ca053408e82cf0042034406580ef05fe25cc069862f08a24d2433a82c50596318c1e6833109021e5c3d38a2f0e221c549fe8d2b0246046c68382eb10b6070418d82e0829b00c407782ff00a211441dc814d0cea139c50488e0829b0144010811d01a2032c07782ff12e600c422882cb0662053468386ad0d5e102c6a3414d80420474077803105960cc492e80510cea4d241dc83e5228e0b3c17f8e6708ee0344065897301a60e94659848127fa260a078c2c5079903be02880310042047406983e50c5e0cac16780ef0a3221cc486923726de28bc16287bd079a0afc94c8cbf0b0218447b540ef8062047401082cf065a014406980d107ca0f3c317845101de048c08d8521029e1ef421b81610e024d2416286ad099a4ff4078878b0daa1db4379877708ba15e437c81491306263c496873710c62652078c45101a2048c069811b0a4225ac06580d108a225cc4c18d07029a06f407841618042053c21b87bd01de00c408e805108a20edc68386ad1a8d053e028845100420474068803101de048c069811b0a420cb419583e50c5e11040a787010e9a17e49a482c50aba097c0b0414f88a20edc20140ef8062047401082cf00a2114491b8a2f0cea0b141e6814f0c123e34ac5899b0abe03bc4d0414f823a01440188021059e48dc51782c5079a4a6412e86751cce4dbc195841b01a2034c05d83e5079e18bc2208cd506da0dac4c0864906a6260c4c8868d0f6626849678cbf08e613340828611029e239461284cb25b1053e30b814f2696552c5d08af7117222dcab3834d258e2ae44928a7082c318443c58bc0829f39d45e08a6f156e053c0ab900282bf0d4490c414f983230c208ec02112c2014401883e5079e18bc2288675058a0b3c165812b21ba0ccc28c86af023a0ee4322886b08b90476199925d025614049d691ff12c20f343cf871505d6080c236815d08de0226078878b0da604740448c1717fa30ac6178161173d022639088eb117a2234a4c8c29173a3f4460a403180a2008401880d10196022409082c7145e0406ad589a68133052c4c1408980a2008401880d101963f644b986750112146473e8a2f068a35f41e4809d029e260a044c0510062008406880cb1fb225cc04488c3130219d4324934901a618bc15284510132040424880eb052a0b044c182710656497434482eb02be0c447c68d9306c60af2188c1230236341c679814b0621057e8bf8ecd00ae057a188c0f11a36356c643811c85c31bcc3c580f084e3260401080d1019625cc069833104e23e347338827088109c622881230236341c67994cd259e332c1e440eb80420344065897308a24ff41e583c5130628bc0a58d068113008406880d308a22e345c38955079100c601880510c5e00846a583710666525473e8270806319dc0958519275a47fc010896100a218bc22890dd0cea1abc04480eb05820ccc19b925d040611b4929800b1bca11741e0871518ae057401882df9eba06a64b6919482bb16cc2b18974806303c408e8855193e339c1bf8030823b29b45318a6f14aa058453340f197022ebc5df8bc102c22ee2075c4911caa258422883c507960b443648715124203ac101868b066a03c469585810afa168c2c140f1886e47440b940eb8a821bcc00f959d011729a45dd83e118390226237808905820572044d3ad078a0b440a1826d062205da028c11d25fa0c74075808901e24d2408e8051266a022c7c6807521f9022e010831d01e2022c0758089269201440d48fd9141242bc3de877d05a20ca433a890d023a026435682df0902128432486f30d1a179496742df820243f4766917f213e197c868405181d60b0418e95c301d60c740458fd9011228243338277010e008407880d101a61ef4486811d01321404091811b0d5a148422e80510e321afc32286c71ae60ea4125c78b109a2962028c11b0cce09dc043867101960344152810112de1e3c14982a300a2057a078c08b0256)))) (q (q (ReplayFast.packedGroup 6 0xd7452189ab0a2a0e6c1c185530d5a29ea1c1c6c10ed61bd208bc33f022e1ff21bfc0c901390cfe28287fc80f301e419f81870ab10cfe03c816787be1ff2064d273224a16442c9866f204901e606480790ab103263fe8079819201e4282811784de005c0b38a39022e3a220b3c01d17da19cc19f86c11402192437a816709f10cfe339872717da154c4c086a1067e1b1432395c7155d0cfe4c0869f0d5a1b0c2af833e80f3141400b8079159628ec4e680df060d01e600b80a1019209bc395807914723a2475a8391072e0dfc052838280f303243938017003a028413780df06ba290c1cd867300f228fc52285cb226d0e6e05086e90ce6260441084f88707154c36a8ed71cda3b0420288f286bb037c18389ce8193197c06483de863f26c475a430780fa3ad2145cf0307320e6c744928d1cd9032632f801700460fe41378ff5063e0a2c0648307056e26c4841907f0eae2f3a145c0df15e6273457a8ae914761edc03e889d05163a2218fc0231fea005c18f83f904de10fc06f8519275210041ae83990706409a1e8c3dd07a2292a211c4231d111b266de905b072a420a351cc6f20950c7e18f865f802e1ff432f431f863e0f7a34ac37b06f10c7e18f868387f2156600b865e87f32cbc2ac8acc863f0c7c96883f90cff037c48843f981be527c5d88023063e4b4400b87c105ba19f44bc8fb5228627d4a49807f1d690c7e1378017063e0fe41ef431f863e197e51c8ecc87f3008c5d882d514723b341fc87c10cf9109e55c8bfd084e30ca216cc0f085a2ab22a0d46f0a8116ee6078c0b0b76302232dc39f2a1d19064c290588c77156c83d462f926e23ba1b0c22506c107a60f981e9046d185e0f781e5046d18463d38cca8a17142c7cf45d9a272445c263912c86f7051c1bd45cd8e8a11722e3c17b27c90f4e1ee83d28b6f147c25444f382ee125605084f286eb396431e88588297052c0a3849506e9146628c90291f7a0e8c88145b18a3e12ba2cccfbd22060e3c872458386662cd229dc39d0a75023e2c18f45011e44622c1c58309a2134c7a84583a27a158626a8f4e8abb1a2c205455987ba2932200c30908020b522a0cdeb088114ee1c590e68817102c3af453787ba0f4452f45219972160228fc6831955108645084208a332ac47cf83991f91142e1d090388a0b1b7c5db43df87be28f486c8b088a0719f45d644dd85c611020ddc1bb2055136e0a18502851b0a342be44d982320de202dc84900b512869ae8560891717f4a1d85f888ef087c27f444386d218aa205c40b278a3d42210c8b308b9102e25d840a882f3e4c0e690068817130c7a24403a22e3d3426a913885330b9c14c43f9959a2cfc1eb8a4c816b06dc05a43f3969617fca6f42f18d7204dc04d867f05e10a2614488cc87c7152490943db885e16821d4cb0117ca0f5c53443818d520d3a0ccc19913250a6614c864886e316042be85df0a890dbe2a38a9086c7418c26a908086c308740fe435f8f8225721aec96314b90d6e1cc883286b301543c3410f8a16043a1abc0370fd90d46a448a98868b188450442938c420a4a18ec62112fd0c6e06f835c86330ca467143178d46237a188c4530e750bd606f8358814b037c05242c9958e253c562429587c6284a12bc39d073e3f7a123c0df11fa442a0c5c36123ae3e542649204830f2f8c566412b8256131c810412ba30a12cc8c6411fa3aa47642ac8fea8113022426c411b802e00741f940d3a3ae473426591d481a3445c7e1903310f244ea065ccc91601026600b809480c70d5c7ed4051940e0d545c94031807603640058504802f51ec00b40218476352200bc0630f82008404c890d00a21c3422880170062046c09580d301a2032c9a48883023e1cb42c3832b26aa061c10e822d246e0eec4b985210d5a252433e8cd905421d042c085b6830f1c0426686730e1a1144304893b079a309c9b386ad0d76364c73a893f176d04ae031867300420264028870d08a243744b085848237018c33980510e1a114404c86090042005c018949b2b0e2e6ca598a21184e004419986a10c7252ba04cc0510062008409580990316061c08d81211306096412b81591291046e028809900c61f040c5822d043a089409586ad0cfa00c4228802112c24eb4a598a2106660cdc6f286890e760bd204cc0630f82014409586ad0cfa2434339870d002e00c4228802104fa24ec1e6872d0e8a19c47b9809901a6034408d812326922a3444189650a42157418b409980c61f0448680510e1a005c1e6827d0ce604ac356867d12761d1451688b300621144010809923fe091c2208a8d066e24841a042478b32196c9b3409988a25254a4d82c91212026457183368257014401884510256089410e92371afe136a095c06300a21c3400b80310ce6368c3e086b11cce00841e6829526ce24d410d8247001204ac46388831cca0cc2170c4d1225d0af615a8ef4852b005c0188051145e56e208fc3c92b5625ca031c0510062005c010806301a2032c31d897322fa047a138c45108ba1c5412d8e6505fd06762d985b10ac617f20a7c7c710c211aa08fc3f10631018e03180510062005c9d680f19b0a19e2031c03101e245f428c811e802f053c0ce806300a21144386802101a6046c065825d01a225cc09182370296260c3e086ad002e11720e0ca6502ae2ab20cec14f00a2) (ReplayFast.packedGroup 6 0x51ac38684cd2562141419194e70e1e0bb49bc92dd05520dfa110c1470bd6005c00e802d0ce61f141fe869b25620384393835f0882028439b86830d020cd2026c4810097051c01680e108da4d24929804d066e0ccc025800d0ce61f1400b801d25620ff431e81c305d61a2c34484f50aba189410d822102ba0e0c2e0455d8bd6110227ac70b09ea15a4a354481805a19cc0a387c5002e0074070848104ee1c1404386ad053a1c9c41886d506be16141e9855d0dd2087c116862504fa1b9c1998bdd0661157601684810e0a1ab400b801d01c219cc14e872706be051c13b808710620f4c3e286d505162692240c481028e570c28b802d0aba13343d7405180a22bf22aec5170d5a19cc3e28017003a1c2c27a946b0d8626942e6855d0fb21d1431282210aa517363858f732a4208bc2e647d9890a157400480130b46178c06c8f588903051c3e292b12b86145c0168673002e1ebc24084850e162b6c009853509563d623e1c679265a19943d7c2b10fb104965928649146604923c1c6c70a790a5614a89b48eb71a2c19941998d420662374c017003a0a6496b46838dd21bb4a8b4657802e14d4243450d8e2a10663d980d8882b1064195841485730bac32442b18d061eba0a3c0e1005a19cc32b850d005a1f0407080a10d06051c1588273002e007415c89810d8a11841bf42b9802e007433986e926920cca0a3c50d0d0600b43e081470563008c5d8867d06fd051e286802d002e00740a386ad0d3e26043e194230d8a364c2308fb4828f00b439380a1002e007433987c10dd2045c1af91db07fa0ac42308643028e201a158c50d0d060dfa156c2b1055a0ae474a42b19d560ac4846450d805a19cc070850d0caf1c14356865705391c1600b801d0ce61f046d18a2f0d624c24ae38bef0e610a763e08017003a008c398867d13861e0c14e46578d5a09dc0438017003a1f0439388310daa0d7c1e989a505164b2c28e450d805a1f0400b801d01c2028476691950cae09cc28686ad26923d7419984c30e0a1a2c8c1450da1fa3b3484f82af232a005c8c492631272143232bd0fd232a005c00e86730f8245d4ae186ad0cae1cc43ad89c28caf02843e08017003a1b5432b89a48f87005c00e86730f821ac49318cbb13011d6e84f82af15fa1f04246917f0cae1cc4385848109d2123a32bc0a10e4e147c247c4bb230500b61ef932d005a09cc3e1402d802e038417e80c5014243f47669195213e414c33c802d00aa193c32b86650eb645fc19c8c9d0fb2123c8c486af2692192c7ae83370fda3792247c48f18a51fde07294b48797308c5178d93079619947bb47ed898602e48c147d9a2fe3b348ba848d15f91f0e340959c817b02f489c47b3815e0bb434646839a261a0a3c7c2b305723a1a3a6c74d0bf11e1e0b689928f070b9c1e9473b8d420d42286d09f1d9a038417e9053018a193c2868904850f0a1c19f455d89023d8c27a433f867e0dfa25bd2051f16135c90144538eb22252209c8cb04cd04ae095917917ce45ca1fcc017003a113c516879f0236191420941cb839629ca192d2b101b9038603c8017064a038451c934908da494c00583f91d4e3b4472493e509ae130c7678ec90bbe2f5a222c5051d4d0c9603c84450a2e005c0708a3907f23b1c76884d5097613447248ec91d9e0c9406e444580f21f1407086b1014a22645a643258bc64b3a191c0b3016e12ac00984b682cf39140038eb281c301e40b387c301be0384976934905aa274c1848323064a51ac0118bb10e121c2c3868fb50386005c240846d08de494ca32866f0012140c0628aff0186290423a8f46864b096c3e18383106e518c222876d0e750c363378a3a81c31e0c03c816701be005c28b86ad0ce600741868769064a51ac383870b0e1a270c2408453251a038433789bb001a0dc41d487f714ed114e06f855d06110c96137830906461cda186c1670ce601e43c186ad0a2e1f0c06f8325061a51ac011870b0e1a42bc2408fb50fea1a444ab430d802e00743398727145a1e1c96880e1061a002c39b845305e51e1e16a84f7295a1cda3c1c0df11321414075437f86fe524a3b4c7c5002e499a3b1c4b922551d862be83712a4a116a3a7c6890e9d16362c68cda8cff07dc06e432581be19fc878910125a20c947a0475f924613fa39dc64b00211cde12d86e88e33005c28e450d961a1434588470f8f3e1c1c08d47058f8219cc4e186e90e611c063328d288553394c15482b71282390a374c821022d1b7e51c8eb48d93247c4084683a1fa3ad415890908cdf43f43828fc28cbf13f4323c0fb26cd15c68188eb1056e43e218fc64b0c91031618f89508187031406189c08abf27442898b108ab31c2c243453788ce047a211c4bb23ed101600b80dc880326ac83589d687af4ed432443a58afa16042c483a487a7199c46c43c78e2a0f1a1cdd5c726110e0e34286890aa5098672a826086ff0f4c51e433f8a6e295c1eb8baa863f2e8c211430784d24d9a145d367002a201a130d125204a3dca08bc72b0e4e161436a86f480f31a0c0b380df067e01e41838079147a0cfc08b87fd00f20a2c03e8017139d01e619f80df00f2005c18f4079822e09bc19f87fd00f209843648a0f05163eb415893f50ace15c480c837f28410c1e51d8017060e27321aec0171399045e08b826f067e01e40508017003a)) (q (ReplayFast.packedGroup 6 0x75427f471d801a540a38ac44f06e51c3e11085fc8e0b01946ed46e99d82453c24691528c871efc99e44838aee190c2a240f99e3a03e407e84828d2f1594a5d4695a072425c1558eba8d072ab42e28c088cb702842d046439ac21602320cd0507d517369b38009110517066a994de87130e248dc900b070e45922dfc31d18350e261c483a1071e45221c4cfd307123f922bfd1d10afd16ce00588828b3f1ee438f4579a5b60d3a2aed00710f2485a2acd05b14d6467a2a5d2cb16963c2a299c16f0f0d138e06680d50049133688b8d6b206505061c3853b204d04fe742813f0282341a1a4c09d24e6532a18ed2cb0ce20c747898348895317c456c4491a9e20c0c1f54481844e087c0fe447b921e495a207c3b70772103c271823684a311ec3f7825088f71f44128446181ee313a221cef9055642d21bbc3770b2907b683e854f2105078e0f681e3046d103e11b840f0d290f561ea893c880316e45e843e397f2307a1eac3e30aaa0f521f1c3e323b10fe653b8b0f00f628621ebc5c90b7e2f62088c0c102210dde3cf87a70f5618aa0a5c14b06ed0f562a591d287a7190432d907b07423eaa1e5c277010e07c40f38269075307c40f387ac874b2f0c59d8b2b105e29221c1c7450b650dc65dd8be507aa3072194ca890182273a192c4a30e290ae63dc93150f721c72075c60d057203aa176c4f104550ac688c8eb7091a448214ec9770ef50a560948237045603dc01241cb81be2d320a1c7bd03790406058887e81e7143c28889ea81d718341eb407182861e02024c9c7152d00061588049002e000403880eb0a2e289497e8ea1092201e2075c07100921f14512926325fa12446c94075852a1002038c0012b3900b60508ca4800301c402487c5002e0074230832d008a0ca4000802d0cea289497e83cb0a2e1ab414e83d302024c1c2f192cf1995000603884610652011419680f300921f1401680750d5a145c3e28001099a3b348ba9195014245fc25d8ca5091a460c8cb82ed1881000635685170cea1f1400b801d01d60924066930703ce178c9678001104608ac94940eb8d5a145c33a87c5002e00740e5853501d603620dec017003a3372075cbb314121ecc2214075a3b61ac403a80ea80e301243e28017070611ec0de8517064a124420180df169a01c44ef432589021a5a0dec1bd0633029435841bf94124a52079c0490752145c0df92fd0922289418c80f2837f0c6419283a90092145c0258f590bbe17b42f5925d09523b4c2558335066618f400d86f125f611040df8c2306e10c6619283a90d5a012428b87c5002e00741d2802d0cea0b44196826d06324bf414e83d30bda0334080897319960f1496691d110c90f4e228801d1b7203643c08d0e874b0c941d480490f8a005c016867505a20cb413683190a664ac40e5c6ad0f8a005c06c80af22ce0fe41e983a5039601f476645338f8a005c00e85eb19b90c961d480490a2e00b416883250a66100c06f812e8a6f037c526453380963d642ef8cb509550c9602487c5002e0c921d4c02d075201243e286b1254601d40de43a980921f1400b801d06a61ac493192a30c7a22a403a9423248e364c51283a88a1b1c242ac440d881a1d3a282c7090e1d123e3e08017003a0d7c3c044278a3e4afa024c049056319dc01640498a0a0ac497e83cb009203cc97e849109d2080a079c0171d4201e64d78071a9ce077c26a84de809314141588079005a0b4497e8c2307961ab43578451064609b433a8017003a0cb419491db053a109c06681010a3a230c4b9879f199613a427683c500e226bc024878123a21a5470d85790efa097c29b80f329d22e5a213c0bb0d5a1abc00b8ea125fa19d400e86570626109c50484191a09109e5c78427091e072a14ec017003a0a74516879f0a19141651282b089eb02a46bb4079856201e4097448f80fa1fda03cc0790cea0b4424782b101be26bc92892fd0012308c243433b9d3a0cec75140ed81da041c736855b1e0503b60768f1489bf3b840838f74891f11ec5a6848181be100a23dc02d04ea0b4223ac1f726f11186168802c856356741c182b12b850f4e8b383f91e790ea6879879322010ac600b87c31d9a427c8ba9195056243f41688329193a12ec8c1851d09be13a48bf848d0b3e11ea1d2c85713890e0eace802d07060b42067d4ad019e33fa1c1c045002e45d48ca80db015e123a1bfc5110a1e2752069c0d3098a131c90a4323978229bc1f08c2e8097012c19184d309aa4662191cf6109a23d7a176d0af15523b4a156ca950182277a142d431050a3b4a000c0011b4e12ec6cc42a98a6637aa14ec017003a28b43cf9430847f091411f89a8850f1bac32442218afa162c1d2410181aa033408041478e660362025d17922ee135c7ab402d809600b2026c461067d00b60168673002e0074070804d04ee021c38286ad053a045c0168017003a051c3e2804d04ee021c38286ad01c219cc14e86d5134a20c41e9872706be0884312828b043e1ba2026c2a9050e051c026802d05da51ac3868fb50752070c2668467055a2bfc8de847516050bb6143804d005a19cc00b801d067e114423086c51302045a154c04d18460cfa143c147009a00b43e282870c4a0874321833e850f051c3e2802d0ce6013400b801d01c20ff453a82870c7a177c110949f0d361ac430f81c30ec2) (q (ReplayFast.packedGroup 6 0x18ae268876286f7173c1bd44a98d4a12a22f7c53526cd1096454868087cb0f94573441d802e1c7a0fec01713f5064667f819103f90d1e20e8bc50ea24b942128bae816302c41a343778bde1172117c377045e18aa0a5c645029509e65e18b3b04f22cda47ac2731a961cfa479c6ed0be215ea477c79707721c52475ca190a2630fa470c57708de15ea46bcd6913bd22a649082cc910f205441d831a8fc3156c46b416b856e0e5c0b547d597660b1496593668e7f4cb400046f3858e026235dc2cb1105182e2d18b4a84531aec02f8009045207ac30542ed83de0bb430b450b802e4f920ddc1bb12a6142a2c3c5b100361ea228ed2fd0cee0cfa254c73f270d108e21192148857165417f8c4b06c10cd68ba919509a2464a18fc6c5180109ee1a1833084b3569ca4c42018c9e333200cc7970031028e3b8876b0daa0c7a041c7bd04f6005c21d9359010614740518677037a3e342f8846d174e32543f040a391c2080423680a2840317c42548681110d028e10080a31a960962100c01726b2020c28e93d50cce4c249b3800908760bfc33c897711061f5467640a3887600042c38c370de6020c21d801726b2147473390ae8107238421d82010be211b405182cd01061a0424040838876238434f82010be211b40518fb301061ef413d867922fa199427f8d11257e0cd2041c7bd05fe19dc5008587190222cc98f80830001028e21d833711c208042f8846d0d3e1ef421d80bb014610ac45490ae8e03413c25d90548857238410085f108da02ec05181f103ce033434f843b05fe1d0c39f85a7085608dc27f8c4b0e0110ae07e8df884031a7c3de827b08760bfc3be8ad912ee10ac332820109fd2386470857511d623bc44348e188760bfc3bf90af03ee282447048ef83ee17c4236843b066e23ae96e82cd85960b32443c43b05fe1ef43be8a01037a1dfc9968259110e127c000488788de4d2456c4259a92a10ec12c8587059e0fc23eac25908760bfc426869b0d3a00441f8425984b210ec17f884d0d361a7400888bf0be21a841988c8f05f61f5460042598f7a10ec17f82591f1a0cdc0de8a0903ee221c2f888b3215d096600b843b05fe23ac5008673012a3204000872704b123ae00b932d11d3025400044138c9e104a469c74311a50d1e81f834708b909e638d812f11d209e452448e9802e144c4ed48e593b62cc403f8aca91c34b7419b475f845a1d7a46fc2570e99103e2268dda8297103c0a54417840a105c54a4207840e51bca0b41a7802e00740d34585a792430212cc277010e09642c248d98f8a189244dc89b0e3105a635c813702d1232e5d98e549187026407047dd8f721edc5bd45538aa6267a026c04d07bd0ba61998c8f05d21102269c4d32435031e01987dd018d0cbe268832e917f1e6463a44d389a655848eb48bda5b24812459c6ad1153154c652489d812a0382269c4d309a23e5244cc665155522562ef852d15b618943cf939e911b11741dc87b0859b0b041668000910300cc133487f8d8e18ac2a24873871e4a5a048c00d002a024226fc05f01fd112e2258be081db03b426f4475a6f211d498341d7847a03040eb486b8f2e36ba431c68905ed21762f5877e882f2174a25841690bb3f947b681cf23691e3e4dd90331f8644ec1d1878e90b712fc8e24857896a44a2206c645081a1172290c521169506165f88a79030a2982192c3250c2121363cc87a10ef507b60f690628cd319a424348019002483207cc0f90a950e8678383a11ce12126a518d92907b134464d40b78b5202da3e7c6510f9d0f6e39683da907313048fc4833823231e40b0482f96c2170c5b3481f903e09045084151845a0544230482d85d60cc2038ca2d00e1209e0fb8e848ac344f42b091188e3f1c7c4fa47d992f61f62411c07b1d61116e22d95250a8920864ee89ed0dfe122624489ac903f1fb45374807898a446a11fc23f10b904d609a8308891327ac43189ec854f12244808e81054e3a523fecf01055e42ea3fbc0df16b11fbe06e81f113450e161c28fba8e67396c3998eba8fdb091467447d185ba1f4229dcfbf0a7640aa38ac71512f11f665998b1f16724f44596478fa22e320c819474d81be2cba2d6c0df16a115c643285ac86974b5c67d834a84271d342204007800e3bea05fc5710f1e02fa0c9c21303251f4602181768bff17fc128428d851a17f226fc4df222d1f0e89b87b39dfe041c7c947af814235ca3a3c16d07291c7e5058ae68b9317245e985d517b517262e485cf17a91bee1a186fa862b0dac38f422984520c5220ac74708290a1692e8284870318841c040ab8f2a02aa20ec41d20c10aa62f382a88f5b15ccabe47ab8c4229d21a3c685068d097612e89fe8f27005c00e41b384b206ca28dc4bf0a351e1e2048dfc8ec31e9c411415d8e8a05723a7c1e515c50c5610d8314885702bc63240ab8f4202aa20ec41d08562ffa351c16f02da00922f7c58f046d08fe121823e8803354c65b4347868e55721ebc3d708022f4a2a7c3f101c10e662a789b8872b09dc04385ee86f716e4542425784ae0dec1ca8bbd1f490e561ca83931f5d095e351825720ae0e847d143918646144c750437b872e0e441cc8fe686e70dec1b943b18e9e0ec4ac28fac8e9f3f944be905a8e670e8c73c471fa1560092148c2911325111e167809886cb0d9431b844683ab) (ReplayFast.packedGroup 6 0x1c6407e829286a30afc220429185220d4219dc0f90e310afe05087bd0f990a2e0508675002e00743de860901450816a4a89210ade48e497b80171ad227844f5850f096d074616a81d104090956050864a84a71d0c06741d5a9be075211ec28b23e612e4904423b8d3e50ac32f421198f631fa0e9c555201507362469544835f323cae2833682b70bf40704127847a34bc51b4109802e23a2059c6670735014e7a8810922610106165827323ae08ec6a582cb0d02010472881af21863ae464c825300a61aec006800b00123c1c2ad92eb097a13247828ef701660e3c76183650676360409384ed002e30ea093c2cb04de2a740f9843503d20edc1b940b3a186352c75c80530d76002c165868102b60cec6c08b851536179c0f980b3024e1c7a0d7cd4b00823ae4165868104a6014c4148ed904763c1c1d0855b02b62a8465e848102f61c7a0adc25300a61aec01380091a9606bc09d83a708323b0a020c2cb1052056c0e980410476073485d91390712041c157835c839b056c0e980410476115412980530d76009c861921922c604dc45690bb21c21f9c02a891e80830b2ca48826f0d76003412a82232432073440482bf042222fc02042558d76003411181d302b60b2c6a5949104a6002413986510ab644e408390bb0ffa01541ac9505240a539c33284ef091e19e20e9c2cb0d023e520adc6bb001204ec165805304a6458c6a5827302b6074c3ea94e706ad074e11d921882b71aec00481af074e0b2c9b3813b04a6014c137802704e620a4193815b0d66074c8b191b7070e4b8a0e9cd150d86074a129c8292011014e414805320110436083810d1f1d08ee396853e84631abc3568d2a8423202421b82be839b088c36282bf2aca20243b8876b132e1172029c8290596352ca4886bb001a002434082731e02475c7ca81cd039e46dc90a9139020e014c8b180ab06ca42ec3fe8055029e486468a845f2a0a539c5d986650305053e3bb82be80a70b2c3408f95039a46dc86190e10136094c6a58f012272041c0e792150d76009c0048273079e014c90c87770e5a005c0a78157137e005c3b388f911ce1c844de414f93fa3ea45e14053826e3e548eb845f0ab6014c26491eb240a2264101405388aa015c246814e80571ae401582110fc221143aa875300a6218204fc7030ffe1fec425880f0cb20eca029c357046208ec09888730356233409b8255006e115421683ff075e014c04f87c6885b214c473951088331ae497143dd8a8e24bc00f43af97f623b4a884375823e32c42ab921684231f3c37041d98b4607642c3418f996e1e8c0c7959f042211720d2c4510e2e1822051c14301460692049c94d01250da646288f686a7158c238800b001a0dd209fc1f7027e222a197c0d9191e037218ac5f10bd21b3a14ec22928290a6604192a88467346462f40b1846602c2114c0a104510a2e263832e830308740c04285802e171a136c0a10c1d096e431937481d71efc07542438b96090a111c7a711dd08463d3875e81ef03dc25241dd8fda207a0ebc0670df502ae3d280aa8383335424841bd883203720dbc28b261106b61b484a0833f0f740cf4141883605020d2c2ff05390606116858c82b7096c14c41038dda3fd2075c74123d9017600b802080b319d40754051889e10dc31c81bd105a028a010c0510cee2e4c5038bb70396014400e8c9500ba016460587c50042303c9ac8903155a19d45048c0302b6181c5328a25038206942da86830bae1df40db8c0508362fd444a81030302301a0d2d359155a075c0d687fb1812221439193bf0436126c644415b834a06ac5fa843701d5016602e8c0d00a2281c5db81cb14ca289402c9499181e22e445b808311ce4b1c55681c104461744060955e80bb014464a8a070a023e3460780210a26302a02cc7510c7e34f46068a070042302c1228bb714ca2894a958aad00ba2f8437f805902fe0434a85402180a219dc0ee8c090b862edc3e2821117261d446068a6500422ab41248e2b25624d8ca478c050dee1404601815b27a212748fd93f5050a2fd2108c0510db619dc60641dd80a219dc3e281b5140e2ab406085db0ea22edc2168c0d144a07040ee87ff1006239c47d953e836f10dc1d7405d8ea234e4108841b00ba2edc0db8f3c8423072c108873917ea10d402e81b7176d08466058a07048a173ca0441b7a4560dac1b681cb00a200742ca826d062901763a88c0d00a2325400e8bb7140e302c69e8245144a017420d8f3d036e18341a985010422301c38b8675145901765038c0b048a1d44606805d180a19b42dd941a8cdb281c6058245181a007461683530a0208449f78c068c7f19dc028459580a21e5c3e28d7d079e302c53287bd00a2303c4558aad036e10d49f386750c9109b606a826d09b1139634f87188487090c31f41ad81ce06b424e81d70ff6221445284e50f1a23520a3c04303ea051a262c0910e29030e0618a950182272a259c4c7098a12cc8fe423d847608f44da45158b2a164c336848482271454a2c811286030cdc1808332921b151c00f8543a97e168c31e80b30a86386c0a44909a57a24722d0c5a101c123f61528098810f00eca6a405f9bb637dc02f8061101901ae13b80870a6a019c035880c8ec74c5c1664205840a2a521e4c22d079233ea352d36700010a6e96b829b0cea0a8a218d4cb0861))))) (q (q (q (ReplayFast.packedGroup 6 0x10c93c822904b904f644887cb020b11e423e80291922310c69f4029998200a426a8e2c81d722543cb8104805300bc6ee80eb0c0e18142368921122e494c2b78009001600a434583090666081432284a30ae22da41128514805300bc6ee80eb005211b44908917292a15bc929800b001e005c25784ad28de070c09e84af0b820be43338337263a0a1c6168440827b1804184833313d6294403e8c9081d73774660813d1c0e00bc41b80ea827b00bc41b84c1098638da082c7950209035e3578c7d04aa19e2042c4e900ca11c2014cddd123200a401786070c0618143008085027a16d406b8179189230e4623899d0dc606e448e86a703fe11fc23b4179810a363412481ff037200bc3018605188a11b448b8d632561035e04285b51b1a00bc301860511a2035c12481ff0372311448b859281af234404285b51b1a180c302860108da312406b8c46827b00bc41b8e26810b3304017883708da494c48b800f010a33e40e78e26810b00bc41b86070c0618143008abd15862afc560864b08fe23442d54029805e021466080290c0e300a014c02f005215d427486531bcd00a601780290aea372a042c575042d00a609e808510ea206c0148de6810b11f40bc8d3b0de63212014c13d005232142238d97128e345c3278d6500af037c1594029827a00a402b817910ea1f6c6b281071b0e021468b82a525b904f62ba802e81d31af409e83be805f03a46609349005d05e63038605259100be6ee8175005e389a0bac4d11c59048e2688e26805f00bc6ee40a7815e02b4053402f82ea24647198651192200bc0918cf90b2205e451387e11c2e21842d187c9259e11e42748df082f3123432c8df0824732440178e2d123205e42468df10cca12ec6ff880509d2048c32f41799c66289c0bc8e16806f00bc01b8c708cbf02dc115465989d2226405b87190c3e04a2328c175041e24622c8ce2d05b712ec6ff420f8242017a0baccc101d3246471684d51c5a03a432c8e2709ae38b2075c4d71c0503a66ee865f0ca238b471980eb1bf64cac44b881b09ae380c9a6892119de03a468e40eb9bba197c3288e2d1c662344107817508da03ac16d84d71c4e181430085e70cd10b6e4908e170b26164416d82250f3e16bc9a68cf881d72344075864ba87a1e5c44a40eb81d6248471680bb0c0e181428b925d18aa1a441998b6882eb181c30186050c0205d462e851718a105d646886070c0605d43258a7d11a2145c0ba464b9c2e248435b932b112e206c2c98591043a1e5c3898625269a0b6c6678ceb0066224c434847d19be0a94a248cd085b74cac44b881b01d2349a107c92110ea21c440d88412656135c3258e1d01d24d3467a417585b62484301860118922fcc3118c611506083c6f8817510ea21c440d884110d24cac69141758f1211f40ba46699592030400b8a308cbf130c71646518ca238b232ccddd06a6130c6ff46518ca2151c236447d8c0e181423e4653898613546e7465189aa3772325cd1d1a5a0d4c69140a79aa2029c6e746458c0e180c3008b6b0a2e2dd230ec65305670acc44044718e322dfc30e847088f3181c3028057091a11e2321c7191ae1178e16e80dd036a106229ec53d2616178c6dc463f907a216c8eb442388464752050c4d30142080a2e1c5c30ded0f8e1f18bba8c433c2c0ea4617a9c60cca307c5ad014a19dc306c4a5003d182638389988b97325435845c78b6a190a2e1c7bd0059105e16a841687170e2c3c844c99f2a20e490a41a399ee068c4a2900a83470e340d143f997920fe45ef4101820240fa0ecc1d90992135485941d99e6e131c79940a181420762051c0a1014504fe050813e8a8702842a1418f8142063a118c0a10461051e050814686ef02841bb429b81420a6a2dbc0a11219017e050805e85db02841764101814204020d3c0a1034d154e05085528b63028443f45a1814222322cac0a10cd1052e050814a8b1b0284459440d814210322c3c0a11b15155e05087ee825b02840964071814201c21edc0a107b5116e050845a83c702840f1448f8142123a092c0a1024915560508782884f028421343a981420ea229fc0a110190a560508294830302840c0430781420c1a08bc0a1022d14b60508d408a3f028439b4509814216c20f4c0a103d1141e05086168843028421045038142147a273c0a10b6d12f605085028973028428444a58142267a250c0a1192512760508cd8893702846944491814234aa238c0a1195d117e0508c2684d3028413441b3814206ca22ec0a1111111460508850845702841154129814204a2046c0a10119113e0508830886f0284273442d81421ec220cc0a10f510ffe050879a876f02843c043b381421b1a1d7c0a10d31060e0508182874302843224149814205221c3c0a10c1108de0508236870302843de87410c950416082852d16e10d560508017003a4a54304828680ff005c3e0926300fe4d7c2888507180501fe33b8099070e368c33b838106aa2b7403f8ef486ab0e041c3867706aa53cc51e4381870e368c33b805d07022bf21aac35500fe3ac21c3c0170cee0e1c503439b910609cc00486a4870f273c04c89b501023bd21c0c82314c900fe01f809283a7155c0e94373a1c60e02048c0a1058e02443f9878086cb02842d0435d8f3e23021acc54b0e310d5e05086a10c421ef450487790daa) (ReplayFast.packedGroup 6 0x2749618349095208ba10bc7f716ae096452642018012494a0f9c2b5055e3e720e7c3b907820b420c8c4b70722464c2659194831f364c2194187802e00744c040b18162020c0308099093e0382080c10109ee2cd204fc70b0b49000e001809e8057000c015417580061f4a09ac0030ff1023e3b9876d0e69018605881870dda1bac047801726b2077404186d3003a1ef435886750a0210dc37c806101be2d5c15c8b5880c3005c00e80b1030e1bb43758675086e1be4041935900c204bc4ef8b4d16b2287c5ab406180c20a641664061811e1ef400b801d141204d446981870a8e0a940e380610b4205d47e1913912b640cc8758137040101860308017003a02c40c386ed011e1bac33a84370f7a1ac428082d121fa1be400b935903ba02c436992fd06460f0415c8bc302ea256a030c017003a02c40c386ed011e1bac33a84370df21ef43588501026a234c9ac81dd0da6352c2239495058e1c744048e7325fa0c8c1e282b900c2256c5e14187811e02c43de8677005905e618481f509ed05d612381f52471050615c87f6826b023c05887710ed617c409a408f82ea05040418179014a023a0bcc1410cc211b43d087a706a905d60a086610f421e9c1aa80b102821e843cc92210b1a020c05280f882831a7c0588083014a1e643d3801726b216d42f4877709ce050413a81f103ee0b740ba930509ee202408086a10fb105d604180b1002e0074ad4868503220c7c3544141814a20dc205413598fa00b2080c53b02820e147cf40f981f244c4403913c81f303e488a84cb223103e626382e08163020c058813501f207e400c40f9816204d42f88763020202c433b81350be203e400b935908da05d43a687f70b5a1b7402e84671c8d05d628c8bc313762e5c59a89f90b3a2f4a09ac0b1002e00740df40f981f202c41a2929481f302c407c8345215d03e609a86a1093a1dbc3ba85e926b21c6496593c90a9603e42c781ce826b1dd495141018f7a061c21c843b02f204d408080b126b205d43cf87a7264628bc2d085f103e60b1423687192792063c1848b51169a119c22c8b2e82eb061c21c843b02f204d408080b1002e00749ac81e9014a33f434f86a10b6a17a42f8959f06121f645a8805b08da05d20f4c49d037d061e00c80b082eb05d445141798f7a02c400b801d037e28244154135859602c2080c0b1020200664268019051504060588017003a07e40df406180c25052058c0b1026a07e467e8101002e00741f383f10f76084209ac10107e2005c00e8a011901040604188c28163020c4618101030e0f9c041826f01620eec1f887290f7605e400b801d140204d2080c0b10cce0fc43dd8179002e00740f98b4281630fc4041826f030e05e408081f303de1eec67e877901620c22080c3f102f21ca40f487bb010609bc0c38135020213e209ac7790e6a07ec09a41e9810609bc0c38179087208b427c8e57015a48e20f2c65b07e106ce1a181b2839f0d0c0f4877881631e7c6a180b1069d061e0418017039e1ef40528179087200749ac8b5713be07948e883b7085a0c6428081870423280433e4187848a061c5ac828316a603246ca41e581062b340e7801704de2cbc05293e502f207941088285043208b420f4211810605e400b81cf014a2cbc3de826f159a4f940f2801d052e08140c383f10345081650084bc83cb0f440d181a707d1073e04181cf042205e421c91d103ca151c236913483cb05e421c91d103ca020c4798b5083cb073c0f281790872020c10291d1042309bc02d4205810644d495483f10a3107960418b510106073c2f881790872061c1f885190b324aa42bf41cf81062cba0bcc77f109a05e40e7848124ae344474b81d388da080a0e7c179109a020c00b92d11c720b740e790af0e7a1d0c1bc862f165d073e9688019109a13dc0e787bb04a632020e7c21109ed05e600c8083002e4f940bc92d103762cbc27b8387191905e6041801727ca09bc16a81bb165d05d618a9134823f047c1ba81d3200d0526475850f0a2228a20a2c63f084504fe29f85f882471b64324410583ca0bb2017cb6713de01f45294029968e2d9c5bc89ef16f6294c3ee8c588007041400186650052119448c81751c4e38b400b802f0cf20b3425d8dff1132530429a8617089900be017872b1232005c33b86ad003a035c36c89a50d0e0b6a090c397032e04e42a694a48007000c6f8410580524d246ee40e982421c12053c67b08261d44118403780da005402181e103d60a52001ce2d0006385c48c8037002e00a40538df7002e00bc074871d0fad03a600b927d002e0074014803b005e11cc956929311c6020c38586b4814f00dc0148c43002e00bc2b28123005e15942a3801d005200ec07486030c0234ec6f1847d10e221bc458887d014e571495681c71136177425f875d1b9e36c4276850703de07940a48c4b12e619aa01bc0e9123204fc6ee864d09a2151c0828003005e051401b846b10c21f2423c8c8b0aca325a0a2c02f0ae615b470e413f827e12ec26880031c2e00a471385431bfd04fe0748ddc827b010c0a29379072a036a082c0e91bba123464840e9805e000c01492210ad2385a001c02926923774014802f000615442a4891919f204fc7134003800621843e481048007180c302813d260203a42928523000618b4235848d0052246467c8c911b06)) (q (ReplayFast.packedGroup 6 0x1ed41f583a70f16050c0909163201214e490c41438242135c131864f1f2e205c3ab88c50b7a09d2090d08109ae3caa025c2df04ba132428d892b0c9e47d48fb81211fed00d602584d3006a0b141678677192a005c2e1814304be1bc4a788e850dc64afc0a241438cee325406f88a90cea0a9400b801d0f7a28240588143050e1bac2e580dd0a6a06f419587ab004e046c02e88990297539c13d94208097012c269408b83864972025c035058a22a433a8017028a02bc6c0804b00863a1406d81f506622d2c2e083f3263a0db4103404b806a05140578677192a005c2c0808b0f8a070c983862500964b3c6dc821b0a5a15c2045c581023e00d40a28017003a06fc1678677192a037c4548149117a1abc38c84e909da022c16485c90f160ec40f7814a81170a2c8ea404b8cee005c3e281c3260e14d446583ea806b037c4548675054a005c00e808b09a6012c14e8035002e134c025829d0cee0a12025c1450002006c025828f09a6022c33b818f0b961ef412f418f8002006c0c78677192a19d400b801d0d5e4b0c01081232596128c0b5824b00c201747f891d522ea3b840cb837b14dd092e29a8db90546395466b416b8cee32542e1404b8002006c04580df115219d41528017003a00d602586491fd6475483191d723b219ec01a87570825022e00b808b0036000414e84d28117005c0b58581023e007433a804b0c92092c0a481bf0cee325406f88a9028a134c45e868b0d0e02bc357871909da4b2c39a84e9172e022c14182c905173bfc83f91e90ab90a0e33b8017003a16b406a83310616141a045c677058e022c64e424b9152005c3e281c325ee4c1c01080011bee16b43ad8340809719dc64a8017003a18f412587c503864bdc98383a100420f1c0008df70095092e2c0811f002e19dc64a8149049618f433b8c950cea005c00e802d028a22f46fb92bf0d5e48cc3a283b30b5d092e00b8581023e052431e88a90cee19d400e800104ee051426992bf0e8a22f435783a11a0a092a0b5c677192a22a4145828f05320cc40c7816b0d7e023c12f418f8386008497b416b8cee0a2c14782c702d64b2c18e93f10e32063c044416b802e134c33b828b050614d433a82a3058e325402e814502d63e342e9884882d7005c00e86750c92134c33b88a905160a0c6dc82c70e324b0c2518e552842539c7f8854509a20cd40b58efe8533134c33b801705310a3e2698677002e0a3c14cc28301b90a3e26986770656050c12f428b89a6000433b8017050b37dc141c06104bd06d633b87990d5a1a7c0da4233802e007411981cf00e109ee00b801d0ea20a1c33d841284eb104c318867b0dca562c8b2426987461adc29488a724ee166c3f44253848a0cca027c0d5009d043633a8017003a1d1450485f280a70434029424987421362122ccb7263a1a2c0b086d0841b04641ff41cd89da137a016c677192a525416788a90cea005c00e818b04061c94ace84d30d5e00b43d78649263a0ccc0e6856529e21d340b983970726416a0e6ca0f0e9900b6a4a818b0d5e0b3cace87251152080c33b8c95041a07341638675002e00740168a0f0b064c7434583a1078e0dc2016c6af0cee3254016420da92a19dc2a3820d192a09140c586af0059091633b820d192a151ca4a80170316080c00f84d30d5e168c38e8418841b525420141cda92a0b1c45482fd039a0c242008202839b0bf400b840e836b172c3f8416b891a05ac8f3402181fe04f43578677192a006c1609065058e19d415281450ce2037c00b80af24ba108425684ab0e3219ec0da86251b7214d406c821b043e009c43292d70536008472a83c129ce50847f8852d1286104c32785470dd20e2c09b81cd199a176c77f40ff827a19c43578677192a19d400b871900d6187c106828f1caa008412980a7015e02dc21080ff078608da053c2c1058e508415280df29ce193c00d8ff12b1219dc83282450492073405342538766116c2ef853c814f539c3578677192a037c33a82a5002e007446d80a707f507360cb807d22ea07348bf420d8d5e04f433b8c95002e01ac33a82a31c7208348328253086654e2106c01700d619c433b8675248e4b3c92e84210c7a168c14d820d0851094e09e801700d619d41518339054a19c416082c72842539c327801b2b120bd2053c0a7024504f633b82c120ca0b1c12980df027a10ccace425381be0b041638017051e008409ec0170406497413a833313bd012e97e804a803704f400d867720ca11bcace413d827a19dc512413d80360b0491c813d1dba006c33b9065058e080c0c582752586005c7508268827b006c160867720ca0b1c09e846f0406094c13acd6900f34b0c03c425384060a9400b89ad13da062c201959d25860f84a739421063654dc41a413d858e19dc83282c10036094c04e8269002e04f4750425d9c9e3bbc2618f0084a70ccc19b825304ba4bf4134cecd22fe1234237917484bb005c00e809d0ce201bc34f8253299614cc17382e314660d42129d2730f6a49fa09ec46f00f1006e09e801700364de2124d1d3097647d2122d53d1ddd006e00d929f027b07ac0f0826903ea010c160867720ca19d400b801d048a1a8c09e8edd049213cc3e8827b075d0926021825d002e007435181f700c207d442186ef07aa450c5dd424583ee02bc2378144845f1c6418b85f48453) (q (ReplayFast.packedGroup 6 0xb400f82d113ca01e45af40ff88da22a400b8173274e0ec461a40a7810e1abc02580350cee325433a8017003a20dc09180a708a202c406e8203016203fc38c84e9045d03fe00b81c30bc20084255927d0001029e0438677006a029c2f58230814f021c00b86770096029c06e80610461029e04386750d5e005c00e8677192a048c01a88370da6140402580df0406140c37c81dd02822d5a043c04b006a19dc45480170b961ef43e280a7025604cc2b7818b0ade172c3e2801701ba179c07f8087015e2f5c168812100b904ce0b5812b802e19dc45480350096172c3de87c5014e04cc095846d003e16b2099c04b006a005c33f846f031504ae06f857d292a4d2446b40a781be1a5c05385670ac6062c9d388de814f11b42f985a3271203cc5a6404b806a19dc64a80a71f1a04ac34b812b0cee029c2e587c5192a3e340258173269200d445480170266052467285210c2d052600b8677269203fa099c5f30b4603fa095c677014e172c3e28c951f1a28bc0258173269200d44548675002e04ac2be801f0bfa23740a481fb03e210ac031849b1792017c6c9412b8cee029c2e587c5192a3e340258035002e04ac2e180af0de253c466a84af1a06179c20a8251088245ac1c891ac8257172c3e29349002e03fa090c3491b2503fe09583912711029e0259349006a19dc64a88a90cea005c00e86af024203fc0a886d90246057409984a914121ddc02e81af05a208a40534151806a012c07f81210d5e05cc9a48677192a22a41528017003a15f400f815f0ea202c415f8051003236e41db832b0c220dc40d181512b124644453919682bf00d402580ff0242057c0b9d349002e006c14e800082bf4d2401a80170afa057c0e1802100be00020afc10d10cd057601a804b01fe048435793490cee32544548675002e0074324813302be0cc4346835d08810546380904c826700740f381f103ee185c06a80cd0d120b9c39a805f06160b442c3853f0796073c0a840ff82421abc9a48677192a22a433a82a5002e00741d9864902ba03fc0f381f103ee185c06a80cd0d120b9c39a805d00be0c2c16885870a7e0f2c1d381cf09e21184a1086e9026608c4ac482d907f503fe33b8c950d5e04840ae8017003a19d41d98649269222a40af868d0e8a17e40e1805f01fe0b420afc0170a6a45c434482eb05ce328c39a82d100ba0a8c38b865704a20c4a0aec3b30cee19d400b801d141202c408d91710ef615942e141218d5e4d2433b8c951152005c10780af05a201ac01081c309da04842d18e590c160ecc30b829b1b7233940d28544824322a416880af0b4e1cd400b8805269219d40908331263a1b643d783a10712050e00f8bba8243070c00b806b003a07ec195829b064a17e40b985f4809700d433b8c95115219d400b801d06660cdc025812124a611b41fa85630012002c0068143263a1a2c92e8b4b0b52169c61685e502ae1abc2768d05049a12820abc337066628bc26e825282870c140909253001a11bc454803508da158c19b867707ea012c20d833305a6325400b85010d5e09240a183ab0bce10d43c58bc31a620b7c0ee83230c3622d44278bbf26e62eba0a1c54711520cdc20d80350b6a19dc64a8017003a1d4405881e90df21e2c0af8bc317821ee411f8ea1154203040c98f2b06b63e42090c203002e007433a88a906662d2c3a280350c161a2c98e81210cee32540c586af0f5e1b64682801f06e25672090c04b11520cdc19980350cee19d400b801b0f5a07e400082030b8202e46c08639081204846728245039a28ba090c24d08b9012e0e188a9066649740e980350cee1f142e5861f038622a4199925d066e325433a8017003a17b42f5844106ba0b8c1758a031a0a4bf42c394951eb100d633b8c95115219d41528017003a00d4a4a9253269211bc236800d0242050c199833702ae1f140e192f7260e189492e821b02ba012a0abc0352692048433b801702ae1abc0c84157806a4d24236925300120034090949511520b440a183370666002c33b8c95002e00742e582490e32063c0de8225044e101c0ab81b9088206fc1ab8569069207520abc227044a19dc33a81c5169601843108231013a238493f852f02ad06f601a846d24a60024090949511520b44237814326920ccc0068677192a09240c785cb0e320cdc33a82a5002e007448481ff1696012e0de81bf0ad2012a0dec6770cea005c00e8231088223841ae82eb0b61063e33b85cb0e32325433a8017003a086c10f824d121201845a5823109fe238404e83b324fe055e14982a2828700d4090934901be19dc09791952326135c7ae4121806a494c005846f2692525406f8017058a04840a186af031e4c1c54a89df018214dc78a81570e99063e00b87192792037c5ab89df16421f0c54085b904b62d520a1c0df002e235a090c2c5006a4d2400b8121279205ec10f88d90e32287425b4121806a4d24454833724a6002c1998de508de525400b81210286245c3da878b0f6627d20a1c035269222a419b9253004e002c236846f01be19d4152857b242a063c13d907e824300d49a488a9066e494c00583331bca009c236846f01be050c2bd88a90cea0a9400b801d0242063c143827b0d1613220c7c677046253c42a084af0609050e01a934911520cdc199846d0a8e494c013846f0cee037c33a82a5122e) (ReplayFast.packedGroup 6 0x6c00282c5059e0f3c01a85b50cee325433a801d004a494c2368563001615bc01783050d5e1c649e4806105e628b45ab81dd120e1fda030c0df005a01645408b29148e2c9c03e8007042901664f688210dfa49cc4f3402f8cee037c2da8c9511520a9400b84010b4e360401686f90e6a1abc3fb82171f16436c9008ffd1ad2026c83a8ce10db6031a016c0df0912037c5408b29143e2c9a012c003000a0b141678035115219d41528017003a00940c540298032000c00282c5059e00d445486770cea0a9400b801d0f8a17b42e5846d004b080c20080210059006603080030036001416780350cee325406f801713c22d9c00c87c50bda11b45af84a501d900665b283cf16c6144c527878504b1000e00d8005058a0b3c1e780350cee325406f80172692000c06e80610032002c012805d27923604321801701ba4d2433b87c50bda2d7c2f1860c804b00d4002801b0006005c9d3934911520094167942106263fc41ce874c804b00141e78003002e0374030844d01be19dc2398bb303861fdc0ee8d3116ae03cc24b8217005e1b6c3a64019802e0374030844d05ba16d406f867701b6155c39d817d00ba00645d994a30b16070c9398b57104200a419e85368033017400b80dd00c24d2433b8c9509ea364c38c889b0d5e178c3074003a692006c00282c5059e00d433b8c9501be22a400b801d000601840f381fb03e203540668059010a00941f589731b2a0704a51801928420c0c3d5805c810b005409482912842017202cc0cd01aa22a430b81f103f6079c0309349059e19dc64a80df054a005c00e8085002a04a4148805d1fe20c4ca738d93073a520c357881500b2233c9db94e50e6a19ec31e9275061614fc07d889b094a0fea042c2cf01aa07ec066806126920b141e780df115219dc00b801d004a0fac4b98d950382528c00c83cd0606138437c8a2f0f5614041d481c300ef0774025401986d60dbc26d83e306260ec42ac4003802e22a40018c8f01b2009c6dc85352692006c00282c5006a19dc64a8675002e007400c807700ba09fc3d5864907d607041818711051a1b341404077859e19dc64a8675002e007403b85fb0bfa1d143e281c30e6a121411185ff062501de4548331059e19dc64a8675002e007403b86af04621ebc2be864905d61a24128873506261624a5140778b96364c42487c504421a5caba40199152323c00d8005058a0b3c1e780350cee325406f8675054a005c00e87bd14120afc7c680510032028c2d086f90a02170c3d585eb0bca017438c81c50296528c2788377047224cc025cbc327ee2f02001c0170a6a4d2400d8005058a0b3c01a8677192a037c4548675054a007419591db00ee01746c9942129ce3fc4357864f0416205446780030ea2282402887770d26168433d878b0c920ecc3d7814280074d244548005059e0b148ed805d2842006c7f88d930d5e005c6dc80350cee325406f8675054a00742208231145a012c111878b0dd2000c697838a80f32e0c5e78bc70a562f2a03bcbb32946070c03b85fd0442053c1094077a94619dc64a8017003a0afc7c688990ec1015e0e1870e80074d2445488010176006c00282cf079e00d42da8677192a037c33a82a51b265084a7386af04ca205c4628ff100961ba41fd85bd0d1e000a025c017003a151c00f85b70bf60ecc3a2811a8007099440881311036093c1c58137199a07241fd87550d7221cc466844903b605fc02580031015012e22a84572379006e01a8017104e11bc00282c5059e00d433b8c95115219d400b801d00360ccc19b87ad03f2012c357823304061a2c5a585c10b521d1431c827107d5012e1998a2f1cce3e345d28cad05d2182c9e48244803711bc00d86af0315006e2378005058a0b3c01a8677115219d41528017003a172c00d840123b6008406f802d13c22a04591402da842539c09081de80431e7444c84e9001200540c68719016e187c14a401b88de080a002c0350cee325400b804b010e1abc00283b3003615ac33f81630405006e33b8c95010e1abc00283b3009600d4454801b08da0084016820301420b44305885929ea060438b813d2596005421840218d5e19dc64a88a9002e4e9c06e85e300c204342a988de8037005c00e86750cee325404386af000a0ecc3248501009600d406f88a90ac6006c2b1856500ae56743928a0f004209e202bc01701764e9c12b89df025e29245988bc3042a2cea010d59d0e4a080c50785030e2e0e9200dc6af002e070c958802101ba00b40004005814e012c06f88a9054a005c03c8057000a080ca4a925308de006c0038107135a215404281970351015e9a481730af9001603c8547014e021c3578501009600d433b8c9501be22a41528017000a00b42be8e3f24a6002c2d387350df2006c0038107122a26b44f689e110aa01dc0428197032a46449fb8057011627aa042c0df20163f74443861c80af065c09c919521a21b24434401b9f2e3cac7c88ce711b63c52002c087009600d406f88a9054a006c237800108022004ace8085000a3dd47958f3514fe3df46b5846907590016002881100ae0d8a002c005103a03fc85d89c923d503fe26a90d706ce42b203cc0a7010e012c01a80df11520a9423680ff040601e400d84010b5a126442381ed024321a426a881121ae19748564079915211b410180df002e)))) (q (q (ReplayFast.packedGroup 6 0xde27f8f0b0c8d00d600b801d0f3e0d74067402f8aee0ecc241402d800615541ea8159161e13ec56840298f72044a010c0171d09006600b80211d0a1ab400b8021053a1f049a4800300321cb40148673003a169421281f703d60784a318037045613c424a823704da0c442718f8702f228e4285857707aa055475b4029803a1c2401480370a6900863398021002e00b4a328517124d00b63398021002e007427287190cee13c49a4802d00321cb425c865b0b0215f43a28f87027d00663e08001003201bc3cf84bc8043008400192210ce6005c6dc801501d20b743e084ef0052121c00c81890d020f9c082801b0661008691087c1002e007401080030ce61ab45d981170d02217ca5180290e6a070c24785a50e8a10642f980c907aa1e2c57683d70541008691080170f8201b4034806500de14d4226853f0012000498384e50cee0f9c0cc8020805b00ec78640298f3e1c2c2ca402583360be2010c70d002e00741af86730006403c5b98487002a123a00dc017003a19cc3e0867d0e8a1c342d280030d1210344d283b324e62dcc04e85788033000c3e080010e62113c2df4007866e105a002c7350e8a1422001c003000a44e489b84d109ae445c9a48f4c800b001400385df0032001400191390806070c7a684c324a60df48934019800a000c9a480bd03864b3a003c005000622a433b8675054a005c00e846d0bb202f420181c300424b3c10788050bc226bc228878e800b000c45486770cea0a9400b801d000a4d240da85d9017a445c89c90330d5e1c6401c84d109d244dc02f8805135e1e3c36c8123263a19ec27c8413099a1d442a38450800b000c45482a522723d3481984030986135c019886908de11b48939137102220647e1854706a615bc44787eb226609a489d4003800a0b140038585000622a401283370666006401a86770cea005c00e801b0d162d2c30580b929820c043a2815707ea062a00dc00708e6000c4548025066e106c19980290032006c01a85b50cee19d4016802f08ca494c236856f00121214a5181c3060a1e2c2808bc3092621dc43d92c71176184c0fe8aa7290206ac3c38bb4805f000c101402d800a0b1400385850006009410188a924a611b4004800b001a528c419957b09b1001e00188a9004a0ccc00282c5000e0ce401681190b82080c929800b001a0bec31e84d8805b000c4548025066e00a400282cf006a19dc016877704620fd46c9402d8092000c45480250666006400d8005058a0f3c01a8677192a005c00e802f0f7a0afc7c680510df214042e0820308da17ac093802c8093000c4548025066600d430582030ac611b2017c00311520094199801b000a0b141e78677192a19d400b801d005e4c7492e85c110d6070c51685cb0df214043c58076805f000c4548025066e006401a802f0f8a0eaa017c0070672000c4548025066e0ccc002820324a6002c6f28677192a005c00e802f05d61902017c0031152009419b80190881001e00188a9004a0cdc19980190036001416283cf006a19dc64a8017003a049c00387bd14120afc7c680510eee168437c85010b82080c23685eb005b1e2c0254007800622a401283330032001416280350cee325433a8017003a001c0e193c90bf21d1407b802d0d1616a40b083eb04e20c0c3578ff8805b080c27f82270339001e00188a9004a0ccc92e820308da0a944548005059e000c012833324ba080c9298017003638fc16280350cee325406f85630ade00bc13f802d000e041c4f8402f9152000c012833324ba080c929800d001619dc01a801900aa005c024802f1876177c11b8a030389015600b824d0c3e1f142e54049800622a40128333066e006426e4025803222a400282cf0036000c71f82c501be0a9400b802506721614156802d9e563cd47ca8e4f1efa193c02a8208804b00b401a801b0006006401280490bd6177c33b87c50b9614040e180df152a3254454801700b203042488f2b1e2a3e0c7cb83a3167901664f789d913d214ac4f1402d804a000c016802f8e320c12016c0170052037c079802500322a540018005058a0b3c1e780350b6a19dc64a8675003a4f24101830524a611b42b1856f0d5e01841878a2d0df22d5c9e987f6804b00a40018005058a0b3c1e780350b6a19dc00b840123b600b40e1802524a611b42b1856f00c100b600282c5080200d401785a3000a0b148ed802900060b3c1e780350b6a037c33b80170092177c38c802d1ad20162024c02908da0092017c0290956002c9298024805300640018005058a22a4017867700521f142e5850103860064001803501be005c03e8a9513c201245ae820301ce119423683f70bbe2d8203ec67700521f140e18005058a006400180350b6a32544548675002e0074199833708360174171827f0f5616140bd81270c9206b4071822707660e841c18303089606145568633026a05d445787fb2902286c50b8ee9140900a600282c50032000c454802f060a00a438c402f81be005c0178049080229fc8ed8b22805f0ccc92e8029a792017200cc003115200641998005058a0cdc21a85c1006a00a42f681d28053000c4548019066600141628337086a170400d83cf006a19dc64a801703ba080c182925307ea140435787190016003412493c91bca1e2c39a86f90095006600b801901be00a407981c70006) (q (ReplayFast.packedGroup 6 0xf7cae180150d5e1a8400d8003007a38e41ef91890f2a005c960942b007e460c9a2925d17ae4ce4154847a807f12d48ca403d8006026400a86af0036005c6b480751eba4654019c4cf231100563508003002a00fc00d89210e7d005600186a1002a00cc01e80928067000c0708015009a005400b803301fa075c2378000806700cc0bd404d802e4b5c1998331043e08b40a340498006026200ac0030132005400d80030e7d005600a800300361a8400b801d292a4b049a4932d006a03848be8c370cf20ccc1a793c9018a0f1c331825505c6089c116925d0b2e0f64024808f094a20dc2b48d548093068c5e18ae915de28ec57581a11399005600186a10092013438a800d002a3cfc9298000809b000c350801709890126001801b0d42005c00e917d00660d3c116814c8067000c996801b8d42005c00e87c1000619cc6d18019003600cc1fe804d0e1a19f41af89990d124b5c8ed83c90dce024419980e0806719cc00b801d0d42196c3a2872906be1cb425c801b0a8e368c00c80030f821c6c024802504de069c1a382d51e864444815804f00661f7c16990e723b60e84636404f85aa3d0c888902b217a00cc3ef840d21cd012600b801d0d42196c394835f0972006c6d1801900061f040248d250d122694220833704e64b743d740498d42196c00d8da328ca012434492cb113501263398017003a1a8432d874504fe368c3e081250675006e027800307ce1a8400b801d009e1ca41af84b91b46006400180990036009413781a7068e0b5451c8ea88037013c1d38673002e0074350865b0e8a1ca41af872d097209fc6d1801900061f0402882e500361a24206804904c226941a185550d66015404b81e3260e0d6202ac00308da026400f83e3180a0c4c3748ff108820c9c90f81c71aae4b8a028c003009e19cc00b801d0d42196c6d1801925ae4b2c19980f5096209cc101404f8f821a8400b801d009a1c34108867d13321b0437a404d8ce6000c35080170696147c0118be905ce2272025c0e5022a4bc49df40398006035a012c0170072012c01280392659009601c917d27ca00943de8793014a46a43a18d0480970fa44614039804a1ef49f28793014a02c43398a010422117c63e8d0119020bbc21e4025a7ca1e4c05280390096072c0268099004901363e0867d01321d2c1a3843f0626006c18e404b814a026407092ed00721f043c980df0ce6196c394872d0e960d1c21f8a39165e3b6c73f838d07463af40388e60804b1f04339836506960d74344802480770af483a40398132153a01bc7270a06048a01ac00326920cdc070402f80060f7c00183cf002e227401b87c1005e000c04c83cf006a00043338017003a02c428e870d007619f43a28039052e012c17281b3081a013c06a827d064e0d82025c7c10cfa1c34333800324ae0f2473380190666525c24740398e1a199c001829f0166019c01c403b806e0f3c0018099006a000433386a10d3e1a6c4fb812d001202d4441874f066100de0018099079e00d40008017003a02c410e821f006e147413e803913021b1430440398e1a1f043338003002e007433e87451cce103400c833324ae173201bc003079e230a017c02f006e0f3c3e08003013200d40008667002e007419f94ed0e1a0a7c35081170e6100de1e78003013200d4000816f02da0cfc38687c10cce000c00b801d01c20ff40cc8527036d00d61e7802f0f8200d433980030132005c00e80e1269224842369253066e0ff4006804d086a359a01ac02f0ce61f040018099079e00d435680370e1a4d2407087310a3e09cc19940378006080479f40358006005c1e7889d005e4d2433987c10006368c358829f0d360024009888323bd00be00183de805b446c43691128033000c01680190f82005c00e867326921ab43408035006e196c394872d0e961d1421380390e3213d42a584ff276e087c11683311ee6051c1ed802f0c2e36e201cd3490d0200dc3968017003a19cc356865b0e8a1d2c25c8729006a151c01682fd00321c6c28094650a2e36e40188e8507b6123c2c08f730b6a09fc01d878b00f200e201dd4211fe21ba44a583fa80732a8c54d8aa527a22a7a01bc0350d021ab49a48673005a1f0400b801d07fa00dc44d80950a6a00049b384bd040a0b9c3a59516806f005c00e80350ce61f041fe863d0d5a4d2400c8039021100d634086ad269219cc0168017003a00d404a803b0002196c39484b90e961d141f387c1006e02b40244037806e0cc2024d3b7081a086201dc017006a145c04a86ad0ce600743409349005a00643e0804b26ce3cfc1028e3918ce11d401d832b0091012e03594630a6901263568673002e007408b87c10e1a19f472a835f0e621d142aa83b5003e0f8c18983f8807719cc3e08017003a0cc4282835f0b4a00de2208617260d00d6356867300321f0400b801d0e3213d401a8037000a1c1c01c89c2806b006435687192692026427a86730f82005c00e80010cb61ca425c8745000a17cc0a2402d80321f0400b801d089a0b74968803b0d5a19cc9a4885f06ca1d144bb871901c21e7c01a842709ea00dc39684ff01b608b40218f7307b617cc016403b8d5a005c06e94650fa2227491087c1260e1da496882dd0032178c31186730cb61ca4396803507ba123c2d68100807300dc281868709da4c7438692570bed) (ReplayFast.packedGroup 6 0x2692029c0290086000c1e9841c809b18ec7d54043805200e402180c3066d010e02681f7002e010c2128029065d01369018041807e16d40018017009a00ec232807309a202bc02990790082011404f808880a7000c026803b09a216d4029403f8072030c19b8029805200fc232806480a744b40019209009a0ad40248ef6807f000c01d80a5005300a402a803f00523ff42328017100a4e2201fc03f0052014c02ac0a71ff900fe83a8039065a030a014c049240a054c01c801700aa0cb40fd912d1cce28bc29a9075005201f401f803b01460ad423293d5050232fc208403f82a600e4196801703f614d4014807d05fa4d248e68e151ad600246c988490cca12140e1848a8053000c014801529724d9c031803e80ab030c83a8ef50c9e3e2c26a803b0186487c01c82fd04ce205441d912d020e0c6a029c00308ca01247c5805309aa3092029c0cf0caa11940248f8b1c9a135402a81d900a6241202ac0c3019201d46568054819f030c36b40c9811e0052061cd4b0182030c7c58041124213548e640c7902628f2061c003073503060428014817701f405cc015016f000c98f839a816b4a8400988170c620da201cc0030071024e017803280bb024c001803d00b9024e02e801b0006024a009c3210eb2004a059cfe91cb23ffa055c5b30955014675b80511d55029e23791cc813b027401a40a5809a480a01dd1cd18d244b447e803a814744b415a80df054a02fc4858e6900fa4c2477c83a7076a23241448ebe814341ec77c82b7231d027e01780d8813b0804286899881370cdc043403f902623c451d40319f8a13447e040138c9e09aa008c0170a6a00a2007c0170a690026004800f011d00260078017003a1ef43588a2f0d361a7400887311cce0022008c011007d003e04d8061001e4d2405880170006004c01880008027003c00a80b10006005c2f7400f8136003c001809d002a027c050866726d64d9c070801306010286003809d0006042204fc00311e9027600183f101371ab400b801d0f7a000c108801b0972026404bd309000e0002023c017008d024e0778032805b1854315802c81230cc4043408f80fe018203ac003183601d2045c017003a1ca41af40878006009485f8017048e111c36f40858036018203ec72d00c101bea00943880ab44b41998024809b009c05880270b6a0154715804c80ab2c2c2e78b07004e0154a32807c80ab51941ef40279512009c2ed8b0a804f015458385c70b6a2a242eb85c5160a2c044e78afd0652009c51e8b03021e2bfc28b806e80fb0fc401940558b6a174454789b70e8228d40818b091262005c94a86ab05862704369808f150e144c37c83e100aa526203cc3df0065016602c807780320fc202cc003002e111c03b8da100b202a40578c3d1ce9016602c804303d607840fa82ff1b4207dc9e7844700ee0f9c06d80cd12e608dc2308e7480ef010c35d805903ea000c1f883e70e5a44b4012874712160f949039075073e46b202cc00303d6010c279817700b2288c1f84075800608ea039c4b30479016600b805880e307cc7d8406f8e821a7c9fc9295094600741c0828680db10fc058843c80d70ce49b3402980520002034c6850d12196a002c4eb0009019e350869d0d3e0474450406581a622f2030c00307e10166350869f2a4900ae1c7802a80ab4c9c2cf405189a23ae201cc025225900d6332803e8067465401a80331d9a52548ba80331d9a5674268820f232500d601984631d9900ce01a9175006601cc00b8003000200548ca936709a201ac8c940339eba4654019959c806b00d49a48f5c806b4654019c007006500a600a9366804f177c075400f8c6a00fa004c255007d001e00786af0d5a000c0039253001a002c0048921292a11bc9a48015006a03849b38333018a37944b4867d041a0cfc0d1841d0619003e3568003000e494c0058921292a4d2401c8015006a0fbc0704007801e001c1188003002e11b44909253292a11bc9a48027066e0b5402a4027801e00fc35782550006198c8329253001a002c49093490156009c1998de504320fa2013c00f007e1abc12a9253001a02ac00180170cca4194013800b124252542379349004a40fc1848a391cf23ae472d8e451d763a447568ea51d3e0ef4178400f88da151c9298027001e0034490949508de4d2438d872d0e521cbc02880170ce6000c00d86ad145a00941b2830f06120154055802900b6239202ac02503a206ec2b188e502cd0146929800b12424d2419b833300a21ab432d405180363792014ce791d761f7c7524007a4a6003c00480070cca13bca51809f007d001e490846f269200a441b872d007e1984331808f000d00a6929800f001624849a48051097200fc00b90650c6a198c1c080290f7e1cd402c863700a90166180834507e10156001846d24a6002c007805109724d24490803f0cc6005c832838100521efc39a885d207e0c2431a874306e6003405585eb292a0fb40128a390c4e03c46318167043a116a014d253001600fc31a84af01622484a4a93490e32000c78584ff06020bdc07180250612056456a80c313962b4c0148ace80a311b40d884e4809f0f4c83d8fab20f241642299072809b2c6c58e85d51631011e1bf855e807f000c33c403d80360fc200ac0150d5e000c00d803d007e011c1ef95c2807f000c00a86af0036))) (q (ReplayFast.packedGroup 5 0xa402487c10046009a014c6730a3e02ec19940278cfa025a004c00903f6009c9f4801900c1009e0308021803219cc73380288013000c9a48009005601dc04c8d9300b9002603e80270042003c9a48bb32946002402b402ba692101417e832d00420264013807d01a2176405e8659135d009e04c8021080a0cb417e8041001e00b4013802b009640cc03e803b055600f40188fc6807b001c89684cb10ad00ee7478eb880634504864912b212a01ac41f402ba06600ec153807d027600c4015403ba26e134489c4031807604ec02d4027804e44dc016d34900fa00842c0811f007a0132015c41b005a03e4028802b2282446c7e3903710f222643fa402b914600fc0158030807f4474268913e805700fc88c90ed00562264158403f804e134448090e91e7e0e9c01f4017802e227a002c793000900de3c9803680a71e4c4d2404f8f2612e2026c0170195012e00b934480871e4c3a24041802e45c201fc6b911fe233201dc6950e660e8c03840298006060c01440398006005c009803b012a145c02e8afd140e2994601803900f6039c08a87e3104a00fc02080071d723aac26a84bb1c8a012c7578b93259e491c2538d8080830f3c0018afd00ba09dc15d403f802e281c02e800315fa299403d8095088900ee01f802f007500fe532803b002e281c01c8c0b00062bf402e807b0162303c3db929d180e00fc08a87e51176186412185bb27de301201fc05d002e281c01c800315fa01ec01f8c0d01ca006c5c9403fa93222ec3f2806e8077005c5568a0700062bf402e8a6500f604445328aad002e281c0018afd0fc60d340cf8bb68073090453240299cea1c64009c0490076004c02180290072000c00b8337017e242c04285ee8077000c02a40138086000c01f8681002601f40b880bf002a08d2009c039000600fc34080d50082005c02680132416079c0f8808d0086000c0508443010a0c1a009c043007600e40018053007e1a0401483d305fa013416b88190fd6071c0208017009e004c7f291af02ca21e4040805f1da9013e021803b0072000c029803f0d0200a41e982fd009a0b5c40c87eb038e010400b92092002059443c808100be3bda009c043007600e40018053007e1a0401483d305fa013416b8817118a11948e78ab3019a01040098759016a19ec1cc855b01663fea026c0390006014c01f868100520f4c021803b08ca473c5598083038e010483b907b20f241647d5804f009a079c3ac84bb02d22f5483690450bce40b48e84053807e00bc020800303ee01648c540438086000c029807d0132031a022c0450d75014e060912d0006014c02ac6810185007600b801d00d2) (q (ReplayFast.packedGroup 4 0xc00a801f000201d49848c1b0a02001c4d780388003001400880490d3e000c0008921000e004c00584fd043e523c06280468017199401a802301390016030808f000e1abc00884e90a2e01f4024869f001e0024001800d0116013c32d86730e52006c4d794df0d0e014c00280430d96002c35d809b06661d9441785608023000c00b804901c2497400880090665005e92e801100120ccc001809b002e0fc403381a6802f0024199802100da026a008c003017202ac008800b095a1d2445081e48023000c441400f85fa004485f800e80230024184800f05fa000c92e9303004a0fc2007c049002d0026024800900320042004c00f00120072010c00307e20f9c04595bf030d0076008801d0042003a00ec00f00060fc43e286290436003c02280031b46021c04886b1191e0074a578abb118d0046030800f8006003c019802f0021005e001815a801f000c00f8093002e02b405492d7001e000c9b38531016e19bc0628a3c804b1a7c0454005800a1082011c72b006d007e00f800d00f1007e1f8800d8036009403f80190d5a00a43e080230cb6009c199827310521aec006802b085e14b400f804c8057009403f80230032009c356872906661aec006848f02160f9a013c07f0d5a0094011808b0cb64edc00594df0032347a011c0190d5a) (ReplayFast.packedGroup 0 0x80090406000400480070609000600280110092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35811 : (runProg 6 (evenMask 217) (s35811,get4 s35811 0) p35811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h76 h88 h90 h96 h100 h102 h108 h114 h116 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35811 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,(R Z7156 u118 118),(R u1 Z4 1)⟩,⟨Z720,Z4836,(R (R Z7818 u44 44) u108 108),Z720⟩,⟨Z1478,(R Z5667 u100 100),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6612 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z161,Z3672,(R (R (R Z7285 u44 44) u108 108) u118 118),Z161⟩,⟨Z934,(R Z5043 u76 76),Z934,Z934⟩,⟨(R Z1812 u100 100),Z5988,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),Z6754,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z353,Z3881,(R (R Z7510 u88 88) u118 118),Z353⟩,⟨Z1078,(R (R Z5261 u32 32) u96 96),Z1078,Z1078⟩,⟨Z2030,(R Z6164 u118 118),Z2030,Z2030⟩,⟨(R u63 Z3035 63),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4526 u32 32) u96 96),Z7660,(R u15 Z519 15)⟩,⟨Z1291,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1291,Z1291⟩,⟨(R Z2188 u108 108),(R (R Z6430 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3229 u118 118),Z7009,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,Z7195,(R u65 Z31 65)⟩,⟨(R u79 Z745 79),Z4877,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1507,(R (R Z5738 u32 32) u96 96),Z1507,Z1507⟩,⟨(R Z2501 u108 108),Z6670,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u1 Z207 1),Z3719,(R Z7341 u118 118),(R u1 Z207 1)⟩,⟨Z967,(R (R (R Z5104 u32 32) u90 90) u96 96),Z967,Z967⟩,⟨Z1897,Z6034,Z1897,Z1897⟩,⟨(R u127 (R u120 Z2841 120) 127),(R (R Z6788 u44 44) u108 108),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨Z392,Z4030,(R Z7535 u88 88),Z392⟩,⟨Z1094,(R (R Z5316 u32 32) u96 96),Z1094,Z1094⟩,⟨Z2084,Z6210,Z2084,Z2084⟩,⟨(R (R Z3095 u44 44) u52 52),Z6905,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R Z590 u44 44),Z4654,Z7693,(R Z590 u44 44)⟩,⟨Z1307,(R (R Z5463 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2319,(R (R Z6475 u44 44) u108 108),Z2319,Z2319⟩,⟨(R u127 Z3254 127),Z7040,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3555,Z7218,(R u65 Z65 65)⟩,⟨(R u15 Z763 15),(R Z4931 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5772 u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2536 113),Z6714,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3764,(R Z7402 u88 88),(R u38 Z262 38)⟩,⟨(R u116 Z1000 116),(R Z5152 u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u38 Z1933 38),(R (R Z6083 u44 44) u108 108),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2943 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4162,(R (R Z7566 u88 88) u118 118),(R u65 Z437 65)⟩,⟨Z1155,(R Z5342 u100 100),Z1155,Z1155⟩,⟨Z2133,(R (R Z6276 u44 44) u108 108),Z2133,Z2133⟩,⟨(R u127 Z3153 127),(R Z6947 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4751,Z7741,(R u79 Z659 79)⟩,⟨Z1382,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1382,Z1382⟩,⟨Z2355,Z6519,Z2355,Z2355⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7085 u88 88),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,Z7249,(R u65 Z116 65)⟩,⟨Z875,(R (R Z4981 u76 76) u100 100),Z875,Z875⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5864,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6737,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R Z299 u102 102),Z3854,(R (R (R Z7481 u44 44) u108 108) u118 118),(R Z299 u102 102)⟩,⟨Z1048,Z5215,Z1048,Z1048⟩,⟨Z1989,Z6126,Z1989,Z1989⟩,⟨Z2984,(R (R Z6843 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨Z478,Z4312,(R (R Z7623 u44 44) u108 108),Z478⟩,⟨Z1236,(R Z5377 u100 100),Z1236,Z1236⟩,⟨(R Z2162 u44 44),(R Z6358 u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3199,(R Z6980 u118 118),Z3199,Z3199⟩⟩,⟨⟨Z702,(R Z4789 u100 100),Z7772,Z702⟩,⟨Z1410,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1410,Z1410⟩,⟨Z2377,Z6554,Z2377,Z2377⟩,⟨Z3393,Z7120,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R (R (R Z7165 u44 44) u108 108) u118 118),(R u65 Z19 65)⟩,⟨(R u15 Z726 15),(R (R Z4851 u32 32) u96 96),(R Z7828 u118 118),(R u15 Z726 15)⟩,⟨Z1482,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6624 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨Z173,Z3683,(R Z7307 u88 88),Z173⟩,⟨Z939,(R (R Z5062 u32 32) u96 96),Z939,Z939⟩,⟨Z1817,Z6006,Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R (R Z6759 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z366,(R Z3974 u76 76),(R Z7515 u88 88),Z366⟩,⟨Z1082,(R (R Z5266 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2035,(R Z6178 u88 88),Z2035,Z2035⟩,⟨(R u127 Z3049 127),Z6884,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4534 u32 32) u96 96),(R (R Z7668 u44 44) u108 108),(R u79 Z551 79)⟩,⟨Z1295,Z5431,Z1295,Z1295⟩,⟨Z2229,(R Z6442 u118 118),Z2229,Z2229⟩,⟨(R u63 Z3235 63),Z7015,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3519,(R Z7203 u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z749 79),Z4885,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1517,(R (R Z5743 u32 32) u96 96),Z1517,Z1517⟩,⟨(R Z2505 u108 108),(R (R Z6676 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3737,Z7355,(R u65 Z221 65)⟩,⟨Z972,(R (R Z5116 u32 32) u96 96),Z972,Z972⟩,⟨(R Z1918 u102 102),Z6052,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2850 127),(R Z6795 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z401,(R Z4052 u76 76),(R Z7542 u88 88),Z401⟩,⟨Z1108,Z5325,Z1108,Z1108⟩,⟨Z2108,(R (R Z6216 u44 44) u108 108),Z2108,Z2108⟩,⟨(R u116 Z3106 116),Z6910,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4733 u76 76),Z7708,(R u15 Z620 15)⟩,⟨Z1343,Z5492,Z1343,Z1343⟩,⟨Z2330,(R Z6488 u118 118),Z2330,Z2330⟩,⟨(R u127 Z3258 127),Z7044,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,Z7226,(R u65 Z69 65)⟩,⟨(R u79 Z788 79),(R (R Z4938 u76 76) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5779 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6719,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩⟩,⟨⟨Z275,Z3774,(R (R Z7409 u88 88) u118 118),Z275⟩,⟨Z1010,Z5179,Z1010,Z1010⟩,⟨(R u38 Z1937 38),Z6098,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2953 113),Z6821,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4210 u32 32) u96 96),(R (R Z7583 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R Z1176 u88 88),(R (R Z5352 u32 32) u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2141,Z6304,Z2141,Z2141⟩,⟨(R u127 Z3164 127),(R Z6951 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z676,Z4766,(R Z7746 u118 118),Z676⟩,⟨Z1390,(R (R Z5544 u90 90) u100 100),Z1390,Z1390⟩,⟨(R u38 Z2359 38),Z6534,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3318,(R Z7094 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R (R Z7260 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z888,(R (R (R Z5005 u32 32) u76 76) u96 96),Z888,Z888⟩,⟨(R u38 Z1725 38),(R (R Z5935 u44 44) u108 108),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2632 113),Z6741,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3861,(R Z7491 u88 88),(R u15 Z317 15)⟩,⟨Z1057,(R (R Z5225 u90 90) u100 100),Z1057,Z1057⟩,⟨Z2004,Z6134,Z2004,Z2004⟩,⟨Z2994,(R (R Z6851 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨Z484,(R (R (R Z4377 u32 32) u90 90) u96 96),Z7635,Z484⟩,⟨Z1260,Z5391,Z1260,Z1260⟩,⟨Z2170,(R Z6378 u88 88),Z2170,Z2170⟩,⟨Z3203,Z6984,Z3203,Z3203⟩⟩,⟨⟨Z707,Z4794,(R (R Z7787 u44 44) u108 108),Z707⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5604 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2384,(R Z6564 u118 118),Z2384,Z2384⟩,⟨Z3417,Z7130,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R Z7174 u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z731 15),(R (R Z4855 u32 32) u96 96),(R (R (R Z7835 u44 44) u108 108) u118 118),(R u15 Z731 15)⟩,⟨Z1494,(R (R Z5725 u32 32) u96 96),Z1494,Z1494⟩,⟨Z2454,(R (R Z6636 u44 44) u108 108),Z2454,Z2454⟩⟩,⟨⟨(R Z190 u100 100),Z3699,(R (R (R Z7315 u44 44) u88 88) u108 108),(R Z190 u100 100)⟩,⟨Z949,Z5069,Z949,Z949⟩,⟨Z1831,(R (R Z6011 u44 44) u108 108),Z1831,Z1831⟩,⟨(R u38 Z2773 38),(R Z6765 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z376,Z3982,(R Z7521 u88 88),Z376⟩,⟨Z1086,(R Z5273 u100 100),Z1086,Z1086⟩,⟨(R u38 Z2043 38),Z6190,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3057 127),Z6891,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4539 u32 32) u96 96),(R (R Z7673 u44 44) u108 108),(R Z562 u76 76)⟩,⟨Z1299,Z5447,Z1299,Z1299⟩,⟨(R Z2236 u108 108),Z6450,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3242 63),(R (R Z7022 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,(R Z7208 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z753 79),Z4890,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1525,(R (R Z5749 u32 32) u96 96),Z1525,Z1525⟩,⟨(R u49 Z2518 49),(R (R Z6686 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3746,(R (R Z7378 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z978,(R (R Z5141 u32 32) u96 96),Z978,Z978⟩,⟨Z1923,Z6060,Z1923,Z1923⟩,⟨(R u120 (R (R Z2909 u88 88) u118 118) 120),(R Z6799 u88 88),(R u120 (R (R Z2909 u88 88) u118 118) 120),(R u120 (R (R Z2909 u88 88) u118 118) 120)⟩⟩,⟨⟨(R Z405 u88 88),Z4122,(R (R Z7550 u88 88) u118 118),(R Z405 u88 88)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5330 u90 90) u100 100),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2115,Z6230,Z2115,Z2115⟩,⟨(R Z3120 u108 108),Z6921,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z643,(R (R Z4737 u76 76) u90 90),(R Z7716 u118 118),Z643⟩,⟨Z1364,(R (R Z5522 u90 90) u100 100),Z1364,Z1364⟩,⟨Z2345,Z6495,Z2345,Z2345⟩,⟨(R u127 Z3263 127),(R Z7054 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z7231,Z88⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4948 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5823,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6729 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z285,Z3816,(R (R Z7429 u44 44) u108 108),Z285⟩,⟨(R Z1017 u88 88),Z5201,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u38 Z1941 38),Z6107,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2961,(R Z6827 u118 118),Z2961,Z2961⟩⟩,⟨⟨Z455,(R Z4260 u90 90),Z7596,Z455⟩,⟨Z1183,(R (R Z5366 u32 32) u96 96),Z1183,Z1183⟩,⟨Z2145,Z6311,Z2145,Z2145⟩,⟨Z3177,(R (R Z6957 u88 88) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z690,(R Z4774 u100 100),Z7753,Z690⟩,⟨Z1396,(R Z5567 u90 90),Z1396,Z1396⟩,⟨(R u38 Z2363 38),Z6540,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3325,Z7098,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3647,(R Z7270 u118 118),Z139⟩,⟨(R Z913 u114 114),(R (R (R Z5010 u32 32) u76 76) u96 96),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5959,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u113 Z2636 113),(R Z6746 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3868,(R Z7501 u88 88),(R u79 Z334 79)⟩,⟨Z1069,(R Z5230 u90 90),Z1069,Z1069⟩,⟨Z2010,Z6142,Z2010,Z2010⟩,⟨(R (R Z3013 u90 90) u114 114),Z6859,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4426 u32 32) u96 96),Z7644,(R (R Z506 u76 76) u90 90)⟩,⟨Z1280,Z5401,Z1280,Z1280⟩,⟨Z2180,(R Z6398 u88 88),Z2180,Z2180⟩,⟨Z3215,Z6993,Z3215,Z3215⟩⟩,⟨⟨Z712,(R (R Z4802 u32 32) u96 96),Z7799,Z712⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5611 u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2393,(R (R Z6583 u44 44) u108 108),Z2393,Z2393⟩,⟨Z3433,(R (R Z7140 u44 44) u108 108),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R (R Z7183 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u15 Z741 15),(R Z4861 u100 100),(R (R (R Z7848 u44 44) u108 108) u118 118),(R u15 Z741 15)⟩,⟨Z1499,(R (R Z5731 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2478,(R (R Z6656 u44 44) u108 108),Z2478,Z2478⟩⟩,⟨⟨Z194,Z3708,(R (R Z7327 u44 44) u108 108),Z194⟩,⟨Z961,Z5081,Z961,Z961⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6022 u118 118),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u63 Z2826 63),(R (R Z6774 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z380,(R (R Z4008 u32 32) u96 96),(R Z7527 u88 88),Z380⟩,⟨Z1090,Z5294,Z1090,Z1090⟩,⟨(R u120 Z2066 120),Z6198,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3068,(R Z6899 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z586,(R (R Z4550 u32 32) u96 96),(R Z7683 u118 118),Z586⟩,⟨Z1303,(R (R Z5458 u32 32) u96 96),Z1303,Z1303⟩,⟨Z2241,Z6462,Z2241,Z2241⟩,⟨(R u127 Z3250 127),(R Z7032 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3546,(R Z7214 u88 88),(R u1 Z45 1)⟩,⟨Z758,(R Z4921 u76 76),Z758,Z758⟩,⟨Z1536,(R Z5764 u100 100),Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z6698,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R (R Z7388 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z987,(R (R Z5146 u32 32) u96 96),Z987,Z987⟩,⟨(R u38 Z1929 38),Z6071,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2921 49),(R (R Z6804 u88 88) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4146 u32 32) u96 96),(R (R (R (R Z7559 u44 44) u88 88) u108 108) u118 118),(R u1 Z415 1)⟩,⟨Z1129,(R Z5335 u90 90),Z1129,Z1129⟩,⟨Z2122,Z6252,Z2122,Z2122⟩,⟨(R u63 Z3128 63),(R Z6932 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4743 u76 76),(R (R Z7726 u44 44) u108 108),(R u79 Z648 79)⟩,⟨Z1371,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1371,Z1371⟩,⟨(R u38 Z2350 38),Z6510,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3270 63),(R (R Z7077 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3602,Z7241,(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4972 u76 76) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5843,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2607 49),Z6733,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3842,(R Z7466 u118 118),(R Z295 u102 102)⟩,⟨Z1032,Z5209,Z1032,Z1032⟩,⟨(R u38 Z1946 38),Z6118,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2977,(R Z6837 u118 118),Z2977,Z2977⟩⟩,⟨⟨Z472,Z4282,(R (R Z7607 u44 44) u108 108),Z472⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R Z5371 u32 32) u96 96),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2155,Z6346,Z2155,Z2155⟩,⟨Z3195,Z6974,Z3195,Z3195⟩⟩,⟨⟨Z694,Z4784,(R (R Z7762 u44 44) u108 108),Z694⟩,⟨Z1403,(R Z5577 u90 90),Z1403,Z1403⟩,⟨Z2367,Z6548,Z2367,Z2367⟩,⟨Z3357,Z7110,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z156,Z3654,(R Z7276 u118 118),Z156⟩,⟨Z922,(R (R Z5015 u76 76) u100 100),Z922,Z922⟩,⟨Z1787,Z5978,Z1787,Z1787⟩,⟨(R u116 (R (R Z2697 u100 100) u114 114) 116),(R Z6750 u88 88),(R u116 (R (R Z2697 u100 100) u114 114) 116),(R u116 (R (R Z2697 u100 100) u114 114) 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3876,(R Z7505 u88 88),(R u79 Z343 79)⟩,⟨Z1074,Z5240,Z1074,Z1074⟩,⟨Z2025,(R (R Z6151 u44 44) u108 108),Z2025,Z2025⟩,⟨Z3018,Z6868,Z3018,Z3018⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4514 u32 32) u96 96) u100 100),(R Z7650 u118 118),(R Z510 u90 90)⟩,⟨(R Z1286 u90 90),Z5414,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2184 u108 108),Z6410,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3224 u118 118),(R Z6999 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z716,(R Z4819 u90 90),(R (R (R Z7810 u44 44) u108 108) u118 118),Z716⟩,⟨Z1465,(R (R Z5656 u32 32) u96 96),Z1465,Z1465⟩,⟨(R Z2398 u102 102),Z6598,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3445,Z7151,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,Z7157,(R u1 Z5 1)⟩,⟨Z721,(R (R Z4838 u32 32) u96 96),(R (R Z7823 u44 44) u108 108),Z721⟩,⟨Z1479,(R (R (R Z5709 u32 32) u96 96) u100 100),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6615,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z162,Z3675,(R (R Z7286 u44 44) u108 108),Z162⟩,⟨Z935,(R Z5047 u76 76),Z935,Z935⟩,⟨(R Z1813 u100 100),Z5990,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),Z6755,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z356,Z3882,(R Z7511 u88 88),Z356⟩,⟨Z1079,(R (R Z5262 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u38 Z2031 38),Z6166,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u63 Z3036 63),(R (R Z6877 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4528 u32 32) u96 96),(R (R Z7662 u44 44) u108 108),(R u15 Z530 15)⟩,⟨Z1292,(R (R Z5421 u90 90) u100 100),Z1292,Z1292⟩,⟨Z2189,(R (R Z6431 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u63 Z3232 63),(R (R Z7011 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R (R Z7197 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u79 Z746 79),Z4878,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1508,(R (R Z5739 u32 32) u96 96),Z1508,Z1508⟩,⟨(R Z2502 u108 108),Z6672,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u1 Z211 1),Z3721,(R (R Z7348 u44 44) u108 108),(R u1 Z211 1)⟩,⟨Z969,(R Z5107 u90 90),Z969,Z969⟩,⟨Z1911,Z6042,Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R Z6791 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z394,Z4034,(R (R Z7537 u88 88) u118 118),Z394⟩,⟨Z1095,(R Z5317 u100 100),Z1095,Z1095⟩,⟨Z2104,Z6211,Z2104,Z2104⟩,⟨(R (R Z3096 u44 44) u52 52),Z6906,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R Z591 u44 44),Z4658,(R Z7695 u118 118),(R Z591 u44 44)⟩,⟨Z1308,(R Z5466 u100 100),Z1308,Z1308⟩,⟨Z2326,(R (R Z6476 u44 44) u108 108),Z2326,Z2326⟩,⟨(R u127 Z3255 127),Z7041,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3561,Z7219,(R u65 Z66 65)⟩,⟨(R u15 Z765 15),(R Z4933 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1550 u96 96),(R Z5773 u100 100),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2537 113),Z6715,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3765,(R Z7404 u88 88),(R u38 Z263 38)⟩,⟨Z1004,(R Z5153 u100 100),Z1004,Z1004⟩,⟨(R u38 Z1934 38),(R (R Z6084 u44 44) u108 108),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2946 113),(R Z6816 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4170,Z7567,(R u65 Z440 65)⟩,⟨Z1167,Z5345,Z1167,Z1167⟩,⟨Z2134,Z6292,Z2134,Z2134⟩,⟨(R u127 Z3154 127),(R Z6948 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4754 u90 90),Z7742,(R u79 Z660 79)⟩,⟨Z1387,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1387,Z1387⟩,⟨(R u38 Z2356 38),(R Z6528 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3296 127),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R (R Z7252 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z885,(R (R (R Z4991 u32 32) u76 76) u96 96),Z885,Z885⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5865,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6738,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z300,Z3858,(R (R Z7482 u44 44) u108 108),Z300⟩,⟨Z1051,(R Z5222 u90 90),Z1051,Z1051⟩,⟨Z1999,Z6128,Z1999,Z1999⟩,⟨Z2989,Z6844,Z2989,Z2989⟩⟩,⟨⟨Z480,(R (R Z4326 u32 32) u96 96),(R (R (R Z7625 u44 44) u108 108) u118 118),Z480⟩,⟨Z1247,(R Z5378 u100 100),Z1247,Z1247⟩,⟨Z2167,(R Z6362 u88 88),Z2167,Z2167⟩,⟨Z3200,Z6981,Z3200,Z3200⟩⟩,⟨⟨Z704,Z4791,(R Z7774 u118 118),Z704⟩,⟨Z1414,(R (R Z5600 u32 32) u96 96),Z1414,Z1414⟩,⟨Z2378,Z6555,Z2378,Z2378⟩,⟨Z3394,Z7121,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R (R Z7166 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z727 15),(R (R Z4852 u32 32) u96 96),Z7829,(R u15 Z727 15)⟩,⟨Z1490,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6628,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z179,Z3684,(R Z7308 u88 88),Z179⟩,⟨Z940,(R Z5063 u100 100),Z940,Z940⟩,⟨Z1819,Z6007,Z1819,Z1819⟩,⟨(R u113 Z2745 113),Z6760,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z369,(R Z3976 u76 76),(R (R (R Z7517 u44 44) u88 88) u108 108),Z369⟩,⟨Z1083,(R (R Z5267 u32 32) u96 96),Z1083,Z1083⟩,⟨Z2037,Z6184,Z2037,Z2037⟩,⟨(R u127 Z3050 127),(R Z6887 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4536 u32 32) u96 96),Z7669,(R u79 Z555 79)⟩,⟨Z1296,(R (R Z5432 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2230,(R Z6444 u118 118),Z2230,Z2230⟩,⟨(R u63 Z3237 63),(R (R Z7017 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,(R Z7204 u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z750 79),Z4887,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1518,(R (R Z5745 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u49 Z2509 49),(R (R (R Z6682 u44 44) u108 108) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3738,Z7356,(R u65 Z225 65)⟩,⟨Z973,(R (R Z5127 u32 32) u96 96),Z973,Z973⟩,⟨(R Z1919 u102 102),Z6054,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6796 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4058 u76 76),(R (R Z7544 u88 88) u118 118),(R Z402 u88 88)⟩,⟨Z1110,(R Z5327 u90 90),Z1110,Z1110⟩,⟨Z2109,Z6218,Z2109,Z2109⟩,⟨(R u116 Z3108 116),(R (R Z6912 u44 44) u108 108),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4734 u76 76),(R Z7710 u118 118),(R u15 Z621 15)⟩,⟨Z1355,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1355,Z1355⟩,⟨Z2342,Z6490,Z2342,Z2342⟩,⟨(R u127 Z3259 127),Z7046,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,Z7227,(R u65 Z70 65)⟩,⟨(R u79 Z793 79),(R Z4939 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5784 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6720,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z276,Z3810,Z7424,Z276⟩,⟨(R u116 Z1011 116),(R Z5194 u90 90),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u38 Z1938 38),Z6100,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2955 113),Z6822,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4212 u32 32) u96 96),Z7587,(R u65 Z449 65)⟩,⟨(R Z1177 u88 88),Z5356,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2142,Z6306,Z2142,Z2142⟩,⟨(R u127 Z3165 127),(R Z6952 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z682,Z4768,Z7747,Z682⟩,⟨Z1392,(R (R Z5546 u90 90) u100 100),Z1392,Z1392⟩,⟨Z2360,Z6535,Z2360,Z2360⟩,⟨Z3320,Z7095,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,Z7264,(R u65 Z128 65)⟩,⟨Z889,(R (R (R Z5006 u32 32) u76 76) u96 96),Z889,Z889⟩,⟨Z1736,Z5951,Z1736,Z1736⟩,⟨(R u113 Z2633 113),Z6742,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3863,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u15 Z320 15)⟩,⟨Z1058,(R Z5227 u90 90),Z1058,Z1058⟩,⟨Z2006,Z6135,Z2006,Z2006⟩,⟨Z2997,(R Z6854 u118 118),Z2997,Z2997⟩⟩,⟨⟨Z485,(R (R (R Z4378 u32 32) u90 90) u96 96),(R (R Z7638 u44 44) u108 108),Z485⟩,⟨Z1273,Z5392,Z1273,Z1273⟩,⟨Z2171,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2171,Z2171⟩,⟨Z3209,Z6985,Z3209,Z3209⟩⟩,⟨⟨Z708,Z4795,(R (R (R Z7789 u44 44) u108 108) u118 118),Z708⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5606 u32 32) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2386,Z6566,Z2386,Z2386⟩,⟨Z3418,(R (R Z7132 u44 44) u108 108),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z7175,(R u65 Z24 65)⟩,⟨(R u15 Z732 15),(R (R Z4857 u32 32) u96 96),(R (R Z7836 u44 44) u108 108),(R u15 Z732 15)⟩,⟨Z1495,(R (R Z5727 u32 32) u96 96),Z1495,Z1495⟩,⟨(R Z2475 u44 44),Z6650,(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3703,(R Z7316 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z950,(R Z5074 u90 90),Z950,Z950⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z6012 u44 44) u108 108),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2775 u56 56),Z6767,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z377,Z3986,(R Z7523 u88 88),Z377⟩,⟨Z1087,Z5285,Z1087,Z1087⟩,⟨(R u38 Z2045 38),Z6192,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3061 127),Z6893,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z567,(R (R Z4540 u32 32) u96 96),(R (R Z7678 u44 44) u108 108),Z567⟩,⟨Z1300,(R (R (R Z5454 u32 32) u96 96) u100 100),Z1300,Z1300⟩,⟨(R Z2237 u108 108),Z6452,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3247 63),(R (R Z7027 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3538,(R (R (R Z7210 u44 44) u88 88) u108 108),(R u1 Z41 1)⟩,⟨(R u79 Z754 79),Z4894,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1526 u32 32),(R (R Z5752 u32 32) u96 96),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2524 49),(R (R Z6687 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,(R Z7381 u118 118),(R u65 Z233 65)⟩,⟨Z981,(R (R Z5142 u32 32) u96 96),Z981,Z981⟩,⟨(R u38 Z1925 38),Z6062,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2912,(R Z6800 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z406,Z4126,(R (R (R Z7552 u44 44) u88 88) u108 108),Z406⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5332 u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2116,Z6232,Z2116,Z2116⟩,⟨Z3124,Z6925,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),(R Z4739 u76 76),Z7717,(R u79 Z645 79)⟩,⟨Z1366,(R Z5525 u90 90),Z1366,Z1366⟩,⟨Z2347,Z6496,Z2347,Z2347⟩,⟨Z3264,Z7058,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,(R (R Z7233 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4951 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5824,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),Z6730,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z287,Z3817,Z7437,Z287⟩,⟨Z1023,Z5204,Z1023,Z1023⟩,⟨(R u38 Z1942 38),Z6108,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2965,Z6830,Z2965,Z2965⟩⟩,⟨⟨Z459,Z4266,(R (R Z7600 u44 44) u108 108),Z459⟩,⟨Z1185,(R (R Z5367 u32 32) u96 96),Z1185,Z1185⟩,⟨Z2146,(R (R Z6330 u44 44) u108 108),Z2146,Z2146⟩,⟨Z3182,(R Z6958 u88 88),Z3182,Z3182⟩⟩,⟨⟨Z691,Z4776,(R (R Z7754 u44 44) u108 108),Z691⟩,⟨Z1397,(R Z5568 u90 90),Z1397,Z1397⟩,⟨Z2364,Z6542,Z2364,Z2364⟩,⟨Z3342,(R (R Z7102 u44 44) u108 108),Z3342,Z3342⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z7272,Z141⟩,⟨(R (R Z914 u90 90) u114 114),(R (R (R Z5011 u32 32) u76 76) u96 96),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1765,Z5960,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2678 116) 120),Z6747,(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨(R u79 Z335 79),Z3873,(R Z7502 u88 88),(R u79 Z335 79)⟩,⟨Z1070,(R Z5231 u90 90),Z1070,Z1070⟩,⟨Z2015,Z6146,Z2015,Z2015⟩,⟨(R (R Z3015 u90 90) u114 114),(R Z6861 u118 118),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4428 u32 32) u96 96),Z7645,(R Z507 u76 76)⟩,⟨(R Z1282 u90 90),Z5402,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2181,Z6404,Z2181,Z2181⟩,⟨Z3216,Z6994,Z3216,Z3216⟩⟩,⟨⟨Z713,(R Z4813 u90 90),(R Z7801 u118 118),Z713⟩,⟨Z1447,Z5643,Z1447,Z1447⟩,⟨(R Z2395 u102 102),(R (R Z6584 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3434,Z7144,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,Z7184,(R u65 Z28 65)⟩,⟨(R u79 Z742 79),(R Z4863 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1500,(R (R Z5734 u32 32) u96 96),Z1500,Z1500⟩,⟨(R Z2479 u44 44),Z6658,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R u1 Z200 1),Z3710,Z7333,(R u1 Z200 1)⟩,⟨Z964,(R Z5088 u90 90),Z964,Z964⟩,⟨Z1871,Z6026,Z1871,Z1871⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6775,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z383,Z4018,(R (R Z7529 u88 88) u118 118),Z383⟩,⟨Z1091,Z5297,Z1091,Z1091⟩,⟨(R u120 Z2076 120),Z6202,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3071,Z6900,Z3071,Z3071⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4552 u32 32) u96 96),(R Z7687 u118 118),(R Z587 u44 44)⟩,⟨Z1304,(R (R Z5459 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2295,Z6470,Z2295,Z2295⟩,⟨(R u127 Z3251 127),(R Z7036 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3547,Z7215,(R u65 Z62 65)⟩,⟨(R u15 Z759 15),(R (R Z4923 u76 76) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1546,(R Z5767 u100 100),Z1546,Z1546⟩,⟨(R u113 Z2533 113),(R Z6710 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z247,Z3761,(R (R (R Z7390 u44 44) u108 108) u118 118),Z247⟩,⟨(R Z995 u52 52),(R (R Z5147 u32 32) u96 96),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u38 Z1930 38),Z6072,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2930 49),(R Z6805 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4148 u32 32) u96 96),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u1 Z424 1)⟩,⟨Z1130,(R Z5336 u90 90),Z1130,Z1130⟩,⟨Z2125,Z6255,Z2125,Z2125⟩,⟨(R u63 Z3140 63),Z6935,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4746 u76 76),(R Z7728 u118 118),(R u79 Z656 79)⟩,⟨Z1375,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1375,Z1375⟩,⟨Z2351,Z6512,Z2351,Z2351⟩,⟨(R u127 Z3291 127),(R Z7082 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3604,(R (R Z7243 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4973 u76 76) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5849,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6734 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3847,(R (R Z7469 u44 44) u108 108),(R Z296 u102 102)⟩,⟨Z1037,Z5210,Z1037,Z1037⟩,⟨(R u38 Z1948 38),Z6120,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2978,Z6838,Z2978,Z2978⟩⟩,⟨⟨Z473,Z4294,Z7611,Z473⟩,⟨(R Z1205 u56 56),(R (R Z5372 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2156,(R Z6350 u88 88),Z2156,Z2156⟩,⟨Z3196,Z6975,Z3196,Z3196⟩⟩,⟨⟨Z695,(R Z4785 u90 90),(R Z7764 u118 118),Z695⟩,⟨Z1404,(R Z5583 u90 90),Z1404,Z1404⟩,⟨(R u38 Z2368 38),(R (R Z6550 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3359,Z7111,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z158,Z3656,Z7277,Z158⟩,⟨Z925,(R (R Z5017 u76 76) u100 100),Z925,Z925⟩,⟨Z1788,Z5980,Z1788,Z1788⟩,⟨Z2700,Z6751,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z344 79),Z3878,(R Z7506 u88 88),(R u79 Z344 79)⟩,⟨Z1075,(R (R Z5247 u32 32) u96 96),Z1075,Z1075⟩,⟨Z2027,(R (R Z6152 u44 44) u108 108),Z2027,Z2027⟩,⟨(R u63 Z3023 63),(R (R Z6869 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4516 u32 32) u96 96) u100 100),Z7651,(R (R Z511 u76 76) u90 90)⟩,⟨Z1287,Z5417,Z1287,Z1287⟩,⟨(R Z2185 u108 108),Z6412,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3225 u118 118),Z7000,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z717,(R Z4822 u90 90),(R (R Z7811 u44 44) u108 108),Z717⟩,⟨Z1468,(R (R Z5659 u32 32) u96 96),Z1468,Z1468⟩,⟨(R Z2399 u102 102),Z6607,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3451,Z7152,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,(R (R Z7158 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z722,(R Z4839 u100 100),(R (R (R Z7825 u44 44) u108 108) u118 118),Z722⟩,⟨Z1480,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6622 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z164,Z3680,(R Z7292 u118 118),Z164⟩,⟨Z936,(R Z5050 u76 76),Z936,Z936⟩,⟨(R Z1814 u100 100),Z5991,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),Z6756,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z359,Z3884,(R Z7512 u88 88),Z359⟩,⟨Z1080,(R (R Z5263 u32 32) u96 96),Z1080,Z1080⟩,⟨(R u38 Z2032 38),Z6168,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3037 63),(R Z6879 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4530 u32 32) u96 96),(R Z7665 u118 118),(R u15 Z531 15)⟩,⟨Z1293,(R Z5424 u90 90),Z1293,Z1293⟩,⟨(R Z2212 u44 44),(R (R Z6432 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3233 63),Z7012,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3510,(R Z7200 u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z747 79),Z4879,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1509,(R (R Z5741 u32 32) u96 96),Z1509,Z1509⟩,⟨(R Z2503 u108 108),(R (R Z6674 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u1 Z212 1),Z3733,(R Z7351 u118 118),(R u1 Z212 1)⟩,⟨Z970,(R Z5110 u90 90),Z970,Z970⟩,⟨Z1912,(R Z6046 u88 88),Z1912,Z1912⟩,⟨(R u127 Z2847 127),(R Z6793 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z397,Z4042,(R Z7539 u88 88),Z397⟩,⟨Z1096,Z5320,Z1096,Z1096⟩,⟨Z2105,(R (R Z6214 u44 44) u108 108),Z2105,Z2105⟩,⟨(R (R Z3097 u44 44) u52 52),Z6907,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z618,Z4694,(R (R Z7700 u44 44) u108 108),Z618⟩,⟨Z1314,Z5484,Z1314,Z1314⟩,⟨Z2327,Z6478,Z2327,Z2327⟩,⟨(R u127 Z3256 127),Z7042,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,Z7220,(R u65 Z67 65)⟩,⟨(R u15 Z767 15),(R Z4936 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5774 u100 100),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2538 113),(R Z6717 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3769,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u38 Z267 38)⟩,⟨(R u116 Z1005 116),Z5174,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u38 Z1935 38),(R Z6094 u118 118),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2947 113),Z6817,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4174,(R (R Z7573 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1168,Z5348,Z1168,Z1168⟩,⟨Z2135,(R Z6294 u88 88),Z2135,Z2135⟩,⟨(R u127 Z3162 127),(R Z6949 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z669,(R (R Z4757 u32 32) u96 96),(R (R Z7743 u44 44) u108 108),Z669⟩,⟨Z1388,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1388,Z1388⟩,⟨(R u38 Z2357 38),Z6530,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z7091 u88 88),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R Z7255 u118 118),(R u65 Z118 65)⟩,⟨Z886,(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),Z886,Z886⟩,⟨Z1712,Z5879,Z1712,Z1712⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6739,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3859,(R Z7489 u88 88),(R u15 Z308 15)⟩,⟨Z1052,(R Z5223 u90 90),Z1052,Z1052⟩,⟨Z2001,Z6130,Z2001,Z2001⟩,⟨Z2990,Z6848,Z2990,Z2990⟩⟩,⟨⟨Z482,(R (R Z4328 u32 32) u96 96),(R (R Z7626 u44 44) u108 108),Z482⟩,⟨Z1248,(R Z5380 u100 100),Z1248,Z1248⟩,⟨Z2168,(R Z6363 u88 88),Z2168,Z2168⟩,⟨Z3201,Z6982,Z3201,Z3201⟩⟩,⟨⟨Z705,Z4792,(R (R Z7777 u44 44) u108 108),Z705⟩,⟨Z1429,(R (R Z5601 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2380,(R Z6562 u118 118),Z2380,Z2380⟩,⟨Z3395,(R (R Z7123 u44 44) u108 108),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,Z7169,(R u65 Z21 65)⟩,⟨(R u15 Z728 15),(R (R Z4853 u32 32) u96 96),(R Z7832 u118 118),(R u15 Z728 15)⟩,⟨Z1491,(R (R (R Z5715 u32 32) u96 96) u100 100),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6634 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R Z188 u76 76),Z3686,(R Z7310 u88 88),(R Z188 u76 76)⟩,⟨Z941,Z5066,Z941,Z941⟩,⟨Z1822,(R (R Z6009 u44 44) u108 108),Z1822,Z1822⟩,⟨(R Z2750 u118 118),(R Z6762 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z372,Z3978,(R Z7518 u88 88),Z372⟩,⟨Z1084,(R Z5269 u100 100),Z1084,Z1084⟩,⟨Z2039,Z6186,Z2039,Z2039⟩,⟨(R u127 Z3051 127),Z6889,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4537 u32 32) u96 96),(R Z7671 u118 118),(R u79 Z556 79)⟩,⟨Z1297,Z5436,Z1297,Z1297⟩,⟨Z2231,Z6446,Z2231,Z2231⟩,⟨(R u63 Z3238 63),Z7018,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,(R Z7205 u88 88),(R u1 Z38 1)⟩,⟨(R u79 Z751 79),Z4888,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1519,(R (R Z5746 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u49 Z2511 49),(R (R (R Z6683 u44 44) u108 108) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,(R (R Z7357 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z975,(R (R (R Z5138 u32 32) u96 96) u100 100),Z975,Z975⟩,⟨(R Z1920 u102 102),Z6056,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 (R u116 Z2891 116) 120),(R Z6797 u88 88),(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4078 u32 32) u76 76) u96 96),(R (R (R Z7547 u44 44) u88 88) u108 108),(R Z403 u88 88)⟩,⟨Z1119,(R Z5328 u90 90),Z1119,Z1119⟩,⟨Z2110,Z6219,Z2110,Z2110⟩,⟨(R u116 Z3112 116),(R Z6915 u118 118),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4735 u76 76),(R (R Z7713 u44 44) u108 108),(R u15 Z622 15)⟩,⟨Z1356,(R Z5514 u90 90),Z1356,Z1356⟩,⟨Z2343,Z6492,Z2343,Z2343⟩,⟨(R u127 Z3260 127),(R (R Z7048 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3579,Z7228,(R u65 Z71 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R Z4941 u32 32) u76 76) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5785 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6724,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z281,Z3811,Z7426,Z281⟩,⟨(R u116 Z1012 116),(R (R Z5197 u32 32) u96 96),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u38 Z1939 38),Z6102,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2956 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4214 u100 100),Z7590,(R u65 Z450 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z5363 u32 32) u96 96) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2143,Z6308,Z2143,Z2143⟩,⟨(R u127 Z3166 127),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,(R Z4770 u90 90),(R (R Z7749 u44 44) u108 108),Z688⟩,⟨Z1393,(R (R Z5547 u90 90) u100 100),Z1393,Z1393⟩,⟨Z2361,Z6538,Z2361,Z2361⟩,⟨Z3321,Z7096,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,Z7265,(R u65 Z129 65)⟩,⟨Z902,(R (R (R Z5007 u32 32) u76 76) u96 96),Z902,Z902⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5957,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2634 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3864,(R Z7497 u88 88),(R u79 Z328 79)⟩,⟨Z1059,(R Z5228 u90 90),Z1059,Z1059⟩,⟨Z2007,Z6138,Z2007,Z2007⟩,⟨Z3003,Z6856,Z3003,Z3003⟩⟩,⟨⟨Z492,(R (R (R Z4379 u32 32) u90 90) u96 96),(R Z7641 u118 118),Z492⟩,⟨Z1274,Z5393,Z1274,Z1274⟩,⟨Z2172,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2172,Z2172⟩,⟨Z3210,(R (R Z6987 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨Z710,Z4797,(R (R Z7790 u44 44) u108 108),Z710⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5607 u32 32) u96 96),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2387,Z6568,Z2387,Z2387⟩,⟨Z3420,Z7133,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,Z7178,(R u65 Z25 65)⟩,⟨(R u15 Z735 15),(R (R Z4858 u32 32) u96 96),(R (R (R Z7844 u44 44) u108 108) u118 118),(R u15 Z735 15)⟩,⟨Z1496,(R (R Z5728 u32 32) u96 96),Z1496,Z1496⟩,⟨(R Z2476 u44 44),(R (R Z6654 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3704,(R (R Z7318 u88 88) u118 118),(R (R Z192 u76 76) u100 100)⟩,⟨Z951,(R (R Z5077 u32 32) u96 96),Z951,Z951⟩,⟨(R Z1840 u44 44),Z6014,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2806,Z6769,Z2806,Z2806⟩⟩,⟨⟨Z378,Z3987,(R Z7524 u88 88),Z378⟩,⟨Z1088,Z5288,Z1088,Z1088⟩,⟨Z2048,Z6194,Z2048,Z2048⟩,⟨(R u127 Z3062 127),(R (R Z6896 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z576,(R (R Z4546 u32 32) u96 96),(R (R (R Z7680 u44 44) u108 108) u118 118),Z576⟩,⟨Z1301,(R (R Z5456 u32 32) u96 96),Z1301,Z1301⟩,⟨(R Z2238 u108 108),Z6454,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3248 127),(R (R (R Z7029 u44 44) u108 108) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,(R Z7211 u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z755 79),(R Z4904 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1534,(R Z5761 u100 100),Z1534,Z1534⟩,⟨(R u113 Z2530 113),(R (R Z6688 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3758,Z7382,(R u65 Z237 65)⟩,⟨Z982,(R (R Z5143 u32 32) u96 96),Z982,Z982⟩,⟨(R u38 Z1927 38),Z6066,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2917 49),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4134 u90 90),(R Z7556 u88 88),(R u1 Z411 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5333 u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2119,Z6244,Z2119,Z2119⟩,⟨(R u63 Z3126 63),(R (R Z6927 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4740 u32 32) u76 76) u96 96),(R (R Z7723 u44 44) u108 108),(R u79 Z646 79)⟩,⟨Z1369,(R Z5528 u90 90),Z1369,Z1369⟩,⟨Z2348,Z6500,Z2348,Z2348⟩,⟨(R u63 Z3265 63),Z7062,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,(R Z7236 u118 118),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5827,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),Z6731,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z290,Z3823,(R Z7442 u118 118),Z290⟩,⟨Z1025,Z5206,Z1025,Z1025⟩,⟨(R u38 Z1943 38),Z6110,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2972,Z6832,Z2972,Z2972⟩⟩,⟨⟨Z465,(R (R Z4270 u32 32) u96 96),Z7601,Z465⟩,⟨Z1188,(R (R Z5368 u32 32) u96 96),Z1188,Z1188⟩,⟨Z2153,(R (R Z6332 u44 44) u108 108),Z2153,Z2153⟩,⟨Z3188,Z6971,Z3188,Z3188⟩⟩,⟨⟨Z692,Z4780,(R (R Z7759 u44 44) u108 108),Z692⟩,⟨Z1398,(R Z5571 u90 90),Z1398,Z1398⟩,⟨(R u38 Z2365 38),Z6543,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3345,Z7106,Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z146,Z3651,(R (R Z7273 u44 44) u108 108),Z146⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5013 u76 76) u100 100),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1770,Z5962,Z1770,Z1770⟩,⟨(R u120 (R u116 Z2680 116) 120),Z6748,(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3874,(R Z7503 u88 88),(R u79 Z340 79)⟩,⟨Z1071,(R Z5234 u90 90),Z1071,Z1071⟩,⟨Z2016,Z6147,Z2016,Z2016⟩,⟨(R (R Z3016 u90 90) u114 114),(R (R Z6864 u44 44) u108 108),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4470 u32 32) u96 96),(R (R Z7647 u44 44) u108 108),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1283 u90 90),Z5408,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2182,Z6406,Z2182,Z2182⟩,⟨Z3219,(R (R Z6996 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨Z714,(R (R (R Z4815 u32 32) u90 90) u96 96),(R (R Z7803 u44 44) u108 108),Z714⟩,⟨Z1452,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1452,Z1452⟩,⟨(R Z2396 u102 102),Z6586,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3436,Z7145,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,(R Z7188 u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z743 79),(R Z4864 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1505,(R (R Z5736 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2494,Z6659,Z2494,Z2494⟩⟩,⟨⟨(R u1 Z201 1),Z3716,Z7336,(R u1 Z201 1)⟩,⟨Z965,(R (R Z5091 u32 32) u96 96),Z965,Z965⟩,⟨(R u38 Z1873 38),Z6030,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6777 u118 118),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z386,Z4022,(R Z7530 u88 88),Z386⟩,⟨Z1092,Z5309,Z1092,Z1092⟩,⟨(R (R Z2078 u100 100) u102 102),Z6203,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z3092 u44 44) u52 52),Z6902,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4574 u100 100),Z7689,(R Z588 u44 44)⟩,⟨Z1305,(R (R Z5460 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2300,Z6472,Z2300,Z2300⟩,⟨(R u127 Z3252 127),Z7037,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3550,Z7216,(R u65 Z63 65)⟩,⟨(R u15 Z760 15),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5768 u100 100),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),(R Z6712 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3762,(R Z7400 u88 88),(R u38 Z256 38)⟩,⟨Z998,(R Z5149 u100 100),Z998,Z998⟩,⟨(R u38 Z1931 38),Z6078,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2932 49),Z6807,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4152 u100 100),(R (R Z7562 u88 88) u118 118),(R u1 Z426 1)⟩,⟨Z1153,(R Z5339 u90 90),Z1153,Z1153⟩,⟨Z2130,(R (R Z6274 u44 44) u108 108),Z2130,Z2130⟩,⟨(R u127 Z3151 127),(R (R Z6941 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4749 u76 76),(R (R Z7736 u44 44) u108 108),(R u79 Z657 79)⟩,⟨Z1377,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1377,Z1377⟩,⟨Z2352,(R (R Z6514 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z7083 u88 88),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨Z113,Z3613,(R Z7246 u118 118),Z113⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4974 u76 76) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5853,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2609 49),Z6735,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3848,(R Z7472 u118 118),(R Z297 u102 102)⟩,⟨Z1038,(R (R Z5211 u32 32) u96 96),Z1038,Z1038⟩,⟨(R u38 Z1950 38),Z6122,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2981,Z6841,Z2981,Z2981⟩⟩,⟨⟨Z475,Z4298,(R (R Z7613 u44 44) u108 108),Z475⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5374 u100 100),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2158 u44 44),(R Z6354 u88 88),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3197,(R (R Z6977 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z696,Z4786,(R Z7768 u118 118),Z696⟩,⟨Z1408,(R (R Z5587 u32 32) u96 96),Z1408,Z1408⟩,⟨Z2371,(R (R Z6551 u44 44) u108 108),Z2371,Z2371⟩,⟨Z3375,(R (R Z7113 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z159,Z3665,(R (R Z7278 u44 44) u108 108),Z159⟩,⟨Z926,(R Z5031 u76 76),Z926,Z926⟩,⟨Z1791,Z5982,Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z6752,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3879,(R (R (R Z7507 u44 44) u88 88) u108 108),(R u79 Z346 79)⟩,⟨Z1076,(R (R (R Z5258 u32 32) u96 96) u100 100),Z1076,Z1076⟩,⟨Z2028,Z6154,Z2028,Z2028⟩,⟨(R u63 Z3024 63),Z6870,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,(R (R Z4522 u32 32) u96 96),Z7653,Z512⟩,⟨Z1289,(R Z5418 u90 90),Z1289,Z1289⟩,⟨(R Z2186 u108 108),Z6414,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3227 u118 118),(R (R Z7004 u44 44) u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z718,(R Z4825 u90 90),(R Z7813 u118 118),Z718⟩,⟨Z1470,(R (R Z5661 u32 32) u96 96),Z1470,Z1470⟩,⟨(R Z2400 u102 102),(R (R Z6610 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3452,(R (R Z7153 u44 44) u108 108),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R (R Z7163 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z723,(R (R (R Z4849 u32 32) u96 96) u100 100),(R (R Z7826 u44 44) u108 108),Z723⟩,⟨Z1481,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6623 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z165,Z3682,(R Z7293 u88 88),Z165⟩,⟨Z938,(R Z5059 u90 90),Z938,Z938⟩,⟨(R Z1815 u100 100),Z5992,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),Z6757,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z365,(R (R Z3931 u32 32) u96 96),(R Z7514 u88 88),Z365⟩,⟨Z1081,(R (R Z5264 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u38 Z2034 38),Z6174,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3045 127),(R Z6883 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4532 u32 32) u96 96),Z7666,(R u79 Z550 79)⟩,⟨Z1294,(R Z5430 u90 90),Z1294,Z1294⟩,⟨(R Z2214 u44 44),Z6434,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3234 63),(R Z7014 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z35,Z3517,(R Z7202 u88 88),Z35⟩,⟨(R u79 Z748 79),Z4883,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1510,(R (R Z5742 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2504,(R (R Z6675 u44 44) u108 108),Z2504,Z2504⟩⟩,⟨⟨(R u1 Z213 1),Z3735,Z7354,(R u1 Z213 1)⟩,⟨Z971,(R Z5111 u90 90),Z971,Z971⟩,⟨Z1917,Z6050,Z1917,Z1917⟩,⟨(R u127 Z2849 127),(R Z6794 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4044,(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z400 u88 88)⟩,⟨Z1107,Z5323,Z1107,Z1107⟩,⟨Z2107,(R (R Z6215 u44 44) u108 108),Z2107,Z2107⟩,⟨(R u116 Z3099 116),Z6909,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z619 15),Z4696,(R Z7703 u118 118),(R u15 Z619 15)⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨Z2329,(R Z6486 u118 118),Z2329,Z2329⟩,⟨(R u127 Z3257 127),Z7043,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R (R Z7222 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u79 Z786 79),(R Z4937 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1553,(R Z5775 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2539 113),Z6718,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z268,Z3773,(R Z7407 u88 88),Z268⟩,⟨(R u116 Z1006 116),Z5177,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u38 Z1936 38),(R Z6096 u118 118),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2952 113),Z6819,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4176,Z7577,(R u65 Z446 65)⟩,⟨Z1171,Z5351,Z1171,Z1171⟩,⟨Z2136,Z6298,Z2136,Z2136⟩,⟨(R u127 Z3163 127),(R Z6950 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,(R Z4758 u100 100),Z7744,Z671⟩,⟨Z1389,(R (R Z5543 u90 90) u100 100),Z1389,Z1389⟩,⟨Z2358,Z6532,Z2358,Z2358⟩,⟨Z3317,(R (R Z7093 u88 88) u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z7256,(R u65 Z126 65)⟩,⟨Z887,(R (R (R Z5004 u32 32) u76 76) u96 96),Z887,Z887⟩,⟨(R u38 Z1723 38),(R Z5899 u88 88),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6740,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3860,(R Z7490 u88 88),(R u15 Z309 15)⟩,⟨Z1053,(R (R (R Z5224 u32 32) u90 90) u96 96),Z1053,Z1053⟩,⟨Z2002,Z6132,Z2002,Z2002⟩,⟨Z2992,Z6849,Z2992,Z2992⟩⟩,⟨⟨Z483,(R Z4374 u90 90),Z7633,Z483⟩,⟨Z1259,(R Z5381 u100 100),Z1259,Z1259⟩,⟨Z2169,(R Z6366 u88 88),Z2169,Z2169⟩,⟨Z3202,Z6983,Z3202,Z3202⟩⟩,⟨⟨Z706,Z4793,Z7783,Z706⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5603 u32 32) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2381,(R Z6563 u118 118),Z2381,Z2381⟩,⟨Z3412,Z7127,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R Z7172 u118 118),(R u65 Z22 65)⟩,⟨(R u15 Z730 15),(R (R Z4854 u32 32) u96 96),(R (R Z7833 u44 44) u108 108),(R u15 Z730 15)⟩,⟨Z1492,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6635 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3697,(R Z7313 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z948,Z5068,Z948,Z948⟩,⟨Z1825,(R (R Z6010 u44 44) u108 108),Z1825,Z1825⟩,⟨(R u38 Z2761 38),Z6763,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z375,Z3980,(R (R Z7520 u88 88) u118 118),Z375⟩,⟨Z1085,(R Z5270 u100 100),Z1085,Z1085⟩,⟨(R u38 Z2041 38),Z6188,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z3056 127),Z6890,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4538 u32 32) u96 96),Z7672,(R u79 Z557 79)⟩,⟨Z1298,(R (R Z5443 u32 32) u96 96),Z1298,Z1298⟩,⟨Z2235,Z6448,Z2235,Z2235⟩,⟨(R u63 Z3241 63),(R Z7020 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3525,(R Z7206 u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z752 79),Z4889,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1520,(R (R Z5748 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u49 Z2515 49),(R (R (R Z6684 u44 44) u108 108) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3741,Z7361,(R u65 Z227 65)⟩,⟨Z976,(R (R Z5140 u32 32) u96 96),Z976,Z976⟩,⟨(R Z1922 u102 102),Z6058,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 (R u116 Z2902 116) 120),(R Z6798 u88 88),(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4080 u32 32) u76 76) u96 96),(R Z7548 u88 88),(R Z404 u88 88)⟩,⟨(R Z1123 u88 88),(R (R (R Z5329 u32 32) u90 90) u96 96),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2112,(R Z6226 u118 118),Z2112,Z2112⟩,⟨(R u116 Z3115 116),Z6916,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4736 u76 76),Z7714,(R u15 Z634 15)⟩,⟨Z1357,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1357,Z1357⟩,⟨Z2344,Z6494,Z2344,Z2344⟩,⟨(R u127 Z3261 127),Z7052,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z87,Z3589,Z7230,Z87⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4942 u76 76) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5788 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z284,Z3813,Z7427,Z284⟩,⟨(R u116 Z1016 116),(R Z5198 u100 100),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u38 Z1940 38),Z6103,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2958 113),Z6825,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4258 u90 90),(R (R Z7592 u44 44) u108 108),(R u65 Z452 65)⟩,⟨(R Z1180 u88 88),(R (R Z5365 u32 32) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2144,Z6310,Z2144,Z2144⟩,⟨Z3175,(R Z6955 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z689,(R (R Z4773 u32 32) u96 96),(R Z7752 u118 118),Z689⟩,⟨Z1394,(R (R Z5550 u90 90) u100 100),Z1394,Z1394⟩,⟨(R u38 Z2362 38),Z6539,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3324,Z7097,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R (R Z7267 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R (R Z912 u90 90) u114 114),(R (R (R Z5008 u32 32) u76 76) u96 96),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5958,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2635 113),Z6744,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3866,(R Z7500 u88 88),(R u79 Z331 79)⟩,⟨Z1064,(R Z5229 u90 90),Z1064,Z1064⟩,⟨Z2009,Z6139,Z2009,Z2009⟩,⟨(R Z3012 u114 114),(R (R Z6858 u44 44) u108 108),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z503,(R (R (R Z4380 u32 32) u90 90) u96 96),Z7642,Z503⟩,⟨Z1277,Z5399,Z1277,Z1277⟩,⟨Z2179,(R (R Z6394 u88 88) u118 118),Z2179,Z2179⟩,⟨Z3213,(R Z6990 u118 118),Z3213,Z3213⟩⟩,⟨⟨Z711,Z4798,(R (R Z7798 u44 44) u108 108),Z711⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5610 u100 100),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2390,(R (R Z6582 u44 44) u108 108),Z2390,Z2390⟩,⟨Z3432,Z7136,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,Z7181,(R u65 Z26 65)⟩,⟨(R u15 Z737 15),(R Z4860 u100 100),(R (R Z7845 u44 44) u108 108),(R u15 Z737 15)⟩,⟨Z1497,(R (R Z5730 u32 32) u96 96),Z1497,Z1497⟩,⟨(R Z2477 u44 44),(R (R Z6655 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3706,(R Z7319 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z960,(R Z5078 u100 100),Z960,Z960⟩,⟨(R (R Z1843 u44 44) u52 52),Z6015,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u63 Z2824 63),Z6772,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z379,(R (R Z4006 u32 32) u96 96),(R (R (R Z7526 u44 44) u88 88) u108 108),Z379⟩,⟨Z1089,Z5292,Z1089,Z1089⟩,⟨(R u120 Z2064 120),Z6195,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u127 Z3063 127),Z6897,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z579,(R (R Z4548 u32 32) u96 96),(R (R Z7681 u44 44) u108 108),Z579⟩,⟨Z1302,(R (R Z5457 u32 32) u96 96),Z1302,Z1302⟩,⟨(R Z2240 u108 108),Z6455,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3249 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3542,(R (R Z7213 u88 88) u118 118),(R u1 Z44 1)⟩,⟨(R u79 Z757 79),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1535,(R Z5762 u100 100),Z1535,Z1535⟩,⟨(R u113 Z2531 113),(R Z6695 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3759,Z7387,(R u65 Z238 65)⟩,⟨Z984,(R (R Z5144 u32 32) u96 96),Z984,Z984⟩,⟨(R u38 Z1928 38),Z6070,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2920 49),(R Z6802 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4142,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u1 Z414 1)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5334 u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2121,Z6248,Z2121,Z2121⟩,⟨(R u63 Z3127 63),(R Z6930 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4741 u76 76) u100 100),(R (R (R Z7725 u44 44) u108 108) u118 118),(R u79 Z647 79)⟩,⟨Z1370,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z1370,Z1370⟩,⟨Z2349,Z6504,Z2349,Z2349⟩,⟨(R u63 Z3267 63),Z7067,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,Z7237,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5828,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6732,Z2594,Z2594⟩⟩,⟨⟨Z294,Z3830,(R (R Z7448 u44 44) u108 108),Z294⟩,⟨Z1031,(R Z5208 u90 90),Z1031,Z1031⟩,⟨(R u38 Z1944 38),(R Z6114 u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2976,(R (R Z6834 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨Z471,(R (R Z4272 u32 32) u96 96),Z7604,Z471⟩,⟨Z1194,(R (R Z5369 u32 32) u96 96),Z1194,Z1194⟩,⟨Z2154,(R Z6342 u118 118),Z2154,Z2154⟩,⟨Z3194,Z6972,Z3194,Z3194⟩⟩,⟨⟨Z693,Z4782,(R (R (R Z7761 u44 44) u108 108) u118 118),Z693⟩,⟨Z1402,(R Z5573 u90 90),Z1402,Z1402⟩,⟨(R u38 Z2366 38),Z6546,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3352,Z7107,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z150,Z3653,Z7274,Z150⟩,⟨Z917,(R (R Z5014 u76 76) u100 100),Z917,Z917⟩,⟨Z1785,(R Z5974 u88 88),Z1785,Z1785⟩,⟨(R u120 (R u116 Z2691 116) 120),Z6749,(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨(R u79 Z341 79),Z3875,(R Z7504 u88 88),(R u79 Z341 79)⟩,⟨Z1072,(R (R Z5236 u32 32) u96 96),Z1072,Z1072⟩,⟨Z2024,(R (R Z6150 u44 44) u108 108),Z2024,Z2024⟩,⟨(R (R Z3017 u90 90) u114 114),(R Z6867 u118 118),(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4472 u32 32) u96 96),Z7648,(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1285 u90 90),Z5413,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2183 u108 108),Z6408,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3222,Z6997,Z3222,Z3222⟩⟩,⟨⟨Z715,(R (R Z4816 u90 90) u100 100),(R (R Z7808 u44 44) u108 108),Z715⟩,⟨Z1464,(R (R Z5655 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2397,(R Z6594 u118 118),Z2397,Z2397⟩,⟨Z3437,(R (R Z7147 u44 44) u108 108),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3500,Z7191,(R u65 Z30 65)⟩,⟨(R u79 Z744 79),(R Z4866 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1506,(R (R Z5737 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2495,(R Z6666 u118 118),Z2495,Z2495⟩⟩,⟨⟨(R u1 Z206 1),Z3718,(R (R Z7338 u44 44) u108 108),(R u1 Z206 1)⟩,⟨Z966,(R Z5103 u90 90),Z966,Z966⟩,⟨Z1886,Z6032,Z1886,Z1886⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6779 u88 88),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z390,Z4024,(R (R (R Z7534 u44 44) u88 88) u108 108),Z390⟩,⟨Z1093,(R Z5313 u90 90),Z1093,Z1093⟩,⟨Z2083,Z6204,Z2083,Z2083⟩,⟨(R Z3094 u44 44),(R Z6903 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z589 u44 44),Z4634,(R (R Z7692 u44 44) u108 108),(R Z589 u44 44)⟩,⟨Z1306,(R (R Z5462 u32 32) u96 96),Z1306,Z1306⟩,⟨Z2318,(R (R Z6474 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u127 Z3253 127),(R Z7039 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3553,Z7217,(R u65 Z64 65)⟩,⟨(R u15 Z762 15),(R Z4930 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5770 u100 100),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2535 113),Z6713,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z261,Z3763,(R Z7401 u88 88),Z261⟩,⟨Z999,(R Z5151 u100 100),Z999,Z999⟩,⟨(R u38 Z1932 38),(R (R Z6082 u44 44) u108 108),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2940 113),Z6811,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4158,(R Z7563 u88 88),(R u65 Z434 65)⟩,⟨Z1154,(R (R Z5341 u32 32) u96 96),Z1154,Z1154⟩,⟨Z2131,(R (R Z6275 u44 44) u108 108),Z2131,Z2131⟩,⟨(R u127 Z3152 127),(R Z6944 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4750 u76 76),Z7740,(R u79 Z658 79)⟩,⟨Z1381,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1381,Z1381⟩,⟨(R u38 Z2353 38),(R (R Z6516 u44 44) u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3293 127),(R Z7084 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,Z7247,(R u65 Z115 65)⟩,⟨Z864,(R (R (R Z4980 u32 32) u76 76) u96 96),Z864,Z864⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5859,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6736,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3849,(R (R Z7479 u44 44) u108 108),(R Z298 u102 102)⟩,⟨Z1046,(R Z5212 u100 100),Z1046,Z1046⟩,⟨Z1977,Z6123,Z1977,Z1977⟩,⟨Z2983,Z6842,Z2983,Z2983⟩⟩,⟨⟨Z476,Z4310,(R (R Z7618 u44 44) u108 108),Z476⟩,⟨Z1235,(R Z5375 u100 100),Z1235,Z1235⟩,⟨(R Z2159 u44 44),(R Z6356 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3198,Z6978,Z3198,Z3198⟩⟩,⟨⟨Z697,(R (R Z4788 u32 32) u96 96),Z7769,Z697⟩,⟨Z1409,Z5591,Z1409,Z1409⟩,⟨Z2375,(R (R Z6552 u44 44) u108 108),Z2375,Z2375⟩,⟨Z3392,Z7117,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z160,Z3671,(R (R Z7283 u44 44) u108 108),Z160⟩,⟨Z927,(R Z5032 u76 76),Z927,Z927⟩,⟨Z1808,Z5984,Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z6753,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z349,Z3880,(R Z7508 u88 88),Z349⟩,⟨Z1077,(R (R Z5260 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2029,(R Z6162 u118 118),Z2029,Z2029⟩,⟨(R u63 Z3025 63),(R (R Z6874 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4524 u32 32) u96 96),(R (R Z7655 u44 44) u108 108),(R u15 Z518 15)⟩,⟨Z1290,(R Z5419 u90 90),Z1290,Z1290⟩,⟨Z2187,Z6418,Z2187,Z2187⟩,⟨(R Z3228 u118 118),(R Z7007 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z719,(R (R Z4827 u32 32) u96 96),(R Z7817 u118 118),Z719⟩,⟨Z1471,(R (R Z5662 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2401,(R (R Z6611 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3454,Z7154,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35811 ok35811)
