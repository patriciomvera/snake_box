import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s19930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008900880973791248) (lf 57349) (lf 57349)) (node (lf 335889) (lf 15033172020) (lf 335889) (lf 335889)) (node (lf 121510733439131) (lf 891789697939456012) (lf 121510733439131) (lf 121510733439131)) (lf 8658067569)) (node (node (lf 13892706443) (lf 1135020364117164048) (lf 13892706443) (lf 13892706443)) (node (lf 8389107771) (lf 8855446079352376918102) (lf 8389107771) (lf 8389107771)) (node (lf 1990851) (lf 1098979475557122090) (lf 1990851) (lf 1990851)) (lf 3506497)) (node (node (lf 86322065875085) (lf 8855220874082240544808) (lf 86322065875085) (lf 86322065875085)) (node (lf 114912455614661) (lf 134155385225254) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429788193594314358828) (lf 107759388000324) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3449251)) (node (node (lf 1035923583082487942) (lf 1008901980485484590) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211795902611) (lf 122608700719172) (lf 118211795902611) (lf 118211795902611)) (lf 66527500640313) (lf 963877535123947578))) (node (node (node (lf 4630618117) (lf 100059182432272) (lf 4630618117) (lf 4630618117)) (node (lf 33538930286643) (lf 119859250413626) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725987057693) (lf 7305757411287486660628) (lf 68725987057693) (lf 68725987057693)) (lf 3219847)) (node (node (lf 14161207443) (lf 1135039055815114768) (lf 14161207443) (lf 14161207443)) (node (lf 1564859) (lf 1044957718492545036) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 1098981675519934520) (lf 6912794663) (lf 6912794663)) (lf 3293515)) (node (node (lf 1319067) (lf 7896161319033439420456) (lf 1319067) (lf 1319067)) (node (lf 1053962173196812426) (lf 1004403883919212594) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722695761) (lf 111057922883658) (lf 62129722695761) (lf 62129722695761)) (lf 3506559)) (node (node (lf 15637881001) (lf 7600959373956556062766) (lf 15637881001) (lf 15637881001)) (node (lf 51132995624981) (lf 1004423676739420234) (lf 51132995624981) (lf 51132995624981)) (lf 8389615731) (lf 16107724912))) (node (node (node (lf 1646761) (lf 1116992771199516688) (lf 1646761) (lf 1646761)) (node (lf 1515577) (lf 116562057658446) (lf 1515577) (lf 1515577)) (node (lf 1135030266232471708) (lf 1098992668220456980) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3440925)) (node (node (lf 1499287) (lf 837755296490618908) (lf 1499287) (lf 1499287)) (node (lf 11953868501719538221060) (lf 1004423673115541524) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108807456308923179341512744) (lf 1044936275599753272) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424599)) (node (node (lf 2214830097) (lf 1080958476085526572) (lf 2214830097) (lf 2214830097)) (node (lf 1712209) (lf 1004411580903374904) (lf 1712209) (lf 1712209)) (lf 16846332147) (lf 13087506460)) (node (node (lf 1417261) (lf 8265069182209072152622) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364932) (lf 134155385585746) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 68727732019293) (lf 1008926176385433690))) (node (node (node (lf 9887652990688889487364) (lf 1080973869248479248) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33539064487979) (lf 131956025983066) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564941984) (lf 1098979475288686630) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3424565)) (node (node (lf 10537361555) (lf 131951865233436) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489772093634) (lf 891817740720455718) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 8560235109484052758588) (lf 7449976939) (lf 7449976939)) (lf 3228003)) (node (node (lf 1867948) (lf 138550008840236) (lf 1867948) (lf 1867948)) (node (lf 123159329751240) (lf 1044940129527726140) (lf 123159329751240) (lf 123159329751240)) (lf 1135041812513980628) (lf 13087653934)) (node (node (lf 3154468903) (lf 9150666020136072118318) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603593) (lf 134155989672040) (lf 48934106603593) (lf 48934106603593)) (lf 2105583) (lf 1116978477548142608)))) (node (node (node (node (lf 90119) (lf 95661001654288) (lf 90119) (lf 90119)) (node (lf 32439284441139) (lf 963886874261880884) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675162) (lf 1099005861823315980) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056889)) (node (node (lf 927837190347636870) (lf 1117009263874179088) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4094074909) (lf 1004393985764278284) (lf 4094074909) (lf 4094074909)) (node (lf 7047258181) (lf 8560199070791429079082) (lf 7047258181) (lf 7047258181)) (lf 3195205)) (node (node (lf 121506572181645) (lf 100066832859176) (lf 121506572181645) (lf 121506572181645)) (node (lf 128107132035269) (lf 882810541734133802) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449731119) (lf 134153572810820) (lf 7449731119) (lf 7449731119)) (lf 3219847)) (node (node (lf 3825541159) (lf 8264961095818015064110) (lf 3825541159) (lf 3825541159)) (node (lf 120410953375891) (lf 1004417079401119814) (lf 120410953375891) (lf 120410953375891)) (lf 113643749955258445145505848) (lf 954873085252239432))) (node (node (node (lf 4764917767) (lf 113254932578320) (lf 4764917767) (lf 4764917767)) (node (lf 11363464596172608782356) (lf 8043744288718243676218) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 123709890977949) (lf 846758099712180244) (lf 123709890977949) (lf 123709890977949)) (lf 3318163)) (node (node (lf 1220629) (lf 94568469331996) (lf 1220629) (lf 1220629)) (node (lf 1441222253529727008) (lf 860278798225293332) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 15638257831) (lf 8117450199120411656248) (lf 15638257831) (lf 15638257831)) (lf 3457359)) (node (node (lf 1826977) (lf 8265105207707556298792) (lf 1826977) (lf 1826977)) (node (lf 61028331806791) (lf 1004410480989077554) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192074449) (lf 134154378117200) (lf 132507192074449) (lf 132507192074449)) (lf 107214061027344)) (node (node (lf 90068884532266470469812234) (lf 8855337970971087274030) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48933972254741) (lf 134155385520202) (lf 48933972254741) (lf 48933972254741)) (lf 8255332443) (lf 1008919579315667022))) (node (node (node (lf 5033271307) (lf 927843783054671888) (lf 5033271307) (lf 5033271307)) (node (lf 3825655849) (lf 131955220676686) (lf 3825655849) (lf 3825655849)) (node (lf 778327) (lf 1098999265290321940) (lf 778327) (lf 778327)) (lf 3408159)) (node (node (lf 12282159239) (lf 100066027552796) (lf 12282159239) (lf 12282159239)) (node (lf 1026937276696404162) (lf 134153237594132) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789404841) (lf 1099005864776106040) (lf 132506789404841) (lf 132506789404841)) (lf 3391835)) (node (node (lf 6509830161) (lf 8855256905078282829868) (lf 6509830161) (lf 6509830161)) (node (lf 62128917192783) (lf 122607895248952) (lf 62128917192783) (lf 62128917192783)) (lf 16846315731) (lf 1008913529384468508)) (node (node (lf 59927477723179) (lf 8855392014166615818286) (lf 59927477723179) (lf 59927477723179)) (node (lf 1761367) (lf 127558314950744) (lf 1761367) (lf 1761367)) (lf 14020102025498287898684) (lf 1117015865977405536))) (node (node (node (lf 95118293049483) (lf 14227767312) (lf 95118293049483) (lf 95118293049483)) (node (lf 103916399648939) (lf 136354475212896) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 846767996659007526) (lf 942183) (lf 942183)) (lf 3424567)) (node (node (lf 12550627475) (lf 8043735265026314502172) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489704943750) (lf 936853736994242598) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 134153035776060) (lf 7181262891) (lf 7181262891)) (lf 3211625)) (node (node (lf 56628003266567) (lf 8855401020266358947884) (lf 56628003266567) (lf 56628003266567)) (node (lf 131956429430984) (lf 134155385405500) (lf 131956429430984) (lf 131956429430984)) (lf 8121147447) (lf 116561319460916)) (node (node (lf 1071961176664260774) (lf 954863182198259764) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526426882121) (lf 6789149493632830849036) (lf 66526426882121) (lf 66526426882121)) (lf 2056431) (lf 900812289282998288)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11677319184) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816619585683) (lf 9150422830154240180278) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555817045) (lf 747678907909849108) (lf 53332555817045) (lf 53332555817045)) (lf 17249050865)) (node (node (lf 3422724115) (lf 1135024762163740688) (lf 3422724115) (lf 3422724115)) (node (lf 68723570810909) (lf 1004406080392364044) (lf 68723570810909) (lf 68723570810909)) (node (lf 1908965) (lf 134151827980330) (lf 1908965) (lf 1908965)) (lf 3342661)) (node (node (lf 8117288054694580748428) (lf 113260972589096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1044949476249747652) (lf 1004418177033715754) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175194287) (lf 1098992671575900230) (lf 16175194287) (lf 16175194287)) (lf 3441021)) (node (node (lf 12416524455) (lf 7379535394676855488558) (lf 12416524455) (lf 12416524455)) (node (lf 8929188018558074372242) (lf 1004423676470984774) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905641238713) (lf 1117002671837872200))) (node (node (node (lf 1368199) (lf 138546787024912) (lf 1368199) (lf 1368199)) (node (lf 31339772796967) (lf 9298167921729048674362) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218709) (lf 7748515297854340235284) (lf 139103322218709) (lf 139103322218709)) (lf 3293453)) (node (node (lf 10537312403) (lf 6862972507520915324956) (lf 10537312403) (lf 10537312403)) (node (lf 614467) (lf 1004406080929234964) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1098987173078155320) (lf 16577781927) (lf 16577781927)) (lf 3244369)) (node (node (lf 1826971) (lf 6862972516317008347180) (lf 1826971) (lf 1826971)) (node (lf 114912858300615) (lf 1004423675128807474) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507124957392) (lf 1044956066809086040) (lf 132507124957392) (lf 132507124957392)) (lf 117660831105040)) (node (node (lf 102815948431499) (lf 116559910174766) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510330785941) (lf 1044957723055947856) (lf 121510330785941) (lf 121510330785941)) (lf 16980599003) (lf 1080980471888609364))) (node (node (node (lf 11476770955) (lf 1116994970222805008) (lf 11476770955) (lf 11476770955)) (node (lf 66524279119913) (lf 123159530176596) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827031) (lf 6789167522324991524902) (lf 1827031) (lf 1827031)) (lf 3211559)) (node (node (lf 1319061) (lf 9150422815860589019164) (lf 1319061) (lf 1319061)) (node (lf 1630279) (lf 860285396503117862) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 882808886963765308) (lf 136905372803241) (lf 136905372803241)) (lf 3408225)) (node (node (lf 1843361) (lf 8265042159511796252716) (lf 1843361) (lf 1843361)) (node (lf 53331750363153) (lf 134153237889080) (lf 53331750363153) (lf 53331750363153)) (lf 139104664576213) (lf 963877533915988008)) (node (node (lf 7315234829) (lf 9150548926545760272430) (lf 7315234829) (lf 7315234829)) (node (lf 103367511432038939215151174) (lf 16376389720) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9445872513900345000124) (lf 819740897712504848))) (node (node (node (lf 11544002701) (lf 16107044880) (lf 11544002701) (lf 11544002701)) (node (lf 7010609527555859234970) (lf 138555109113976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 1098986072358551590) (lf 1892581) (lf 1892581)) (lf 3391803)) (node (node (lf 1286173) (lf 94569274638376) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 122606687289382) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 7674737355146901635140) (lf 15772246187) (lf 15772246187)) (lf 3309933)) (node (node (lf 100617059377319) (lf 9298239971626505338924) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033483997203) (lf 1004413780731969604) (lf 50033483997203) (lf 50033483997203)) (lf 16712130775) (lf 900827140072210486)) (node (node (lf 385065) (lf 1008908577555300404) (lf 385065) (lf 385065)) (node (lf 66526963769417) (lf 6936804511016068513804) (lf 66526963769417) (lf 66526963769417)) (lf 2023647) (lf 1116985074618007568)))) (node (node (node (node (lf 1597579) (lf 1008901980485435408) (lf 1597579) (lf 1597579)) (node (lf 133053390700723) (lf 136351656640566) (lf 133053390700723) (lf 133053390700723)) (node (lf 51133398294557) (lf 6936804515414115024916) (lf 51133398294557) (lf 51133398294557)) (lf 17248952545)) (node (node (lf 10403094675) (lf 1080987063388209168) (lf 10403094675) (lf 10403094675)) (node (lf 103916332482716) (lf 105012756414476) (lf 103916332482716) (lf 103916332482716)) (node (lf 1892455) (lf 7453331383668640809016) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 270351) (lf 123156577386536) (lf 270351) (lf 270351)) (node (lf 12175328519691862294538) (lf 1044940128319766570) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8855513644349823500462) (lf 108858899628102) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3383707)) (node (node (lf 15637749927) (lf 8264979110216524578862) (lf 15637749927) (lf 15637749927)) (node (lf 51133264076883) (lf 1004417079669555274) (lf 51133264076883) (lf 51133264076883)) (lf 1121531563521933496) (lf 14228676692))) (node (node (node (lf 11208417415) (lf 927841584031383568) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925158) (lf 131954818023496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520916) (lf 1098987170662236180) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3277077)) (node (node (lf 1237015) (lf 8264925057125391384604) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 1004417076045676564) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 936849884811231288) (lf 66528037642313) (lf 66528037642313)) (lf 3277139)) (node (node (lf 1564815) (lf 8855220876281263800364) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125297862) (lf 134155385323570) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1990771) (lf 107212853116956)) (node (node (lf 1053944579064430763) (lf 131953073193006) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 134705007206597) (lf 122609640079442) (lf 134705007206597) (lf 134705007206597)) (lf 16846250203) (lf 1008923977362178134))) (node (node (node (lf 13624369291) (lf 954873077803057168) (lf 13624369291) (lf 13624369291)) (node (lf 16711622839) (lf 123159664394326) (lf 16711622839) (lf 16711622839)) (node (lf 106390194929471084095537232) (lf 7305739406784581795878) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3326251)) (node (node (lf 1269787) (lf 116558702215196) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768226848834) (lf 846767995786592294) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9150666052579048063144) (lf 891816087560699964) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3514795)) (node (node (lf 15369347241) (lf 119858310889516) (lf 15369347241) (lf 15369347241)) (node (lf 123709085573321) (lf 1004418178241675324) (lf 123709085573321) (lf 123709085573321)) (lf 9298276040563618513108) (lf 900827139401121836)) (node (node (lf 103915460059277) (lf 9298140893534214635566) (lf 103915460059277) (lf 103915460059277)) (node (lf 999917328870719638) (lf 134155385667676) (lf 999917328870719638) (lf 999917328870719638)) (lf 1007735) (lf 927827290380009488))) (node (node (node (lf 5301723147) (lf 981897974504865808) (lf 5301723147) (lf 5301723147)) (node (lf 9224227823600260169882) (lf 9150593980134220103758) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 91266713583654) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 51131384569869) (lf 7379481348182792060968) (lf 51131384569869) (lf 51131384569869)) (node (lf 48933703852101) (lf 1044957720237375526) (lf 48933703852101) (lf 48933703852101)) (node (lf 110016824881924623630630956) (lf 8560226106682844512324) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3252619)) (node (node (lf 127005875314855) (lf 900815587817979950) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438002440724053245970) (lf 1004423676336767044) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577650871) (lf 1008913531129298998)) (node (node (lf 7583686673) (lf 963880277192015924) (lf 7583686673) (lf 7583686673)) (node (lf 67626072694859) (lf 7305757406889440149516) (lf 67626072694859) (lf 67626072694859)) (lf 1827007) (lf 11543085072))))) (node (node (node (node (node (lf 90117) (lf 1080958476085461008) (lf 90117) (lf 90117)) (node (lf 925737) (lf 16107044916) (lf 925737) (lf 925737)) (node (lf 121510733373595) (lf 8560226075896518934540) (lf 121510733373595) (lf 121510733373595)) (lf 8658067553)) (node (node (lf 11745222791) (lf 981901273039798288) (lf 11745222791) (lf 11745222791)) (node (lf 68723570860085) (lf 9298239996915272777818) (lf 68723570860085) (lf 68723570860085)) (node (lf 1089999768121016514) (lf 8560136020396645777450) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3522881)) (node (node (lf 121506572230797) (lf 9150368779262130241576) (lf 121506572230797) (lf 121506572230797)) (node (lf 13490512069) (lf 1004400584847409194) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 134153572646980) (lf 1957999) (lf 1957999)) (lf 3506553)) (node (node (lf 1035927981128999046) (lf 1080959575597154350) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 120410819158163) (lf 134153573490756) (lf 120410819158163) (lf 120410819158163)) (lf 13872528070710259417144) (lf 1008913531397734458))) (node (node (node (lf 4630683653) (lf 102258474123280) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579221) (lf 123157785346106) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718556701) (lf 7453331363877431509012) (lf 68725718556701) (lf 68725718556701)) (lf 3252619)) (node (node (lf 12013756563) (lf 1135043453861691408) (lf 12013756563) (lf 12013756563)) (node (lf 1564855) (lf 122604942622732) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 7305793459875714990136) (lf 16040927463) (lf 16040927463)) (lf 3342667)) (node (node (lf 1319063) (lf 8265096200508301541416) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 846774592856358962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194665) (lf 1044949469739286608) (lf 7584194665) (lf 7584194665)) (lf 3539327)) (node (node (lf 1400875) (lf 7822320302841473335342) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 1044946177043005514) (lf 46734814781461) (lf 46734814781461)) (lf 8389615723) (lf 16644595832))) (node (node (node (lf 13423149190) (lf 1135007169977434128) (lf 13423149190) (lf 13423149190)) (node (lf 3825655861) (lf 117661569302606) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 8117513229723985657876) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 1761431) (lf 10469408796) (lf 1761431) (lf 1761431)) (node (lf 11953940559313576148996) (lf 1044940126843371540) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 101162318233656) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490135)) (node (node (lf 270365) (lf 1135001672419278892) (lf 270365) (lf 270365)) (node (lf 53331750412361) (lf 1004413779926663224) (lf 53331750412361) (lf 53331750412361)) (lf 16443662547) (lf 954870333855924252)) (node (node (lf 4094009387) (lf 9150512897748741242926) (lf 4094009387) (lf 4094009387)) (node (lf 990909030104334484) (lf 120959097602136) (lf 990909030104334484) (lf 990909030104334484)) (lf 70926889492573) (lf 1117012567442522202))) (node (node (node (lf 9887652997286160605194) (lf 1117002666804314128) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11584825526706189451290) (lf 136354072559706) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1153045214564843680) (lf 7231970444888118886438) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3506485)) (node (node (lf 10537361547) (lf 136349911810076) (lf 10537361547) (lf 10537361547)) (node (lf 7896134315035445444742) (lf 1004411579695415334) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255283307) (lf 1098993770416455740) (lf 8255283307) (lf 8255283307)) (lf 3309923)) (node (node (lf 1368103) (lf 8265069181109560524844) (lf 1368103) (lf 1368103)) (node (lf 131955422773448) (lf 1044957721713770556) (lf 131955422773448) (lf 131955422773448)) (lf 1135043461982748884) (lf 1008913530592428078)) (node (node (lf 96218744414351) (lf 9298239972726016966702) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426882133) (lf 16376389740) (lf 66526426882133) (lf 66526426882133)) (lf 2105567) (lf 1134992876326060048)))) (node (node (node (node (lf 155655) (lf 819750793317302288) (lf 155655) (lf 155655)) (node (lf 63225878470707) (lf 1008923970718318644) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029609626) (lf 134149814714380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8657969249)) (node (node (lf 5435957261) (lf 1008923970718318608) (lf 5435957261) (lf 5435957261)) (node (lf 8389107765) (lf 1004396184787566604) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 8560235099588448108586) (lf 7315693637) (lf 7315693637)) (lf 3227973)) (node (node (lf 121508719730837) (lf 102265856147496) (lf 121508719730837) (lf 121508719730837)) (node (lf 14027399365) (lf 1004410480452206634) (lf 14027399365) (lf 14027399365)) (node (lf 16175194347) (lf 909835982286176326) (lf 16175194347) (lf 16175194347)) (lf 3375485)) (node (node (lf 7046766631) (lf 8855256906177794457646) (lf 7046766631) (lf 7046766631)) (node (lf 133605092909203) (lf 1004418178912763974) (lf 133605092909203) (lf 133605092909203)) (lf 13872528070709319761976) (lf 963880277192015907))) (node (node (node (lf 4765048839) (lf 117653515960336) (lf 4765048839) (lf 4765048839)) (node (lf 1387139475112869908) (lf 8855419042361449857082) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 139103053766869) (lf 8560136008302017871892) (lf 139103053766869) (lf 139103053766869)) (lf 3326211)) (node (node (lf 46732801187861) (lf 8855211860285916020764) (lf 46732801187861) (lf 46732801187861)) (node (lf 1597507) (lf 1004393986301149204) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 882806689282687032) (lf 16040911047) (lf 16040911047)) (lf 3490127)) (node (node (lf 1269911) (lf 9150666016837537234984) (lf 1269911) (lf 1269911)) (node (lf 61028197556295) (lf 1004413779524010034) (lf 61028197556295) (lf 61028197556295)) (node (lf 141303419314385) (lf 1044950569250914386) (lf 141303419314385) (lf 141303419314385)) (lf 109964249595920)) (node (node (lf 102816082665643) (lf 9150485876150976970798) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132995510293) (lf 1004418179583852624) (lf 51132995510293) (lf 51132995510293)) (lf 8255135803) (lf 963886881576763476))) (node (node (node (lf 5033517067) (lf 963872580610506768) (lf 5033517067) (lf 5033517067)) (node (lf 8120639543) (lf 138552290541646) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 1044916484659019796) (lf 778319) (lf 778319)) (lf 3440927)) (node (node (lf 14429905047) (lf 9297978754052024352796) (lf 14429905047) (lf 14429905047)) (node (lf 116561655931074) (lf 134155385077780) (lf 116561655931074) (lf 116561655931074)) (node (lf 136905372803301) (lf 134152767504440) (lf 136905372803301) (lf 136905372803301)) (lf 3490139)) (node (node (lf 794657) (lf 102266124582956) (lf 794657) (lf 794657)) (node (lf 53331750412305) (lf 1004423675531460664) (lf 53331750412305) (lf 53331750412305)) (lf 16309182643) (lf 1080971123422527516)) (node (node (lf 59926403964941) (lf 9150539919346505515054) (lf 59926403964941) (lf 59926403964941)) (node (lf 48934106587207) (lf 12818677848) (lf 48934106587207) (lf 48934106587207)) (lf 139104664395965) (lf 1135030264486920288))) (node (node (node (lf 94568470126730) (lf 14362001424) (lf 94568470126730) (lf 94568470126730)) (node (lf 103916399648923) (lf 138553498501216) (lf 103916399648923) (lf 103916399648923)) (node (lf 942187) (lf 1098981674311974950) (lf 942187) (lf 942187)) (lf 3506487)) (node (node (lf 14698111123) (lf 9298239962830412316700) (lf 14698111123) (lf 14698111123)) (node (lf 1646665) (lf 1004417077253636134) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 1044938474891575356) (lf 16040943819) (lf 16040943819)) (lf 3228009)) (node (node (lf 56628540137479) (lf 8855419034664868462636) (lf 56628540137479) (lf 56628540137479)) (node (lf 1728595) (lf 891820491177246788) (lf 1728595) (lf 1728595)) (lf 7986667575) (lf 117660831105076)) (node (node (lf 1071961176664260750) (lf 963870381587218484) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332287332425) (lf 747674509863337996) (lf 53332287332425) (lf 53332287332425)) (lf 2056415) (lf 11274616848)))) (node (node (node (node (lf 1138823) (lf 927837185984806928) (lf 1138823) (lf 1138823)) (node (lf 133603213631667) (lf 119858981978166) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057755) (lf 1098969578475929620) (lf 68725987057755) (lf 68725987057755)) (lf 17249050849)) (node (node (lf 5570207763) (lf 1008926169741606928) (lf 5570207763) (lf 5570207763)) (node (lf 103916399599773) (lf 882810539720867852) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443547845) (lf 7674674294856513683506) (lf 16443547845) (lf 16443547845)) (lf 3162439)) (node (node (lf 8117414157133615939732) (lf 116559507521576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663051) (lf 105014769680426) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 945864779305205830) (lf 16040943791) (lf 16040943791)) (lf 3506557)) (node (node (lf 1384615) (lf 102266258800686) (lf 1384615) (lf 1384615)) (node (lf 8929206032956583854226) (lf 1044957722384859206) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1153058410315284712) (lf 1135017070347386952))) (node (node (node (lf 1630343) (lf 837769590141796368) (lf 1630343) (lf 1630343)) (node (lf 11437512781245968695318) (lf 9298239979323086733370) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123709890928797) (lf 8117450179329202356244) (lf 123709890928797) (lf 123709890928797)) (lf 3326221)) (node (node (lf 14295408787) (lf 7379481341585722294300) (lf 14295408787) (lf 14295408787)) (node (lf 680003) (lf 1004410478975811604) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 909828285704781880) (lf 15503777959) (lf 15503777959)) (lf 3162451)) (node (node (lf 1237135) (lf 7379481350381815316524) (lf 1237135) (lf 1237135)) (node (lf 131405666967755) (lf 1044940128856637490) (lf 131405666967755) (lf 131405666967755)) (node (lf 140753663541456) (lf 127550597431384) (lf 140753663541456) (lf 140753663541456)) (lf 123158389325840)) (node (node (lf 102816082649227) (lf 117659421818926) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704470319301) (lf 122609506025552) (lf 134704470319301) (lf 134704470319301)) (lf 16980598971) (lf 1117009268907638868))) (node (node (node (lf 13624254603) (lf 1135009369000722448) (lf 13624254603) (lf 13624254603)) (node (lf 8120639529) (lf 131955623329876) (lf 8120639529) (lf 8120639529)) (node (lf 1827023) (lf 1098971778707177510) (lf 1827023) (lf 1827023)) (lf 3162411)) (node (node (lf 1515669) (lf 9297996768450533867548) (lf 1515669) (lf 1515669)) (node (lf 47834058006599) (lf 1004400584578973734) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789159081) (lf 882808888305942588) (lf 132506789159081) (lf 132506789159081)) (lf 3440993)) (node (node (lf 319523) (lf 8855337969871575646252) (lf 319523) (lf 319523)) (node (lf 62127843385361) (lf 134155385372728) (lf 62127843385361) (lf 62127843385361)) (lf 139104933028069) (lf 1008913530189774888)) (node (node (lf 59927477723149) (lf 9298122879135705120814) (lf 59927477723149) (lf 59927477723149)) (node (lf 103367511432038939215151126) (lf 1044956072647655516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153060609606779068) (lf 837755296490422288))) (node (node (node (lf 1171471) (lf 16643981328) (lf 1171471) (lf 1171471)) (node (lf 9224227824150620029098) (lf 8265105228598277226574) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 891803991590617126) (lf 1925349) (lf 1925349)) (lf 3440955)) (node (node (lf 33537050976269) (lf 9150359772062875484200) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933703852103) (lf 990896932522786854) (lf 48933703852103) (lf 48933703852103)) (node (lf 1126030764498567338) (lf 891820484265033796) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3342701)) (node (node (lf 96218610196615) (lf 9298276000423524368428) (lf 96218610196615) (lf 96218610196615)) (node (lf 63228026216531) (lf 1004417079266902084) (lf 63228026216531) (lf 63228026216531)) (lf 16712130743) (lf 13087719478)) (node (node (lf 3154452497) (lf 1080966172666970164) (lf 3154452497) (lf 3154452497)) (node (lf 12691900403601495457864) (lf 828739303156154380) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2023615) (lf 783720896249823248)))) (node (node (node (node (lf 1597587) (lf 1080959575597105168) (lf 1597587) (lf 1597587)) (node (lf 133053122240658) (lf 138550679928886) (lf 133053122240658) (lf 133053122240658)) (node (lf 68725718605853) (lf 7674674278363839266836) (lf 68725718605853) (lf 68725718605853)) (lf 3162371)) (node (node (lf 12013707411) (lf 1117015860944044048) (lf 12013707411) (lf 12013707411)) (node (lf 138551150198956) (lf 122604942458892) (lf 138551150198956) (lf 138551150198956)) (node (lf 7986815079) (lf 846777890921480248) (lf 7986815079) (lf 7986815079)) (lf 3162443)) (node (node (lf 221207) (lf 131952670539816) (lf 221207) (lf 221207)) (node (lf 1053962173398212802) (lf 1044957720505810986) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 134153706864710) (lf 1974385) (lf 1974385)) (lf 3408255)) (node (node (lf 1515689) (lf 8855274920576303972398) (lf 1515689) (lf 1515689)) (node (lf 48933972369477) (lf 1004418179181199434) (lf 48933972369477) (lf 48933972369477)) (lf 1153058410315186360) (lf 14362894422))) (node (node (node (lf 13356032135) (lf 963870381587218448) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925142) (lf 7896134315027861192776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008927827197329564) (lf 1098989369685524500) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3326229)) (node (node (lf 5838921751) (lf 8855220867485170778140) (lf 5838921751) (lf 5838921751)) (node (lf 1728707) (lf 1004418175557320724) (lf 1728707) (lf 1728707)) (node (lf 66527500509225) (lf 1098992670636376120) (lf 66527500509225) (lf 66527500509225)) (lf 3293523)) (node (node (lf 1826959) (lf 9150368781461153497132) (lf 1826959) (lf 1826959)) (node (lf 8781650092566125297806) (lf 1004406083345154104) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7986896979) (lf 878301993364799516)) (node (node (lf 1053937981860438154) (lf 136351119769646) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 121510330671253) (lf 1004423677276291154) (lf 121510330671253) (lf 121510330671253)) (lf 16846250171) (lf 1080981571400237142))) (node (node (node (lf 13624500363) (lf 963880277192015888) (lf 13624500363) (lf 13624500363)) (node (lf 16711622825) (lf 131955757547606) (lf 16711622825) (lf 16711622825)) (node (lf 106390194929471084095537184) (lf 7453313359374526644262) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3162419)) (node (node (lf 3959660571) (lf 117658213859356) (lf 3959660571) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 1004406082137194534) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8855486620552901755048) (lf 8560199080687033729084) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539297)) (node (node (lf 1409192) (lf 123156845821996) (lf 1409192) (lf 1409192)) (node (lf 132505178595529) (lf 105015977639996) (lf 132505178595529) (lf 132505178595529)) (lf 1135043461982863588) (lf 1080971124496269356)) (node (node (lf 12684992653) (lf 8855446057362144362542) (lf 12684992653) (lf 12684992653)) (node (lf 1108007568553951382) (lf 127556167499880) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 14093889000144529899614) (lf 963856087935844368))) (node (node (node (lf 5301723143) (lf 1008919572671741968) (lf 5301723143) (lf 5301723143)) (node (lf 1548349) (lf 8043744303011894837332) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 134151559381030) (lf 1990887) (lf 1990887)) (lf 3375425)) (node (node (lf 85835946946058649289785356) (lf 95668786282536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729796874309) (lf 105014501408806) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429734148749317144620) (lf 8117513256112264724548) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3375481)) (node (node (lf 100617059360903) (lf 11677368366) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020455122562727954) (lf 1044942878508122180) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2039929) (lf 1135014320695902262)) (node (node (lf 368681) (lf 1008916274136809524) (lf 368681) (lf 368681)) (node (lf 50033349713947) (lf 846753701665669132) (lf 50033349713947) (lf 50033349713947)) (lf 9445859000902036996286) (lf 927836086473162768))))) (node (node (node (node (node (lf 286725) (lf 1116987273641295888) (lf 286725) (lf 286725)) (node (lf 925713) (lf 16643981364) (lf 925713) (lf 925713)) (node (lf 9224371956933029675210) (lf 1044912086343942156) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056893)) (node (node (lf 13892706439) (lf 1008922871206674448) (lf 13892706439) (lf 13892706439)) (node (lf 68723570860061) (lf 1004384090159480844) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 1098981674580410410) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 121506840682637) (lf 11274715176) (lf 121506840682637) (lf 121506840682637)) (node (lf 14027399367) (lf 1004403883382341674) (lf 14027399367) (lf 14027399367)) (node (lf 7584211023) (lf 1044942872938086468) (lf 7584211023) (lf 7584211023)) (lf 3539321)) (node (node (lf 1035927981531652230) (lf 100067235512366) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133604958691475) (lf 134155385471044) (lf 133604958691475) (lf 133604958691475)) (lf 13872528070710259286072) (lf 1135014320964337722))) (node (node (node (lf 1105927) (lf 109955995041808) (lf 1105927) (lf 1105927)) (node (lf 33538661834773) (lf 131953878499386) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709890978005) (lf 7674692292762348781588) (lf 123709890978005) (lf 123709890978005)) (lf 3285391)) (node (node (lf 14161240211) (lf 92369446043676) (lf 14161240211) (lf 14161240211)) (node (lf 1564847) (lf 134153237528588) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 7748515317645549535288) (lf 16577798375) (lf 16577798375)) (lf 3359055)) (node (node (lf 1319055) (lf 8855392010868080934952) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 1004406082942500914) (lf 1695823) (lf 1695823)) (node (lf 7584194641) (lf 114356457766992) (lf 7584194641) (lf 7584194641)) (lf 107212852920336)) (node (node (lf 90068884532267570048622626) (lf 7896107279136445759534) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 51133264076869) (lf 1044957722653294666) (lf 51133264076869) (lf 51133264076869)) (lf 8389615707) (lf 16913031292))) (node (node (node (lf 1138699) (lf 900822184887795728) (lf 1138699) (lf 1138699)) (node (lf 31339772813353) (lf 119860592590926) (lf 31339772813353) (lf 31339772813353)) (node (lf 794719) (lf 1098993767732101140) (lf 794719) (lf 794719)) (lf 3522845)) (node (node (lf 12282159251) (lf 1080949679992504348) (lf 12282159251) (lf 12282159251)) (node (lf 97926681115941660810297348) (lf 1044957719029415956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205353373736) (lf 134152767340600) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3539287)) (node (node (lf 6509830173) (lf 7379517379178834346028) (lf 6509830173) (lf 6509830173)) (node (lf 62127843434569) (lf 1004418177973239864) (lf 62127843434569) (lf 62127843434569)) (lf 16443662515) (lf 963877533110681628)) (node (node (lf 3020251149) (lf 9298086850338686091310) (lf 3020251149) (lf 3020251149)) (node (lf 1098995421161226388) (lf 122610311200856) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 68726792364093) (lf 1135026965952036954))) (node (node (node (lf 9887652997285959254020) (lf 1135017065582231568) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11585104750433446281242) (lf 138553095848026) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 876645) (lf 7305757421183091310630) (lf 876645) (lf 876645)) (lf 3522869)) (node (node (lf 12550643867) (lf 138548935098396) (lf 12550643867) (lf 12550643867)) (node (lf 8486430125394151096454) (lf 909832139229970470) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 1044938474623008828) (lf 7315742795) (lf 7315742795)) (lf 3342691)) (node (node (lf 30239724199943) (lf 8855364991469339918380) (lf 30239724199943) (lf 30239724199943)) (node (lf 131956429430990) (lf 122608163848252) (lf 131956429430990) (lf 131956429430990)) (lf 8121147507) (lf 109964249595956)) (node (node (lf 131403384971431) (lf 9298276001523035996206) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287348809) (lf 6936642381429482881036) (lf 53332287348809) (lf 53332287348809)) (lf 2105535) (lf 774711497837576208)))) (node (node (node (node (lf 286727) (lf 837765192095219728) (lf 286727) (lf 286727)) (node (lf 92487031301390908245950482) (lf 1135030259721961524) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956382669815962) (lf 6789149498030877360148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056865)) (node (node (lf 10035389081661512728588) (lf 1080981565829988368) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8389107757) (lf 1004400582834143244) (lf 8389107757) (lf 8389107757)) (node (lf 16443580645) (lf 1044928579286925354) (lf 16443580645) (lf 16443580645)) (lf 3260741)) (node (node (lf 121508719730829) (lf 109962437656616) (lf 121508719730829) (lf 121508719730829)) (node (lf 15638012101) (lf 1004411579963850794) (lf 15638012101) (lf 15638012101)) (node (lf 16175194343) (lf 936857580050448454) (lf 16175194343) (lf 16175194343)) (lf 3391869)) (node (node (lf 57728185999399) (lf 9150404811357684154414) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206034056162730178) (lf 108864469663814) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 136905775554793) (lf 963880284506996808))) (node (node (node (lf 1171591) (lf 123151745187856) (lf 1171591) (lf 1171591)) (node (lf 1387141674337476628) (lf 9150566947541339553850) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 121510733455517) (lf 846758101054357524) (lf 121510733455517) (lf 121510733455517)) (lf 3178765)) (node (node (lf 10182981046450943836164) (lf 9297933718055750565916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 565315) (lf 1004396185324437524) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 891813887195267128) (lf 16040911015) (lf 16040911015)) (lf 3539279)) (node (node (lf 1269903) (lf 783720896652492844) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929465358) (lf 105015306551346) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731804368) (lf 134154512171090) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 1597456)) (node (node (lf 96218878664843) (lf 9298059828740921819182) (lf 96218878664843) (lf 96218878664843)) (node (lf 121510330785989) (lf 122609505861712) (lf 121510330785989) (lf 121510330785989)) (lf 16980599027) (lf 981901280086278228))) (node (node (node (lf 9597722763) (lf 1008908577555300368) (lf 9597722763) (lf 9597722763)) (node (lf 3825639465) (lf 117661971955796) (lf 3825639465) (lf 3825639465)) (node (lf 1843423) (lf 1099005862360186900) (lf 1843423) (lf 1843423)) (lf 3490079)) (node (node (lf 1237141) (lf 102265050841116) (lf 1237141) (lf 1237141)) (node (lf 125357748953282) (lf 860280998456541222) (lf 125357748953282) (lf 125357748953282)) (node (lf 132506789388457) (lf 7305793462074738245692) (lf 132506789388457) (lf 132506789388457)) (lf 3318163)) (node (node (lf 1319069) (lf 8855274919476792344620) (lf 1319069) (lf 1319069)) (node (lf 62127843434513) (lf 1044940129259290680) (lf 62127843434513) (lf 62127843434513)) (lf 139104933028083) (lf 1116999920441557020)) (node (node (lf 4094009357) (lf 8265105211006091182126) (lf 4094009357) (lf 4094009357)) (node (lf 65426915254355) (lf 14966161496) (lf 65426915254355) (lf 65426915254355)) (lf 1153060609606975708) (lf 1135043458626453624))) (node (node (node (lf 10470137994) (lf 14630469648) (lf 10470137994) (lf 10470137994)) (node (lf 103916399583387) (lf 136355548954736) (lf 103916399583387) (lf 103916399583387)) (node (lf 942147) (lf 7305793449980110340134) (lf 942147) (lf 942147)) (lf 3522871)) (node (node (lf 12550627467) (lf 6420241649148895789096) (lf 12550627467) (lf 12550627467)) (node (lf 44535120453701) (lf 1004418176765280294) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 1099005865044541500) (lf 16040943787) (lf 16040943787)) (lf 3178861)) (node (node (lf 88859811120685952419553314) (lf 8855446056262632734764) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 50033618231379) (lf 1004411581708681284) (lf 50033618231379) (lf 50033618231379)) (lf 16712130803) (lf 123158389325876)) (node (node (lf 1071961176664227982) (lf 981884780365135924) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526963769429) (lf 1098969577939058700) (lf 66526963769429) (lf 66526963769429)) (lf 2056383) (lf 954855485616750608)))) (node (node (node (node (lf 1204359) (lf 963865983540641808) (lf 1204359) (lf 1204359)) (node (lf 133602945163411) (lf 123157516910646) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555816989) (lf 6936741465019331723284) (lf 53332555816989) (lf 53332555816989)) (lf 17249018097)) (node (node (lf 5570453523) (lf 1117012562409111568) (lf 5570453523) (lf 5570453523)) (node (lf 139100906021037) (lf 1004410478438940684) (lf 139100906021037) (lf 139100906021037)) (node (lf 2007269) (lf 846774592386596914) (lf 2007269) (lf 2007269)) (lf 3211591)) (node (node (lf 8117414157133615939724) (lf 117659019165736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 58829979639883) (lf 122606955724842) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 990900775847395398) (lf 16040911023) (lf 16040911023)) (lf 3539325)) (node (node (lf 15637749927) (lf 7896044228741662457902) (lf 15637749927) (lf 15637749927)) (node (lf 8929206034056095482002) (lf 122608834936902) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9445854497302812360888) (lf 13826023502))) (node (node (node (lf 11208351879) (lf 900819985864507408) (lf 11208351879) (lf 11208351879)) (node (lf 11437512781245968597014) (lf 117661166649416) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 139103322218653) (lf 1098986071150592020) (lf 139103322218653) (lf 139103322218653)) (lf 3457297)) (node (node (lf 14295474325) (lf 95667980976156) (lf 14295474325) (lf 14295474325)) (node (lf 1614019) (lf 1004411578487455764) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 936849883469054008) (lf 1908841) (lf 1908841)) (lf 3195219)) (node (node (lf 1564823) (lf 95669054717996) (lf 1564823) (lf 1564823)) (node (lf 131405666967751) (lf 1044957721042681906) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731804368) (lf 134155988697176) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 136352529055760)) (node (node (lf 129205167055019) (lf 119858445107246) (lf 129205167055019) (lf 129205167055019)) (node (lf 117112149942421) (lf 134155385569360) (lf 117112149942421) (lf 117112149942421)) (lf 16846315739) (lf 1135023667417153620))) (node (node (node (lf 11476787339) (lf 13422362640) (lf 11476787339) (lf 11476787339)) (node (lf 12416639145) (lf 138552693194836) (lf 12416639145) (lf 12416639145)) (node (lf 1843297) (lf 6936804525309719674918) (lf 1843297) (lf 1843297)) (lf 3195179)) (node (node (lf 1515681) (lf 7896107269240841109532) (lf 1515681) (lf 1515681)) (node (lf 56630151028807) (lf 860288695038050342) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835670185) (lf 1098986073834946620) (lf 136904835670185) (lf 136904835670185)) (lf 3473761)) (node (node (lf 352291) (lf 9150485875051465343020) (lf 352291) (lf 352291)) (node (lf 62128917192721) (lf 882810542942093372) (lf 62128917192721) (lf 62128917192721)) (lf 139104933028053) (lf 1116999921246863400)) (node (node (lf 12684992683) (lf 8265123225404600696878) (lf 12684992683) (lf 12684992683)) (node (lf 103367511432038939215052822) (lf 1044957723861254236) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1056891) (lf 900805692213133328))) (node (node (node (lf 3154255887) (lf 16912449552) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150620029082) (lf 8855401038958056620110) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 1098992669428416550) (lf 1990885) (lf 1990885)) (lf 3506491)) (node (node (lf 51129237020685) (lf 9297933724652820332584) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729796874311) (lf 1004423674323501094) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930605) (lf 8560181070686570725444) (lf 68727060930605) (lf 68727060930605)) (lf 3285391)) (node (node (lf 127005338443943) (lf 819750793317351470) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033618214931) (lf 1004418178778546244) (lf 50033618214931) (lf 50033618214931)) (lf 16577880247) (lf 954870335600754742)) (node (node (lf 385041) (lf 1135009369000722484) (lf 385041) (lf 385041)) (node (lf 1794139) (lf 1098979473543856140) (lf 1794139) (lf 1794139)) (lf 1958111) (lf 819749693805658128)))) (node (node (node (node (lf 106662426919046) (lf 1116988373152940048) (lf 106662426919046) (lf 106662426919046)) (node (lf 133053390676114) (lf 8265105215404137693238) (lf 133053390676114) (lf 133053390676114)) (node (lf 68725987057749) (lf 1098979474080727060) (lf 68725987057749) (lf 68725987057749)) (lf 3187075)) (node (node (lf 14161191059) (lf 1135030259721961488) (lf 14161191059) (lf 14161191059)) (node (lf 138551150198940) (lf 1004423672578670604) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274567) (lf 8560136028093227171896) (lf 7047274567) (lf 7047274567)) (lf 3244363)) (node (node (lf 188431) (lf 136350717116456) (lf 188431) (lf 188431)) (node (lf 981897982089117834) (lf 122606955888682) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946281) (lf 1099005865715630150) (lf 62129856946281) (lf 62129856946281)) (lf 3441023)) (node (node (lf 15637881001) (lf 9150422825756193669166) (lf 15637881001) (lf 15637881001)) (node (lf 48933972369429) (lf 111063492919370) (lf 48933972369429) (lf 48933972369429)) (lf 1153058410180968632) (lf 14631329882))) (node (node (node (lf 1384583) (lf 1008906378532012048) (lf 1384583) (lf 1384583)) (node (lf 9076653869361651826838) (lf 8043744296414825070664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9298167940976811344028) (lf 8560226080294565445652) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3375389)) (node (node (lf 1237139) (lf 9297942725255005323292) (lf 1237139) (lf 1237139)) (node (lf 1613893) (lf 105013293285396) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820872) (lf 945857082723811384) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359063)) (node (node (lf 8191210140627507527822) (lf 9297942734051098345516) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092566125265038) (lf 882810542673657912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7718199347) (lf 878304192388087836)) (node (node (lf 1053944578930204810) (lf 138550143057966) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 134705007206549) (lf 1044957723190165586) (lf 134705007206549) (lf 134705007206549)) (lf 16846119099) (lf 1117010368419266646))) (node (node (node (lf 7453250302387237781643) (lf 981894675969933328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 136351858475176) (lf 138552827412566) (lf 136351858475176) (lf 136351858475176)) (node (lf 106390194929471084095471648) (lf 828753596807315494) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3309875)) (node (node (lf 6107144219) (lf 119857237147676) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 882810541465698342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150634525732254580904) (lf 8560226102284798001212) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162467)) (node (node (lf 15302230184) (lf 131952938975276) (lf 15302230184) (lf 15302230184)) (node (lf 132506252353743) (lf 122608163684412) (lf 132506252353743) (lf 132506252353743)) (lf 1135043461982863572) (lf 900815587817930787)) (node (node (lf 103365704237196) (lf 9150593962542034059310) (lf 103365704237196) (lf 103365704237196)) (node (lf 1108007568553853078) (lf 127558314983528) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105595) (lf 1008892084880637968))) (node (node (node (lf 5301985295) (lf 1080977167783411728) (lf 5301985295) (lf 5301985295)) (node (lf 4094124085) (lf 8855401042256591503444) (lf 4094124085) (lf 4094124085)) (node (lf 1892547) (lf 1099005863568146470) (lf 1892547) (lf 1892547)) (lf 3408193)) (node (node (lf 85837127663781805736280084) (lf 7895990182247599030312) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57730333745221) (lf 122606687453222) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429788193594314407980) (lf 1098993770953326660) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3408249)) (node (node (lf 127005875364007) (lf 927837185984856110) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410953392339) (lf 1044957722250641476) (lf 120410953392339) (lf 120410953392339)) (lf 66528440295513) (lf 900827140340645946)) (node (node (lf 368657) (lf 14362001460) (lf 368657) (lf 368657)) (node (lf 67626072629275) (lf 8560136003903971360780) (lf 67626072629275) (lf 67626072629275)) (lf 2105473) (lf 954857684640038928))))) (node (node (node (node (node (lf 548869) (lf 1135001672419213328) (lf 548869) (lf 548869)) (node (lf 1466419) (lf 16912449588) (lf 1466419) (lf 1466419)) (node (lf 8191345281055680184474) (lf 1044912086612508684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658034785)) (node (node (lf 13892968591) (lf 1080980466318344208) (lf 13892968591) (lf 13892968591)) (node (lf 4094074925) (lf 860278797688422412) (lf 4094074925) (lf 4094074925)) (node (lf 7315726437) (lf 882798991359115306) (lf 7315726437) (lf 7315726437)) (lf 3178821)) (node (node (lf 103914386137229) (lf 1080956277062271016) (lf 103914386137229) (lf 103914386137229)) (node (lf 15638012103) (lf 1004406082405629994) (lf 15638012103) (lf 15638012103)) (node (lf 7584210991) (lf 1099005865581412420) (lf 7584210991) (lf 7584210991)) (lf 3187075)) (node (node (lf 1384489) (lf 7896026214343152943150) (lf 1384489) (lf 1384489)) (node (lf 133605361377491) (lf 1004413780866187334) (lf 133605361377491) (lf 133605361377491)) (lf 13872496543862660726840) (lf 13423370312))) (node (node (node (lf 4764852231) (lf 426000) (lf 4764852231) (lf 4764852231)) (node (lf 1387141674337476658) (lf 138550948364346) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 139103322218715) (lf 7748479269057321205780) (lf 139103322218715) (lf 139103322218715)) (lf 3293443)) (node (node (lf 14161436819) (lf 774704901304713244) (lf 14161436819) (lf 14161436819)) (node (lf 499769) (lf 134155385012236) (lf 499769) (lf 499769)) (node (lf 15638257863) (lf 882806687940509752) (lf 15638257863) (lf 15638257863)) (lf 3440975)) (node (node (lf 1564833) (lf 9150539916047970631720) (lf 1564833) (lf 1564833)) (node (lf 44535523139655) (lf 882810542271004722) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584161873) (lf 1099005866386718800) (lf 7584161873) (lf 7584161873)) (lf 107213926793232)) (node (node (lf 90068884478223274941366282) (lf 8265042160611307880494) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133264076821) (lf 122609103372362) (lf 51133264076821) (lf 51133264076821)) (lf 8389615675) (lf 963883583041880142))) (node (node (node (lf 2885787659) (lf 12482723856) (lf 2885787659) (lf 2885787659)) (node (lf 66524279136309) (lf 123159127523406) (lf 66524279136309) (lf 66524279136309)) (node (lf 778331) (lf 134150351421460) (lf 778331) (lf 778331)) (lf 3359007)) (node (node (lf 14429642899) (lf 1134992876326256668) (lf 14429642899) (lf 14429642899)) (node (lf 11953940565910645915652) (lf 122605479493652) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803303) (lf 1044936275868319800) (lf 136905372803303) (lf 136905372803303)) (lf 3277145)) (node (node (lf 270353) (lf 100067101294636) (lf 270353) (lf 270353)) (node (lf 44535523123217) (lf 105015709204536) (lf 44535523123217) (lf 44535523123217)) (lf 16577880275) (lf 981891931620196380)) (node (node (lf 7315234859) (lf 8265096203806836424750) (lf 7315234859) (lf 7315234859)) (node (lf 1098999269653250196) (lf 127556167467096) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 14020102025499227422780) (lf 1080987068958376032))) (node (node (node (lf 9887652997286160605188) (lf 13825064976) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11585104750433446215706) (lf 131956428636256) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 876647) (lf 846767995316830246) (lf 876647) (lf 876647)) (lf 3359031)) (node (node (lf 14698127515) (lf 9150512887853136592924) (lf 14698127515) (lf 14698127515)) (node (lf 8486466154191170060422) (lf 1004413778718703654) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 103361341489212) (lf 7315742763) (lf 7315742763)) (lf 3178857)) (node (node (lf 56628540203047) (lf 8855392013067104190508) (lf 56628540203047) (lf 56628540203047)) (node (lf 1080987069898670280) (lf 134153237921852) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8121147479) (lf 1597492)) (node (node (lf 855780147877691534) (lf 837769590141796404) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526963769431) (lf 1098959682334261260) (lf 66526963769431) (lf 66526963769431)) (lf 2056439) (lf 783718697226534928)))) (node (node (node (node (lf 155659) (lf 900815587817930768) (lf 155659) (lf 155659)) (node (lf 92487031319405306755432466) (lf 1135039055815114804) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810525) (lf 6936723450620822208532) (lf 1810525) (lf 1810525)) (lf 17249050873)) (node (node (lf 1204243) (lf 1117010363385823248) (lf 1204243) (lf 1204243)) (node (lf 8389107741) (lf 1004403881369075724) (lf 8389107741) (lf 8389107741)) (node (lf 15638241477) (lf 1099005863836581930) (lf 15638241477) (lf 15638241477)) (lf 3293509)) (node (node (lf 6936696433977169445004) (lf 8855337967672552390696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15638077641) (lf 1004413778987139114) (lf 15638077641) (lf 15638077641)) (node (lf 16175194319) (lf 8560226107782356140102) (lf 16175194319) (lf 16175194319)) (lf 3416479)) (node (node (lf 7046897705) (lf 9297978763947629002798) (lf 7046897705) (lf 7046897705)) (node (lf 8043744303020015894674) (lf 122608834773062) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 141303956283625) (lf 1008916280780783688))) (node (node (node (lf 1237127) (lf 131948911951888) (lf 1237127) (lf 1237127)) (node (lf 1499191) (lf 9298140900131284402234) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 1098981673104015380) (lf 139103053766813) (lf 139103053766813)) (lf 3244301)) (node (node (lf 10182981059645083369476) (lf 6715398554930970476572) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 581699) (lf 1004403881905946644) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 891813888537444408) (lf 16577781959) (lf 16577781959)) (lf 3211601)) (node (node (lf 1564827) (lf 6715398563727063498796) (lf 1564827) (lf 1564827)) (node (lf 100949364644900102929432590) (lf 122607492595762) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541480) (lf 1098999269451071570) (lf 140753663541480) (lf 140753663541480)) (lf 116561319460880)) (node (node (lf 129204361732267) (lf 113261375242286) (lf 129204361732267) (lf 129204361732267)) (node (lf 134705007206611) (lf 1004423677142073424) (lf 134705007206611) (lf 134705007206611)) (lf 16980599019) (lf 1008922877850550356))) (node (node (node (lf 10403029131) (lf 1080966172666970128) (lf 10403029131) (lf 10403029131)) (node (lf 8120639541) (lf 119860995244116) (lf 8120639541) (lf 8120639541)) (node (lf 1827035) (lf 134150351585300) (lf 1827035) (lf 1827035)) (lf 3162407)) (node (node (lf 1515671) (lf 8855274910680699322396) (lf 1515671) (lf 1515671)) (node (lf 125358554259650) (lf 1004396186532397094) (lf 125358554259650) (lf 125358554259650)) (node (lf 136905372803273) (lf 7748515319844572790844) (lf 136905372803273) (lf 136905372803273)) (lf 3375457)) (node (node (lf 15100813469) (lf 7600959372857044434988) (lf 15100813469) (lf 15100813469)) (node (lf 62128917192777) (lf 122607895412792) (lf 62128917192777) (lf 62128917192777)) (lf 136905641320661) (lf 1135014318951071772)) (node (node (lf 7315365933) (lf 8855401021365870575662) (lf 7315365933) (lf 7315365933)) (node (lf 48934106587159) (lf 16376127576) (lf 48934106587159) (lf 48934106587159)) (lf 1153060609606975676) (lf 85765396856848))) (node (node (node (lf 11543879818) (lf 15033171984) (lf 11543879818) (lf 11543879818)) (node (lf 102816351084699) (lf 138554572243056) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 882796792335859750) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035)) (node (node (lf 14698373275) (lf 6862963506918730334248) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964805) (lf 105014501244966) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250155) (lf 134153035939900) (lf 16846250155) (lf 16846250155)) (lf 3244397)) (node (node (lf 88859811084653856798556166) (lf 9150666019036560490540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 63228026200147) (lf 909834889686761540) (lf 63228026200147) (lf 63228026200147)) (lf 16712130791) (lf 138551552344116)) (node (node (lf 385069) (lf 12482723892) (lf 385069) (lf 385069)) (node (lf 66526426865737) (lf 8560054939110678544396) (lf 66526426865737) (lf 66526426865737)) (lf 2023663) (lf 1080956277062172688)))) (node (node (node (node (lf 1204363) (lf 981880382318559248) (lf 1204363) (lf 1204363)) (node (lf 102266796662930) (lf 131953610063926) (lf 102266796662930) (lf 102266796662930)) (node (lf 68725718605909) (lf 1098971777499217940) (lf 68725718605909) (lf 68725718605909)) (lf 17249018081)) (node (node (lf 10134659219) (lf 1135026961187029008) (lf 10134659219) (lf 10134659219)) (node (lf 139100905906333) (lf 1004418175020449804) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876165) (lf 7231970454783723536440) (lf 1876165) (lf 1876165)) (lf 3227975)) (node (node (lf 270359) (lf 119858042454056) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 1004423674591936554) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040714415) (lf 1044943972181147718) (lf 16040714415) (lf 16040714415)) (lf 3359103)) (node (node (lf 12416524455) (lf 8043618181331607306286) (lf 12416524455) (lf 12416524455)) (node (lf 1744981) (lf 134155385487430) (lf 1744981) (lf 1744981)) (lf 1153058410315284664) (lf 14227767331))) (node (node (node (lf 13355835527) (lf 12214255632) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957927) (lf 123158724870216) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053717661) (lf 891794095985967124) (lf 139103053717661) (lf 139103053717661)) (lf 3490065)) (node (node (lf 116558702747794) (lf 7895990175650529263644) (lf 116558702747794) (lf 116558702747794)) (node (lf 1630403) (lf 1004413777510744084) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 8560226100085774745656) (lf 66528037642343) (lf 66528037642343)) (lf 3227987)) (node (node (lf 1826967) (lf 8264925065921484406828) (lf 1826967) (lf 1826967)) (node (lf 131405666967695) (lf 122607492759602) (lf 131405666967695) (lf 131405666967695)) (node (lf 140753663492304) (lf 134155988729960) (lf 140753663492304) (lf 140753663492304)) (lf 878294296783290396)) (node (node (lf 837765199746654346) (lf 123156980039726) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 134704470319253) (lf 115461539430482) (lf 134704470319253) (lf 134704470319253)) (lf 16846315707) (lf 981902379597906006))) (node (node (node (lf 11476885643) (lf 927851479636181008) (lf 11476885643) (lf 11476885643)) (node (lf 136901614297257) (lf 119861129461846) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555800657) (lf 7231952430489609371686) (lf 53332555800657) (lf 53332555800657)) (lf 3309867)) (node (node (lf 101165808402580) (lf 113260167282716) (lf 101165808402580) (lf 101165808402580)) (node (lf 47834057990151) (lf 860290894061338662) (lf 47834057990151) (lf 47834057990151)) (node (lf 9150666052579048063176) (lf 891816086218522684) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3490145)) (node (node (lf 417827) (lf 116559775957036) (lf 417827) (lf 417827)) (node (lf 12396716465226540187664) (lf 1004413780195098684) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 136905641205973) (lf 1135014319756378152)) (node (node (lf 11611234445) (lf 8855419035764380090414) (lf 11611234445) (lf 11611234445)) (node (lf 1108007568553951430) (lf 122610311331932) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1056887) (lf 10469212176))) (node (node (node (lf 5301739535) (lf 963883575726948368) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150619963546) (lf 8265123242996786741326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 1044926379995103270) (lf 1876163) (lf 1876163)) (lf 3522875)) (node (node (lf 51131384569877) (lf 6862972514117985091624) (lf 51131384569877) (lf 51131384569877)) (node (lf 57730333745223) (lf 1044940128051331110) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429788193594314408036) (lf 936856480538820676) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3482023)) (node (node (lf 100616656707719) (lf 837765192095268910) (lf 100616656707719) (lf 100616656707719)) (node (lf 102157552558725185994768402) (lf 122608700555332) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16577781943) (lf 963877534855512118)) (node (node (lf 925743) (lf 954873077803057204) (lf 925743) (lf 925743)) (node (lf 51133398278219) (lf 7231970430594467725324) (lf 51133398278219) (lf 51133398278219)) (lf 1958079) (lf 900814488306286608)))) (node (node (node (node (lf 1409392645) (lf 1135002771930857488) (lf 1409392645) (lf 1409392645)) (node (lf 1089973376620322962) (lf 9150666024534118629430) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53332555767837) (lf 7231970434992514236436) (lf 53332555767837) (lf 53332555767837)) (lf 3195139)) (node (node (lf 12013723795) (lf 1117024657037197328) (lf 12013723795) (lf 12013723795)) (node (lf 138551150084252) (lf 1044940126306500620) (lf 138551150084252) (lf 138551150084252)) (node (lf 7047274535) (lf 846777892263657528) (lf 7047274535) (lf 7047274535)) (lf 3260747)) (node (node (lf 10551960966120767406094) (lf 138549740404776) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1053955576127045770) (lf 134155385258026) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 70926084186217) (lf 1044946171204403274) (lf 70926084186217) (lf 70926084186217)) (lf 3473791)) (node (node (lf 1908905) (lf 109962840309806) (lf 1908905) (lf 1908905)) (node (lf 51132995625029) (lf 122609103208522) (lf 51132995625029) (lf 51132995625029)) (lf 2056315) (lf 15033983072))) (node (node (node (lf 1646727) (lf 1080963973643681808) (lf 1646727) (lf 1646727)) (node (lf 9076653868811560468630) (lf 8265105225299742343240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 936830093601931284) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3391773)) (node (node (lf 1237127) (lf 819740897712701468) (lf 1237127) (lf 1237127)) (node (lf 11953940565910847266882) (lf 122605479329812) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 108807751488355205487820840) (lf 8117513249515194957880) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408215)) (node (node (lf 1318945) (lf 11543150636) (lf 1318945) (lf 1318945)) (node (lf 8781650092016033906830) (lf 1004410481391730744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577896691) (lf 900827138327379996)) (node (node (lf 1053944579064422538) (lf 7896134300734210031662) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134704470204565) (lf 122609640243282) (lf 134704470204565) (lf 134704470204565)) (lf 2072701) (lf 1135024766928781398))) (node (node (node (lf 1155085) (lf 1008916274136809488) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 123159932829786) (lf 1531963) (lf 1531963)) (node (lf 106390194929471083827036192) (lf 828753598149492774) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3375413)) (node (node (lf 6107389979) (lf 123155772080156) (lf 6107389979) (lf 6107389979)) (node (lf 127008023060679) (lf 1004410480183771174) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 936852083834486844) (lf 1925227) (lf 1925227)) (lf 3195235)) (node (node (lf 1867944) (lf 136350985551916) (lf 1867944) (lf 1867944)) (node (lf 132506252353737) (lf 1004423675799896124) (lf 132506252353737) (lf 132506252353737)) (lf 1117027414004498644) (lf 900827139535339566)) (node (node (lf 1433647) (lf 9298167915131978907694) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 134155989409896) (lf 53332287348821) (lf 53332287348821)) (lf 2105591) (lf 1080949679992307728))) (node (node (node (lf 11745222795) (lf 1117005965339246608) (lf 11745222795) (lf 11745222795)) (node (lf 4094124061) (lf 9150566961834990714964) (lf 4094124061) (lf 4094124061)) (node (lf 1990891) (lf 134151559544870) (lf 1990891) (lf 1990891)) (lf 3440961)) (node (node (lf 85837127663781805736280076) (lf 8264925063722461151272) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57730333810761) (lf 134153237741606) (lf 57730333810761) (lf 57730333810761)) (node (lf 13429788191944845590572) (lf 1044942872669519940) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424633)) (node (node (lf 819750800968704134) (lf 963865983540690990) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 133605092925651) (lf 107764958199876) (lf 133605092925651) (lf 133605092925651)) (lf 70926621024345) (lf 954870335869190202)) (node (node (lf 925741) (lf 14630469684) (lf 925741) (lf 925741)) (node (lf 104576584825608357357961242) (lf 882782498684698636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658067577) (lf 963864884028997648))))))
set_option maxRecDepth 524288 in
private def p19930 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xacc1bb432d88960cb2341c6850d0519de34286768cdb1a1433646658d0a199208fc6d9023d190e36c86428d571b6435546798db21b2a31bc6d90c6d004633c80108c6719e431946278d9a189a318c6cd0c611aee36686ba8d531bdc35446618e021982360c7010d811bd6387870c8d931c3c36446718e1e19c2370c7190dc118ae38c862a8d7b1c6435e46a58e321a92337c7190cdd199e38c86668d8f1bd436346b18df21ac234ec6f90d3918be37c862e8d5f1c2435746dd8e0e1b7230dc7070c351ace38386b28bb71c7c2ed471b8e46176a38bc71b0bb51b9639085da8dc71c742ed46e18e2e176a237c6e108dd1b7e36f846e8dbb1b74237464d8dca11ba325c6e308dd047e326811e8c8f192c08f462b8c8e047a008c62b0021189e31380108c3f187c008461b8c3600426f8c145088a1174368870f0e1a169c2e34def87760b3a1ffc44707fd0f4622483d087a711241e943d588920f52197c44b065d0c66158831886f70acc1bd445b888a116a22cc44508b1310e1d48c429bbb052c6ee4463889a118a6e3c44d1b8d368e2288da29b870aec6e14d81896636026cfc4e91b3d18fe15c863e9b07152c6c14d7b829e35ea6b8c0331ae10c7e15c831e9aeb0abc6ba4537854a14da6aac4971aa907a615281e8867f114c19f42cd856a0b32202c44f08090b2e15a82ca859f0ad416742c9856a0b22191c2b906450c7615c831c86370ae418d433988a60ce219ec453067908e61518238847b0a8c11e423f854608fa1c6c2bb071909e6150827884e70a841394271854209c21cac2bb07290e3e15d838e85cf0adc17343dd88a20f721edc45107b508ee151823a8ac701fc2b142e9856e0ba2172c2b705c90b8615b82e085c70adc171432185720c821c9c2bb07250f5e22883d687b311441ec4461889a1182206c44f081910262278408880f113c203440b889e102a6f1c2b71bc5377e12c8dde9b7f0aec6df4ded892a057a6aec4511ab935961518d649bd700d40c046498c92047a6f4c02305891b0e36c86c28cd31c043344de78a2214ba6f2c0e5021d378e01d84b305d13786041807f00390b1615682c49bbf0a8c2b980c104753776222860d08b5376e218846087230aec1c84dd38c0e0fb420f8dd31bb3051436d80fd0c8b1a143224c6781be16ac1b683fe88bf111422f492987da0f8c4944c11895213725f5cc1118ce03cc5f54dd78a1a142c2414dd58da61bfe38086fe9ba711140a2841f08b533f661a8d03073a33f26cac2ad004602bc6ca82c48723152c1c84dd185760ad41e24c6b98d6304c0798bec9b9f18442e74dcd95962f041d18b849b97054406b4391814e0e426e4c44d02a2184c2304275854209d26e3c15108c13716273804708de069c37286598cf219626e1c09d0725370601881829b7f113c228838c9b7b12c425685fa841b055c1064dbb818208f213bc2a104ed36e615085b304ed36de278805b037936d62ff85c683db0a940f64db3892a05826d8c489098536be0f48dad8a2a144c24143f387960fca160c2ad058136ae0aa80470351118e1af861908c5194e0e58652830b064411d81849b53179c2ee859a9b4f2984537841314cd369630085c69b47030c1ed4da18042366a6cfc155009606a26cec1db02c1366e24582c68ca7122c27382ad02aa011c01081a90ca60b1a347c6cd0d1d366624b815e9b2f12542ad4d958d2218ee33c863a997b12cc65e4d9387da116a6c8c6050551363e156848b058536362d6860f0bf5362e15b845308a20ba26c4c04b034d361e0d681af0641196e383865a9b0b256c27a8a6a9b07029c1ca4d81846e32f210ac01d1a8e085411d463f80a60c722d7c70f0c7d16b62d785ad09050c7e029831e8677114c043833a9aff1a0436bc6d90dad35f62d580df04c935ee226843308c135e62aa85d09aef152c053821a9adf11bc6b784fe9aeb128401582dc8b3b144429945998b3a177c2cc4d73892a33126b8c47708e20c141724d6f8dda1c1c36e4d6d89ca13ea6b5c4e7039613ea31cc14d01ad189634686250c7202b26b4c2c31acf13fc6b1c68b0ddf1be437746539ac6194a6b2c579019608ea6b1c7070d0d188e34586230dde358629184fa9abf0344066813c9abb15e406583da9ab71bd431c469b8d361c1c3164d598b1a163c2fd4123824a048c0f685ef047914de28881ec82bb12440ae4501889a118a04cc2b9013113f6280846509f914c629885e10a6d355e27284fe813313c402d831e812f026404b813c8677145c19d41eb854a07aa6a8c4530a2e0cfa0e4c1c91aa1355624884951a0d1a6636686988d271c1c34d461d8c3a1a4a350c2b50d41354e38386529aa3001400184e7034d353e061813c8d73189435c46e98986188631086e88d2b188434a4d4d892e05826a5c4ff0d361c1c37646518e121942350c493077e0b3a0f3c2a503cd18a631486a08c9f1c1c3274d498daa18d637b86349a8f0324062801c817f02fc05e801c997b00ec0c145638bca17840d681ea8abb158c23a855c994b32f41cc83a5194932f6653839f1979331e2938525198d351604d85450435338e15d8ce30f321e741b6879a901b07dc102880c9a8714942938cea946f28dc1aa88549a831d840fb87a09a7f17942f18035007204f269ec1f7040a2072621c39b074a310a69dc2ad07520b0269cc14b0551) (ReplayFast.packedGroup 6 0x70411181a500063a4c15082a303ae076c57d8acd15ae139c5728aa91ca22b44110826115aa06a40ce8d5315ee1bb4579c4871ac1083e0b0849515fd06960d2820f04472bec74985f70bca0a94111819f15ee14bc2918ae983ea260a111cafb1d2617dc2f2819f15ee14bc291882e841f2aa4749820f05420a8c1118e9095cb0a8415182251d2127d62a2821885cf09fc4fa420f83362b520d2caff05460a847288ad1054a12540b081c1041e069417380f11d4a2b9456681d7150e019402280491d452b9656b80f115f607042f682a10bca09844658a8702122bcc2e985c5144d232e0238064834b2bec107849502c207041cb83bf15ba122c37b86870d16354c32d86ef034a36740ea8a87159a011c2738e9e85cf3a4c173825b0bca17cc0cf859a85cf2bec15080b7002e0a9424a855f08fe06fc56684e708f615742df801502c207043508add09161c3c17582e68613096c2cd420f95f60c2431986f30c5a196c6a981a595ae12540b081c105460a847288ad111962a1c0eb8acd04c2139c0d281a9001e0114574820f15e61714572420f892a0a8c1508e5115a20ef42b08539041d2ba62df8ae583ee13f2465cad7092a05840e082a30542394456888cb15e62ba45668ae5077a3a9c7544ae585420a9426f84e5037e016c5724ea99d26157412d82a715a93a9e2df84ff0d42122c56e4e358b7e1582574c26109ce36aa107c4951d260a84152855d0ac2096c23f8ad5037e08845668261041d232e02f85ed05421794093812f0546103c07c85c5022a174c46588d30412231a184c6330de612540b081c10542075457d8acd09ce38d414e85bf09fe13f4243848b0a4a2bdc56e8ae9077e0c241644e35892a058457d86330d220a5c71a855d072e0efc37b8adc9c6b12540b081d5159a070457d84e70c661bcc7498ea709f6121c2458af715ba135471a4ea79d26148c0cf8af69d4b0a8415280f1020e2a1c0328045008e01245668ea395ca13c40df4dc3821202da460c8c10502231a6d8c051036d082e10586dc95df17942f9859a95c30bc424e8db0885f14f404a837885cf2bbc09a85ed025e17cc17c82ef15d22b8417382e507b60cc42a1809d1b86158405b842f08153a862f285f30b2d3a467488ad09d3f0a8427f80651d3b16fc078829c9d370a84151821908ea057a74cce9504b90c3618682cc9d2f150c6e14e958bca17cc2c94e939bda2bfa748c2190a8a2bfa0bfc2a3054a00c40bf4e8f85163642746c5a70dc13a2e14080bb0ad6082412182331b22199c33d4e898c2a13442974e87849e32ea720c01d1bc23902742c5df0bde14ba741c2fd1b613a0607785bd0811319e3018c669cff185c2cb4e7d886639ee30b8d929cf3036c2d382649b730a546dc4d3f8bc234fc0f64e778cd219ca73ac6710e2d39ce2098a629b0b36145334e719a6e16046654e6f8ace1612736c0e1021d028605280a1027939ae1c1843e9457169c2d28a2a9cd313d44af4e678542039409e4e6581ca09da731c517010e0cf2722c0bb1c89398612188409cbf15142af4e2f81ca38ba335c0bb0ad6047c335823282f7020c0bd81ec816702cc00e4e5d86fa0f6a723c5171c8d396e05a81128ceb19d407e4e5983ce06cc6a34e578422378272ac2091af9394e10482649c9b02ec7264e518136085a727c0cb07b9319e22d8c670b8d3936224856b041208cc336871a9c9701dc03a89c29c9337840f6440785760ae42034e47810e07b2722c56b046500be01e80bf005e0072707ce0f0d4d03ae075813c9c87169c2d28a2c9c7b177c2f08e3c8ceb190c33a4df1884237c2720c1ad03d538fe31086de9c7b05c40f68133047938ee1be8d5c9b0f021c6c34e398c661a4271bc6210d110f3e33c80dd0b4a047c1e783fe9c6b0efc1644e3381fe190c3404e31806200726e2c6131b8938be0d58db89c37036c70d4e2d81c2038c00e4e2b81860f7270dc2851c3538a605a80d69c4f019427f8e258c661bca711c5090659388634086d708bd387e01080649c3b1084301845c9bff06ac2ee85e104ee04b46ff4e1b8b4e099a70cc40d1aee09d26a7c4511a9d385e37a867c9c2b02c400e4e1380820d82708c6ab0dc9383e36083d49c1b00f400e4e0b86fa368a0dec1e703da144c0de4e099a8e08f2703c07d065d38162de840c9c070f94169856b01760f52700c0c1047537fe0d581ea9bfb191438a4dfb81be16ac1334df980e604f26fbc0310301053e0a785009beb039c2054df389660b9a6edc14d016a044231bc6370d01371621a8d929b7735fc22e4daf8182035a6cdc61b0d0d364e0a784609b1314440f54d878a2e07aa6bcc033008535a60ed815a9a771bd438b4c678dea1b4232cc68f0c95193632c864c8e4712440af402f8166035a016c02d005e04f2313c6270c951c8628881e88e3f19dc36d471d8cde09922a5c0a70a96087238cc1551b8906160c28180842b0a8c10a470f855a35a2386c2a31b751c261528dae8e0f181c6c94701889a376a37cc44718cd1bde1568d9a8db313a46c446cd8572361a091c12702451b2e3078d78834b05540d241a982aa06a20d3c155034d1176222845c85b30abc16c42dd855e0b720b6c15302d905be0a9816e862f0ac418b420f82ae083a161c2ad05851a160118d3a857f0ab415f42c7855a0b1a1bcc2b306f10b6e15782da86ef)) (q (ReplayFast.packedGroup 6 0x1a7c35c837b16512e4e01082c70d0e1a4434586930c661bbc5c94bd583962e845bc80210a4637ca5cfc4991b162e425c3c3b717360acc5cf8397012a0de400883cb004a2e1c15b80b2977b151404d821c97632c2c5878b170912008416386870d221a2c34986330dde2e4c58e4ba5876e0efc1cb85e3089a11442f8844f16c62e945bb8b7516e22de41fb84e514ae297c6cf83e70d3e298c35c859b04b20dec6a28b28974b03e424382ad1b421a2c3778ba5174213946d981c11ac12e961568da10d161bbc34886330d0e1a4c01080f9090e2e4c07c85f50bd6178c6d981d50ba62d5c29785c50a4629ba5c9c04909ca2bfe18c8aff16fb07046d94aff80922bfa5b1c0f90bc6113422885f1089e2e9c5eb8bcd177e2e041fb84890042295c52f82c707ce1a1c53186b30b3609641bd8d45166d2cd617e8bc49637066c0af46f7919638e437b4ac5889e114c31f46b78056128416d42699baa162207ccbe117622ef45c98bd501f22e941fb8eeb16fa0e7c5ee869d06f62cd41348ac51636351234ec4e50d6e1ae434e868d0632000c37b4b1b9bda04dc2f88aa183263b3a134ceeb16fa2e4c5ea8bb1177a0e7c07c8ba507ee2f74272802301261bdc34386910d261acc31d8d9f06320dec0568aa100962cd407880f716362d8c0ec826897632e4c5ea8bdd1dd62df4228844f0576360c59a8bb1158a008c1d580910dee1a4431d80ad01ea03dc5508b6317c22f260ed8db297630e3c1db8be097272e4c7138bbc97272ec4228845317920f2c5c9803305c6362c020847102bd389e71383af17c13b960198d8a9c4f2f747758b7d176217ac2f1844d089e10e421d80f11c4e2a84084810d158a173c0118ee51db61bdc5278bbd0d220dd431d80ac9c4f113c226843b08722f747758b7d091603e45d284e5009200840e88e269dd72f847758bbd07663b6a775cbc917620f2c5c98a2f88a2114c5174d5b88ae0c9c5234a739402230c20a89fe945f00cc18182e293cf0c2c16643b5876a0e3a07cc0f9177a2766228844f08a60c7418d801708fe0e52184c9e70d2103e6227845301f218fc55040f99dd2178c2f88d5b158a2f745398bd51dd603e45f08ded06121572463c1f713b103e658d85eb089a04c422780b51dde2d8c13b85c501f228bc13e88c69ddf2f8405a8397077e2df4329825f05393bae6ad8ac517ba29cc7748b1b0396139c5d885eb0bc616fc2e985cd1b660a5c77583bf16fa2f24010848b0e1e0f2c76b8b929dd737b424a85e30be2113c22980b7002e0c8c23f83090abd29ce6ad8ac5089a113c775810b1dde10ec2df8397077629cc5be4eef889a113c21f4eeb9dde3bac1de8be09ddf3ba402f85eb0bc6173c776c1dd1b65389e2df8bdd01e2389a775c44d089e10e2774c44f08a6016c27883229dcf172c21e4d5b97ba3b9c00f809305662ec45e483cb073a2e4c0568d671ab60c0c3468da116f93b9e226844f01e203d40798bd516c62f842e5843e9daf11442298ed680f7113c229831b08e60b3a03cc07900f6186a771c451089e3b626b3c451089e114c17082e308f2004c191426984d20a625d8cbb10bea178c6b3852f1dc5359e226845314eb146c1b24a73889e114c31f831b01320c7455084df08f22c6c0098bdd1b16072c5c982af0916359c6d04a5d88a2113c52b841314b90d362288453069a29cc53a834b11192ec65d8845110d611442298ee70696290a773c44d08a22962772c3a317c23b6c5de4ee388a2296a73ac2970ba52a062d58e751ca929ce228845306920d5443b434d889a11442298a7315020d344454ee1829618342d2841305163a3c70b85c69dbf066c6f64edd813a0e521c7c451089e0e3a76dc5431b7d0e3e04e838e9db30aec6c14ed785d6394601982e28b7b16f407782769be713942458e508e0f00ec6f9433d86b60cf2222c445083a1c1c76acdd50b093b4e1d982c89da318542cd4ecf84aa08f2766ce3709813b2e17e84890b0206342614ec9805605ba6cfc0491b3d3b1e12f821c9d8b129c1724ec386f2002c16e4ec186d6103c76045b18b621012760c40507ee293a75fc4f106413af602480609d77139475cc52109f53ade02484e5062d3ad627381cb1b553ace11b81829d6316cc2e7461f8ca2187a757c0c307b13ab617782c29a9701242728d4b062d3a6e150810b1d353aae04880ae9d532d442c24ea7802e01ba752cb0903c205fa751c62b0cf53a7e0ec81a886f702541bd4e9b8b960a721bdc53d06f53a660d48b08955305fc15082a515512d463418704955309845544a2f945e28c420a88d2955307844bb49e78c7602ba45fc2a10546279c13f88be954b0a841518aa904323a6c23a8aa51b3a2d9c153819b16a13a4e0eb81a89d23139c27d4e51858e358c27d4db1802e01b257bc20715ed367e1fb831895ff019420d8d5695bb149c260487d89ce139458c8add1745193624e84c0834b14d4293808b10f905fe0bf81a489d313a43268d9e82ff064c0bf48ed83ea23b257dc2a31d312bde15082a3170627d45934ae5808e018256ec2a1054a2b5e278805b037d2b56045887095a306440af49b183ea26c2566c81103ee21c2554c2a1054627d2543c4cf0b25088e009806c841f124c1dc82ce83530a841528db0834b3a4c0d2820f02b206a45438021003e2b745548aff077e010416441a9841e) (q (ReplayFast.packedGroup 6 0x72c0aa846f0dba35bc31786871196108c6d045c186e629d22b2c4e70396011c0108487089a110c22784530e1e12dc16185c30b82159434386910d16354c31986ef034e232c5728eb909f6106c21080750a3a29dc7088e2294eb3ba407c8a75162a2ddc5e881cb004229e417582f11ace2e3a53cc4e70af6121c38784b70b7e14e46cb4a7581f2160477483bb1bda29d40cd8b0494eb37b453c8db30382125407c857b090e05542738a750d3e157c2ad83970b7e13fc37686f10d1e0afc5ba89570566001a53cc0f90b020bac17b82fd1ace066c6514a7582763ba42fa81eb0bf204dc2f8844f08a611ec29c847f0a8a0c8c00981851b1629d401082fd096d29d62438b6d12ae2b7c15781e10e3112de2738155090e0ab416186870d161b7437784b709f50eee2438b85163e008417e82c30396139c311437380be03e42f185f1092e0dcc03d83bb0b2629d458d8a7894eb2f6422681311726376c18a4373877e01ea16bc00501f22b1c4ec8bbf05ae122453a8b8085af03e40028ac713b22efc7748b1d05ae1e5c22784530636137c2398a75170200841b98687058529f627b8eec86e705545b1837294eb113c229831d00260c6c23c8d8b172a11cc2f585e3089a11443508def0b9a2f5c5e683cb14ba29623cbc45108a6127c24e879686e70acc6a986dd1b5614f412f8b37177a2f8a16bc2eb1ace2e5417b8bcc834b3b5c1788ab4800f139c6a986dd1d6a14f412f8b29177a2e12002c2d7034a29d407c85f50bc614bc010838f1656001455b8b74800b2adc2438021000e000c002845116e2255c272852303a2358437686930dba0c641b9836f170a0ef453e4b2b97022ade1dd8a7e95570d945cc46b7864e1ada21cc44d089e10e421f839701e20b1c71c806494eb0b5c0d28a7517c613dc6f68b6503360a9c5a74a75834a0b5c07c8a75072e0eec1de8ba9170a148c0e88df294eb2aac2728049090e113422781d11ac21bc43188a7495572ea427b8ded16ae0a9c0cd8b4294ff125c1674a7580ca03c421d443d889a113c348868b0c6610f2520cb2b0d1110f6377806509fe03c42df843c875b12241d644f78216113422783bd1dcd0fe61188ade875b0b0c17e82fb17590e3e1d8838e85c738e416141a585ae2adc17183ad15720c9c55c80f90bea178c22981a4875b0eb4559802101f2122417882c30d161bbc226844f08a60fe421c85bf158e139453a84f687f32afc1d68ab3004203e424482f105861a1c30e8399089a1144221844f08a629042be857f15960ebc55d83cb14ae0b745218a5907f60fe4013802906561b9408f814910d52906559802101f2122416186890c420e64226845314ea12f21d6c3ad11c70c2c325c44d08a60d821d6cab9064e113422884531486291c55f83cb15760f7c1d68a4085c72ad453f8ab711c6114c2288ab51bc62aac0a982b101f20e6424480211dae0b8c161868f158e13945c3864b0b7e14e46df8abb06de2df2171c0f9156e00842448397058e0b8c2df8ac7170f1a2c377848909ca148c27b42e3956e0e5c1718ac716fb2adc55a80f91dae114c2288ab51bc62aac0a9839900421224163868f0562192c29c86890c42148c25e857b1b2e2b2a471cab511c629fe5178ab291c703e455f80490912008417e82c30d0e1a4c18c82e389ca2b1a16bc2d705c62b2a1ccc45108a6127c24e8aab1bc62ad218ac8e3082a29a2171c2d705c60c545d48b7d076a178c2f8844f0b262e1c5cf8bc107ee0e6453f4b9f889a2e4c53480b5082a238a5c9c44f14c52e1e2278bb907ee298a5bec2d701f2034c53ccbd10b022d4a526c46b08ce3b0a4abc45108a6127c24e8adf1bc62db218ac2d7170a0b5c18a82e291d311442298af11bc62e3a18ac0f911ce03e45e885f10bc6164c18a858101a62d4a473c49f093a0dd23cbcafd1bc62e521bac45108a62c046f18b96862b008424482ad08a2113c5d48bd1074a0b1c343869306ea1e5c15d8d83071e2ce40ab86dd14c61134229831514f2105405a88e68f2f113c1e08bc107ee29fa34fc451089e3b721bac451089e11ac29c8d9f1dba2f02171cbd905af03e434f88e90d42255c5be82d716f10096012845108a60c1417142d7804203e42448edb177601241588451089e114c5c38a4d149e29043cb82c706e60dd418a86870c361b7401282d7173d2e1e76d8bbb07362f125bec9570bd62df42448b87174a2e4a57fc44d089e106457f4ba59db60e945dc4b939db62e4c5df4b87873e3b025becedb00be17ac22681290262113c5ba83f71d82297c20e841f14ca237408a82971b65255e76d8b9b17422dc41cf85eb0bc611342278b7d149e29444ab8413082a295473a88d891d33b6c02f81290262113c5608ab702222aec1fb8b8711d20e6455f4b87956e2b0476d8abb07ee17ac760844d089e2bfe20f8a5e8d3f1a7c5608ab715fe2b1a595c62109792bfe024839701f2121c2728b2b15760ecc5598021058e1a1c348868b0d2618cc3778afe96571394158839701f2367c34986870dda3684559849316562d8e0e0816096571394579469f872e017c07c813b02620efc1db8ba500ba2ec45b181cb09ce1a7c5de825f1b56194c32b8b7516e22de43148d9e8d3f139c243804702aa0edc1df839717aa1a7c5cd8b71165614f401082c70d0e1a443598b868d3f2e4c5ba83f71b3e) (ReplayFast.packedGroup 6 0xdd457e8487087201ec1dc8b0088733ba45678afd09ce2b1454481cb008e001400f843915bd0dd625a8ac51512001457a8ee9159e0acc17b82cf06ea2b7c2448023058a2b143488a890c6603d40e288ca86eb02a457a844d025204c45628a89022203d41ba845711bd10f621e8b0109260ee4164443d85660bdc0548451025204c457a8b01092610f47698a8902222bb407a83cb11a910f65628ae708a2113c107849315ea0c2c7698aed07960fdc51e430b889a114c1858d5b15d50dd61858aea859f0b3c1ba8b8507522f421bac375059e0e5c76d8b7507522ee21bac2cf07460e745bb42cf892e0e5c16742b386ea11442298de3030a0c14575852708a611446f18a2f15be23a425a807107520614175848900460b143448621087a11c41da82b3098111be054807088db064c0af443d9dca0dd21ddc3a3058d0ed624c8ee5093e12741bacae307320dd21d9c10908750dce038831d826e04a405480d6832f065c6e041a580a206ea0c2c45108a63942038c07101f206940c28ac7092a17d42f585e3026205846ce81d7156214bc13b8523144a09f45014185959601c60c281a5021217ac2f1844d089e10ec21f83bd0b9e076c03841a5830a001454281a505af3b7c55341a5826e17c454781a5047a2a24553838f152e114422783bd09ee35145488a8d044208c44f689eb06da27a20d2c1931bda2a9a0c2c00501f217ac2f18131030a06942df85cd0ba612546f68db303aa36740c381c11b722a2c5518bbd09ce121c2918a8d09f21bb4327819b151e0b5c0c98a8885af127c0f0823102d906960c2800501f217d42f5813b0bc61134098844f034a0b5c1da831d0776075c29781eb04ee0ecc24a8bbd15a20dcc5eb8afd16ca2c7459b81e104c2265c209899886e704c42f58277027617d40f5837316622d7c58b8af50a4609840f0899a86e704ec2fa81eb089a113c2e28adb06e62c1a1ddcdb307650ed607c85f50276178c226844f153a2a8c2e28aa7152212546d981d515a207ac545852f15120dce0f0852313ae104c4ed42d781f217d409d81370bc617c41b9823d05ae2a745518a8f151217145538a911b6635140ea8a8d03d62a2c297823103c2148c4c542d78be2178c16b859b07690b5e6d982d707650ed609b85f106e608f407c85f50bc6076c29783b31a8a0ed45a782a716c90ed61da85c5054e2d2a1dac1370be208f459d8b2515b62d7411885230b02287a1d9cbe317b217145b4437386e60e660c98dec86e72a9c5f18bd90b8a2da418ec1db05af041c14f41a5830a001407c85f50bd6178c098852f063a0b5c0d28a9d17ae076c0eb852316be09dc519827d141d0b5e2fa813b089e2a0c2918aa303ae07ac46341a58382114422782d70a462a8c3cb81db03ae2b145b28b1d174e06940aa82b10576360c1da869f166e2e0429c8261091213a218ec5f50bc614bc07c8db3063a148c5f1431d97b20b5e226844f1b4d06965d383f7177d06165658ac1158e001454280f90bea17ac2f1844d089e36cc0ed85d30a5e148c6d3400783ea266a002c007157e001c0028aca8137061c6cc4005800a3ba40038aad01f20b5c243809b06022aec18e807b156600840d2839b030a0b1218ecee9155a139c0e58047090e0ee45598021034a10e2180c3af1db5026e003849505ae00147748aad01f20e6424383131582026c55d8edb07662acc01081a50aca170c159c18702bd026e16b80071582017c09481310222125407c85f50bc611341b5809b07860acc2968ab90a42115c53342b3889a114422782cd06022ad41e58a5714b2105446d409b85ae001c24a80051dd22ab427381cb01f20e64243807b156600840d2846f0e1e14e471a400781f20b5c24380051dd2113c2298373000e0e3c21e809b07762c2c4ab8b7502aa072c27382b30dbe1c6434a81df063a0c6c00984791b162db417b83cb1aea2b7c0c981808777001416b800708da3ba41dd8b1e88db03e416b8487004200141b98007087a0bf4161868b0dde1a4431986871aa60ab404d840f1dd2178c22185f1089e055402381cb09ce0eec25b8eb500c21c3c46584fb0dba164c12f8e4301b60a140a0851d0a3e126c07e86450e35026e21e838f090e3ba4235853908da008417e82c30d0e354c261853d07762ce458f809b1d8e3ad2261c48700423ba45888047039610e638785bf087111b61c785eb02622dd429e8b85165213dc13b8bbc887b3ba45e883bb80be29f20c2c4e70396011c010843c800f0dcc07c8ee90b82001c58a8b0b0042121c228845305fa0b0c3448621163e37b40c385c315c2127c5868de3159d001e2e0837301f2121c7748155030a11b423485390d3e0eec6f681870c462ddc5ba80070dce130c17582f71ace2db2311c5390d3e11a424380210b862ee429e8b2f177a2f141cf825f0ca5170e17e8e831c6e0b0a1ddc3bb17a106162e0837301f2121c0c28b8511ce11bc5ec418589ce05542438ded030e061434f862316ea255c2e182b3000e359c37382eb0985188e27381cb090e0084317849f093a23a417e8623058506160c384e702aa121c77485f90bea04ec09b85f1089e114c23d847f0a86151419180131b16170c317849f093a0612317c2ad09ce055424386df08de18847418bc48b872dd44ab8b7716da0acc36f82f70dd1061657181eb030911be01082ad09ce)))) (q (q (ReplayFast.packedGroup 6 0x1fea4a5c14907e2117c4a1cd49011924e62508ec88c5f08143fa43b182860a3c6c841bb86821402096c0ab1ba5048e301862e818b0ec46e1407f8e1e01fc0dd86df12e612540c98939025a03144a189ec818b11dc23a85ef024608f44a580c50471250e0ff8a1f128501fe3878973032601fc49c4a1f83fa090c41f49ed97ea0744665493983fe24e24f4ccc71972148c65b40398072060a4cbc0cf027924fe0ff893e92e71c3c374c1ff0dd1231e01d818080ff01bc03f88c692bb07f4438495785522d442c441bd9daa117a096c12d037a079a332c6650e35252e4a581331cb1252e2fb85f50bde04f472b823e928707f4417493f83fa2182320c6610c8124e60fe81ef103524862d38e4c9223248448849239a46148c69249218a4e14946254911987e148c61e48f58bfe1612062c0c5043923ce355870291df08143ff479782961e5a474c1510a0109b61d78da2846b08143fb41178df61c143338683046a045c15441bd84da015c0de470f8e1e2572473c683055123560a58722918f01440f348ad85a60f52453c24f1281201e10287fc900337746bf84f88f2f183471084f88f1707dc499468d840a2012146c1f7040a1fca0ddc1bb0d1a0a340e78495092233b2146c1bb0d1a1b7c146472387e209a6134845e8e3305c42d4428d8bc217a42f784950922173c2ca871912de1c8c24a828c8e33178424a85ef0922165438c8723854e332238cc491193a1c644b9824f12851c6624a8e6903ca24fa387c2050ff1019e2b4858880c7173c10288068007019c00180628dd307ec48d46dd860e00cc762469586962592346c1bb092a124469b41bb892a06ec36f86e9096a17bc2f085950a461a340fe882f049e227a346c1cf194119ae40181f512710a364a081e5849e32820ddc495037617842f485cf19de07fc14641bb8dbe12d424b84950376061c677868d0a4e34a40f2869503ee0a9c62f8cab195e00ac1dc864f0dce1c8c57041e58bc217a42e786dd03ee0794145871883cb17a44a1892d051e079473288a6837712d42f785e1092a16542f485cf19de19ac0dd870f11e60a9c391ce7119851c66144893d115a0794732470f8316063c62f41bb8bd211dc0dd827701da03a4718466b8cd6080c47a828111dd1ba6291895c8dbf066c0ad46dd92c20a044a546d985e22fe2363c333063d1ae62338af28d6b00cc172428d851a0a1c507469f9d9a0b0a346c5e90bc212542e7868d12e11a5619a8d70837711cc23881ba8d1b0a2c4a0466b92e20a044a641bb83ca060400981ba846f11d423882371d66005410f4653889219aa10ac48104290eee01183ba8c8b008475644458bfe1112317c2831be10b6624482d88c57127c765462380420b1a2e1c48b1aad17062438eba897b020c69f4177839612f2064c0c902ed0dde1cb83768b530304767433d8a1e0cf22b2c2851cf114ee14a8e2e8a73051470e451f8c261c0228ec1550db113e63068d38876f0edc74b400d801a2be2274c4971b39130e488834b123112f602384e7034d12de08580b68937025c05b44998af2393a247c4a3094a17ea186c48f061911161f6844486fb10b41be44578ad208ca21ec051009a07aa1bec37d081105760cf815c8873347c69883f71a5510260738408885f345468983f71a15100e25582e487f70fec4378347148d0fee1a8834310cd0fce1f98351069e21c21f9c86f06a6299a0bbc17704790ee624f816e874b067c39143999bda057c2488afa86530f9c1944321841208a202cc05908060c82075c44f01d50dde1ce83a9170a3b6c5ba4375828a03f2195c1ff040a2002194c6071cdd0c2e1938a4885bb2ea47748b1e85b30bc46f442af88a2113c20a8a5680f7114446d4079879610ba035c92107ce248a014c3990019009e0c98042801b2bc425a800d004e2b7c21e8070804f12d403884b5004e122400682b305ee0abc1da844d08a2110c22982cf058a1a1c348868d0c3a1acc31d86c700d62bd403d82d915da0f2c1bc83770f1628ec51f82dd0a7616a403c802905ee02b41f9857f01ba051408f862b0dca1b3c194845c85b30c04580407b88a2113c049809115da3b64569406b85660bdc0068451146a103c25a802705660bdc24482cf058a1a4431d80a9057a114422783cb15da0aec6c183b915a60f1c048807b00d603dc5e48ada80d70244056400d85660bdc228844f096a0c2c56f848906ea0e5c00682bb1b062b4c01382c50d2218ec0388b0106022bd4048806b00f701ec544406b889e003422882bb1b062b4c1ba839705660bdc1858adf091212d401382c500e22c042a1839501220c0400b8af50d2218ec05680f101ee01ac0ed8ada80f703d40564027804601c2006c375072e0c2c56f848905660bdc1da8aed0796003435a86b90d2a1a3416e80010589003657682b305a212d4185831107960dd41cb8adf091201ec57382f7055e0ed422684510886114c15f86870d121874349862105ba0b64526800d001200a4013832b0dba0c6429d85a907f60d944358a590a36052425e811f0afe1b921bac30b15be01ec57382b308a2113c1ba8af5074a0ee457683cb07ee29ea1dccedb16010dd61858adf09120acc25a82f7089a113c21d80f100e20b3c01182c50d2218ec5808301015a024c576430b80f62b9c159837506162bd21bac20f160101ee15982f7096a) (ReplayFast.packedGroup 6 0x27c05144378bd2178414b85d30b9e10dc2af44358bd2178421a8e7491b717a42f085cf0ba610c42af471d80ae1c72469c6090551234600d821c895712ac17448cf99be148c66e48038d9e200a462c60912ad22b62f481d904ea1c72455ccc30a463302403c9230a4e149469942399ae608e2401c8c5051e283a38ec4ed037d15462f485e10aa2173a08cc5690231085606482148bab09f4144828b11a514662ea85190e3a0f9c3c645d58baa1f2238ec3f10a31194e1f883e7134902ae0a180aa8bab1ef41f287908a331ee41f4878e891f17dc2f485f50bc2123c11c84730a3103fe0a1880301fe1fd4329863d0baa1c74508480381ba036c51647ff8c12236c3fa80dd01b628a23fdc4f90b0f161c33f41e5851607923fac143051238cc317475b82863a2a394c28904fa2342393c28904fa22c2374c6d1118a09fc4f946d1851209f446746cf8d7a07dc362c289051622f235ec289051623aa356c73f05121d92320c5451b2d0a1e03182870c8214443744641850e07ea286c5f70bea1356027804d02790f564b187ea806f00dc172411d8ace0b4c08e83d4850f0a1c031834383fe2572170c3e9023324dc26a811911ce1b12143c06300fe17bc28785110a1a142c143845502a2118c32089af0bae0b841a18255018208ec0fe81ef0da2204c40a848305a61514404824f19610d0e2eb851108aa26bc28781fd03de1ab4304880b102620542b483e909aa1af437d8e6e850f144428780630c8207bc367804115120fc40fe880910260a1c12783428dc7274433a89ca8da307f439446cf83fa2062356c1fd0496202a354c2350dc51a9e15d82b507811a9637a86488c8307bc0fe881c88b7169420d80dd08b503ee20989fe8157036c05583210c8203ea34ac5290a0119d62f7837f156e375a323c56909a9018e03189928baf0544231850d0a1e175a317c14305120aa2305c92f03ea1fd22c3c6ff0b0d176e1278a3289a7134c1af85308a2b34ec2e3447b88f611fc28c445b81fa37f46da44458b4e3a341a343878bfe05141c343fd8aa217321c3c29108421b4422d43478e16171a142c565050a036c33a42398946135a031c5170a22018c4b2844b00fe1d6c6d689730bc217bc4018077068e1c644a4814706fe25a405d823912de092c1c3896d02a211843808d7b084a25c4455896b051e364406e8ea2870f200c0a38695070d08e62f085ef04710e1e306824b069f0f9c22f82350da50d1e28b851100c62594401807712e6145428185ef12ce0d3c1c38719088a25244a98a7d068e25a41f08936870f145c288806312ca01dc03f875b1b5a25cc2f485e10a0617bc4b7871902a22524280824b028e18242b48341070e25a41f180bb046a0ff433f89711d1e25021c3c1510a020d042258da31c560e1c2a182d112d60cbc35686a90d06176c15485a504f6173c4b84513868e24da1fec567089617a428182350d4e191c371832d01b20ff41898a3512d50d3e288806312ce145c4b2880300ee01fc3ad8dad12e6178428185ef12da1a541a7871904b611144a4859712a6150c1f589371b4625a21a7c511100625b40a485170d2a259c4b280770a0617bc4b7860707da117c36986cf0d4a0cbc16887191c5625244b4824b0469018e03185e102a2140428b8511069e0d8a26ac0bb11590d3e0208972846b1bfc73740638656018c4b985130a2a01fc2f085ef0e4e08d41f583f1100e1a3411cc25b0a9e165a11ac07f0a2a144c39385170a22018c175836703be0d3c4b985e10bde08140a58a3d0da61b0411a82390ff6096c6d185430b2d08e64f682eb02e2095c26a823905c21ffc2a28a4c89ab05c412b8a1e846b145c031807f0a2a1444175836703be0d3c26b8a490d19018e195897300c608d4222c25b09a9018e03189730a2e17bc34689ed0e3218bc22283e711dd11162b483490c16052c1258ed51479018e03185130a2a01fc2f7868d0e4e0fb41bf880680c725cc289851500fe17bc34687270e320dfc6d1862f100e150c2b4824b0296145c4f683490bd217843cb844504f6018a393c2050e4d2ade15d82b707ad1fee3fd87f51c061ffa26ac5e10bde13542cd49738a2225ca2ebc5ef14f9162e1a38077126d0dfe1bf8da28b0f162c2eb85868e4f1c9c24149af83fa07bc4d78a8912770544231407f927607bc0fe807f0a22204249dc07f0a22264a402c80503ea24ea4c9c9930ff124ce49981f50fed2ad612d8ed095630fa449b4aad849a3a3a548c0410fe52a36044813c9517115428787f2951307f44074a838a620104287845506c129f606186b507b91b4636986d10dfe1bd42c285d91b6929ee6918cf705e2343249bc0bb126d29e62d280dd0b8e37f407e493785a615ac49b4a778cd208ca53ac5690e4529361698d10935f07bc40c499383ea24d24a1c9af137a264c4c289b5089617fc2b48a8091db26dc1a589ae8fe70d8429847e5928611720fdc8ed0fca07ec0f887f28fcb23b43f281ef0fcd23b610081fd11d9032e065823e92c71154261495181760f4a4a7cdd908b91a5634a8802926f383c197478b88420a3c400434f869e24dc4a88517068a258a1a7c34f06921e2c28b894e949312e46914a3f8c1a36ec27c4a3d8c16117a51dc5ab1c9928d6213840a823b0474197434386861e5a051c0a3027928ce1448800943f032c11e49ed840a)) (q (ReplayFast.packedGroup 6 0x182441288211052162c41545bd8c12210c440889110ca162e2b482e08aa328143f088a3108221443ad888e84e70a1c0ed804d047214c414380e100ce0a1c0268551029e02ac08682470ad2143c30481d70bd2140c0a381f50d8a234c4e089df0cfe19ec2258e8d0cc2089c4cc820704e515461438239009a019c05587dd107a22e441686090ad218bc33d81db081b140c287887b08961b8428585310d8e1034070889c881b17a42818e8d0b4a213444985bd01de103402888ac8a1b10a46fa44a383ea182473789230b0910ee0fa89bd0516250a1b4c1f512f50cd630488431102214c44b8569089609f4540414f83ea2602086c1f5131102ae39a889a809b019c33a810d1b8a019c2f0867504720544086870111de17dc036804f009a14346a780c1103202ac45084d7048e08140a783e30875053e0a885e10a02010443182cb06c60cd406780a28157054428680c1050e013c0288db90bc21c0402f888b029e22e445b87df0dd2221c055884e829f23bc3048151050e17dc2f4850300a60144027804d0a1a28d46dc8d4f018222e4406410d84721784033867511de0da4086804110c6128c0a788628a5317fc0a3824f1d1e2d44737414f8bc2053c6bd8363066a15741658d1b1a6a0bc468144a3902e0d8c0a7410d86d21784033867511de207c44584a30516364c6bd810d0aba33a21b4c0670cea054456688a111de17dc102806d009e01342868d4f0182206426b824706d20fa4020886286d323bc033867508be200c1b480410a510da62ae8369198914a62ff81510bc217bc2308501081e10941b183351c56206473786fd0dea36d42d281f513ad128e02085e102a214042f7885b06c60fa4329445f83ea278a21dc1f513910da606a80cf037b1434036406780ce08e454140e1928210ea033c4a30c0e017c14385f70bea350403381bd00d2053405f8355008200f4431801d129603846fc41bd80ce0d5403384a31142093c0338369037a0524251860708be1b5431a88a10db61a0c02f808d00ea18bc45d436988aa15420dec04100ce11542518863097208e41b48d2280cf019c6a08287037a01a40a680bf007a385406b41bd88aa1544251888b049e14a40a584a30c0e117c36d868311d608e4455806789461154120825500ce135c2a885690292181c1aa81bc80cf019c294c45507e614a2033c4a308aa1544438860700ce1c0c36b814b1479019e12a88b70482019a2a8c041126d019e03384b90a53010442d44d7840a22f204fc5ef01923804044809f003910ee28586c70bd2178421d44a38082128a21dc1db02b2373c2e9806d1bae013c2a88543081a10ea251c8ef04722a2a247c1f513c909a6303856707ce09a21fdc3e707da1b8c70589c886ff022404f4239808208e20f2c55b03c908e62f78239033216a211cc5e104720dfc0a885010a52123c42f42398bc20fec0a88695047110de4bc897d12fe162c4ba42398472068425188ef09ae22841278d7287f708e40d084a3096a0fec2668529086e191c391c1f5049e092c4ba4647940a07d4121898c886f143c47382870bd217840a381f50c121c8c459864704f60a242e785d30ff6042421b88ed0a8a306c1128c929167051c0fa86090e4622cc4b1828b0f2e25744c44723930225d44bc897d069629d21fdc8ef1142093c4ab42398bc20fec0a886951172068411c43fb917212d41fd8722917322e4127824b104122e67308a0487f7143c43983fb10de215441b856911a91c8e477888b049e12d447788b70ad21c8a459c1f511d90fee1fd8854915f263c4e289ad0b16274a3fdc8af11721fec4594963931e277c4d687fb8ad2092c3fd472391de182442d867502960fcc391495d8ad2092c4624957926e35cc26b48b7916e20fa3fdc1490ff5239e0fa89ba91ab182446a47fb8c0e0d443914647918a1fec2b489888b131824473858902861c0c3ea87db0fb21f4436186468fc71f8c145828f0f9d1f8e3f182891061250600c806c924715a44c3451383ea392c4c689ab1386144c4e848e78c12234c5a885888ebf07d43af48bd83ea262a45bc1f71015222e4458808916322bc45888bd124222da450c20515d1222e0fb882e891f123c49b435586aa22260fa89b8910b20bc13e884e903f207c0fb88a086b30d64474448f91de123c40b8863840a239a40bc5e10bde0fa437181511c560cd4280480d83ee20344058809102a28ec40b485f91de17842f7848f10b60fa40a885010ca70cd4715865290b7248c43048198dc6194e32988148ceb206433a46e383ea1b8a40cc20512811b8e10289ce8ceb206444c465383ee22321bfc937099a0dfc37186530cea07d44d346758ca60fbc1f481f5139a19d44e3465383ea0fb41f886530cea268a371c6e310be0fbc1f488850cea222a371c3e707e20fb442d867510b10dfe49b837f0e6a1b8c0fa89aa8e6b07d44ee46e387d60f940fa86e286ff17bc431889b0e6a0f946eb83eb111e0dfc444493791de24dc102894107e2239a4a0c1f513b524de49b889907e2218249bc81907e2248e0fb880e91df23bc69e81f513c123be69e889e91d720bc31787de8b131624033856710751b1646881f50d8a2602468c82d05121f7240cc1f7103122b66bb88ac842b17bc10a823b11a2375a473c1f513510ff62f485e107f9028e6568cc105e2329a04fc5f70bea) (q (ReplayFast.packedGroup 6 0x178428181f5028e1c8c304843701fe3a3c145867f0d0219f437f86ab0dea128c28084610682103c2e385c90bb216842d18583090e042c03b832d065e0ac424e82f70c9a1d7471f410b937e0fa44d0405d822e03a40408007009a0a1c45c805c81d30204143804d052a05640ee88db03621204074405d82a217840dd84d30bae054428785f70bd217d4281811b025a01f414980e500ba043c13a813d0152081c039822b0cc6197c3558667065e21ac1698e45106901f6281850f023617843f185bd00ce1184435840f089618241f183e910b21f544078425028618bc03e885d079e1a02033c6090232019c41d87db0ad23aa431740678c12019c73787d502161c1208cc6091016205408c880e825b182444088771072215c224856701760fa473787030df61c1436186e10d060f4c2d2862f06d621e43ec84291d01046e4148821101220ac412807d1561045e4738872821b15a430486fb022e199c33781e108ae046c131410b8d0618ba076c21301d902e614580b881db05646eb40db8c0e0d3a05cc5a7046902161f3886a8103001c287819f1521017606080bd0256077413a81b100a3086c24080be800f17840288287000e10d40a8870100ba066c0a885f70bea178428080d70082126c19b836280bb014400381511a820134040805d0bc214042308427025902061438051000e17840a8870114fe056456688a111de03040278247009a020421a85bf03822b5c10286e903aa236c23d832503362fc464f8c99192e122c6a5408180a2001c1438d41009a036a003c5e1159a228402881511a820a1c026813f0102021400381bf03ba05446c9810b0336035a003c5e111de140c06180c11032013c08684490bfe08141458a2b046a001a040c8ef159a228409f805102a2013414386cf01020a740ee81bf0186030440c804f048e02e42ae80ec8173159c22485ff02a217842818461081e10941028a2b0a29020656688a10d9e23bc02682870382097c05c804f048e02042ae814f03362fd46658c8109ce3ad46a9819f0dda2bcc664414f959a2284477804f048e0a1c0ea80ed83363282070c08b17e902062f0805102a23504026850108c21094070812d00ba066c2fb85f5005e035c07680411abe02041b1405d825604cc02e80be825b13ac199831a81c301440a88d41050e06c40cd802e81b70a540ee8159036203a446d40b98bde0852028c5e111de013414385e90cea181c56688a1029206f402880b9029a0a5c2e981dd06aa103c0df845d018603043698819009e1bfc123832881730a1c4778acd037a014433a88a11a8217bc0fa8205049e1b444cd88bb09f2036c33f867b025a19a433789c90172013c12a85a91c0205e4103854b1afa275c0ac80e08173082472284571caa1b8c05c8e5d13ad014633a88a10bde04fc028814e837f17dc2fa84ed037e1c7402a813c846b15a412382090e3619b433b8457042f046c1324051829217a42f781f5040a0a2c1278ee11336275c2d383fb024201444e441bd8bc22b3445086751a8223bc143804d0bd217bc04281bd052a173c10b85d281d317a42f085cf0a8a09d40748e0c842f103c0fa82051176176c1f383ed0dc609b44e440858bd217d42f7814d01ca0a4c732810f04ea06c40588e15017e0214733421581822a820a7c14f0ce906f62f788ef0cea2b340a7c8a1027e07d4102824f1dc222ec1c383fb13ad04fe102845e81c317a421580e1080a13ac2414085806a02142d4847b043504861f6841d18cd04362148d9281c310ac1fe406785a60fa40338e6e81572d4447a409f84121c5c338856480cf23cc703405183ea14a44eb837d0dc5013e26b88b6809b0a1c2fa85ef009a143c0278069029a014412a80c10192027c04484771cce0852028c28703b6013411c85310682143c027814d00a2118c2eb85e90a160a1c18f850d086a01a428181d71cca038403380ab08760da2055c8b9015503fe4d688af07d2274a055c827066a02ac41b40e1842e00541bf40ab851618242b480ab0412169c5918665044d02ae170884880cf28142228895117221044518851111e16943028e4c809f013c060805102a206f2028c04d0a1e08e4548404f850e076c1438239009e054402680670156048409f850b0a621b1c2878051021a053c2b4824701c218242f4850303ea1b1415489c113be19ec22580ff0dc10386070853081ff169c2d289991c322752028c2870472013c0a8804d00ce02ac09f88d1107a22e446986090ad2103433d404f850e076c2f0827304720134298806d08c2103c02780511b62143c26985d70a161b1c1a0805f0bd209dc10b80ff0bd21784281814703ea08d43808a35091e182439184370e4e1ffc469867f0dfe39bc289c3e907c6268a247c513135627441f089ca846b07d428184450c121c8c21b88b10fea18bc06d867f132226541f48234886f25fc4bc83e9086d11160fa8147140a123c4c6899d1d16274207fc5e108c2103c2f48503117211143808a3501fe18242a886470ffe159c2c586350896182417082091502325442e83ef1105162e144827d0fa515463e7882304fe162a07fca050fc221fc40e88410e522144447807d041203fa222c8b90fc6154430485bd0b16191c22286358fa218d44194445889618242b4844505c315a4304884b05c22112323c7d9109218d606d87f48b17) (ReplayFast.packedGroup 6 0x366a008cbcf054a0a8456b8b9d02fe054c74f80c9157a1394245801107fa2edc2a18127025e04441d781678b960d3a008c2a505422b5c0648abd01223a7c54c8bcf02fe12845c681670b960e7c078801102d605a42054011854a0a8456b8b9d00920084272848b055a05fc0a980110c361a44351862d058e0eec16183191d6e01941cb8bb705d60fd419281c105a606e2205c2a3054a26121cfc2a10539059e55e8a9902fe049c09782a3054a04445e180f5116a059c46440c9973a2f3c2f6812f1d36102c5e183b7176e0fdc1cf80c887fb0ab41dd853d0cb1025604a83fc86630bec198447d8916122469b433185c6000a158c47d08ee136210fcd5d1979082e716810e82df187c0b741a185460a944968209125d05560d08155154a2c9c10f8ea516fe0a842fb85e505460a945bd852f0a46266c4c58209130506861588155154a2c9c549821f1d4a2c240d082a1054a076c0cf8b5504c223da0aac17f0416087c5848b7f1d4a05dc32a865102fe24e45b5848f16de087c5848b7f1d4a05dc6a986ed0342139c0e085f715e62dec0aa83310db9123e10f8b0916fe3a940bb8d530dda195c31484e70342070475b8af3064a1b745bd42b182fe082e0c5820a851b007c0798064843f06840ea8b55170637b40cd82a71679082e1d28b7a83432dfc0d081d1038e3a6454941a183422cf40bf818911e2068459e85f7054a0a341058e890cd5082e15182a5100a092c30541b7928e092c4af41a196fe123c0d48a9303a2126c0f881b7034223c20dbc49b03ee0a84152848f037211fc15181b7002e087c5938b7f03522a4c0e88db716de0ac426f817f02a617dc2f28b7b0a5e127c57984871292253410586ec89372dfc24781a9152607441528934891f2dfc5848ea5038e0a8c152892f054224c457b8b27041224b223cc49f098105562538307033e124426d84dd0c2a14ca025c4e709fd009623c8025074a03e429385f50bc60d0429a846f0bd604a4098804b03ae076c5af827702261ba2025c025074a03e429385f50bc60d0429a8ad5153900965d7847b16f20e9407c8b35175e11ec5bc83a501f21224038802305861a2c37786910c661a1c2478ba1004a2a7424d8b170096055224dc1d708f336cc5ec402588f62de41d280f9091201c401182c30d0e1a44319868b0dde123c5d08049004a00a45ec402588f62de41d28071004611e415681530c3600940158b9082ab11ec5bc83a500e2008c23c82ad02aa186c0128b9117b200ac014448f9aa611ec5bc83a500e2008c07c84891dd22b142478b17153a2f5c0bb8ae503f23a42247cee9158a2c5c54e81cb17ad03b60a980ec88f7125c4f34479812602445988ee31775117e20b86f888bb1b2435f44578aae153c241444b8b8e385c46944458dda3a42077c0ef1c0910ee2da85b9090510de17582cc886b1ac434b442b892e0b32213c09d003910362b88da287fb14f410643fb89ca0c621e9c6171b8d0f460af83cf88e237da018c14b147d009e018802687270a8c2b985fa86ff016c75f403b80760dfa1c6c4cb098e120a1c3cbff18020bc4602437f89660b921bdc5490a8e17ea01bcec5094e00dc01d853686ab150429f85fa869f12542b043378b6609e219ac8910502212a199cb49168e04f2197c56f0ada120a196c0c102a215cc6ef825901ae2ef473f432984b21c3218dc4cf1da10c5675e869b1d6d0b862b9871885a711e423f8393002a0b92143c26d120207d43f7424783363662027c247009d09ce431885a84df2284445426d840a07dc3f340e38c2e1182058c0b1054a378409e80e31c2909ae00e8de1006207b2131c7f1040a24aa12fc41706da34ba12ac543071908d611a820503fa259a11fc93f0fee08144a94239913e07f44b74235910e07fc3fe423387c21eca046c147011a18dc1544051817a030402842178cfe19ec334866f042e08ca115c5e90bba14ba10dc4cb098e16b210ac0c1047d084e26484cd0b5900a601480f8837f054430b8500837b122c32241bb82a21c020d8c4b3118d060622383ce8217042c1248253143105e60118df2829f0c54531412d914a09fc485411d823a33c417b8cf8823b0bf41778d0e82370bbc17e82f91a1d046667e83a907363112072c03101c904360c58c5c82172474125890881ff0e741d38d2e81db00ac31340e981260e8c6ca40e5895a0602064c69d06f5020620a8a4e80fb037420a837480cf159c1e8405d835603941498276809b14e438f8e1a800f17bc10a8287000e013404084d30bae061c08b805d02a2143c28d85e10a0607d40a3872301fe10dc21a87010e4e234c33f86ff136607d428984a280bb22e40a8850f050e1784281805d086a1c04413858b00fa21ac076858900ce12d405cc3410a6101f63048849102621dc41c88570412159c1f4810d0b090176304850f0a06017422580c900fa224442580b9107501f60a885e10376140c287860900ba05442f0807d1af603a4076c3e907c62162074c567089618242c287030df61b0c35586e1023a21942d388448193140c287860900ba112c4188821104620ac41285a70ad20fa4354405d905222044248877124220e2026c08102a2001c287804d050e17dc2fa85ef00ba09540608e01019203b400c8089027a09bc13581dc80bb03a4003808109a6175c0a8850f0a36061c08b805d01ff))))) (q (q (q (ReplayFast.packedGroup 6 0x104c3a343af875e108c21087ae875f1d0c20e8748875718546f343898852039a1bcc5550d4d0cfe28b82b70572021c19f433b8ae22ada199c2b705763aba198c2bb07d60fbc1f087c9081a1ee2192c50f0671039e0738406860f08143d842e9810e3542173c2591b5d05960b2891884e305347334139851e04e2136c1390baa0b9a131c20110e909461008868847308044374003800635e2090c281024108b66f386190fe503863838e471ca1029605280e11235089e723840303d9029610180a4824b0cc409241c583ea23e2092c1250fd506c61f8824f0f2d05b61498de482cb22943c5891e825b004417e8154824b07d447d40eb89aa2a32070c2050fd5032e439886907da21ba052c20110e101162a685530905000e0208307014a057c24a8599006611c46c5815b060a14c415b80cb024a03ac0018045050e241c3f780bd01620382092c80713d2160473885251a4d03ae15b803302be11c46c581b102da02c418384950b32032c0ad830501d60384100890681c31254092824f092a0382075c47102da32f40d880eb0fdd032e0658262824b09ec3748dff1d621af2058c14d0162035a070cca1197635a407040eb806611c46c582b7105e18241288d7301d602a406880b10fbe23ac144867f0cc208b2075c82f04a2182406b8dcb029a22643ef88eb07ce0a2433f888d0cc2359410382268197080c100889e818f049406b40a7847207fc34640a58336056c019819b019e035406980cb054a3b7c18283070a620c0c15b80eb03ae076c6c380a7096636046f181651b1613540af801d07020294138812d100e244410180c6825b07140968325040222120e2c88704022492096cce9185e0ea466a40c785d2031c10287ec818f0ea46aa40a781d6075c019819b01963b7c06381e908e2029a075c0330336033c06a80d301960c1418382b7038a0c8c0d681ab0416007407580030a6204b4199891a81d70a9425981e31b16028407581650d9a0cea0e2c0cb03363b7c1828303060e0bac0e240a78bc2029a0e2c1df0a620714438820112350716174826d038a349a199cd43119d0ba629385231a51032e0cd81b100060c141838531050d029e0228017060a0c1c298800300660adc14380bf03d2361c2f782e90b260f6c12e80a701950c960cd8305060e14c448d432383aa1b7a10fc88910e1072e01082c30d12188426084c5093e072c0e8821e8397072c63c41a7838e069a0e5c58118be3b7c63f41a783c2139c1dc8009034d0716292808b1a0a32340e281ca84db301c2928c02808b011415b8de103da079c01982b7003a06b40e9c07f02c101160228003008209b2022c305060e14c400180411235000e182818702be1254001818b18ea000c0c5818702be125463f80030a4e062c0c783af030e057c24a848502b60704183830307560bac15f868b0dde3a4462981d703aa0ccc01081d318d6034c6304003830e057c24a830718fa061c0af8495060e0c146938189030e057c24a83070006034c6644003830e057c24283af05d60c1c18183ab0066056c2388473092a34dc0e082b70a4a0afc34386910d121a2c35986330d5e1bbc74884fb08d6139400183f51ad207545f78c89011600840308357001e0114192801d05d20c8c1e4838906f2322a1fac2b71906336c0eb805b17fa0074045808f06ae0c94174832307920e241bc8ce0800707046268c8f03ae302404580f300050ebe0c3815f06060eba1dbcd5308890eae0c3815f092a0eac1d7c4951aaa062c63843ab875631f463d818f075231840698c12875706240c58cc901a60e7e62683a91a69031e15b81e91b0e079c0b585ef0956031c6f0438b9cd611021a7c1c50042022c572433383162fb20b5c47f02d50ca610181f106510cc610081f110210ca6100881a85bf10f403740c7856e0b7c06383db0716120a18cc489093e1a7a169c8f104021fe2141c511000d08860eb81a4843f1a2434586210dde1ae426041d38912022c19841cb8042011c030862d0c66354c34881a708ca0b0a0dcc6111bcd05b6060803880c7018c29740cb8af2032a0b5c1af0e1105a614182091caa39dc7224165843e378a0a9c18b0a46127c243806503c21954328862102da092c25f40f789960cba064c57306510046008815501922d6c2748a99179635340ea8b1302fe07840bb8d530dda070407b8af3074a2f1a07bc2a1054a139c2728b1315ae2e72064c0c904f617b42f285d3002205541078bce81932f3c0088155041e032455e827b0542049c0978bc3022603dc09cc5d51181032600881550d422f3a008cbcb05420a8c5e7801113ea2cb2008cbcf026a04e4093812f00222c4c064849517922d6c0a9822102be066c199415397922aa45ad40c9953200840088b13179e122c0a980f11dda072c0bf82a1053a16fc02580c90dd9054e0e5817f119618b4064cd5300cb07840bb4011979e122c0bf8135054204e4093812f054617cc1528ad7173a13940088b5b02a603240788e931532043c0e9804900ca18b43198ded0d261a4418c82c707ea066c1db833307b62edc118822106da27aa0a9c0211d262a62064c01116b62f3c0bf81350272049c0978ded03360ccc1188221117d004615282a115ae2e745e7848b055a05fc0a982a31d3e2a64010804901922af40488011073e172c5e180f5075622d4464862302ca) (ReplayFast.packedGroup 6 0x36607683df08aa006415a82b905760f043d680ef07fa10143bf8315085209643b48e8b0ee902ee07683df003202ec1fe85550f5902ee07683e50032120423b82b505720aec2b083c30f3a03bc203840501fe2ef406c859f0842377c3c9876f0f0a1dec0208209017615ac3ab8265048a29dc33940ff81520ae415d80ef080e10145de80d90b3e377c1ba863d0c8619bc38985c70ede1e14729877a81db01bc00c82b505720aec3a280ff0f560f041e180a90ed6038c3dc814501da15543df84210c060a4453c87b701de1e045de82851bbe08243bb40ed80de1d1407f87ab01c61ee40a282bb00320ad41e1876b01520f0424084770f7a156c28c860707fa1edc06e841501da0a244a740ed8682059c19280ec81c70aec00c82b50782120423b815101c6147c2ad40ff80de1d1400c848108ee0ae415d839703021ee40a8846101c617f42ee8613028610143df85590f6e0a3c21180ff14f106061cb806f0e8a006c20f80e7816e006415a82bb03f101be00c82b50576039c0c081951cf607943db87ab0f72104403781f9988630cc1ce8cfa80df06540c080191cf6079403780410f72039c3db87ab082207e43bb87510ed609140698019056a0aec65f839b195107e6020875104b215cc18d82030f75079600c8e7b0302039c0f2879900320ad415d83df07c21f043b6878f06da01043a981f904b209346528cbe83f31d4c00c82bb0ef209140fc80d3197d07e615a82bb01a632920f2c0191cf6039c15a82bb03ca0f7c62187c106da30c41d38cfa83cb06043cc4195832a1e6a0e5c7af0e5e24ec183407580ea00642408477056a0aec1f181190f9237242ac4195830201d400c80e7090211dc15d855f0f320f8c3e487c31b92097c3e6418180320ad415d835882cf0ad415b82b0825704ac3c883e30f1104ae1f4823281db1cc41a587a6803311dc0af833300821e6c00c83e50f0d01d61ef83e70f6501be3d583310f1900660b3879f003209b2028c4d10b31006621284310866103c23b815100ea09ec0af816103aa0a743d2879d0e82050c2d281cb003202a4037845b0f46185c2cc859709a206542f781e91a81006624080191ba2035c6cb83a5025601446d4827880eb0f2421883110302050c21887a5084a1e742d280dd02a211241e4840f08ee057c3b381cb03ca07e41de833b05ce01d407641f9881e10c43d284250f3a050c30282b505760f140548a7883cb1d9c3d2848108ee07943d141cb8c0a090412d844b0f4506061e48311051e1e920b3c79f0f3209b41e48167062203c40b3826d07c206041d4801b08ee057c05b80410d5a07e20c0c26d02ce0aac0e541678902006c15a82bb096e059c08c411f85fe33d203bc5050a0e1ea419f876280eb081c3c383e9081e0dc421984250e821e8c3ce87a51bbe1dcc39680bb0b4a03740a080770f2a0cfc19c87610f42141c03a8601023d01de0a0807703021c4c14780a286e31e1c1f0879886df0f7c3cc43158f960f7c3da431186220c546e2874307c2054439f84630e4a08143a543158f4a0c443a0838909461d9c1458ce2862310cc3a042d585161ce2158c2b106210aae144876684db0ccc3cd40ed8ee6090c07641f9856e0aec61083cb184d072e15a82b70576333c1e58ccc823f111c08f86490dca1b241ae415389f20ec431787c90f9a17f40dd40ed881e3b8405187110e2a19a43418e4507621ee421987448147169430285c680df0ef4250406180c2070423b816080c3018415a8445032631bc0cd8ca7033e33fc03784770146058468081d502a6321a051c2b500c211140cd848f194d018623b815f056e0ae40308d0b033e347c17884890326061c0378d210a46072a030c061091612241db406180de012400d82b5056e0ae415d846503f211140cf819b0326028c03082a701da1bb437886930d1e0fec3118397080609b41788d13085e335c1dd84b7186d09b615c82bb19ca10e42e5826c81db08146b6406189ca01bc024802105560adc15d8061062a18b431986930d221bcc1fd862315e634ac68b8c7706de0dc416a80ec83f301bc024802108ee0b0c34386910d16193c31986ef00c235b40af82b7030e067c0c9852303f2345c49c8c7688cb01bc0248021056e346423282c30d0e1a44327863300c211140c3819f032634cc63c81cb03f224e2232c2b71a320bc41dbc3a51a6501be23b806f02bd04360c7810c870f0edc28e406f80320ad40cd838717fe329c03781db09350e1e1c380410326066c3ac872b0eca119423f84aa88cb1d940c9819b08ee36742328bf28957119464d43878336067c15a82b7070e028c15384ab19ae0bc467244ab88ee3672253ca7b05da0bec68b4403856e346c1788d3484db0e5c240847704da15842508ce886b302d41e1426d890211dc1cb8561080504e609c826c86771cb419d879b0c2e054449d835905ce1e843ca87731b4a01dc05d86a48947120423b855b1cfa1582250c01b096d126e15a848f854e334223fc7650ebe1ab4145827d0f2614ec3be44658486093c3b880c90f21111623b815e8853179c2ee859688070ad415d8d0307ff311c1d18d2c879b05243f2435d879a0ffa192c2b705720c9219cc2b70572143c1ae833887eb0fd4201874e88170c3c1b342b180820ac2201c7cb082a1f121fec2b9057616c21fac3f5083610843e043f58e92)) (q (ReplayFast.packedGroup 6 0x7ac4db85f1162207dc0f881e114ce246412b84d10052038a136c40f00ea050c14b811103b209b45d441d9826207646ed426d889a17e42fa85eb0276178c0f58b0f09e626dc0f0826d046e2b9a0a1c44d04aa288c500840f0bd6178c04082b711be050c06f829514d1037e13e8451089a29642b3824f0c12234c06f867a84eb0fdc5ab4255889a0954133c9b703ea21ba12ac0750bd604c402e81ab1b720ada0b4c44d1dc609d45118a0108a22964173827d02d229a42b3860901be19ec16a82a881bf11342278a5f01be16ac2298a470276110c33786e104ce141428481a314ce36244db41699dc60b9c22682751446280420785eb0bc61144227816914d60bfc2e886cb04a90bfe226807514023b8c13a8a2305ce05a4535840f0bd6178c14b8081052b15542e64169889a113c52f845114b205a46ef8a1484eb01d42f5813104ea0a5414982b685cf04dc22685f1048208ec50a8243140101d603a85f50bc60584248852e85ab051c43742b990ea104c43642b19ce629c211ac91f0826245a0ffc6df01ad01d62278075056210540ff4111889a113c0888a5f14d6105c5284075857201d405a82b1046a113c20881ff94c207fc4ac42b1889a299c226832a8223044420e841114c9044652a8413149d01d62078129026201d408882b1057322a40ff88e08563103c098812900ea044415c807b089e0adc1588081082a03d416a855514c60f9c54d42d5881e04c4094807502220adc2f585e30b990ae6158840f026204a403a8111089a237c07a8a671546057429180f8856f1134227811314d6297c20d88de8227044c472841311b90ac6038840f026204a403a8111056a11342278453056e0abc15842b780ea2a14226895b03a22b1a03ac40f0bd6178c16a8075158e113422784531b4e361415b84f514960d241b28ab880eb01d4227845102c211d47538394822710542108a6481f7113422780fb140d01d622784530c7e103c2f585e300ea2e9c16a844f08a618fc2268d851b4e0adc27a8a4b06922aaa03ac11305721134227845307ee298452f8a4512b20d2403a8a6509ea0d945d94075889a113c52f845114ae103c2f585e30b9a15544ff807514c50ae620785eb0bc62efc15c82d58b9a2f242e942bb889a113c53942b9889a113c2298d851b4e0adc27a8a4b06920d945d542b792b2104c4b04113881e04a4098844f0102044c15c82b717922f0215cc44f08a618fc5cd83a104690ade1fb83a1149d0abe1a488e1082a2982040c44f055e0adc20f8080856f237420888d8856b11342278453148a291c20a88d68563102c55c42af889a237c2268aff14a101ee157807a855717bc744429d84b215cc064859b095237da14cc2811001015e02b80d5132d02be24880ae81f703ec5004291891a158213cc9f913f60f7c4fb423782c636f42548028832309e409e81e31bd502be0ce815e8017000400580ae8163064411b815e8157093c0558e8e80330064058404580320112143c0191c9103de00c80f682d700640b542858032109a136c01908ad09ae00c843a841700641054265803209aa12fc0191c59084e00c82128437006410d424580320cba119c0191c1108a600c838c843b006472041f980323852059c019016500be00c802e83cb00646eb41cb803236320ddc0191a8d02fe00c80be803b006400e41958032120a0c0c0191ab213bc22b40a3851e028a0b3c19307a1054e00c8de0828b134455a41418c3235ea095c0211195048619b8298816f15ac05b40a38836028a08cc4a90332370207fc303085501ae494806a81fb008c31282c481df33f408c83fe81db00642db85bb0719039e194828680c31854543401980320182071c61509a2165206ec60708b103662d982951b9d02ee2d3814b024102de05b845d08bd02de1b68950813f143c297407d8c2606ea03bc2830a5d01d60a5824f01b501be145824f09f1006e129878a80330ccc00c82b5057601bc03e807507a61d2405b83c301b202a43b687cb0522006c1fa87c100ee190c38980a280ef037407e81410e65006e03e801900ea0f4c03b87c7016e03643e5806f0e921db414882bb056a0f0c054848100360ae407784050f0608746ef8779041215943398661064209041228da909a21d4a03bc07d003201d41e980b701b21f2c3b6806f0e9203b4224848100360ae415d80770c0202ec07784050f0608742cf8ddf0ef215ac04f40bb80fa006403a83d3016e03643e5860100ee01bc3a4876d052203b422483f50f8203742d28da50e261c2c33c835d0dc102de037801b00fa006403a83d30f5e02ec05b87ca817701f400c807507a61ebc037874900360ff43e0841901cd02de1d780e680eb01d403e80b701c61e7a05bc0ed07c601f40e5812a80eb01f4076806f00361f2407187b3016e01d203ec0ed00de00642408477056a0aec22a83df07ce02ec3d985190e9a0f041e180a9140a156c1fe87c3051201f42d7867d02a609340208754817703b41f283df00de006415a82bb01761cfc3a180410786036439b80a90e721d3c16a82b90576052c556824d0cfe3b843308747045203bc103873d1bbe082439d40bb81da0f7c05d828f05121dbc06c8768817702ec00c82bb056a03fc1e180a9028a059c3d24145882a05143018a7882cf036407fc36f01d9036600c83788177051406c860d0175) (q (ReplayFast.packedGroup 6 0x140e5400d800a025a005c0050bf5002609e800581f6003400280230012024c1d1804706120b02004c45300161b7402380050046011415e800d00ea0094014848b1b1e1a1c349806b00120c045c58b9b064e139418b800f00e20ddc6ca400980d6001401180470052363c3438ba917820024040406b800a008c02380450052363c348863306262b1403582dd069e2a9a035cac51dd200140118047008a00a46c786910c6601d4012830116220d3c54b402980ea00940358be280130244022845300161b745cb8327008e003430e865b0d261adc0048b0100520832035c301177d00262358469001100a6117811880130c5c00482da801701ac0028023008a0d0407c83ad0d161bbc00583131dd22b14014818d000a122402280a9015601e45f18edf169d02ae16b8a8e81530b7476f8b048053002c5628313008a0d04002802301f20eb434586ef091200a45f18aa705ba01e62908d6a8017002c03c8029175101e607c818b00d5002e0228341000a008c07c83ad0d2218ec343861d076a01ac023800d03160acc167832700160b6a035c06b008e001401182c10d0a0e8c038c075004a2f441808bb880d70e943448621008e011400280f9076a122456e4047800a0114228845305d60bb417c8e51171d0116022806b05d6011a035c045000a00340358bad061e03e42448079177203a40384079808a01d4012830117a101ae02280478c962eb2022c06b0152011403c83cb175601d4023802480d703e402280790796001415e8075004a01c41bb82d90d221a2431d862100d60c040148edf0c562d12035c005057a01c41bb8023001a2f047718eab1671011600280ab01f20bf424482b300d601140388023058a1a24310862b16823b7c5cb406b815603e4002848905fa0614182806b00e102ae22986dd171202a6229830f089a0d82022c005057a01d40128045073602aa04ac28f006101e6006845113f9001603c800511c62ed403c830d000a03e404a852117c5025604a8079061a178c00285f511c614b45178453172e0c2c5d489d9069a0f2c5e04095800a2f4203ccb85000b01d40128137089a04a42278111000a2a5476f80d7077a0eca002c075004a00141de80ae800b01d4012830102222dd40068137089a11442f8845316ee02a455980050dba12345b683cb0162397c069809504762ca459f865d02321a6435d8adf00f2037c11883eb143902c60888b7700ea00941808b7508a61b745b683cb001a11342288591141602c450483eb04f102c62f8831b061e0d345b940a9815202be09b81291dbe035a055c301171501ae0068075004a03a45d5804786022ed2022c075004a0ddc5c28acb07360e3c5e0402b83ae056a006c02b008e01142fa813b03360e941918b1b001a07ac1e7402b80d602c40358163027617d40f680ab008e01142f1844d08a217c40cd83a5064603e42c9802b0a5e062c0f08901120623fc47e852307ce2f32035c247008900ae02280af015600ac2f184510be2113c58a8b031db2066c1d283c501f2164c0c5806a8163011405780ab005611442278b391db23732055cedf0089011e0158075004a011c18080819dc62ce2023c0450056011c76f8b38808f0e94040804700e202ac00f80f3008a02bc0cd8edf1b32056c58f8b851b9a070437b8be2815703e42f58131010209dc022845303363b7c0af8aa7016212142398be3001a0c7c0554081808a0e9407c80711dbe3ba402280af033636640ad8dcd03822f8c2918080808f011c022c0e316a6038c0158b210a8a17c409b80450052058c11e8d45043201d401285e3092a058408985cb0b361902089caaf01f217d42f585e3025204c459d827703ae2d3c547816d0a5e03cc29188e0808b04dc09480d7091a038c0158b210a8a01d401285f90bd604dc2f181310be213dc6a28bbd077a08f413b8e5f0ac208dc02281b503320a72015c02b044a03ea015c0e300562cec023cedf16d100ae07d831d01f60e9407c83b50122055c2fa813b03363b7c1918d9902be35a40f58b1f170a11c45538167008e0ab40118ee516022e5c0f0818b005605ba088c075041e009207dc3a500e1038e1d2824106e5025659f81370be208ec594811907f20252057c0af08dd037e1e58d7481572ea458f8523038e07841c34081970a2f8c0bc8ba880d71134228806b124d01ee0a583e70ace02aa03ac40f0bd6178c03a85d300ea037c20781290262113c0898e5b022101d606f8075089e01ec0408293052e044452e80fb0296038c5328a211d16284c09b8129016a096406b40e380ea020414b8111026e04a407182411c51038e06f841300ea020414b827b14ba03ec0a5860d0526289c2d580e3143601ec154867b0cde35f41038dde81c715ac1218209042e0aa2040c07b081e17ac2f18081052a0ada03dc27b089a113c071814f01be052c15d807b056a17d42f1844f07ce159c12788c50f2e12d41a0852d055d038e13d80df00ea113c229829714ba03ec158814b07ce159c12780ab0f2e292c1a5887481bf11345008255144604540a180df01c629a20a1c44d05a904560a1844d14020954511827d02d2113c52f840f025204c4229811516b218fc13a40e3828611342278a5f04aa288c0b48a0108a6114452c8075081e04c414b811114d63a2c50a81d901c60fdc136863f1bb5038e22685f50276) (ReplayFast.packedGroup 6 0x186403b406383ea26f2014c0310051013e5668205043d00c6018804f01d202742f682a100c604e45b3409d824e013c2f2810908c1013e077804f006204d42f982a5013a00441ed80c501f319d440c83e711dd03167508e95033a0e6204ec09d018903be02780310bda179415280e90ba204fc137828b16cd03a602f8aa503b603a2076c26112ed013e2fb85e5074a14ba018c5f70bca37b4018819f0a5d00c61d28edf01da0bac018815505460a940088aef05fa013c5a640ed9bda01040c240e78bee1794152852f01cd03a60d4812f020e03b206cc87d17b500c61df803081af096c0cf8598819f05340ca406b8072233413e88c2807309fc14489ee806f0a9401b80e100d600e2027c8ef009e09ba046c02300422f9a024c0490b86389470f40379c8e00da03cc02105c6387a03ac0031c55005600a804280e722d40fa87d680d33b7c57d40638c26173a02ac0ef022900c624982c8805b11f468384871a1100160698005074a14c2002c02d000a0c3c3088062800b0f1401681c1006200147538069072a11d40b04005878e0d7c018843f03820f1401680691db20154187814d038208ac742804100b200fc067825d02fa066412f8005053501a6020830501f1015601680e880630f1c1e2802d06be10b407482a502c500b6016830f03820f1406c854b0c223a14297828301ae0162016c30f03820f1c20783c506b60d7c1a0839704820bac1158e850222070c02f807901e210b40348103020a18fc08d85111bce017425e821d0bfa152c0478381070a00b4039804100aa01d40a78031011a21ba0a7c15d079a09f40a7885080eb06cc1e6815d0119015612e805902fa015403a84851a0603f4623411b878e02fc01f817080f3070c1e380790a2210f4036407986be046c0208223022207041ad825d0182035403c41c3878e103c1af83410482070c020819904f600c411c8918838707041e283c706be0e2c020825d027a04920e0c4cf0381058e06a80cf02360e2c0b141c19d0a01820ccc14d033100d66c4803503d106ee1b48826805f158c01741b383662812042c08510dd06e60fa89b4829f053c1f38334836b0ae443741b3905a0f9c415405583c601520d3c34b07ce290a0d2c18b034d047e216811e800b0a8400240fb849e03ea0ccc03f0415065e503828113dd0656736803f0039064643a820514dd063642a8205147106161528272827f04fc40f415382a6079a0bcc1790402080c43041839b0e0dfc1744181840a209a0bcc7e9040a243a0bac3f3146e28e202cc21504b9002602c800882bb0574145827d146105c6082810300f105a60b484fa813f14c404f836082df0d4448c416d807624ca05bc87510d2211c41b886b016e21b20b5c85503ea267a0b4cd630585058e0a98008823f0e0c20440c38186047a09ec5110279048e482890b114a247c0918918823f07143f440938a220a1a040c11f122a0524134402581020092023c093047900962c7858d004a011c14840399aba32f41eb83d9096200e20aec9f1050228320abc27d0516289a0a7c89d0502213209dc1af0275050e69a818b18f504f60bd821c827705f40ca4137812608ca072c39701c904c601d82d28157185405540638076018a094c47302d5048601d8af2823f0f5448c40c38402030a08ec1bb047503be08e824f01de247208ec0ef1209046e220843f08020f1208ac7971231044e482828b123d01d60f280748203255412589448017084c00540fb87e2161c03740f989320972077c24d04a62812076c121053d03961c880ee815f02bc07284a719e60bd467f40e582360bcc08f40e38912290415f40d78a220392044c6b7064e03e2006c0bf003a003406b403b807607040ae407589e6065201dc07501c500d601a81828027004c01d407580ea022206fc60f008901fe28882a50c2a0914005404d914a01344854075868606e41a180750e4205c40ba8d89006a04cc03f81c1032e006414f4075868606e403a40a18326391c2988de70c32384a03ac1c100fe0a6c14f80751c8e01041168342812715dc2ba819480eb078c0d9807480ff01fc044c1c102b501fe0e0815d0382024c03f8161092a03ec04440938382057408080930a62379c30c81931c8e0d82049c0df00fe07046a680930202064c0b08e4708e21ad4050823f05e203b40e88cea81bf01fc0e08db301f501fe0e081611b6611cc03f81a501be33bc0e38c8481bf070c0e78c9080ff07040b0807f05bd028666c81d117f1024e66981d117ed022608080df0142024a02ac0550111024e08981d119d6024c669411397fa2fdc17e8bfa81d7008407541118bca17dc29740ed81da2ff2080c1c10082056a07dc1cf039a302a071c1fd01c500ee00a8264806700cc01d822681f310d41ab40ed8db22fda03ac0bf00e903ae244869e80e30354067807081d301040fd40e383de204202bc05500ad037e0fe81ef101d032605f86388187203c0f887e881631c3406484a509b902ae15080ed001500a606680d100e202ac0368101005102be08e8a7a815701c40fc806c8153054406180d6814307046a64097892e10da049c2fd19cd0246043833c800b00140c84057800a015a040c005030101e600280ea80eb00141384019800a0062038c00509a901ae002837a808f00141aa4045800a0e4a016c005014100a6002802c804b)))) (q (q (ReplayFast.packedGroup 6 0x4940078007074a002c01381bb0042093c1d28015005201cc0a0826700f63b8400f8e851c16008c43540298042093c1d28609002a18bc340867d0dae1bd4051801f0052099c05c853880531864053402383ea26ca00fc1b910d900561d28125001e001c00a800b9d0a002a00ac125001e007c0138015083a008c0dd80210a620d0406e86db0d0601ba011c021024a0fbc1f6816b09a6099a010c00f022d007e03b8266802b26c4434400b80221844005852e801f013c04f81248013084408e400581f6209a000c001001e0024683824700090026007800501a600041cf800f000a034c004800f000234d400781870002000c014801100460014038801f0042061c00a402b84022152011c005001e007c01181870006000401582c50d2218cc31d86871aa600ec63e8c091a6e01440328ced0646323a015cd3500530bbc68e401f890a2c6a007cedf000b061c6f68001000a062463e4005830e37b46648001830e000c01d818f031600040078005003e2fa4014808d18be303429184871b32315c01183a91be6316c0298020802b005404e4021807e00740478020803f062c0008edf17da00440c38d991dbe034c001818f0316003c0028071005631c4016801f011e00241d4802181fa03c4036401f803a054c01f816a801f043476f81428003062c0c7818700060004002818b030e31cc1788d9918dd001617b82fd18b2091c63640018042017c0c5818f030e000c00f800500623b7c6cc8beb000203cc00440018076318c6348c6515b20004291800e806331540798c0c803f062c0c7818701a637b463040058042017c0c5818f0076061c0028c55011a00fc018801f115100c60a6820a803f01ac0ee40058022061c02f802100063b7c6cc815b03ba015c04680cf003e3a140028e2b00c2016407288d8803f080410187de801f007c24e82f7090e06f41d480b501c61a2c00784e109c615fc2be86ef0dc20d1c27e40218316063c0c38003007600c462f8c590a46008462881d502b50086273809b18ae008417880b48063061c6f6818b064636646298c7116361214069818b006200241d48c7a806300840c5803b058e1a1c3488d530c662b940f9817718fd003e07a800e8003000460f804900623094000847b183d00c60008c1f092e057c0008c1f012e066c60c8031181e062c25a83410a6230b429184870076000460f849708f21b9c3758d530c9e1bbc0d285c1182a308c02d84f1026e000460f8d4d03ae2f94045883f048620ba018c001183e064c6cc40018002064c6f68008800330b41d28c2b0a46303c0c5848b0002305401c84790dce354c32781a48003303c1d28c2b0062000201cc3a50071000624f8c2d0a46062c245847901d60c6437386eb17ca000432786ef077204840ef84df044101261868c2a807330ac018c2fd18510046018830d0062179401c81350be6166c07f83dd002200c424b85f70bca049c152830d13ce14bc28080f880730e9401c403180920a94018804102d500c60968030809300c425a80e68073066c034403182aa012c01883a516323a4c54f82a505422b5c5d18b6100762f6c05685bf00720122056c04b074a0a840568b608063068c02585ed0bca032401881dd007636cc2e7804b02fe0a8415281e1126224f414080c48193068c025817f05420a941d28b6115860784064805f154a2ccc11280ec819300ec02582a1024e04bc15281dd021e24c4454827f018b2d84152819f03f5012e1d28155018a012c5ef8e9b17a6008401d817f1b662f6c06c81d509162c6403286571aa618c434786ed02560b1c21184fe809705540628021007605fc15080c903aa2f6c58c848b00ca195c6a986310dda232c74e804a819304d409381fe818b00ec0bf82a1054a2a9454f8b331d3e2c640ed81e1034224c2035c125014a06ac28881ad00d6033c05f40c38402211a05fc013008502d62458168804b123401240ad82ae065a053c4251b8d027e155814481270e94308809e80f302d4064406387b60f6425782e4801f007c16186910c76003c03c4051803e0a34079800f801e02b2013c06310e900261d28c4d0012009c61a82fd188d009e05f8027074a02e2013c0a700a2056400482eb074a313401382fb059a30d2013c3a5189a00241758027014e066c6208093183a311c06b858111dd02fe02880a702b20312049c2eb1c8e0d9c05480e10125029e00483a5189a000c049405182b6014400483a5189a066c60e85990076029c25c88a6812730e417a82f10125014600482eb02b6066c60e802700760e9474280510b5206da004c00902b60104004819b183a074c01d83a5017e254c028852f02da38f408040bf874a31342918c4e8127310423d8c34811b024c0614009989e002461a808d017e075461780d51b31024e0138015012503560cd82a7183903164f38c40817f2f9c1d28c4d0a46121c01d8c171d221bb46a9817700ca0312046c3a5189a148c24384970076075c60b8e910dda354c32781a508da304a004c03b074a31342448c4f0a46002404681db03ae30bc60b80e91d2100261d28c4d189e148c244803b15920b0c0b486890d16119c26f84e709ca188437784c1182e30ec27e818f0316016c0ea8c1d182630bc05f80d50b8a059c62481e3001103a63768d530c9e07240d280c583be059c609409d8186024e049817880ef) (q (ReplayFast.packedGroup 5 0x4c05e80c70009004e01e801d001f06b40c9815280170d4c1a28866800b001c0008041059600140198363031a00261d280ae800b000400381931c8d000e01d870e8003029400580030002008401580150472024c13184bb04020012001c00100420054005857b0fd6246448683f106a201540008021002a024c089400182620054003800b0af6177c00089190006042c00483e700ea2452001c00700020054098800b0006184448f89190482002448283ed07ce3b8448989151c76245a000c61102620054005857b0472094c10088750002003c04280cb1c7621b477088268003002c000857b04b9003e11c86110bba001c129820110ea006c3eb805d018602ec14c8251036a047c09e400992321fac0a48611123e17740b2805d12160a0405d8299022a234c489840f046a05bc261867f08120df448680910d820dac48a82d100cd000e003851102f6005400087eb0262000c00c800f0122008409e84c30bbe184400b80090245000600a80070a22002c11c820104a600040bd8003003212643eb80850f1635cc43a86110a5e008401280b08003080400a82390016000c00083f1010a00ac71585df0041000600385110026002c1298d730086000400f81190171009600a8239000e1444005857b0a5e0084608802b07e235ca00cc0c10031008e2108094803f00842ef8015001632f400f82390402052c71580db10d5007e3f58919029238ac06d891480030084308813105d600540038511001615ec29b81e91c8e04a40998083034606ac58d80470216007c00087eb1232247c26180190099007e2ef84b50a56000c00385370266391c00a800b07ba007c3f580811231007e0038e470a2207a404c80150a36002c11c8023010a069c00f402398ba32cc6568cb504020222010c0070a2214bc187859c803f00540058085028e080448c8269122900560038619001e0d7c2ce400f800e144405f400b800e002c0078131014a144426780210022007c00a86050fd6051c005800f014a131c2658615000e14440988035034600940d781ab01ee01fc485826b0502245c6fd866f0cf60aa41208596802b007c005800f014a131c26784cb0c2a001c2888131002a080442a8023006a20dc0d181af03560924114807f108e1524135828110da37ec337867b09f20ec411c87d71af61034434886b07c202da011c007014a1444005800f099e04c4010c0210ae602ac30a859d065a0d82010c4cb098e1854288804504d6133c6c38e47030600dc09d401f802a21d4100891e802b003c00580070262029428884cb098e086c03f80df035e00d2005c00b001f24741008872801702941d58007809e) (ReplayFast.packedGroup 3 0x540008007040a280c5298a67051606c41f58a6d0f2e0b841218a16802b0004003882710d221bc14581b107d621cc3cb82e10029004e0ba818d000a06440018001000e00640c0820510de0a2c0d8887305c220dc12180130046005c03c87d6803305d40c680050322000c00080071406299c14581b114da0b840098a17002e090c03c802311c1001600c81810006001c1028005051209f43eb853b108d0016002807d003208144378181000201040c681750362006c4394019800a01f40018001000e280c5338019008206340ba81b114da006e2aa80d680330a2413e88e10a76289200ac243106d00160018001000e))) (q (ReplayFast.packedGroup 2 0x391c0d6817301a20032002c0030002001c0098151008200f400283631b0e021c0d680110019001600080130082001c05480e1031a05440028003037e002c01788e88017001c73181910aba002c1028a0314a629b452d83ef0a51002e438882710e6002c7434013802601040004013800a06440c681750026) (q (ReplayFast.packedGroup 1 0x282001c0030002001c0028017001d0016005800100820d8c0c68007000a00f406680b3050a0b2c03180e10011002e0088005000600040038d87010e) (ReplayFast.packedGroup 0 0xc0cd80008007000c0008007033e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19930 : (runProg 6 (evenMask 217) (s19930,get4 s19930 0) p19930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h58 h68 h72 h76 h82 h88 h90 h96 h102 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u68 (R u65 Z64 65) 68) 82)
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s19930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4795 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R (R (R Z5555 u38 38) u90 90) u102 102),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2328,(R Z7004 u108 108),Z2328,Z2328⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z341 79),(R Z4882 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 Z1504 32),Z5857,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2537 113),(R Z7433 u58 58),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3618⟩,⟨⟨Z702,Z5219,Z702,Z702⟩,⟨Z1845,(R Z6292 u58 58),Z1845,Z1845⟩,⟨(R Z2779 u38 38),(R (R Z7761 u108 108) u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3861⟩,⟨⟨(R Z966 u81 81),(R Z5427 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2113,(R Z6564 u118 118),Z2113,Z2113⟩,Z3091,Z4492⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4813 u72 72) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1289,(R (R Z5675 u38 38) u102 102),Z1289,Z1289⟩,⟨Z2364,Z7119,Z2364,Z2364⟩,Z3320⟩,⟨⟨(R u65 Z447 65),(R Z4902 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6092,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R Z7642 u58 58),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3668⟩,⟨⟨(R u79 Z742 79),Z5292,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1922 u102 102),Z6404,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2871,(R (R Z7810 u108 108) u118 118),Z2871,Z2871⟩,Z3885⟩,⟨⟨(R u68 Z1016 68),Z5465,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2143,Z6616,Z2143,Z2143⟩,(R u63 Z3125 63),(R (R Z4612 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R Z4836 u72 72),(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1394,(R (R Z5789 u38 38) u102 102),Z1394,Z1394⟩,⟨(R Z2400 u102 102),(R Z7157 u58 58),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3454⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5103 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1734 u38 38),Z6156,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2670,(R Z7679 u108 108),Z2670,Z2670⟩,Z3719⟩,⟨⟨(R u15 Z760 15),(R Z5337 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2030,Z6460,Z2030,Z2030⟩,(R u113 Z2943 113),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨Z1076,Z5484,Z1076,Z1076⟩,⟨(R Z2183 u108 108),(R Z6672 u58 58),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3185,Z4696⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4865 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1452,(R (R Z5808 u38 38) u102 102),Z1452,Z1452⟩,⟨(R Z2503 u108 108),(R Z7342 u58 58),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3566⟩,⟨⟨(R u79 Z645 79),(R (R Z5162 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1812,Z6258,Z1812,Z1812⟩,⟨(R u49 Z2701 49),Z7720,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3769⟩,⟨⟨(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90),(R (R Z5389 u38 38) u102 102),(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90)⟩,⟨(R (R Z2078 u72 72) u102 102),Z6522,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,(R Z3016 u90 90),(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R u24 Z1130 24),Z5506,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2244,(R Z6708 u58 58),Z2244,Z2244⟩,(R u127 Z3250 127),(R Z4766 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4799 u72 72) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1236,(R Z5566 u90 90),Z1236,Z1236⟩,⟨Z2344,(R Z7035 u58 58),Z2344,Z2344⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R Z349 u72 72),(R Z4887 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u32 Z1512 32),Z6040,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2544 49),Z7465,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3633⟩,⟨⟨Z715,(R (R Z5238 u38 38) u102 102),Z715,Z715⟩,⟨Z1856,Z6310,Z1856,Z1856⟩,⟨(R u63 Z2826 63),(R (R Z7768 u58 58) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3868⟩,⟨⟨(R u24 Z975 24),Z5439,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2122,Z6576,Z2122,Z2122⟩,Z3096,Z4564⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4818 u72 72) u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1311 u58 58),Z5693,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2378,(R Z7123 u108 108),Z2378,Z2378⟩,Z3326⟩,⟨⟨Z459,(R (R Z5079 u38 38) u102 102),Z459,Z459⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6106,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2624 113),Z7648,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3684⟩,⟨⟨(R u79 Z746 79),Z5299,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1983,Z6412,Z1983,Z1983⟩,⟨Z2891,(R (R Z7832 u58 58) u118 118),Z2891,Z2891⟩,(R Z3992 u72 72)⟩,⟨⟨Z1048,Z5470,Z1048,Z1048⟩,⟨Z2151,(R Z6628 u58 58),Z2151,Z2151⟩,(R u63 Z3136 63),Z4636⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4841 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1399 32),(R (R Z5793 u38 38) u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7169 u58 58),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3462⟩,⟨⟨(R u79 Z555 79),(R (R Z5118 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1759 u102 102),(R Z6166 u58 58),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2680,(R Z7686 u58 58),Z2680,Z2680⟩,Z3735⟩,⟨⟨(R u15 Z767 15),Z5349,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2038,(R Z6476 u108 108),Z2038,Z2038⟩,(R u113 Z2955 113),Z4176⟩,⟨⟨Z1085,Z5491,Z1085,Z1085⟩,⟨Z2189,(R Z6680 u108 108),Z2189,Z2189⟩,(R Z3203 u58 58),Z4716⟩⟩,⟨⟨⟨Z281,(R (R (R Z4869 u38 38) u72 72) u102 102),Z281,Z281⟩,⟨Z1478,(R (R Z5812 u38 38) u102 102),Z1478,Z1478⟩,⟨(R u49 Z2515 49),(R Z7351 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3575⟩,⟨⟨(R u79 Z656 79),Z5173,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1817,Z6266,Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R (R Z7726 u58 58) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3794⟩,⟨⟨Z936,Z5405,Z936,Z936⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z6532 u58 58),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,(R u63 Z3025 63),(R Z4396 u90 90)⟩,⟨⟨(R Z1177 u88 88),(R Z5514 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2250,Z6920,Z2250,Z2250⟩,(R u127 Z3254 127),(R Z4774 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4804 u38 38) u72 72) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1273,Z5596,Z1273,Z1273⟩,⟨Z2349,(R Z7063 u108 108),Z2349,Z2349⟩,(R u127 Z3292 127)⟩,⟨⟨(R u1 Z414 1),(R Z4893 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1519,Z6060,Z1519,Z1519⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7488 u58 58) u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3641⟩,⟨⟨Z719,(R (R Z5277 u38 38) u102 102),Z719,Z719⟩,⟨(R Z1865 u108 108),Z6328,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u127 Z2841 127),(R Z7781 u58 58),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3876⟩,⟨⟨(R u82 Z998 82),Z5444,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2133,Z6588,Z2133,Z2133⟩,Z3112,Z4584⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4825 u72 72) u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1343,Z5704,Z1343,Z1343⟩,⟨Z2386,Z7131,Z2386,Z2386⟩,Z3378⟩,⟨⟨(R u76 Z486 76),Z5090,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6128,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R Z7659 u58 58),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3691⟩,⟨⟨(R u79 Z750 79),Z5315,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2004,Z6436,Z2004,Z2004⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7843 u108 108),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,(R Z4028 u72 72)⟩,⟨⟨Z1057,(R (R Z5474 u38 38) u102 102),Z1057,Z1057⟩,⟨Z2169,Z6644,Z2169,Z2169⟩,(R u127 Z3153 127),Z4664⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4847 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1409,(R (R Z5798 u38 38) u102 102),Z1409,Z1409⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7295,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3500⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z5136,(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1765,Z6242,Z1765,Z1765⟩,⟨Z2691,(R Z7692 u108 108),Z2691,Z2691⟩,Z3759⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5378,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2048,(R Z6490 u58 58),Z2048,Z2048⟩,Z2997,Z4232⟩,⟨⟨(R u24 Z1092 24),Z5497,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2210,(R (R Z6688 u58 58) u108 108),Z2210,Z2210⟩,Z3226,(R Z4755 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u102 102),(R (R (R Z4873 u38 38) u72 72) u102 102),(R (R (R Z299 u66 66) u72 72) u102 102),(R (R (R Z299 u66 66) u72 72) u102 102)⟩,⟨Z1494,(R (R Z5816 u38 38) u102 102),Z1494,Z1494⟩,⟨(R u113 Z2525 113),(R Z7361 u58 58),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3591⟩,⟨⟨Z671,(R (R Z5199 u38 38) u102 102),Z671,Z671⟩,⟨Z1821,(R Z6276 u108 108),Z1821,Z1821⟩,⟨(R u113 Z2745 113),Z7734,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3816⟩,⟨⟨Z948,Z5416,Z948,Z948⟩,⟨Z2090,Z6540,Z2090,Z2090⟩,(R u127 Z3050 127),Z4432⟩,⟨⟨(R u32 (R u24 Z1187 24) 32),(R Z5528 u90 90),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2259,Z6971,Z2259,Z2259⟩,(R u127 Z3258 127),(R Z4782 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4809 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5623 u38 38) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2355,Z7107,Z2355,Z2355⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z437 65),(R Z4898 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6082 u108 108),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2594,Z7635,Z2594,Z2594⟩,Z3649⟩,⟨⟨(R u15 Z728 15),(R (R Z5281 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),Z6338,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2855,(R (R Z7789 u108 108) u118 118),Z2855,Z2855⟩,Z3881⟩,⟨⟨(R u68 Z1006 68),Z5450,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2137,Z6604,Z2137,Z2137⟩,(R Z3121 u108 108),(R (R Z4596 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4830 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1389,(R (R Z5758 u38 38) u102 102),Z1389,Z1389⟩,⟨(R Z2395 u102 102),(R Z7144 u58 58),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3417⟩,⟨⟨Z512,Z5098,Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6144,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2664,(R Z7671 u118 118),Z2664,Z2664⟩,Z3703⟩,⟨⟨(R u79 Z754 79),Z5324,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2024,(R Z6448 u58 58),Z2024,Z2024⟩,Z2912,(R Z4136 u90 90)⟩,⟨⟨(R Z1071 u81 81),(R (R Z5478 u38 38) u102 102),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2179,(R Z6656 u108 108),Z2179,Z2179⟩,(R u127 Z3164 127),Z4680⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4861 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u76 Z1430 76),(R (R Z5803 u38 38) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2475,Z7334,Z2475,Z2475⟩,Z3525⟩,⟨⟨Z618,(R (R Z5158 u38 38) u102 102),Z618,Z618⟩,⟨Z1786,Z6251,Z1786,Z1786⟩,⟨Z2695,(R Z7703 u118 118),Z2695,Z2695⟩,Z3763⟩,⟨⟨(R u82 Z903 82),(R (R Z5385 u38 38) u102 102),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2061,Z6512,Z2061,Z2061⟩,Z3012,Z4276⟩,⟨⟨Z1110,Z5502,Z1110,Z1110⟩,⟨(R Z2237 u108 108),(R Z6700 u58 58),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3237 63),(R Z4760 u72 72)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z4878 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1499,Z5833,Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R (R Z7390 u108 108) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3613⟩,⟨⟨Z691,Z5212,Z691,Z691⟩,⟨Z1829,Z6284,Z1829,Z1829⟩,⟨Z2775,Z7751,Z2775,Z2775⟩,Z3854⟩,⟨⟨Z952,(R Z5421 u90 90),Z952,Z952⟩,⟨Z2107,Z6556,Z2107,Z2107⟩,(R u127 Z3063 127),Z4456⟩,⟨⟨(R u24 Z1192 24),(R Z5545 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2312,Z6983,Z2312,Z2312⟩,(R u127 Z3262 127),(R (R (R Z4790 u38 38) u72 72) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4796 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R (R Z5556 u38 38) u90 90) u102 102),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2330,Z7019,Z2330,Z2330⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z343 79),(R Z4884 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1507,Z5867,Z1507,Z1507⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7441,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3619⟩,⟨⟨Z706,Z5220,Z706,Z706⟩,⟨(R u68 Z1848 68),Z6300,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,(R (R Z7762 u58 58) u108 108),Z2806,Z2806⟩,Z3863⟩,⟨⟨(R Z967 u81 81),(R Z5428 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2116,(R Z6566 u58 58),Z2116,Z2116⟩,(R Z3093 u58 58),Z4500⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4814 u72 72) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1291,(R (R Z5676 u38 38) u102 102),Z1291,Z1291⟩,⟨Z2367,Z7120,Z2367,Z2367⟩,Z3322⟩,⟨⟨(R u65 Z449 65),(R Z4903 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6096 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z7643,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3670⟩,⟨⟨(R u79 Z743 79),Z5294,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,Z6407,Z1923,Z1923⟩,⟨(R u24 Z2872 24),(R Z7824 u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3886⟩,⟨⟨Z1023,Z5466,Z1023,Z1023⟩,⟨Z2145,Z6618,Z2145,Z2145⟩,(R u63 Z3126 63),(R (R Z4616 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),(R Z4837 u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u32 Z1395 32),(R (R Z5790 u38 38) u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2401,Z7159,Z2401,Z2401⟩,Z3456⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1735 u38 38),Z6158,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2671,(R (R Z7680 u108 108) u118 118),Z2671,Z2671⟩,Z3722⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5339 u90 90),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2035,Z6464,Z2035,Z2035⟩,(R u113 Z2946 113),Z4164⟩,⟨⟨(R u24 Z1078 24),Z5486,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2184 u108 108),(R Z6674 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3191,Z4704⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4866 u72 72),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1468 u31 31),(R (R Z5809 u38 38) u102 102),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2505 u108 108),Z7343,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3569⟩,⟨⟨(R u79 Z646 79),(R (R Z5163 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1813,Z6260,Z1813,Z1813⟩,⟨(R u49 Z2705 49),(R Z7722 u58 58),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3773⟩,⟨⟨Z917,Z5393,Z917,Z917⟩,⟨(R (R Z2079 u72 72) u102 102),Z6524,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,(R Z3017 u90 90),Z4356⟩,⟨⟨Z1167,Z5507,Z1167,Z1167⟩,⟨Z2245,(R (R Z6712 u58 58) u118 118),Z2245,Z2245⟩,(R u127 Z3251 127),(R Z4767 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4800 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1248,(R Z5573 u90 90),Z1248,Z1248⟩,⟨Z2345,(R (R Z7036 u58 58) u118 118),Z2345,Z2345⟩,(R u63 Z3272 63)⟩,⟨⟨(R u24 Z369 24),(R Z4890 u72 72),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u32 Z1513 32),Z6044,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2547 49),Z7476,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3635⟩,⟨⟨Z716,(R (R Z5249 u38 38) u102 102),Z716,Z716⟩,⟨(R u68 Z1857 68),Z6312,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u127 Z2834 127),(R Z7771 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3873⟩,⟨⟨(R u24 Z977 24),Z5440,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2125,Z6580,Z2125,Z2125⟩,(R Z3097 u58 58),Z4565⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4820 u72 72) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1312 u18 18) u58 58),Z5699,(R (R Z1312 u18 18) u58 58),(R (R Z1312 u18 18) u58 58)⟩,⟨Z2380,Z7125,Z2380,Z2380⟩,Z3327⟩,⟨⟨Z478,Z5085,Z478,Z478⟩,⟨Z1659,Z6108,Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R Z7650 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3686⟩,⟨⟨(R u79 Z747 79),Z5310,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1989,Z6420,Z1989,Z1989⟩,⟨Z2902,(R Z7834 u108 108),Z2902,Z2902⟩,(R Z4012 u72 72)⟩,⟨⟨Z1051,Z5471,Z1051,Z1051⟩,⟨Z2154,Z6632,Z2154,Z2154⟩,(R u63 Z3140 63),Z4652⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4843 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1401 32),(R (R Z5795 u38 38) u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7170 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3463⟩,⟨⟨(R u79 Z557 79),Z5126,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1760 u66 66) u102 102),(R Z6168 u58 58),(R (R Z1760 u66 66) u102 102),(R (R Z1760 u66 66) u102 102)⟩,⟨Z2684,(R (R Z7687 u58 58) u118 118),Z2684,Z2684⟩,Z3739⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5354 u38 38) u102 102),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2039,Z6480,Z2039,Z2039⟩,(R u113 Z2958 113),Z4180⟩,⟨⟨Z1086,Z5492,Z1086,Z1086⟩,⟨Z2191,(R (R Z6682 u108 108) u118 118),Z2191,Z2191⟩,Z3222,Z4720⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R (R (R Z4870 u38 38) u72 72) u102 102),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1479,(R (R Z5813 u38 38) u102 102),Z1479,Z1479⟩,⟨(R u49 Z2518 49),(R Z7352 u58 58),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3578⟩,⟨⟨(R u79 Z657 79),Z5191,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1818,Z6268,Z1818,Z1818⟩,⟨(R u113 Z2738 113),(R Z7730 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3795⟩,⟨⟨Z937,Z5409,Z937,Z937⟩,⟨Z2083,Z6534,Z2083,Z2083⟩,(R u63 Z3037 63),(R Z4400 u90 90)⟩,⟨⟨(R Z1179 u88 88),(R Z5515 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2253,(R Z6927 u108 108),Z2253,Z2253⟩,(R u127 Z3255 127),(R (R (R Z4775 u38 38) u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4805 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1274,(R (R Z5620 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2351,(R Z7067 u58 58),Z2351,Z2351⟩,(R u127 Z3293 127)⟩,⟨⟨(R u1 Z415 1),(R Z4894 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1534,Z6062,Z1534,Z1534⟩,⟨(R u113 Z2575 113),Z7571,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3642⟩,⟨⟨Z720,(R (R Z5278 u38 38) u102 102),Z720,Z720⟩,⟨Z1871,(R Z6330 u108 108),Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R Z7782 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3878⟩,⟨⟨(R u82 (R u68 Z999 68) 82),(R (R Z5445 u38 38) u102 102),(R u82 (R u68 Z999 68) 82),(R u82 (R u68 Z999 68) 82)⟩,⟨Z2134,Z6592,Z2134,Z2134⟩,(R Z3118 u108 108),Z4588⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4826 u72 72),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1364 u31 31),Z5706,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2387,Z7133,Z2387,Z2387⟩,Z3380⟩,⟨⟨(R u76 Z489 76),Z5092,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6132,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7662 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3697⟩,⟨⟨(R u79 Z751 79),Z5317,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2006,Z6438,Z2006,Z2006⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7846 u108 108) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R Z4036 u72 72)⟩,⟨⟨Z1063,(R (R Z5475 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2170,(R Z6648 u118 118),Z2170,Z2170⟩,(R u127 Z3154 127),Z4668⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4848 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1412 32),(R (R Z5799 u38 38) u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7306 u58 58),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3517⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z5137,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1770,Z6244,Z1770,Z1770⟩,⟨Z2692,(R Z7695 u118 118),Z2692,Z2692⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5379,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2049,(R Z6492 u58 58),Z2049,Z2049⟩,Z3002,Z4240⟩,⟨⟨Z1096,Z5498,Z1096,Z1096⟩,⟨Z2212,Z6690,Z2212,Z2212⟩,(R Z3227 u118 118),(R Z4756 u72 72)⟩⟩,⟨⟨⟨Z300,(R (R (R Z4874 u38 38) u72 72) u102 102),Z300,Z300⟩,⟨Z1495,Z5824,Z1495,Z1495⟩,⟨(R u113 Z2526 113),(R Z7365 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3593⟩,⟨⟨Z688,Z5206,Z688,Z688⟩,⟨Z1823,Z6278,Z1823,Z1823⟩,⟨(R Z2750 u118 118),(R Z7736 u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3817⟩,⟨⟨Z949,Z5417,Z949,Z949⟩,⟨Z2095,Z6544,Z2095,Z2095⟩,(R u127 Z3051 127),(R (R Z4436 u38 38) u102 102)⟩,⟨⟨(R u24 Z1188 24),(R Z5529 u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2266 u12 12),(R Z6977 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u127 Z3259 127),(R Z4784 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4810 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5624 u38 38) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2358,Z7111,Z2358,Z2358⟩,Z3317⟩,⟨⟨(R u65 Z440 65),(R Z4899 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6084 u108 108),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2596 49),(R Z7638 u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3661⟩,⟨⟨(R u15 Z731 15),(R (R Z5282 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1918 u102 102),Z6340,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,(R (R Z7790 u58 58) u108 108),Z2859,Z2859⟩,Z3882⟩,⟨⟨(R u82 (R u68 Z1010 68) 82),Z5451,(R u82 (R u68 Z1010 68) 82),(R u82 (R u68 Z1010 68) 82)⟩,⟨Z2138,Z6608,Z2138,Z2138⟩,(R Z3122 u108 108),(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4832 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,Z5762,Z1390,Z1390⟩,⟨(R Z2396 u102 102),(R Z7151 u58 58),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3420⟩,⟨⟨(R u15 Z531 15),Z5099,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6148,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2667,(R Z7672 u58 58),Z2667,Z2667⟩,Z3704⟩,⟨⟨(R u79 Z755 79),Z5325,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2027,Z6452,Z2027,Z2027⟩,(R u49 Z2926 49),Z4140⟩,⟨⟨(R Z1072 u81 81),(R (R Z5479 u38 38) u102 102),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2180,Z6660,Z2180,Z2180⟩,(R u127 Z3165 127),Z4684⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4862 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u76 Z1440 76),(R (R Z5804 u38 38) u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2477,Z7335,Z2477,Z2477⟩,Z3553⟩,⟨⟨(R u15 Z621 15),(R (R Z5159 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1788,Z6252,Z1788,Z1788⟩,⟨Z2696,Z7709,Z2696,Z2696⟩,Z3764⟩,⟨⟨(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),(R (R Z5386 u38 38) u102 102),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90)⟩,⟨Z2062,(R Z6514 u108 108),Z2062,Z2062⟩,(R Z3013 u90 90),Z4304⟩,⟨⟨(R u82 Z1119 82),Z5503,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R Z2238 u108 108),(R Z6702 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 (R Z3247 u31 31) 63),(R Z4762 u72 72)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z4879 u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1500,Z5838,Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R (R Z7391 u58 58) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3614⟩,⟨⟨Z692,(R (R Z5213 u38 38) u102 102),Z692,Z692⟩,⟨Z1830,(R Z6286 u118 118),Z1830,Z1830⟩,⟨(R Z2776 u38 38),Z7755,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3858⟩,⟨⟨Z960,(R (R (R Z5422 u38 38) u90 90) u102 102),Z960,Z960⟩,⟨Z2108,Z6558,Z2108,Z2108⟩,Z3071,Z4468⟩,⟨⟨(R u32 (R u24 Z1193 24) 32),(R Z5547 u90 90),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2313,(R Z6987 u108 108),Z2313,Z2313⟩,(R u127 Z3263 127),(R Z4791 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4797 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R (R Z5557 u38 38) u90 90) u102 102),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2342,(R Z7028 u108 108),Z2342,Z2342⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u79 Z344 79),(R Z4885 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1510,Z6032,Z1510,Z1510⟩,⟨Z2541,(R Z7443 u58 58),Z2541,Z2541⟩,Z3620⟩,⟨⟨Z712,(R (R (R Z5226 u38 38) u90 90) u102 102),Z712,Z712⟩,⟨(R u68 Z1851 68),Z6304,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u63 Z2814 63),(R Z7766 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3864⟩,⟨⟨(R Z969 u81 81),(R (R Z5434 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2119,(R Z6568 u58 58),Z2119,Z2119⟩,(R Z3094 u58 58),Z4512⟩⟩,⟨⟨⟨Z88,(R (R Z4816 u72 72) u90 90),Z88,Z88⟩,⟨Z1294,(R (R Z5677 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2375,Z7121,Z2375,Z2375⟩,Z3324⟩,⟨⟨(R u65 Z450 65),(R (R Z5064 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6098 u58 58),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z7646,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3680⟩,⟨⟨(R u79 Z744 79),Z5295,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,Z6408,Z1977,Z1977⟩,⟨(R u24 Z2875 24),(R (R Z7825 u108 108) u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩,(R Z3980 u72 72)⟩,⟨⟨Z1045,Z5467,Z1045,Z1045⟩,⟨Z2147,Z6620,Z2147,Z2147⟩,(R u63 Z3127 63),(R (R Z4620 u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,(R Z4839 u72 72),Z194,Z194⟩,⟨Z1396,(R (R Z5791 u38 38) u102 102),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7162 u58 58),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3458⟩,⟨⟨(R u79 Z550 79),(R Z5112 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1736,Z6160,Z1736,Z1736⟩,⟨Z2673,(R (R Z7681 u58 58) u108 108),Z2673,Z2673⟩,Z3724⟩,⟨⟨(R u15 Z762 15),Z5342,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2036,Z6472,Z2036,Z2036⟩,(R u113 Z2947 113),Z4168⟩,⟨⟨(R u24 Z1079 24),Z5487,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2186 u108 108),(R Z6676 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3197,Z4708⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4867 u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1470 u31 31),(R (R Z5810 u38 38) u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2510 49),Z7344,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3570⟩,⟨⟨(R u79 Z647 79),(R (R Z5164 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1814,Z6262,Z1814,Z1814⟩,⟨(R u49 Z2706 49),(R Z7724 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3774⟩,⟨⟨Z934,Z5394,Z934,Z934⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z6528 u118 118),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,(R u63 Z3019 63),(R Z4384 u90 90)⟩,⟨⟨Z1168,Z5508,Z1168,Z1168⟩,⟨Z2247,Z6890,Z2247,Z2247⟩,(R u127 Z3252 127),(R Z4768 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4801 u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1259,(R Z5583 u90 90),Z1259,Z1259⟩,⟨Z2347,Z7056,Z2347,Z2347⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R Z375 u4 4),(R Z4891 u72 72),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u32 Z1515 32),Z6052,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2569 113),(R Z7486 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3637⟩,⟨⟨Z717,(R (R Z5268 u38 38) u102 102),Z717,Z717⟩,⟨(R u68 Z1860 68),Z6316,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u127 Z2837 127),(R Z7777 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3874⟩,⟨⟨Z979,Z5441,Z979,Z979⟩,⟨Z2130,(R Z6582 u108 108),Z2130,Z2130⟩,Z3099,Z4568⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4822 u72 72) u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1314 u18 18) u58 58),Z5700,(R (R Z1314 u18 18) u58 58),(R (R Z1314 u18 18) u58 58)⟩,⟨Z2381,(R Z7126 u118 118),Z2381,Z2381⟩,Z3372⟩,⟨⟨(R Z481 u12 12),Z5087,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6112,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R Z7655 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3688⟩,⟨⟨(R u79 Z748 79),(R Z5313 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2001,(R Z6430 u108 108),Z2001,Z2001⟩,⟨(R Z2906 u118 118),(R (R Z7836 u58 58) u108 108),(R Z2906 u118 118),(R Z2906 u118 118)⟩,(R (R (R Z4016 u38 38) u72 72) u102 102)⟩,⟨⟨Z1052,Z5472,Z1052,Z1052⟩,⟨Z2167,(R Z6636 u108 108),Z2167,Z2167⟩,(R u127 Z3151 127),Z4656⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4845 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1405 32),(R (R Z5796 u38 38) u102 102),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7171 u58 58),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3465⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R Z5129 u38 38) u102 102),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R (R Z1761 u66 66) u102 102),Z6234,(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨Z2686,Z7688,Z2686,Z2686⟩,Z3756⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5360,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2040,Z6482,Z2040,Z2040⟩,Z2992,Z4184⟩,⟨⟨(R u24 Z1090 24),Z5495,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2192,(R (R Z6684 u108 108) u118 118),Z2192,Z2192⟩,(R Z3224 u118 118),Z4732⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z4871 u38 38) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨Z1481,(R (R Z5814 u38 38) u102 102),Z1481,Z1481⟩,⟨(R u49 Z2521 49),Z7353,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3579⟩,⟨⟨(R u79 Z658 79),Z5193,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1819,Z6272,Z1819,Z1819⟩,⟨(R u113 Z2739 113),(R Z7731 u58 58),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3810⟩,⟨⟨Z939,Z5412,Z939,Z939⟩,⟨Z2084,Z6536,Z2084,Z2084⟩,(R u127 Z3045 127),(R Z4408 u90 90)⟩,⟨⟨(R Z1180 u88 88),(R Z5516 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2254,(R Z6931 u58 58),Z2254,Z2254⟩,(R u127 Z3256 127),(R Z4777 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4807 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1277,(R (R Z5621 u38 38) u102 102),Z1277,Z1277⟩,⟨Z2352,Z7071,Z2352,Z2352⟩,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z426 1),(R Z4896 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1535,Z6064,Z1535,Z1535⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7583 u108 108),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3644⟩,⟨⟨Z721,(R (R Z5279 u38 38) u102 102),Z721,Z721⟩,⟨Z1885,(R Z6332 u108 108),Z1885,Z1885⟩,⟨(R u127 Z2850 127),(R Z7787 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3879⟩,⟨⟨(R u82 Z1000 82),Z5448,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2135,(R Z6596 u118 118),Z2135,Z2135⟩,Z3119,(R (R Z4592 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4828 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1366 u31 31),(R (R Z5755 u38 38) u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2390,(R Z7136 u58 58),Z2390,Z2390⟩,Z3395⟩,⟨⟨(R u76 Z498 76),(R (R Z5093 u38 38) u102 102),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6136,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R Z7668 u108 108),Z2647,Z2647⟩,Z3699⟩,⟨⟨(R u79 Z752 79),(R (R Z5318 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2009,Z6440,Z2009,Z2009⟩,⟨(R Z2910 u88 88),(R (R Z7847 u58 58) u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R Z4044 u72 72)⟩,⟨⟨Z1064,(R (R Z5476 u38 38) u102 102),Z1064,Z1064⟩,⟨Z2171,(R Z6652 u58 58),Z2171,Z2171⟩,(R u127 Z3162 127),Z4672⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4859 u38 38) u72 72) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u76 Z1428 76),(R (R Z5801 u38 38) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2454,Z7332,Z2454,Z2454⟩,Z3519⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z5151,(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1771,Z6246,Z1771,Z1771⟩,⟨Z2693,(R Z7696 u58 58),Z2693,Z2693⟩,Z3761⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5380,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2050,Z6494,Z2050,Z2050⟩,Z3003,Z4248⟩,⟨⟨(R u82 Z1107 82),Z5499,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2214,Z6692,Z2214,Z2214⟩,(R u63 Z3232 63),(R Z4758 u72 72)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R (R Z4875 u38 38) u72 72) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1496,Z5825,Z1496,Z1496⟩,⟨(R u113 Z2527 113),(R Z7382 u58 58),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3595⟩,⟨⟨Z689,Z5207,Z689,Z689⟩,⟨Z1824,Z6280,Z1824,Z1824⟩,⟨Z2768,Z7738,Z2768,Z2768⟩,Z3823⟩,⟨⟨Z950,(R Z5418 u90 90),Z950,Z950⟩,⟨Z2096,Z6548,Z2096,Z2096⟩,(R u127 Z3057 127),Z4444⟩,⟨⟨(R u32 (R u24 Z1190 24) 32),(R Z5531 u90 90),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2295,(R Z6981 u58 58),Z2295,Z2295⟩,(R u127 Z3260 127),(R Z4786 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4811 u72 72),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5639,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2360,(R Z7117 u58 58),Z2360,Z2360⟩,Z3318⟩,⟨⟨(R u65 Z441 65),(R Z4900 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6088,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),Z7640,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3665⟩,⟨⟨(R u15 Z735 15),(R (R Z5283 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),(R Z6344 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2860,(R Z7795 u58 58),Z2860,Z2860⟩,Z3883⟩,⟨⟨(R u82 Z1011 82),Z5452,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2140,(R Z6610 u108 108),Z2140,Z2140⟩,(R Z3123 u108 108),(R (R Z4604 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z4834 u72 72),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1392,Z5774,Z1392,Z1392⟩,⟨Z2397,Z7155,Z2397,Z2397⟩,Z3451⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5101,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1712,(R Z6150 u108 108),Z1712,Z1712⟩,⟨Z2668,(R Z7673 u108 108),Z2668,Z2668⟩,Z3716⟩,⟨⟨(R u79 Z757 79),Z5326,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2028,Z6454,Z2028,Z2028⟩,(R u49 Z2932 49),Z4144⟩,⟨⟨(R Z1074 u81 81),(R (R Z5480 u38 38) u102 102),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2181,Z6664,Z2181,Z2181⟩,(R u127 Z3166 127),Z4688⟩⟩,⟨⟨⟨Z244,(R Z4863 u72 72),Z244,Z244⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5806 u38 38) u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2478,(R Z7338 u108 108),Z2478,Z2478⟩,Z3560⟩,⟨⟨(R u15 Z622 15),(R (R Z5160 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1789,Z6254,Z1789,Z1789⟩,⟨Z2697,Z7715,Z2697,Z2697⟩,Z3765⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z5387 u38 38) u102 102),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z2064,(R Z6516 u108 108),Z2064,Z2064⟩,(R Z3014 u90 90),Z4329⟩,⟨⟨(R (R Z1126 u88 88) u118 118),Z5504,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2240 u108 108),(R Z6704 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3248 127),(R Z4764 u72 72)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z4880 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1501 32),Z5840,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2532 113),(R Z7396 u58 58),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3615⟩,⟨⟨Z694,Z5216,Z694,Z694⟩,⟨Z1832,(R Z6288 u118 118),Z1832,Z1832⟩,⟨(R Z2777 u38 38),(R Z7758 u58 58),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3859⟩,⟨⟨Z961,(R Z5423 u90 90),Z961,Z961⟩,⟨Z2110,Z6560,Z2110,Z2110⟩,Z3079,Z4476⟩,⟨⟨(R u32 (R u24 Z1196 24) 32),(R (R (R Z5553 u38 38) u90 90) u102 102),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2315,Z6989,Z2315,Z2315⟩,Z3264,(R Z4792 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4798 u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1235,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1235,Z1235⟩,⟨Z2343,(R Z7034 u118 118),Z2343,Z2343⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z346 79),(R Z4886 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1511 32),Z6038,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2542 49),(R Z7448 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3632⟩,⟨⟨Z714,(R Z5232 u90 90),Z714,Z714⟩,⟨(R u68 Z1854 68),Z6308,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u63 Z2815 63),(R Z7767 u58 58),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3866⟩,⟨⟨Z970,Z5437,Z970,Z970⟩,⟨Z2121,Z6572,Z2121,Z2121⟩,(R Z3095 u58 58),(R (R Z4556 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z4817 u38 38) u72 72) u90 90) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1310 u18 18) u58 58),(R (R Z5679 u38 38) u102 102),(R (R Z1310 u18 18) u58 58),(R (R Z1310 u18 18) u58 58)⟩,⟨Z2377,Z7122,Z2377,Z2377⟩,Z3325⟩,⟨⟨(R u65 Z452 65),(R Z5074 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z6100 u58 58),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2623 113),(R Z7647 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3683⟩,⟨⟨(R u79 Z745 79),Z5296,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1978,Z6410,Z1978,Z1978⟩,⟨(R u24 Z2878 24),(R Z7831 u58 58),(R u24 Z2878 24),(R u24 Z2878 24)⟩,(R Z3988 u72 72)⟩,⟨⟨Z1046,Z5469,Z1046,Z1046⟩,⟨Z2149,(R Z6624 u118 118),Z2149,Z2149⟩,(R u63 Z3128 63),Z4628⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4840 u38 38) u72 72) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1398,(R (R Z5792 u38 38) u102 102),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7166 u58 58) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3460⟩,⟨⟨(R u79 Z551 79),(R Z5114 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1737 u38 38),(R Z6164 u118 118),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2678,(R Z7685 u118 118),Z2678,Z2678⟩,Z3729⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5343 u38 38) u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2037,(R Z6474 u108 108),Z2037,Z2037⟩,(R u113 Z2952 113),Z4172⟩,⟨⟨(R u24 Z1080 24),Z5490,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2188 u108 108),(R Z6678 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3200 u58 58),Z4712⟩⟩,⟨⟨⟨(R Z273 u38 38),(R (R (R Z4868 u38 38) u72 72) u102 102),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1471 u31 31),(R (R Z5811 u38 38) u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2514 49),(R Z7348 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3572⟩,⟨⟨(R u79 Z648 79),Z5170,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1815,Z6264,Z1815,Z1815⟩,⟨(R u49 Z2707 49),(R (R Z7725 u108 108) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3793⟩,⟨⟨Z935,Z5400,Z935,Z935⟩,⟨(R Z2081 u72 72),(R Z6530 u58 58),(R Z2081 u72 72),(R Z2081 u72 72)⟩,(R u63 Z3024 63),(R (R (R Z4388 u38 38) u90 90) u102 102)⟩,⟨⟨(R Z1176 u88 88),(R Z5509 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2248,(R Z6900 u58 58),Z2248,Z2248⟩,(R u127 Z3253 127),(R Z4769 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4803 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1260,(R Z5585 u90 90),Z1260,Z1260⟩,⟨Z2348,Z7057,Z2348,Z2348⟩,(R u127 Z3291 127)⟩,⟨⟨Z406,(R Z4892 u72 72),Z406,Z406⟩,⟨(R u32 Z1516 32),Z6056,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2570 113),(R Z7487 u58 58),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3639⟩,⟨⟨Z718,Z5274,Z718,Z718⟩,⟨(R u68 Z1863 68),Z6320,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u127 Z2840 127),Z7779,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3875⟩,⟨⟨(R u24 Z988 24),Z5442,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2131,(R Z6584 u108 108),Z2131,Z2131⟩,Z3108,Z4576⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4823 u72 72) u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1341,Z5701,Z1341,Z1341⟩,⟨Z2384,(R Z7127 u58 58),Z2384,Z2384⟩,Z3375⟩,⟨⟨(R Z483 u12 12),Z5089,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6124,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R Z7658 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3690⟩,⟨⟨(R u79 Z749 79),Z5314,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2002,(R Z6432 u108 108),Z2002,Z2002⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7839 u58 58),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,(R Z4024 u72 72)⟩,⟨⟨Z1053,(R (R Z5473 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2168,Z6640,Z2168,Z2168⟩,(R u127 Z3152 127),Z4660⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4846 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1407 32),(R (R Z5797 u38 38) u102 102),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7172 u58 58) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3498⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z5135,(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R (R Z1763 u66 66) u102 102),Z6236,(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨Z2690,Z7691,Z2690,Z2690⟩,Z3758⟩,⟨⟨(R u79 Z788 79),Z5374,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2047,(R Z6488 u118 118),Z2047,Z2047⟩,Z2994,Z4188⟩,⟨⟨(R u24 Z1091 24),Z5496,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2193,(R (R Z6686 u58 58) u108 108),Z2193,Z2193⟩,(R Z3225 u118 118),(R (R Z4754 u72 72) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z4872 u38 38) u72 72) u102 102),(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,⟨Z1490,(R (R Z5815 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R Z7357 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589⟩,⟨⟨(R u79 Z660 79),Z5196,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1820,(R Z6274 u108 108),Z1820,Z1820⟩,⟨(R u113 Z2744 113),(R (R Z7732 u58 58) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3813⟩,⟨⟨Z940,Z5415,Z940,Z940⟩,⟨Z2089,Z6538,Z2089,Z2089⟩,(R u127 Z3049 127),(R Z4420 u90 90)⟩,⟨⟨(R u32 (R u24 Z1184 24) 32),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2256,Z6943,Z2256,Z2256⟩,(R u127 Z3257 127),(R Z4781 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4808 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5622 u38 38) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2354,(R Z7081 u58 58),Z2354,Z2354⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z434 65),(R Z4897 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1546,Z6080,Z1546,Z1546⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7633,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3645⟩,⟨⟨(R u15 Z727 15),(R (R Z5280 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),Z6336,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2852 127),(R Z7788 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3880⟩,⟨⟨(R u68 Z1004 68),Z5449,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2136,(R Z6600 u58 58),Z2136,Z2136⟩,(R Z3120 u108 108),(R (R Z4593 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4829 u38 38) u72 72) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,(R (R Z5757 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2393,(R Z7140 u108 108),Z2393,Z2393⟩,Z3397⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z5096,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6140,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,Z7670,Z2652,Z2652⟩,Z3701⟩,⟨⟨(R u79 Z753 79),Z5323,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2013,(R Z6444 u118 118),Z2013,Z2013⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z7852 u58 58) u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z4124⟩,⟨⟨(R Z1070 u81 81),(R (R Z5477 u38 38) u102 102),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2172,(R Z6654 u108 108),Z2172,Z2172⟩,(R u127 Z3163 127),Z4676⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4860 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1429,(R (R Z5802 u38 38) u102 102),Z1429,Z1429⟩,⟨Z2465,Z7333,Z2465,Z2465⟩,Z3524⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z5157 u38 38) u102 102),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1783,Z6250,Z1783,Z1783⟩,⟨Z2694,(R Z7700 u108 108),Z2694,Z2694⟩,Z3762⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5383 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2053 u38 38),Z6504,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3005,Z4252⟩,⟨⟨(R u82 Z1108 82),Z5500,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2236 u108 108),(R Z6696 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3233 63),(R (R (R Z4759 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z4877 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1497,Z5828,Z1497,Z1497⟩,⟨(R u113 Z2528 113),(R Z7389 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3596⟩,⟨⟨Z690,Z5210,Z690,Z690⟩,⟨Z1826,Z6282,Z1826,Z1826⟩,⟨(R Z2774 u38 38),(R Z7749 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3830⟩,⟨⟨Z951,(R Z5419 u90 90),Z951,Z951⟩,⟨Z2105,(R Z6552 u108 108),Z2105,Z2105⟩,(R u127 Z3062 127),Z4448⟩,⟨⟨(R u32 (R u24 Z1191 24) 32),(R Z5544 u90 90),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2300,Z6982,Z2300,Z2300⟩,(R u127 Z3261 127),(R Z4789 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4812 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1287 u81 81),Z5650,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2361,Z7118,Z2361,Z2361⟩,Z3319⟩,⟨⟨(R u65 Z446 65),(R Z4901 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6090,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),(R Z7641 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3666⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5284 u38 38) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1920 u102 102),(R Z6348 u58 58),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2870,(R Z7809 u108 108),Z2870,Z2870⟩,Z3884⟩,⟨⟨(R u82 (R u68 Z1012 68) 82),(R (R Z5464 u38 38) u102 102),(R u82 (R u68 Z1012 68) 82),(R u82 (R u68 Z1012 68) 82)⟩,⟨Z2141,(R Z6612 u108 108),Z2141,Z2141⟩,Z3124,(R (R Z4608 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),(R Z4835 u72 72),(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1393,Z5775,Z1393,Z1393⟩,⟨(R Z2398 u102 102),(R Z7156 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3452⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5102 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1733 u38 38),(R Z6152 u108 108),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2669,Z7674,Z2669,Z2669⟩,Z3718⟩,⟨⟨Z758,(R (R (R Z5331 u38 38) u90 90) u102 102),Z758,Z758⟩,⟨Z2029,Z6456,Z2029,Z2029⟩,(R u113 Z2940 113),Z4152⟩,⟨⟨(R Z1075 u81 81),Z5482,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2182,(R Z6668 u118 118),Z2182,Z2182⟩,Z3177,Z4692⟩⟩,⟨⟨⟨Z247,(R Z4864 u72 72),Z247,Z247⟩,⟨Z1447,(R (R Z5807 u38 38) u102 102),Z1447,Z1447⟩,⟨Z2479,(R Z7341 u118 118),Z2479,Z2479⟩,Z3563⟩,⟨⟨(R u15 Z634 15),(R (R Z5161 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1799,Z6256,Z1799,Z1799⟩,⟨Z2700,(R Z7716 u118 118),Z2700,Z2700⟩,Z3767⟩,⟨⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R Z5388 u38 38) u102 102),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90)⟩,⟨Z2073,Z6520,Z2073,Z2073⟩,(R Z3015 u90 90),Z4332⟩,⟨⟨Z1129,Z5505,Z1129,Z1129⟩,⟨Z2243,(R Z6706 u58 58),Z2243,Z2243⟩,(R u127 Z3249 127),(R Z4765 u72 72)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z4881 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u32 Z1503 32),Z5845,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2534 113),(R (R Z7397 u58 58) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3616⟩,⟨⟨Z695,Z5218,Z695,Z695⟩,⟨Z1835,(R Z6290 u58 58),Z1835,Z1835⟩,⟨(R Z2778 u38 38),(R Z7760 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3860⟩,⟨⟨(R Z964 u81 81),(R Z5425 u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2112,(R Z6562 u118 118),Z2112,Z2112⟩,Z3088,Z4488⟩,⟨⟨(R u32 (R u24 Z1197 24) 32),(R (R (R Z5554 u38 38) u90 90) u102 102),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2318,(R Z6996 u108 108),Z2318,Z2318⟩,(R u63 Z3265 63),(R Z4793 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19930 ok19930)
