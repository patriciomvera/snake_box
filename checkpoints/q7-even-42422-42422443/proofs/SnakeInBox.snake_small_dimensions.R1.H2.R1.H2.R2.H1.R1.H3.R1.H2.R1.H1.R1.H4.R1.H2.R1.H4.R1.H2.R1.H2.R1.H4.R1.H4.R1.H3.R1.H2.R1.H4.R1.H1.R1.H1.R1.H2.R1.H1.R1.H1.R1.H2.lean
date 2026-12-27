import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s38351 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 88521223348365) (lf 102264245534736) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 131956025983066) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 882782500026875916) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731907719) (lf 3318163) (lf 9731907719) (lf 9731907719)) (node (lf 57728185999399) (lf 117657945423896) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 14966997074) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 11409162282) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892968591) (lf 89620398571544) (lf 13892968591) (lf 13892968591)) (node (lf 31339638579221) (lf 981896874993221672) (lf 31339638579221) (lf 31339638579221)) (node (lf 999917328870719638) (lf 122609103208522) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 15570108504) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429659287) (lf 1116992774085738550) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 8855274923874838855732) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 7453313342881852227592) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 115454224498748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 778267) (lf 6862891440528599253016) (lf 778267) (lf 778267)) (node (lf 99740291179273090748661770) (lf 74773166751752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623227781164) (lf 990868891083964428) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 9597722763) (lf 3260781) (lf 9597722763) (lf 9597722763)) (node (lf 1053944579064422562) (lf 9150368772665060474908) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843418129) (lf 1004418176765280294) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712114405) (lf 134152364916786) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812111379) (lf 10940022812) (lf 1812111379) (lf 1812111379)) (node (lf 101167217918100) (lf 11677319212) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003542139091) (lf 115455969452114) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 882796793678037030) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84626873552489231146975240) (lf 13691805772) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064438813) (lf 8855401025763917086774) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258181) (lf 74774039166984) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 891820485607211076) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 9463472261) (lf 9463472261)) (node (lf 1318945) (lf 819738698689380376) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 1004393986301149204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 747678907909849108) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594819598) (lf 131951865233436) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698569875) (lf 122607492759602) (lf 14698569875) (lf 14698569875)) (node (lf 16577880279) (lf 14093533244) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496389) (lf 98966985670700) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802102669479) (lf 13690830892) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718491165) (lf 630578720528236552) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056863) (lf 101162318004280) (lf 1056863) (lf 1056863))) (node (node (lf 828750302635278472) (lf 16912769148) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1597507) (lf 9298276008120105762874) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 120955675049996) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 111057922818122) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 7600878297068635340824) (lf 1368103) (lf 1368103)) (node (lf 51132727140365) (lf 11409285162) (lf 51132727140365) (lf 51132727140365)) (node (lf 8255332403) (lf 990873289130475540) (lf 8255332403) (lf 8255332403))) (node (node (lf 918820095555379338) (lf 3383707) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 92487031301390908245950482) (lf 810743593928343592) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120960373522580) (lf 1004423676336767044) (lf 120960373522580) (lf 120960373522580)) (node (lf 136905775554793) (lf 13556645962) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537345173) (lf 138549404860460) (lf 10537345173) (lf 10537345173)) (node (lf 66524279136281) (lf 100067235512366) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 9127460872) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 1044936275599753272) (lf 8658067577) (lf 8658067577))) (node (node (lf 8043618171440365453450) (lf 9664004112) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13758931077) (lf 9298239989218691383372) (lf 13758931077) (lf 13758931077)) (node (lf 16175145191) (lf 8560117989505461846028) (lf 16175145191) (lf 16175145191)) (lf 3457325)))) (node (node (node (node (lf 548869) (lf 3522871) (lf 548869) (lf 548869)) (node (lf 720662262378037388) (lf 9150503874056812068880) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15637979273) (lf 138554572243056) (lf 15637979273) (lf 15637979273)) (node (lf 62129722712109) (lf 7748542315054057996300) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10268778629) (lf 3228003) (lf 10268778629) (lf 10268778629)) (node (lf 10920940896786378440712) (lf 138548666662936) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 100949364644899552838074382) (lf 15570108511) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724936103172250681396) (lf 11409391658) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10035172900632860393480) (lf 918823944382414872) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64324987412501) (lf 1135019264605519912) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426882073) (lf 1099000918181838922) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 14764834908) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 12483584058) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 113261777895476) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 9002839845076273135624) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 7248412732) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 86441664369572614215221262) (lf 9297861658262689251352) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813212455051) (lf 14966423564) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211023) (lf 97866467393556) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 3375473) (lf 11476787339) (lf 11476787339)) (node (lf 33538124898317) (lf 7896026204447548293148) (lf 33538124898317) (lf 33538124898317)) (node (lf 1513271052884082704) (lf 122606687453222) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 139104664461493) (lf 111063023042616) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10134659219) (lf 1134996726765027356) (lf 10134659219) (lf 10134659219)) (node (lf 134152768102548) (lf 918833285130780716) (lf 134152768102548) (lf 134152768102548)) (node (lf 138003407855819) (lf 122610311200856) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 909820589123387434) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252200188107210760) (lf 13826023502) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570810925) (lf 138550679928886) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443580645) (lf 666609716033650700) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 8117477227315245695044) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (node (lf 10805813401) (lf 10200907800) (lf 10805813401) (lf 10805813401)) (node (lf 59928820162635) (lf 1004413777510744084) (lf 59928820162635) (lf 59928820162635)) (node (lf 70926084186193) (lf 828743702544842772) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 81000834017453136196747268) (lf 3506553) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11745419407) (lf 9298239962830412316700) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 1004418177973239864) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 884796) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836931263069331474) (lf 112163272884268) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135801968320663) (lf 1117005965339246636) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 666607517010395144) (lf 14832853197) (lf 14832853197)) (node (lf 115457138689183988937637950) (lf 8117450199120411656248) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107144219) (lf 1135039060579942512) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 8855365009061525962828) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 6789149493632830849036) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 1044946171472969802) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3211609) (lf 13356032135) (lf 13356032135)) (node (lf 56628540153895) (lf 9297978751853001097240) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551661581) (lf 14966784056) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 11140562982) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 3506559) (lf 5301739535) (lf 5301739535)) (node (lf 102816485367955) (lf 918833285130780712) (lf 102816485367955) (lf 102816485367955)) (node (lf 134155184144532) (lf 1004413780866187334) (lf 134155184144532) (lf 134155184144532)) (node (lf 141303956283577) (lf 13556875338) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 99516339626117) (lf 819754099167117364) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279021593) (lf 9150503890549486485550) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827031) (lf 127552476479496) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 1098979471933669432) (lf 17249050865) (lf 17249050865))) (node (node (lf 33537050976269) (lf 918813493921415184) (lf 33537050976269) (lf 33537050976269)) (node (lf 13758931077) (lf 9150548944137946316878) (lf 13758931077) (lf 13758931077)) (node (lf 16712016101) (lf 891789696731414540) (lf 16712016101) (lf 16712016101)) (lf 3440943)))) (node (node (node (node (lf 286739) (lf 3440955) (lf 286739) (lf 286739)) (node (lf 990878240020267148) (lf 117657408552976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127556637982856) (lf 1004384089891045384) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727060930605) (lf 76971720179724) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1006739467) (lf 3178857) (lf 1006739467) (lf 1006739467)) (node (lf 90068884532267570048622626) (lf 810733698323644444) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1071978770998051014) (lf 1826924) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028083) (lf 107764085456946) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035389081661512712200) (lf 13087473688) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 64325524299797) (lf 16107044904) (lf 64325524299797) (lf 64325524299797)) (node (lf 189124053770264) (lf 127550328922192) (lf 189124053770264) (lf 189124053770264)) (node (lf 16846250171) (lf 16375513196) (lf 16846250171) (lf 16846250171))) (node (node (lf 48929945346069) (lf 1116994973108994106) (lf 48929945346069) (lf 48929945346069)) (node (lf 102816283967642) (lf 131953475846196) (lf 102816283967642) (lf 102816283967642)) (node (lf 1925283) (lf 7453367386077380771848) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 127550328864828) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1826977) (lf 918817891967893528) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 1004418175020449804) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 111060607123476) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 3482023) (lf 13624500363) (lf 13624500363)) (node (lf 1351139265865949226) (lf 102265050841116) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 12470512453668972421186) (lf 122606955724842) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023543) (lf 120958627840056) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 107214597963816) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 918834384642424876) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191345281055680184474) (lf 120953527591004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 97863783120946) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 101715094462601) (lf 14362894422) (lf 101715094462601) (lf 101715094462601)) (node (lf 95509714816837451367415836) (lf 9298077849736501100602) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892455) (lf 101164465455116) (lf 1892455) (lf 1892455)) (node (lf 3473689) (lf 107759387934788) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617319431) (lf 3293521) (lf 2617319431) (lf 2617319431)) (node (lf 1319065) (lf 95667712540696) (lf 1319065) (lf 1319065)) (node (lf 42336231399437) (lf 81370236518420) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323209296) (lf 945837291111677972) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 112710479093899) (lf 3375485) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071952929991475342) (lf 100059182366760) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443400389) (lf 7248535612) (lf 16443400389) (lf 16443400389)) (node (lf 66528440295481) (lf 13154058308) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86321931657363) (lf 1335340) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107986675685179542) (lf 1117012562409111596) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510733389981) (lf 91268592222216) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105567) (lf 909828287046959160) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 8855121781696298680336) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 8855401037858544992332) (lf 1728707) (lf 1728707)) (node (lf 66527500738601) (lf 8560036924712169029644) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375401) (lf 120953527566416) (lf 3375401) (lf 3375401)))) (node (node (node (lf 22541129293829) (lf 3391835) (lf 22541129293829) (lf 22541129293829)) (node (lf 127005875364007) (lf 7600977376260437671960) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849485) (lf 14966882372) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846315731) (lf 120957419880486) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 89619861700624) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 918834384642424872) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587159) (lf 108858027212870) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812360888) (lf 14764703824) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6641530511650192507012) (lf 981883685752750132) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 136901614297269) (lf 131953073193006) (lf 136901614297269) (lf 136901614297269)) (node (lf 942181) (lf 6567788562548890320904) (lf 942181) (lf 942181)) (node (lf 2105585) (lf 945863679390810172) (lf 2105585) (lf 2105585))) (node (node (lf 85835946946058649289785356) (lf 1116971880478507024) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027664488512300269574) (lf 138552290541646) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 990868890009960460) (lf 7449976939) (lf 7449976939)) (lf 3162419)))) (node (node (node (node (lf 1204357) (lf 3309885) (lf 1204357) (lf 1204357)) (node (lf 270351) (lf 136349106503696) (lf 270351) (lf 270351)) (node (lf 50033081294923) (lf 1004410478170505224) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623630630956) (lf 990868890010189836) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2885804043) (lf 3309929) (lf 2885804043) (lf 2885804043)) (node (lf 129205167055019) (lf 1134992876326158364) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 1004400584578973734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664576181) (lf 11946098738) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10805715085) (lf 878300893853155356) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 1135039055815114792) (lf 101716973740181) (lf 101716973740181)) (node (lf 104575551798932480008470554) (lf 122609640079442) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732084845) (lf 91265371176998) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 48929945329673) (lf 963882483530252364) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126002723126591642) (lf 7527109351664846848054) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8929278100447367282850) (lf 909801897425715208) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 127550597431356) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 1237135) (lf 1080947480969150488) (lf 1237135) (lf 1237135)) (node (lf 8634058124478226456770) (lf 122604942622732) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943791) (lf 9932996628) (lf 16040943791) (lf 16040943791))) (node (node (lf 42332338626565) (lf 3277173) (lf 42332338626565) (lf 42332338626565)) (node (lf 1433647) (lf 112160655638556) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 1004413779524010034) (lf 14698602707) (lf 14698602707)) (node (lf 16712130803) (lf 13153894460) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 1597480) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 12482723884) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 76974940848136) (lf 1810525) (lf 1810525)) (node (lf 140754468946140) (lf 101160438956088) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 101715631349897) (lf 16107462768) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515681) (lf 131953878499386) (lf 1515681) (lf 1515681)) (node (lf 16040927463) (lf 111060070252556) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 990899677409542212) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3227987) (lf 9597689991) (lf 9597689991)) (node (lf 417827) (lf 7527082313574408159256) (lf 417827) (lf 417827)) (node (lf 51132727140421) (lf 81371108990996) (lf 51132727140421) (lf 51132727140421)) (node (lf 140753663541480) (lf 990873288056635412) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 112710479093893) (lf 3473789) (lf 112710479093893) (lf 112710479093893)) (node (lf 1974417) (lf 360488) (lf 1974417) (lf 1974417)) (node (lf 14832672917) (lf 1004418178778546244) (lf 14832672917) (lf 14832672917)) (node (lf 66528305946681) (lf 134153572876356) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537312403) (lf 131954482479148) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813337) (lf 1117024657037197356) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353181) (lf 9127297032) (lf 16980353181) (lf 16980353181)) (node (lf 2023663) (lf 1044936275599687736) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 9297861653864642740240) (lf 14698111123) (lf 14698111123)) (node (lf 11953940561512599404548) (lf 131955086458956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196222757368004648) (lf 7453313345080875483148) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244331) (lf 134148204101712) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740061023700435124228) (lf 3539291) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1035923583015338118) (lf 113259898847256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713499443340) (lf 14966931530) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007157) (lf 101166478721066) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 10939924496) (lf 11745222795) (lf 11745222795)) (node (lf 8929061900174174208146) (lf 1135007169977434152) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 118211661586583) (lf 122608834936902) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410180968632) (lf 14093582418) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5838921751) (lf 1135006073083625524) (lf 5838921751) (lf 5838921751)) (node (lf 12416622745) (lf 7527091336166825705524) (lf 12416622745) (lf 12416622745)) (node (lf 106994141370981130044981282) (lf 801715504489578504) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 1098987168514752572) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736230924) (lf 7527082309176361648144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15503843527) (lf 9298140915524447191126) (lf 15503843527) (lf 15503843527)) (node (lf 7181262891) (lf 882782498147827724) (lf 7181262891) (lf 7181262891)) (lf 3375413))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 90117) (lf 90117)) (node (lf 121506840682645) (lf 9297996761853464100880) (lf 121506840682645) (lf 121506840682645)) (node (lf 15637995717) (lf 136354072559706) (lf 15637995717) (lf 15637995717)) (node (lf 15772246187) (lf 7453376395475658784780) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268778631) (lf 3514795) (lf 10268778631) (lf 10268778631)) (node (lf 57727112241161) (lf 119856968712216) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 1826904) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528306044981) (lf 11409227818) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 7600842263877932630150) (lf 107212584615960) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864371) (lf 13690830888) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553951382) (lf 1044946171204460618) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 884824) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 1135007172595253302) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 112162266251316) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 828737103596027912) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 5906235452) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 188431) (lf 85772107743256) (lf 188431) (lf 188431)) (node (lf 99740291233316286277107722) (lf 122604674023432) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1957999) (lf 9003056020057410568204) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 3309933) (lf 10403029131) (lf 10403029131)) (node (lf 1053937981793255562) (lf 7527082315773431414812) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513271052884099148) (lf 122606687289382) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 136905641205941) (lf 12348522552) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3422724115) (lf 13087506460) (lf 3422724115) (lf 3422724115)) (node (lf 134152768102578) (lf 1116988373152940076) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510733439131) (lf 122609640243282) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 909818391442309158) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84628054144109948558278664) (lf 1080976073842098252) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723570860077) (lf 119858981978166) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852630117) (lf 9003001974662858768392) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 909834882237677636) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 10000343173) (lf 10000343173)) (node (lf 2214830105) (lf 837753097467297816) (lf 2214830105) (lf 2214830105)) (node (lf 1679437) (lf 882786897200971796) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 8117315071340380995604) (lf 1974385) (lf 1974385))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 136349911810076) (lf 11745452199) (lf 11745452199)) (node (lf 16309182611) (lf 1099000916571226162) (lf 16309182611) (lf 16309182611)) (node (lf 16577880247) (lf 720956) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004497941) (lf 107214463729708) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669463) (lf 1080976068271767596) (lf 135802102669463) (lf 135802102669463)) (node (lf 1567320846287716428) (lf 8559919828922833928200) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 1007727) (lf 1098979471933276216) (lf 1007727) (lf 1007727))) (node (node (lf 828750302635262088) (lf 16912449603) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 565315) (lf 7896134317226884448332) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 127552744914956) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 945866979670638666) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (node (lf 30239724216359) (lf 100065759117336) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162573) (lf 14966669354) (lf 59928820162573) (lf 59928820162573)) (node (lf 7718199347) (lf 93469628776486) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095354028164) (lf 3408255) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 92487031319405306755432466) (lf 11677319208) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134155184259220) (lf 1044942872669577284) (lf 134155184259220) (lf 134155184259220)) (node (lf 136905775554745) (lf 13556711498) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99516071190661) (lf 138551552344108) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638497305) (lf 7527109347266800336942) (lf 31339638497305) (lf 31339638497305)) (node (lf 778327) (lf 115457848393736) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 990893080339775544) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286173) (lf 783705503087034384) (lf 1286173) (lf 1286173)) (node (lf 1876165) (lf 9298276018015710412876) (lf 1876165) (lf 1876165)) (node (lf 16712016103) (lf 828739304498331660) (lf 16712016103) (lf 16712016103)) (lf 3522861)))) (node (node (node (node (lf 90119) (lf 3326265) (lf 90119) (lf 90119)) (node (lf 8117288054694580748428) (lf 7896134284241535614992) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15570878660) (lf 138555109113976) (lf 15570878660) (lf 15570878660)) (node (lf 68727060930661) (lf 909804096448970764) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10268844169) (lf 3260771) (lf 10268844169) (lf 10268844169)) (node (lf 1333122668064743432) (lf 9150666008041444212760) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 131405532717255) (lf 15571083368) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724918087124272316468) (lf 134151828045866) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10035389073414974177288) (lf 918841536568459288) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 33538930286613) (lf 13825065000) (lf 33538930286613) (lf 33538930286613)) (node (lf 189124053770326) (lf 122609640030288) (lf 189124053770326) (lf 189124053770326)) (node (lf 16846315739) (lf 134155183489116) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 13087752250) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 117659824472116) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 882780298319200264) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 134148203872316) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 1319067) (lf 83565836828696) (lf 1319067) (lf 1319067)) (node (lf 129207314784459) (lf 1004400582834143244) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584210991) (lf 101165002326036) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 3408241) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723179) (lf 100066027552796) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 1099000915765919782) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 12348686392) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403094675) (lf 1135014318951071772) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 12080021548) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 127550328922200) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 93464394596394) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107194376) (lf 1080977173353726030) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723570810909) (lf 9150666024534118629430) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638241477) (lf 666609716570521612) (lf 15638241477) (lf 15638241477)) (node (lf 3375385) (lf 909834884116725828) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 13221666949) (lf 13221666949)) (node (lf 10805813393) (lf 1116976278525018136) (lf 10805813393) (lf 10805813393)) (node (lf 44535388921869) (lf 122605479264276) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577380161132323242088) (lf 882786895388966932) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 81000834017453136398098436) (lf 3539321) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16040452263) (lf 9298275991627431346204) (lf 16040452263) (lf 16040452263)) (node (lf 14832787653) (lf 122607895248952) (lf 14832787653) (lf 14832787653)) (node (lf 9150697582724241866934) (lf 16375513148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182836929063844724740) (lf 113262784528428) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 828762948696850582) (lf 14362001452) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16980353243) (lf 8117233999950018412552) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 882806689282687032) (lf 2105595) (lf 2105595))) (node (node (lf 3959644179) (lf 7526956208386795044880) (lf 3959644179) (lf 3959644179)) (node (lf 1614019) (lf 9150512914241415659596) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 7231871351402665394188) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 127550328864848) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3227993) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 7600896311467144855576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625468941) (lf 778300) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662515) (lf 107763280150566) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723147) (lf 3539327) (lf 5301723147) (lf 5301723147)) (node (lf 133603213615283) (lf 12080021544) (lf 133603213615283) (lf 133603213615283)) (node (lf 1761367) (lf 122608834707526) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 134153975529546) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537312389) (lf 837768497676632116) (lf 10537312389) (lf 10537312389)) (node (lf 11511025036863824265240) (lf 113261375242286) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1827023) (lf 9127690248) (lf 1827023) (lf 1827023)) (node (lf 2105597) (lf 891820483057057852) (lf 2105597) (lf 2105597))) (node (node (lf 51129237020685) (lf 927820693310373904) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 119860592590926) (lf 1630279) (lf 1630279)) (node (lf 16712081641) (lf 76971183144972) (lf 16712081641) (lf 16712081641)) (lf 3457327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 990879889489035404) (lf 8855401004873196158992) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15570878600) (lf 9127583752) (lf 15570878600) (lf 15570878600)) (node (lf 62129722466349) (lf 990868890010124300) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1812045835) (lf 3211625) (lf 1812045835) (lf 1812045835)) (node (lf 90068884478223274941366282) (lf 837755296490520604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 999912930287337614) (lf 16375513183) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712114419) (lf 111062620389426) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956877) (lf 89620666974236) (lf 9731956877) (lf 9731956877)) (node (lf 11363716799950966136882) (lf 16643981352) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794139) (lf 14966161488) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 765703200144965670) (lf 16846119099) (lf 16846119099))) (node (node (lf 48929945346057) (lf 1135009371618508858) (lf 48929945346057) (lf 48929945346057)) (node (lf 137451504287914) (lf 136351522422836) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990851) (lf 882780299124572168) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 7248478268) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 1269911) (lf 927825091356852248) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 122604942458892) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 9932767252) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1351139264859291660) (lf 9150422815860589019164) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 12470404365078690807826) (lf 1099000916034355242) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147479) (lf 127555697705016) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 102265520603176) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 12214255660) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675162) (lf 122610311331932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 882803390747803698) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88520954912905) (lf 14631067738) (lf 88520954912905) (lf 88520954912905)) (node (lf 516155) (lf 113262180548666) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 9395732492) (lf 7047274567) (lf 7047274567)) (node (lf 3490073) (lf 1098986069003206724) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3342673) (lf 4764803079) (lf 4764803079)) (node (lf 1319057) (lf 8855220865286147522584) (lf 1319057) (lf 1319057)) (node (lf 59929625469003) (lf 122605479329812) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132188991568) (lf 81369766526996) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 86321394720901) (lf 3391869) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433745) (lf 102258474057768) (lf 1433745) (lf 1433745)) (node (lf 14161584277) (lf 909834883244310596) (lf 14161584277) (lf 14161584277)) (node (lf 70926621122649) (lf 120959433146436) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 99516071190675) (lf 548908) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107986125593821334) (lf 16107044908) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103053766813) (lf 93467615510536) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 945857082321141816) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 702640709391581200) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 9150548943038434689100) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 765688907835981836) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424553) (lf 1098999263142838352) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541666164741) (lf 3440987) (lf 22541666164741) (lf 22541666164741)) (node (lf 127005875298439) (lf 112160387203096) (lf 127005875298439) (lf 127005875298439)) (node (lf 121509793800333) (lf 13288333382) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315699) (lf 127554489745446) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 810737552788455440) (lf 9731956871) (lf 9731956871)) (node (lf 6863008549520194945170) (lf 12214255656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151126) (lf 122608834773062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284664) (lf 15570108496) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 136351119769646) (lf 12416639129) (lf 12416639129)) (node (lf 876647) (lf 747672310840082440) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 107759387836476) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 1134986279256424464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736546106338197510) (lf 9150666037728258162766) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742795) (lf 76973062193164) (lf 7315742795) (lf 7315742795)) (lf 3227955)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 778273) (lf 138548129792016) (lf 778273) (lf 778273)) (node (lf 58829979639883) (lf 909801897895477256) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016382146554406048989228) (lf 1044912086343942156) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2885902347) (lf 3178861) (lf 2885902347) (lf 2885902347)) (node (lf 129204361715851) (lf 810733698323677212) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843434573) (lf 882796792805621798) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443662517) (lf 120958225186866) (lf 16443662517) (lf 16443662517))) (node (node (lf 10805715081) (lf 819744752848519196) (lf 10805715081) (lf 10805715081)) (node (lf 134702591025331) (lf 1135043453861691432) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357961242) (lf 990907373118521426) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084797) (lf 990883183661121574) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 48932092846101) (lf 13690830883) (lf 48932092846101) (lf 48932092846101)) (node (lf 33539064504365) (lf 112162400469046) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 909801898767892488) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 1099005860212703292) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1409392645) (lf 1409392645)) (node (lf 1826967) (lf 1116976278524985368) (lf 1826967) (lf 1826967)) (node (lf 8043708269824413548682) (lf 1099000914021089292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 134150351650836) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740957921293) (lf 3309941) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142112669538808283150) (lf 113260167282716) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309215443) (lf 122607492530226) (lf 16309215443) (lf 16309215443)) (node (lf 16712130791) (lf 13288128572) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 131952334995496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 1116994970222805036) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605901) (lf 6124949611188743929864) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105000128732) (lf 101160975827000) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 720660063086346376) (lf 16107724912) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2105529) (lf 136351925076026) (lf 2105529) (lf 2105529)) (node (lf 16577798375) (lf 9395896332) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 909835983628353606) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 10134560903) (lf 10134560903)) (node (lf 1368227) (lf 98966247473176) (lf 1368227) (lf 1368227)) (node (lf 59928820162629) (lf 122605479493652) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990771) (lf 81371108868116) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 3506557) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16107552912) (lf 131948911886376) (lf 16107552912) (lf 16107552912)) (node (lf 16443482261) (lf 107758515585092) (lf 16443482261) (lf 16443482261)) (node (lf 66527500640313) (lf 13288210502) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12147925139) (lf 136347495268387) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136309) (lf 1135043453861691436) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053652125) (lf 107761266884616) (lf 139103053652125) (lf 139103053652125)) (node (lf 2023647) (lf 101162318168120) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 79167790317584) (lf 12550627467) (lf 12550627467)) (node (lf 1459221259480481796) (lf 136353133035596) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044840) (lf 828739302619283468) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309867) (lf 1098993765584666706) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740061028098481635332) (lf 3244381) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1035927981061849222) (lf 8855364980474223640600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120960038027404) (lf 778320) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727597867123) (lf 11408998442) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706443) (lf 9664225296) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 918836583665713192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164759) (lf 1099000917913403462) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 14093746258) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 837769597188259894) (lf 10268893331) (lf 10268893331)) (node (lf 16711622837) (lf 100067638165556) (lf 16711622837) (lf 16711622837)) (node (lf 1892581) (lf 801715505831755784) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 111056043720764) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 98965710602256) (lf 86322065875085) (lf 86322065875085)) (node (lf 13893165191) (lf 131955757547606) (lf 13893165191) (lf 13893165191)) (node (lf 16040943819) (lf 7748515293456293724172) (lf 16040943819) (lf 16040943819)) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3473719) (lf 155653) (lf 155653)) (node (lf 121506840682637) (lf 7896125277042280857616) (lf 121506840682637) (lf 121506840682637)) (node (lf 13356277897) (lf 138553095848026) (lf 13356277897) (lf 13356277897)) (node (lf 1126030764498567338) (lf 891789699281633292) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 84122371432581) (lf 3162467) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999369) (lf 131951596797976) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929465358) (lf 14764728412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936103172250681444) (lf 120957688315946) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187857) (lf 810737553325326360) (lf 1187857) (lf 1187857)) (node (lf 33538661834773) (lf 1080976068271767592) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553853078) (lf 111057922941002) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 16375513176) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 918836589504331834) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 8855355988668131672116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 8560117987306438590472) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 120952453726268) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 778263) (lf 8855139800492854706200) (lf 778263) (lf 778263)) (node (lf 120410416455883) (lf 1044909887320743944) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211051) (lf 91269397528596) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476770955) (lf 3342701) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578863022218) (lf 98966515908636) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513254010252525584) (lf 1044926379995160614) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16712114357) (lf 107764488110136) (lf 16712114357) (lf 16712114357))) (node (node (lf 5570207763) (lf 1080953531236483100) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296319124) (lf 819754091852234796) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003542139083) (lf 1099000918718709842) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 91266713518118) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84628054252200188107210772) (lf 1135019269370642508) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570860061) (lf 131953610063926) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 1098953083654602760) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 7748542345840383574084) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3490127) (lf 13221568645) (lf 13221568645)) (node (lf 2214830097) (lf 918817891967926296) (lf 2214830097) (lf 2214830097)) (node (lf 44535388921925) (lf 1004410478975811604) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856946257) (lf 828743700665794580) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452175) (lf 138548935098396) (lf 11745452175) (lf 11745452175)) (node (lf 133605361377491) (lf 1004413779926663224) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 14764703804) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465157) (lf 100066497314860) (lf 29139004465157) (lf 29139004465157)) (node (lf 100617327796375) (lf 1117004865827602476) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492372788972978204) (lf 630578721870413832) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1007711) (lf 7453367412465659838520) (lf 1007711) (lf 1007711))) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 8043708269816829296716) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 9396125708) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 111057922883658) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 11208417415) (lf 11208417415)) (node (lf 56628003282983) (lf 8855256894083166552088) (lf 56628003282983) (lf 56628003282983)) (node (lf 59929625468997) (lf 14966734898) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577896691) (lf 97867675353126) (lf 16577896691) (lf 16577896691))) (node (node (lf 918820095555379332) (lf 3441023) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102816619602099) (lf 819754091852234792) (lf 102816619602099) (lf 102816619602099)) (node (lf 134154513055892) (lf 107759388057668) (lf 134154513055892) (lf 134154513055892)) (node (lf 136905775456441) (lf 120959835799626) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268876933) (lf 11678277678) (lf 10268876933) (lf 10268876933)) (node (lf 66524279119913) (lf 102266258800686) (lf 66524279119913) (lf 66524279119913)) (node (lf 778319) (lf 9127526408) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 9003002001051137835064) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944730714125) (lf 810727101253910544) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613957) (lf 117661569302606) (lf 1613957) (lf 1613957)) (node (lf 136905372803301) (lf 9002839847275296391180) (lf 136905372803301) (lf 136905372803301)) (lf 3359023)))) (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 990879889489084564) (lf 113259361976336) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13289160840) (lf 9298276037806919712880) (lf 13289160840) (lf 13289160840)) (node (lf 62129722662957) (lf 8117477196528920117260) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 684626317392527492) (lf 3309923) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 9298275989428408090648) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 884799) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936101522781798452) (lf 101167015591986) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10035389081661512728588) (lf 10200834072) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325524332597) (lf 14362001448) (lf 64325524332597) (lf 64325524332597)) (node (lf 189121973370904) (lf 14965997648) (lf 189121973370904) (lf 189121973370904)) (node (lf 16846315707) (lf 15570141288) (lf 16846315707) (lf 16846315707))) (node (node (lf 7896026202252887867526) (lf 1080966176089964602) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001260109979) (lf 8855401024664405458996) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 945830694041911304) (lf 1990891) (lf 1990891)) (node (lf 3522827) (lf 1098993765584617532) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 1319063) (lf 810731499300388888) (lf 1319063) (lf 1319063)) (node (lf 120410282221707) (lf 882782499154460684) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449731119) (lf 9932603412) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 3441009) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964941) (lf 8855256896282189807644) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618214931) (lf 1004400584847409194) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443547829) (lf 115461069619256) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013707411) (lf 10939105320) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 1080962874132037676) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 14966161496) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 828760195219259442) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84122774184073) (lf 1135020368882270286) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570745373) (lf 9298276005921082507318) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547845) (lf 91268860657676) (lf 16443547845) (lf 16443547845)) (node (lf 3408153) (lf 107758045757508) (lf 3408153) (lf 3408153)))) (node (node (node (lf 882786900221427845) (lf 3244369) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1319069) (lf 6641611576436974796824) (lf 1319069) (lf 1319069)) (node (lf 51132458688581) (lf 945837291984273428) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577312605488510992464) (lf 891794094777925652) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 86321394720907) (lf 3187075) (lf 86321394720907) (lf 86321394720907)) (node (lf 16040452239) (lf 95660598984744) (lf 16040452239) (lf 16040452239)) (node (lf 16443482323) (lf 6376063036) (lf 16443482323) (lf 16443482323)) (node (lf 2039929) (lf 111063828348996) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931262867980292) (lf 117658683621420) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107986675685277862) (lf 1117010363385823276) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832853149) (lf 666607518889443336) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 891813886658396216) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 7600743184681767469072) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 8043744298613848326220) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 747674509863337996) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 7248478288) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3277145) (lf 1122313) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 102264782405656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793849541) (lf 1826876) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880275) (lf 11140726822) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723143) (lf 878287698908119056) (lf 5301723143) (lf 5301723143)) (node (lf 133602810945683) (lf 1080962874132037672) (lf 133602810945683) (lf 133602810945683)) (node (lf 48934106587207) (lf 945864779774967878) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185273) (lf 14093533264) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12147990677) (lf 878304193998700596) (lf 12147990677) (lf 12147990677)) (node (lf 12416639157) (lf 117659421818926) (lf 12416639157) (lf 12416639157)) (node (lf 843877) (lf 134149546344456) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 909834881834975292) (lf 17249018097) (lf 17249018097))) (node (node (lf 51131384569877) (lf 981863889644126224) (lf 51131384569877) (lf 51131384569877)) (node (lf 47834057990151) (lf 131955220676686) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621465828) (lf 945832893065166860) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506479)))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 1106053) (lf 1106053)) (node (lf 270363) (lf 119856431841296) (lf 270363) (lf 270363)) (node (lf 15570862216) (lf 14966390792) (lf 15570862216) (lf 15570862216)) (node (lf 68726792233005) (lf 76973062357004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2885787659) (lf 3228009) (lf 2885787659) (lf 2885787659)) (node (lf 90068884532266470469812234) (lf 918820090991149084) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071978770998050958) (lf 16376389748) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641320629) (lf 11946033202) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956873) (lf 89620667007004) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 16912449576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 134155384815696) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 801731997163995174) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48930482233365) (lf 1135014320964337722) (lf 48930482233365) (lf 48930482233365)) (node (lf 137451504287898) (lf 138550545711156) (lf 137451504287898) (lf 137451504287898)) (node (lf 1990819) (lf 882780301003620360) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 134148203937852) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 1269903) (lf 981868287690604568) (lf 1269903) (lf 1269903)) (node (lf 129206509461643) (lf 990868890211549196) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194287) (lf 9932832788) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 3539313) (lf 1155085) (lf 1155085)) (node (lf 11068532865973856059404) (lf 7600977378459460927516) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12470512451469747699730) (lf 1004410480989077554) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147447) (lf 12348915768) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 119857706909736) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 1116992771199516716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 127550597431391) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140754468946164) (lf 97862441107506) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 101715631349909) (lf 14631329882) (lf 101715631349909) (lf 101715631349909)) (node (lf 516151) (lf 117660227125306) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 107761535320076) (lf 7047274535) (lf 7047274535)) (node (lf 3522841) (lf 945863681135755332) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617368583) (lf 3162451) (lf 2617368583) (lf 2617368583)) (node (lf 319523) (lf 6715425574329711493144) (lf 319523) (lf 319523)) (node (lf 51132458688525) (lf 1004423673115541524) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194345) (lf 81371108704276) (lf 16175194345) (lf 16175194345))) (node (node (lf 112709673787525) (lf 3416479) (lf 112709673787525) (lf 112709673787525)) (node (lf 1974447) (lf 112155286667304) (lf 1974447) (lf 1974447)) (node (lf 16443400341) (lf 1004413780731969604) (lf 16443400341) (lf 16443400341)) (node (lf 66528306077785) (lf 127556503011396) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10268876947) (lf 1597484) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 16643981356) (lf 1515577) (lf 1515577)) (node (lf 16980353229) (lf 97865662087176) (lf 16980353229) (lf 16980353229)) (node (lf 2056431) (lf 101160975990840) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 6641530507245635469328) (lf 14698127515) (lf 14698127515)) (node (lf 1459221259950268482) (lf 119860458373196) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 13282196226605860044900) (lf 7231952416195958210572) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457321) (lf 127550597431376) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541666230281) (lf 3473755) (lf 22541666230281) (lf 22541666230281)) (node (lf 819750800901554310) (lf 8855355973274968883224) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120960038027460) (lf 14966898758) (lf 120960038027460) (lf 120960038027460)) (node (lf 16309182643) (lf 11140956198) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 819744752043212816) (lf 11745239183) (lf 11745239183)) (node (lf 8929061901273753084066) (lf 1080963973643681832) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103367511432038939215052822) (lf 990900776048754758) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1121531563521933496) (lf 884816) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3691192343) (lf 13087703092) (lf 3691192343) (lf 3691192343)) (node (lf 16711622839) (lf 138550143057966) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 6789167505832317108232) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 909835981346619452) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 7527055287578597376016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736550504384708614) (lf 119861129461846) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742763) (lf 7305793435686459179020) (lf 7315742763) (lf 7315742763)) (lf 3309875)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 221207) (lf 9150666003643397701648) (lf 221207) (lf 221207)) (node (lf 50033081278475) (lf 1004413776705437704) (lf 50033081278475) (lf 50033081278475)) (node (lf 110016824881924623630434348) (lf 76973062422540) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 5033517067) (lf 3195245) (lf 5033517067) (lf 5033517067)) (node (lf 129205167022219) (lf 10469343260) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535523155985) (lf 1004410480183771174) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980582645) (lf 127555295051826) (lf 16980582645) (lf 16980582645))) (node (node (lf 720655664502898824) (lf 837759151358033948) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702322573461) (lf 918829986595848236) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357895706) (lf 1004423677276291154) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558125) (lf 91266713354278) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 48930482233353) (lf 13691543628) (lf 48930482233353) (lf 48930482233353)) (node (lf 33539064504349) (lf 113261912113206) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315726437) (lf 74772696924168) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 134148204101692) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 4630618117) (lf 4630618117)) (node (lf 1826959) (lf 1134990677302902808) (lf 1826959) (lf 1826959)) (node (lf 8634004080183119200394) (lf 9932890132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911023) (lf 6789149498030877360148) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (node (lf 11142328850567594852390) (lf 117658213859356) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430134419) (lf 1004418177570586674) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 13556596796) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 136352529055784) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 927853678659469356) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398229021) (lf 6789032397843495747592) (lf 51133398229021) (lf 51133398229021)) (node (lf 140754468896988) (lf 990893079265771576) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 828750302635278484) (lf 16644595832) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2105505) (lf 138550948364346) (lf 2105505) (lf 2105505)) (node (lf 15638257863) (lf 115458116829196) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 111056580640842) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3293523) (lf 11208302727) (lf 11208302727)) (node (lf 1400995) (lf 8855247886883911794712) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 1099000914557960212) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852679251) (lf 990873288056700948) (lf 7852679251) (lf 7852679251))) (node (node (lf 7526974222789667537028) (lf 3539325) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 136347495268392) (lf 1466419) (lf 1466419)) (node (lf 16443285653) (lf 122608700555332) (lf 16443285653) (lf 16443285653)) (node (lf 113643749955258445950943288) (lf 13288276038) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86321931657349) (lf 136350381572140) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772715033) (lf 7527082325669036064814) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135028616763637916) (lf 108860778528776) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1958111) (lf 1098979471933440056) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 819734300642836496) (lf 14698111115) (lf 14698111115)) (node (lf 11953940561512599404548) (lf 138552156323916) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860028456) (lf 828739303156154380) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3326251))) (node (node (node (lf 9740061028098951421956) (lf 3277149) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8486322024707295297670) (lf 9150512885654113337368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 1826896) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528306159669) (lf 107763548586026) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11745222791) (lf 13087408144) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 12482723880) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 122609103142986) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 134154512400466) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893319) (lf 13087719478) (lf 10268893319) (lf 10268893319)) (node (lf 16711622809) (lf 7527109350565335220276) (lf 16711622809) (lf 16711622809)) (node (lf 1925349) (lf 7748434226463977652232) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 945866977925742652) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230805) (lf 100065222246416) (lf 121506572230805) (lf 121506572230805)) (node (lf 15503909063) (lf 136353804124246) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 882782498684698636) (lf 16040943787) (lf 16040943787)) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 286725) (lf 286725)) (node (lf 121506572181645) (lf 112159850332176) (lf 121506572181645) (lf 121506572181645)) (node (lf 15637995657) (lf 136355548954736) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930667) (lf 909804095912099852) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731907717) (lf 3195235) (lf 9731907717) (lf 9731907717)) (node (lf 1333122668064743462) (lf 136349643374616) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 100949364644900102929432590) (lf 14967079004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434676557187077582389300) (lf 127554758180906) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 44531361882121) (lf 819744752580083736) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524299827) (lf 1117004865827602472) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798001593970114710) (lf 122609103372362) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 127558113624156) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 927848738104918074) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 9298077846437966217268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 828737105475076104) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 127550328799292) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 516111) (lf 9150287705672744402968) (lf 516111) (lf 516111)) (node (lf 129206509478091) (lf 9396019212) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211047) (lf 93468420816916) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 8855247889082935050268) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396716465226540220432) (lf 91266713640998) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16980549861) (lf 108863999754296) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 1116982328255512604) (lf 5570453523) (lf 5570453523)) (node (lf 134152566751380) (lf 837768490630152236) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510733373595) (lf 120952655151192) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 93465736609834) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84628054252196339615170568) (lf 13825761358) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33538661785629) (lf 136351656640566) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852564549) (lf 81373255860236) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 909834882774548548) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3539279) (lf 10000375941) (lf 10000375941)) (node (lf 2214797329) (lf 927825091356885016) (lf 2214797329) (lf 2214797329)) (node (lf 51132727140427) (lf 1004411578487455764) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129722695761) (lf 8560117993903508357140) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 81000834017453136398098442) (lf 3473785) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 9150666010240467468316) (lf 16040452267) (lf 16040452267)) (node (lf 120410953375891) (lf 101161445752888) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 15570108476) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182728842672787832836) (lf 102265520603180) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 13825065004) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846287601692) (lf 81372987424776) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 974959) (lf 882806687403638840) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 1135039058432458864) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 113263388508236) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 134149814779916) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 990902975944425546) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3178841) (lf 13355901063) (lf 13355901063)) (node (lf 30239321546759) (lf 9150404799263056248856) (lf 30239321546759) (lf 30239321546759)) (node (lf 51132458639373) (lf 12348547128) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846332147) (lf 101166210285606) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 3473791) (lf 3154255887) (lf 3154255887)) (node (lf 100617462112403) (lf 837768490630152232) (lf 100617462112403) (lf 100617462112403)) (node (lf 1098999269451923604) (lf 122608700719172) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141303956283625) (lf 127556905664586) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12147957909) (lf 13087653934) (lf 12147957909) (lf 12147957909)) (node (lf 66524279119897) (lf 112161863598126) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827035) (lf 120955406614536) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 1044936275868319800) (lf 17249050873) (lf 17249050873))) (node (node (lf 18143888187405) (lf 837748699420786704) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369609413) (lf 8855401038958056620110) (lf 15369609413) (lf 15369609413)) (node (lf 16175145189) (lf 882782497342455820) (lf 16175145189) (lf 16175145189)) (lf 3408175)))) (node (node (node (node (lf 155659) (lf 3391803) (lf 155659) (lf 155659)) (node (lf 990879889489084556) (lf 9150512881256066826256) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127556637982856) (lf 122608834625599) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727060930637) (lf 909804097791148044) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1138699) (lf 3342691) (lf 1138699) (lf 1138699)) (node (lf 32438747504683) (lf 85764860084252) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717199) (lf 884831) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936103172250566708) (lf 11945869362) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10035389081661512728584) (lf 10201096216) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64325255864341) (lf 14630469672) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248486510616) (lf 122610311200848) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846250203) (lf 134155988795496) (lf 16846250203) (lf 16846250203))) (node (node (lf 1253401) (lf 1080971125435793466) (lf 1253401) (lf 1253401)) (node (lf 138001260044443) (lf 119858847760436) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 74774038937608) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 120952453791804) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 1319055) (lf 819738698689347608) (lf 1319055) (lf 1319055)) (node (lf 129206375243915) (lf 122604942393356) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194347) (lf 107762072190996) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624369291) (lf 3457393) (lf 13624369291) (lf 13624369291)) (node (lf 59927477723149) (lf 9150404801462079504412) (lf 59927477723149) (lf 59927477723149)) (node (lf 63228026183699) (lf 1004418177033715754) (lf 63228026183699) (lf 63228026183699)) (node (lf 9298276040563618513076) (lf 12348751928) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161191059) (lf 4496654376) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 1135006070465789996) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 134155384815704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 97861904072754) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 101715094462613) (lf 14362632278) (lf 101715094462613) (lf 101715094462613)) (node (lf 11658617006051033448476) (lf 112162668904506) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 134155989721284) (lf 93467883945996) (lf 134155989721284) (lf 134155989721284)) (node (lf 3424537) (lf 990899676335702084) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3260753) (lf 1105927) (lf 1105927)) (node (lf 10805780625) (lf 7600842268271616311320) (lf 10805780625) (lf 10805780625)) (node (lf 59928551710789) (lf 1004418175557320724) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132323242064) (lf 81369229656084) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 112709673787531) (lf 3219847) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384971407) (lf 98959536521256) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832787605) (lf 120952655151164) (lf 14832787605) (lf 14832787605)) (node (lf 66528440393817) (lf 13153992772) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10182836931263069331460) (lf 119857706909740) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1107986675685277846) (lf 14630469676) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 139103053766861) (lf 9002677715489687502856) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105583) (lf 909828285167910968) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 83572547584016) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 117661435084876) (lf 1663171) (lf 1663171)) (node (lf 62129454243881) (lf 8117315066942334484492) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309863) (lf 134148203937872) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541129293831) (lf 3342681) (lf 22541129293831) (lf 22541129293831)) (node (lf 100617059360903) (lf 8855274908481676066840) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713566560397) (lf 13154115652) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880243) (lf 11140792358) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 89619861667856) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 1135006070465789992) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426915254355) (lf 1004418178912763974) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153058410315284712) (lf 720976) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12147925125) (lf 963869287243235380) (lf 12147925125) (lf 12147925125)) (node (lf 101717107974297) (lf 119858445107246) (lf 101717107974297) (lf 101717107974297)) (node (lf 876645) (lf 6272640657369000624136) (lf 876645) (lf 876645)) (node (lf 2105593) (lf 107757508788284) (lf 2105593) (lf 2105593))) (node (node (lf 51131384569869) (lf 9664036880) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504854511682) (lf 136353267253326) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 76971720015884) (lf 1925227) (lf 1925227)) (lf 3522863)))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 1138821) (lf 1138821)) (node (lf 270359) (lf 131951059927056) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 882780300131205128) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630988) (lf 945832894810177548) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5033271307) (lf 3260777) (lf 5033271307) (lf 5033271307)) (node (lf 102816082649227) (lf 10469310492) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998018190) (lf 1004396186532397094) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549875) (lf 115460666966066) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731940489) (lf 810737553593761820) (lf 9731940489) (lf 9731940489)) (node (lf 11363716797751741530132) (lf 1117024657037197352) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 104576584825608357357961290) (lf 115455096979538) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 882796790993616934) (lf 2072701) (lf 2072701))) (node (node (lf 31337759285257) (lf 927853686511222860) (lf 31337759285257) (lf 31337759285257)) (node (lf 137451504222362) (lf 9298239976024551850036) (lf 137451504222362) (lf 137451504222362)) (node (lf 1597603) (lf 909801896888844296) (lf 1597603) (lf 1597603)) (node (lf 3408145) (lf 120953527566396) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 1409359877) (lf 1409359877)) (node (lf 1826971) (lf 10200875032) (lf 1826971) (lf 1826971)) (node (lf 129207314768011) (lf 76973062479884) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943823) (lf 127553281785876) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559941) (lf 3178869) (lf 15944059559941) (lf 15944059559941)) (node (lf 1351139265865949196) (lf 8043699236229295472668) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 12470512453668770955282) (lf 1004411580500721714) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986667575) (lf 134152767569976) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1335336) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 1135007169977434156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 134155384815724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975708) (lf 1044932977333436466) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 101715094446217) (lf 1080983770423492698) (lf 101715094446217) (lf 101715094446217)) (node (lf 516143) (lf 9298140900131284402234) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 108861046964236) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 107759388000324) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3195219) (lf 4765048839) (lf 4765048839)) (node (lf 352291) (lf 6862999526919656341528) (lf 352291) (lf 352291)) (node (lf 59928551710733) (lf 1044916484390510612) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248952553) (lf 81369766690836) (lf 17248952553) (lf 17248952553))) (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174669969) (lf 113254932512808) (lf 16174669969) (lf 16174669969)) (node (lf 16443482309) (lf 945863680263340100) (lf 16443482309) (lf 16443482309)) (node (lf 66528306077753) (lf 13154222148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516339626131) (lf 131952334995500) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813353) (lf 16912449580) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832738461) (lf 101164197019656) (lf 14832738461) (lf 14832738461)) (node (lf 2056415) (lf 990893079265935416) (lf 2056415) (lf 2056415))) (node (node (lf 12550627475) (lf 85771570872336) (lf 12550627475) (lf 12550627475)) (node (lf 1459208065340948484) (lf 9150566957436944203852) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 13282160193960349040680) (lf 7305739392490930634764) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162411) (lf 1099005860212703312) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3490139) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035927981531652258) (lf 9150503878454858579992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 990904631520952460) (lf 13556768842) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224480056519836713138) (lf 134151559610406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 9663963152) (lf 13892722831) (lf 13892722831)) (node (lf 8929043885775664726162) (lf 1116992771199516712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 1044943972181205062) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315186360) (lf 16375513168) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5838675991) (lf 1080962877555081268) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297241) (lf 9150666020136072118318) (lf 136901614297241) (lf 136901614297241)) (node (lf 942187) (lf 765686708812726280) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 108857020432444) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663780156267462668) (lf 95667175669776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14430101703) (lf 9150566962934502342742) (lf 14430101703) (lf 14430101703)) (node (lf 7449960523) (lf 7453367388276404027404) (lf 7449960523) (lf 7449960523)) (lf 3326259)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 221199) (lf 702645107438092312) (lf 221199) (lf 221199)) (node (lf 99740291233317385855918146) (lf 945830694914506760) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824868412175078228012) (lf 1098955282677694476) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 80396297311661228071944203) (lf 3244397) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 837765199679471754) (lf 95667980976156) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434513) (lf 1004413778718703654) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028021) (lf 11946262578) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1204243) (lf 918841536836894748) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 927837185984806956) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733439179) (lf 1044950569250971730) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 1098969576328626214) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48932092846089) (lf 13690830915) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570860085) (lf 117659958689846) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852597349) (lf 74774039101448) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 7453376426261984362564) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 4630683653) (lf 4630683653)) (node (lf 999887088542466190) (lf 810731499300421656) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8634058123378647646346) (lf 14966489108) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040714415) (lf 747678906030800916) (lf 16040714415) (lf 16040714415))) (node (node (lf 42334217707533) (lf 3375481) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328850567594852366) (lf 119857237147676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309248211) (lf 122607492595762) (lf 16309248211) (lf 16309248211)) (node (lf 16712130743) (lf 655420) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496403) (lf 138549404860456) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107859607) (lf 963882476215304236) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 630578718649188360) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 1044936275599523896) (lf 1056879) (lf 1056879))) (node (node (lf 828746454143238280) (lf 16912449571) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17181376672) (lf 9150666026733141884986) (lf 17181376672) (lf 17181376672)) (node (lf 15638257831) (lf 9395961868) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 1044946171204337738) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3342675) (lf 13355786375) (lf 13355786375)) (node (lf 1466531) (lf 9297969744653746339864) (lf 1466531) (lf 1466531)) (node (lf 59929625501773) (lf 14966636582) (lf 59929625501773) (lf 59929625501773)) (node (lf 7852679219) (lf 81371108933652) (lf 7852679219) (lf 7852679219))) (node (node (lf 918813498284261508) (lf 3359103) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 32439284441139) (lf 138546786959400) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184259268) (lf 990899676537126980) (lf 134155184259268) (lf 134155184259268)) (node (lf 113643749955258445145505848) (lf 13288439878) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 99516339658901) (lf 136352529055788) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524279136297) (lf 98967723868206) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 111059801817096) (lf 1826911) (lf 1826911)) (node (lf 1153058960071049438) (lf 945857084065988664) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 14698373275) (lf 918813493921382416) (lf 14698373275) (lf 14698373275)) (node (lf 1679557) (lf 9150666036628746534988) (lf 1679557) (lf 1679557)) (node (lf 136905372803303) (lf 8117396131735627300876) (lf 136905372803303) (lf 136905372803303)) (lf 3391789))) (node (node (node (lf 84122371432583) (lf 3293533) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833174537) (lf 9298086838244058185752) (lf 31338833174537) (lf 31338833174537)) (node (lf 120960037978252) (lf 14093639762) (lf 120960037978252) (lf 120960037978252)) (node (lf 68727597867109) (lf 111062083518506) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892706439) (lf 734172511369134104) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286643) (lf 963882476215304232) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553951430) (lf 1004418179181199434) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 14764703832) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282175639) (lf 1080963977066709046) (lf 12282175639) (lf 12282175639)) (node (lf 1116994424628740248) (lf 102266661453876) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990885) (lf 7231952413996934955016) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 111057922768956) (lf 3326211) (lf 3326211))) (node (node (lf 121506572230797) (lf 9150404794865009737744) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430036103) (lf 138552827412566) (lf 14430036103) (lf 14430036103)) (node (lf 16846250187) (lf 8117450174931155845132) (lf 16846250187) (lf 16846250187)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p38351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448c7e0512983ba408a893c05d00d21042892c0690b921002381c25f0e121c0c17d512381fa03e401843db87860f6a890c589004a3f0288fc6bf223b05fc1a7511ba22a196288cc7070aa61cda88bc18122091efe40e87be9e331c241c94e4185320e4a6e6ce411e3207a46e651158c6218bc2cc511382fe0d2a461c8c5118544462df85eca21f0174886c0430119442e3a687530e6544261e1803f029642c41ed510787a20f2c27251058ad21b141fe8504a20715a470390f30d8a141278dc3cf0c061662721c0472039373e7218dcf03d23c6a880ca87162601d450c50ff8b12009413d47dd90361f7287ec01d004a023287dd0f121e543e6010808ca1ef0bec018829703b60e5a87ac74f0e7143ce02e827aa1e3171c2e1875e85c3096417050ef8e120e52876c5f504ae0aac82650638ed2418a875c76b077d43a603d8789913222043c450e784b616fc13b50e584a20efa871c0e7058143863848396a1bf074c10750dd8c0602c415250db8ec21a0439550d98b42176286bc63d0c72166286ac4ed0a1d1dd61568774a1a3286405d8ac2a19f433c8688dff089e3882868d0cf21a2113470050d38b420f6a868c453219f383c70684651bed43362fa8257012a414414a90cba00e1e3a864c7530e961bda863c7630e5543160c08502a18711542288fb8a18300f41ec50bf845608cc0dd50bd84ae027414a50bb8cd213823bac4690b4a17d41e18257012a00f43ba48279102209a85cc22b046607023d3c8810f4d42de32b86550ebd42d612f817d026209ec2c382f6a1670da434550b190521ea640d87a8a15f16142c38714a15b15f42bf87149c0f172470350ab8ed61ce2854c62b076e039c15f50a791a6235445550a58c56184432750a38786116c1ecc5a507b1414604a9050a143168c390861ea13f42543d0509d9fe61d9c3af509b8dca1bb43af50998332052a84bc09d0525425646687f0a127424c308861317b9424e5a0860f16ad424607b811c9f673a9413f8e6a9f633b5c2d18ed88387070c7d885a71fb1070e2d185a51f6506fe0df822d0385423e09c84c8866b0ed419a508d80720f6403b908b8f0a2082844c03907b1421e1e680630202100213cc25b00d20b2c13c50858672381a7d6cfad08d23842841c0a7087542060ea81d1087541fe2b48ffb0062073c11f47e591c21f923dbc8d50f6d41f612881810381403e807883e9fe71c14381859881cb17ec32040e181c2005c0724fc184b609e27d1c0a70879381e12d8ff29b3f367c7d88df91f45367e6cf8451089e38526cfcfc108d2381a6cbc5ff087a10e4014870b0b31364e6c98d9f089e365a83dc5a90d3a17b283cc5a90dd617b283bc21f021941d638385530e7141ce0e4851c9bf3115c2278df8892b15ac0808494a0e3029c21f506f8e1612fc299506da0da3ec42338e14a0db11942358df89f5f384c7e884691f5d41ae023900b006141a60bf825106e60702833c701039a0e12832c71120c718bc3af50618ace1c4c3af505f8d3a1cda82ec67502720bda109c515088e2f32108c2110456084a826c579209a187a82dc3090246053282cc5b700ae0fd23c2c8cf0f091be615c810505b51bd637c874d0de9415e3b48732a0ab218447087aaa0a71c7c235861ea0a300d423181070189413e415881e87ab0f0c1ea504d91362334442504b8be6186a824c041022e037a1eec3c307b9411e2fa82ad0c354116390856ea08709240de504181b607ec100823ea07f0f6430f903d9046227e45e889ea0731c8434647d7a0721f5a3bcc77911721a323bac2950fae1dd440f83dca0771b240c5834e906f20dc81cc8cd103d40de0d981ad047d40d62d3803f07b940ce339871305f140c6092814ca05f1b240c585028f4b229c3d2502d906e23343c7502b8dc21b9c3af502982ee1acc0d486df0f66220c4645027876a05d435a83370dbe40963ff88e1117d408e3838532a03b029406d400988920022310c3cf203918762df833f00ca09ea2b7c6210ade1872810d01f036a05c280fd00b047e06bc0b8501d8c0602c421e50158e220e4a003c007000a405280dc0a505860a8a80cc171004e402c08c80daa01704ac094823e89fb13f436547cda0161f3224ac63f0929405e2b5863f09311cf61558e848e771cec3a5873ca003019c0184fe984be0c747f440098012000c80050158cbe0b82809c56b0929400e155900290672204419501185860b6a807c8e111514036466883690571dd4415500b919a2242804c5f50be639fa803c8cd0fad40164168838a007001c00185f50525202e0c0823e8f031e04405485b8ef2216a449c009000216cc1f947778eee224a416c777105940062f984208efb1df43ed483d8ec619423bec77d10791fce46687cc8fb31fcc45e87d89fff16d42ec4ffd8012001425a479b91621e6a7fdc185031200c27fcc187030600c27fbc17d02f600c27fac70703aa14ca7f9c06904f53fc62b384250929089e113821f0dfe0e1c396880d11c223427f7c0a9058a0a9a7f6c319025a0bda7f5c0bb02113fa6096866b05ed3f9e1168233041d3f8e0e881d5087d3f861178235041d3f7e7ef8fe31fc13f967558ebf05fe3a527f1cfe31d953f7e7ef830d05fe3a827f1c3031d1d3f867518fdf9d6e0c1c74643d787860f5a7eecfdd1fbe00d46d34fdf9a8e3f7601b803b1a71) (ReplayFast.packedGroup 6 0x446688c84d5041946fe3848738a37b1b043af51bb883246e631684848cdf19bc3af51b78c5a0afa8dac24d21bd46ce3888396a3631d6416851af838e46b637f8386901715a440551ab87be11d28d4c15d02a200c28d3c3df0829469606c816b0415468e3bb889c8a3b1c0420c851ca3433fe41a8519f8e2614da8cec4b90a6d45b6314916ca337011c06e42f18e1a075c1788398a333077c29a51978f6e1f0a46ec72d0f7f1efc46e515983ea4564086519587be10328c9c55722e146461ef8478a31f08bc11c81baa31b05fc1a8518b8b7e461a8c4c42508e9461e02e8fc0a0ef41dc0fa51858b7e3f028c1c235023946060e4853f22ff1bf428e517d9036236a8bdc24902c2082a8bcc425092945de37f901b0c560a3c8b0c8a90fca20348b082be844f1bfc396822711a21f9415f5175884a077c38985348e7f0fdc249465387ee125c3ac85048c9b194c39f864ca2e71cb43a1864ea2e30f7c23f516f892a0b6a8b6c0e9090945ae02c808ca2d3071c0fa5167851e3a028b2c0a701c5458e3b9881ea2c3087c1c3515f8c5219428aec83f0f29456e2df90f28f3f043c3cf8650a2b31e6c3dd515790b620928aac6fd0a35454e0b084e8a2a308e40e0514f904e1f1a8a6c075017604428a3c05900b608fa8a2c77b0f8d1f8e3f188dca26b08a4446512b821a193c3cfc79f1169440e3ef82b6a1f718cc24b50f78082036c871c01f0119434e3088eb4a19b169c89a50c384c6399a860c249228942d60688030a14b18cc32c509987ee141284bc6fd11894236074810ea113062c364902f09760d4c09c82f8a0e704e433a82f8a0db097c87b5019808e4062820c047208140fe1e1903ea0c7096c8a3505f84b6440a82dc25b21f5414e1e1908ca0531424814505184b644aa813c0372131406e3b190a49fd70d848134faf8b46414a6fcd06d1f5d365e1228fea91d7115c86148e9855a4332473c4692181239601c90d291c71c1483148e1876e438a46ac17f21690f661e183d891a70f0c84448cf8bf2425a466c2ad20a123162b09072917b11246fc48b1879e365a441c03f20b522063b3905e90ef097480d42bf876e0afa148c25705210a5612b82948527095c14943ef878a0fba1fac3c507e90cde1da833684db0954136426b84aa09aa160c3b705810aee1db82ba88430f1c2104333876a0cca15ec3b705790b8e12c82e2903b00fc1eb44b5879212d21f8c3c507e10fce1e283f289630f2425844b3879212ca28cc5610a3114762b0851c890b159424245178ac2145a3e0c81d0f81027e40e809e902f207440b4809903a20223f7c81d0fdd1f8e40e87e28f6b20743da479f903a1e7a114c88304511ef644187bc908b220c422481b910621da3cec8830f391ece44187b28027206c009479390361e4a3c5c81b0f151fde40d87f68ef722043bd487f910221fa428c88110a11e46440879090bb220442e48af916222ba421c8b110851fae45887ea8fc322c43f047d591621f523fec8c50ff9218e462886291732354469487191aa21c2407c8d5101d1fee46a87fa8fbf23543ef488991c222223bfc8e10efd21864708860907f238441f480d91c220323ffc8e10ffd229e45388b890fb229c43e486d914e21b243dc8bd10f5213645e884c907722f441d4869919e21a2425c8cf10951f2e46687ca8ee723343b94855919a21523a4c8e70e91237e4758748911f238c3a4488d91d21d22445c8e50e91222646f87488af3222c2bc4887911215e2442c8870af11f2e44285788f93223c2bc47c7911a15e2114c7c904511f163e382288f831f2c114478d8f8a08a23bfc7c10451027e3c6809e80271dfc009477b8ef6004a3b9c77300250e161d98384870f0ecc1c3451b8ac2146a279c56309e513d62b184f48913159424444878aca121a211c3c70845107e1e3841e896f0f2425b512f84ba44ba894c5672251408e2b39022a1eb1d5487a50f384b643ca862c56921893c6e12e8f1aa24b0de487250858b92421285ec5f9217942061e79080a1070f3c841508f8cea423a838c3cf20e140d61e19034a067097c81950678766419a7d1c3cf1f4541661e29058a0df159c8374ff58aa63fd224cc56b09310a7e12e829e8547097415142a184ba0a82297c5670a5d11061e7844088770f3c21d4439879e10e27f6c25f1fd9124e2b58492892315ac24844978ad6125a13dc25b04f509de12d827684fb096c13e42a584ba0a927f7c25d1fdd0bce12f82f285ef097c17b44c987a2132213ac25b04e9141e2b485068a0b15a428245038ad2140a17dc25f05f50bd612f82f485f3097c17c42a784ba0a9a200c3cd080110f61e7843c887f0f3c21f44ff8ad213fa280c5690a013fc63198ff08a6f159c29b45338ace14ca298c5670a6114d62b385349fc70f3c7f1511f879a449287fc377223d437612e90dc8b2f165c87f502f8ad240ba82ec25f20b9187612d861ca297010c87c8170a29316a4357509f82460b8484f814c8f5f23143d751479c0e09ec2df8410a28b05840dd42798b9209e23e1c7c30451450e01f83daa283053489fd0b107b544f60929108a27716a42f691398b0e1aba3f8c7f1119a22dc34547d3918a1f4a89bc0751aad440e0c091030375200e4628802a26b1a2c1ed9133904e22ea898c123221144be16280a905451f463f287d0a25b1e9c45d512b80c2)) (q (ReplayFast.packedGroup 6 0x1f049328055235d4dbe2b485670a122fd29b6c36920511de63bc8824a6d7111c2418bc6a6d320941eb536788a20f727d7c2ad1f5d4d962b485670ad610ec21c802726c7163426452fda5fa20a29b0c4db0e694d7e2b3856b26bb02c43018440a6b719ac17c5359803e036a9abc0eb01da1dca9aac8a70d094d4e45c8728a6a315a42b39334a69f119c1ee534d8eae1d4439c534b82964d26896868ca68f288c541853f151146de07791b6a68b1d5c3a893438d561cca9a0d0b1028d4cfe4348820a67b15a450885690ad62f9424e8bcea67708f42b482310ad62f945fd849f1422022c08e5339825e132299bc8a7112d30c62848b8a985730c4615933587a2423a999c71303be0e5a003c5a7116e22ec84a8827000e0f6a330c6610dfe0b8a998c76d0ded4cbe8fb85d6a65b168436d82810bb1460e1159182a56f4adc50c532b8b3e4a8a994c38105494c9e2df9308a64b0b0c7e05005812e115480253239aaa0c246a353218b1a0a9242ec85d0fe94c7e3b686ef263b1d6432c531b8daa142a98cc7070a5d4c5e342860f0ba94c5615193138b0a3f02988c603087d4c3e23186470c354c360488228a617025c22b80c4a603025c2f99300a6130ce413d53078e121cd2982c5b524714c0e32385d6a603115c21052ff86720bda97ec7a9029549863649260a5f7100402f8414a5f30e94346514584aa099c1349144a5ef049c33184b6a5eb113c2f9861ea5e7066403d52f1801e0b8a450c8a711414aa623892a88f930b8c3fb87c8813320cc40c405584aa026402a8012a5df1fcc13552ed8032009c06f52eb803e037a974c019004e0372973d15709694b9600c802701c540e632e9038a5c7183c8954faf8bea3eba802c5150845224e03c87890bad00262418009200a224a970c5b30bad4b7e8028420a5bb04940a552db8b1a0a9a96cd08b07b54b5e01c83db211601e296ac18f22114b4e415881f07b54b461428039105220843c5877700f60d8486c52cf8fae0f723c6c8030f194b3609682faa597163435752c98c0602c415352c78bea1f2a962d2bf179d4b0e2fc8420a5830bf417a52bf97b6142453952b382460c249599027a25a409a959c59f06124aca95ec3f50aea12d295dc4b52573216c41852b78a12284295ac56501de08a2959c65f25454ac62e4806904f94abe2f586eea55b007c06e52ab833e01ea954c51f20e14a9e04e85f908454a9604b80c8a5471b5434552a1827219d417d47ef8fde237a94fc65f02464a7c17087f5212a1e9c45b90b3a166052a94fc35d06be052c896868aa53b19ac17a529b812a032294cc6d517254a5e052829ea52b014c1fa52938cc6049c25a52918336052a947c05d04e94a36315864e89e71424279528b87661bfc444466f8ce619ba944c6ff0e594a1e05e824503e946e607791b8a50b06040dd52838156028423c528181ae092c107527f80a200e403d927da1160f5a800c23f24b6400293dc1df0e2614ca93cc0f101e600c293bc1c724eb1bfc1c252738d8e0d4a0bcc6b702f20cda938c3ad051e46ba279c1770d6613ca937c803102149b651e8611147148160e383a5240923761d288dca40b48148d7526b9ff200c4173834ea0d7029412e906aa4d31ad41b086dca4cf361c0cc8e48a4c7498c8498b52a4cb0d840ba86b5066d498e8498c090c2a2f626d5c1ed03de36aa8afc5d322bd49860c58506a4bf073c104525da19e23ac7d484691f8d496e09b8133047d49667e28e1d08a23eda92bc4b909fd49560ad8030a4a705b4104525183a60822927ca19093a2fba926c1d3047d476e07f863323b548ae0e9839687d3155c06c83e908fd46962ab91a5245600c28f5c2a30c6e47aa925cc071432127c5f752498c7e040424b521d82f24872923c2fd24523f7a921d243143149160e990eea487301c2508bdaa483486c0ef9199072d481690281f4a38f22248e35077848a1e743de9076a47f05540b280308f371e6c086523d8082036a91dc4b90a0548b691681d905e548e6028826ca46f1304270522da0ba48b417a5235843a0e1a919c6fd0e5948c690281f2a45f2b0c2a08bdaa0670be481986750a6548b63398532a457073c0ac820aa0cf0b7c8335229825a0bca913c18b0a0948960c08504a447202446f4227851e089a910c4b90ea614ca90fc3d1079e14c285ac557046605f40bd917b234a42d290ec6b70669486e21681dd0a6948660108170a42f10949065203a40606a290ac763048a184405d912a908f1f04423521382f21adc89a521183b208fa907c7bd03e548363a5874f241714d4904c2352025481e3df81f4a40b1ef440a48dd838e1bfc46e81f4a4071ebc3c65201808e036a8ffc2350a6947f625c902ea3f703148fcc793105147de3bb8820a3e708447f0820f23e604728fac081006147ce0218081239947c60219147006147be0db804323db451c04651eb8c06404a8f4c4ab09c9479e1fd8492a3cb439c8f1ce07082547863098ef4a3bf05fc0de51dd89ba1cea8ccc2a3053e180c8cc51db87f6125a8ecc7050549475e3b48738a3ab0a341cb51d38c223bd28e8c2ab1c29473e2aa847ea0ff034c83f51ad838e46b28e6c1cf03a200c28d6c3a52359472e0ea820e8f371e6c3e251c990e221028e3c8a90c9d47161248161217e08228e1c1cf02b208328e0c74d0ea61ce2452c7931149) (q (ReplayFast.packedGroup 6 0xe8c8bb53c98b4a4f229ddc13527754f7e08b923ca65b16d499652f58b4a4bd295ac3b7256946ee07791ba8a3b073428e53d9855a4f62982c283260949de1d292769c831c4472048e78786239a472c3c311c9233e12b88cea24b1dac8924ff58ace3fd29eec5a111a54f6e024846f22c94f6604a85f505254f5e2d383daa7ab147c21f51f3849647ca9e9c42927a303ec24952278d92489a9e7c5b90b761d7a992c5bf26494f2e2a693caa79b1ad419a53cb89724f1a9e4c44f07a94f1e0ea8532a78b08cc116820aa78717ec220406380c608fa9e0ce35060a3a629dfc24b01e608fa9dec37104ed4eee11b93b98cde0be29dbc56b01ee08fa670c44d0a2a33842a2887b90f621629dac56317f90c5616f8314a76718dc2cc539d8eaa404a9b5c6110ec6193a99ec0e9093e18a42435211814a0a92694c7670ddd34762b392109a1f092c06b9090996709341df4c1d8d4a1bd25e6c44909062f225e2c4cb1a512ade684935f19652ad632f82e08f1f0c24632445597ae0f1411882370ace15ac2e6939d09a22f145e68c331a32106c01d813d09ae082c69481eb07be307422a8d0126be10ec658808f1a5a095c156846b01922adc55a84ad0f1d115628a8455156d2f369ce84d7190e2f5c5e2939d0ad208c411b85670a722f3427683df09ba082c60e8bcf0a7a2fd260ec56915792f369ce84d119012f169ce84d117ae15ac2e6934f09ae2f141ef8d0f179a33fc9b58d0a979b134426b84dd1a1e30fc9a785690ace13b460e933d19fa14545e684531a25307626e823b0ad208c40dd8d1d183a06645404d1d8ad2159c28a8bf49a1f347427683eb0826343c99ec11726792f169ce84d71a524d3c68084d11a3214545eb83df1a1a159c2b58483088e2f129d8d0831a014b9e331812725cd4ebe42a84b4a75b13b494953ab89b6321a9d4c31b05ed4e9e5eb8c8109da14329d2c125024632f29d1c37303794e862b48567273f19a4264539d97ae0fac2e6840aa73719ac3575399a1620532430c861117d4e5e0c7939180824e429cacc8703da31b29c9cc65060a31b29c8c05d26f54e3e05282c3053d4e3626886eea717009c00c80daa7130b4c13a538787be037a9c2c49b16152f5e2b4856b17ad4a460929290a653425412c87cb05c617bc9945383899213929c0c823113e185a9bfc7f30f052fa62b4856b17d14df605282a2a6f7045c0464c319862296a9bcc05f08154dde0db8117221d4dd62b3856b014e11029a7c5670ad611bc8415303904e0f52826c5b320994bde4159058a58f095c2ce92c69f5f05b40704cf9824e198c3e4441b987e324420d935f1916318c9818c8719f231c42698c8119063ebc26e8c949f5f167436a865d1f5e228497c4cf999f2325401e846b0bea0ab404a859d207e0f743ba881f10520e0442a879319b20324632853f25ee13546405303a6be318c2fa82ad0b3a1364638803d08d20f74411889f261e31f2303c6070ba94be638f8684a11f47dc1ee5005878617d412b914f11cd33e61e18faf207a239a66ac02702e132a6096817098bb049c1714c4f890646ba625c39d25f131261ee91f90191311e2da8051050609aa257c5a107b9106e6488c7918fa115c20d84af016a322c3ae87510c8e196426c847917b131060db808c97d316d42d98bd798be447c63a44af8836322c62484af17ae31142d0803d08a20f7440f900d1896120c9808c5a97af322c3a8875b09ae317462986ef0daa132c5f484ed189d12be624841b1916311c5eb8cd5188a316c2b58569223e31042028c1100a20a0c01a84cb189e095404b83c7195216742f984af11224c0c62544af8ee612bc3e54ce788f2157266acc5b1892322c22883d3016a1d743a88659189611e43238bd898ab02ec5a34bd799161d443ad856718a62f5c62284d718ba1bbc36a8c0297af322c04b85a1007a11441ee881f201a108c2f98c5a8837335420d8c5518922f5c2744ca98ad215ac2da85b31882447c6234bd788aa317464587510eb6314c37786d517ad106e66a8c87083632a467384550ea21d6c3778bd699cf321c66a841b195211542698c8b19f21b5468c85150ace339a67cc5671a4a1454673c3df17a932a66458d0919ce32a436a8d0099cf1d443ad86ee995333f42308bd787be2f6a423c847090912b625683ed0ee5106e638875b19aa1d443778c871916325420d86d51905106e20d85a10aea16d42d98bd7007a15a42b5934f104a229c342871f1952447c67c4bd78ad215ac655911f19f5106e233803d0b420f0c05a85690ace339c684934f103e403480284df07a2423c66182590f96106c23b8bd6883715ac20d8beea67315a42b39338a00b15a42b385770cb6401499c8d2499cf00f42d0934f104a229c67384de9a6704b417c4ce78b4215a42b3812f0992196c3428bf78e3e32425f4c5690ace15ac5fb8be907be10645e94cd599aa30fa670c51525ed3366335812d063a0be266ac4d509ba02d42b3847d19ce34cc66c8cd519c214544758bd49a67321c1e188e7103e403463c85f3200a3202673c0b508fa159c6838d331a46339c22893738a2a2f5287cc01921f14dc6461888aa69311c484151af80ae16dc1f948178cba4d24818466190764c0202ac65f0f52169c1e183091106048c346868b0486072433082e305c214fc28d83a502ea21cc43c8803102e) (ReplayFast.packedGroup 6 0x3a0269dcd43050234eaaa4ceb51ad609fc73a5547855a0abc73d5543aa8634e2aa2ce83055a36faaa1c2ad1aa5550623184491c1554fe24d8beeaa6754cc6b5553d88da52d2a9dc6b504c653a2961c09d258554e612990eaaa6f370c1418dacaa6b3c1c1418e70aa6739d41418f0c9ce71cd426b87389ad339cc6b48d510502355a739d533050a09fc73955339cce0a0c7594d9b9b26111422d8d9aaa6316942d08f0caa5f111422d8ee89e471114791552d8b863f02a95cef5089e3b82a94c5c305963f02a93c03921994fae14193ea9afb048c0928d7caa4b003488455239daa39ac1418d5aaa431974346551f9ab23b1c1418e68aa3b059c0dd54938eaa1d3ca49551b9d56358413f8e6caa3318dc83894c8aa2b54546b055179d0e0a0c73155159de60a0c73655138c8e36eaa88ce35032e3abaa87c48b01c954367fb81c080fb234c01c807ca9af097ca6b550b807e4332a84c5a51f6152e602894b8aa0f17f432055059bc6112c7a8550390261fac8db5501803600a4071451d92fa26a449189a1131626d435a853d0a3952f635994bc857b0a3c15e54e9866e53a415e54ff8d3e1bcaa7ec22d04720472a7dc0c1169553e61e683cb082153de1e683cb081953d609c84e4a8971bfc0e3872da8961cb2a66d23b0ab90e160ec94cc843b4f3410e8384a9e7152c39950cf8a82281a475d0cf24ba23ac23584671f5553c605e88dc911f0b7c447880f24ed09b602b826ca9df05b410854ed82da51fa89ac5630d6644d2a75c0e901ce2daaa74c7eb1009539e02080dc8f7f0eac3df54e587562ef2a71c49d17d953867ac86d51eb93f2e7aa8fcf0dae3f2aa6bd4d70061529e17294a707294e0e2a49382a8e31d64a3893b2a9bf14245b654dd825e137a66cd07319b21382956c3fb00d5395e00a92ac9b3b367472b8f54a9b7134c33b4c5d8cbe3172a6cc2df28e5535e3ae8131284153569ad907309c948be9178c0a866705d419954d3980e2a14a68c50917f5533e2e08400a99b130429b54cb8cd60bdaa64c0f70925531e24d8abaa98b03cc03554c3897a140a72bc1971cad5306079818700d5516ea34945aa94319aca5054bfa47e06eaa5ec6b5173d52ee2a0853f17a952e62d293f8a96f1d543ac85930cee130c01854b58bf610f2a59c0a3014208faa58c04901b552be2fe82a2a95b0b7c90e54ab815a08faa54c1fb01c5529e119834ea94b0f441e584dea8d70baca3554a3802a007c07154a1a8ce1392a0cc3d12831527e0c5946706a552762a4852e8f7f1bf429f81c90f7d526e2fe82a0a933016c0c654978c22184c5c35495897e0782a36c54d28d9524e3558734a9234bec205548f8e9e1d64957548d8802103258fc0e7163d51de2c3858d0c8114762b2851d0e0251da3dfc1f30f7e436aa45c54b20dd52261a7834d030e3f029f0c39327c20e52a43c4bb0a0533e612c8cf8a90b0f7c274548387ee13faa40c04702e151fe2ab8210a8fb096c12f834ca8f717f49be54798eaa1d3c39a547790e2223aa3ac5b90bd951ce93b83a5038e48c2a38c3f728a94ece31d93b2a8df007401580e2a8db12fc9e3546b8eaa1d6425d869b0ced51a61e883cd09fd519e12f83d10cea1662481c901120616624afc95d12be16624aac95112aa1662a32c1ff01c5518e1888f04a8c30c2474c545f8cea1392a2ec1991c49516e7fd8504a8b30b7433b545789764312a2ac4bb09fd514e25d902ea8a3040c11f544f81520a8a8e4d1c92375513637e81c90e56512e3df81f2a893155c23f41ab818206aaa23c243205151162ad8738a8872d9c24e8b6aa883009c0108102a87f0b9481d543d83160d4aa1dc1b7082950e63a787590ddd50de1ba86f0a86b091c4f0542f9c6e50bc78754339dee38cc1848e94834b050c0d2543180be124aa17c3091d394ede12593b6a0ab41540d4542d84660d4aa15c175279945a61d0916889eb1acc27a41ab828606aaa14d00b0319509e1c4823ea84b0f8ca11c6ad0b5d0f9e35683e70b5d508609a823e9ecb1c943908f64a80f14e423a4f2f824a12d210bc18b06a1085616f8f2e83f3501c5aa41f78392481c91941ab83ee08540fc41a78356085c0d351f7a1b247dc1ea541f80ca09eaa0ed07306a5506e9f98ed708ba3712a0cc4bd0061031e0638ee91dae1134784508b80d23f0203ed08b00f9505e30886131611505602893f8a82716d462387cd8f9a175a991d3231ad92e860bb8175174150462a484b909bd503e35a81752269503602e805b06a5502e00a9358a8133bdc1818e94a80f14245a554059c4a0c247325403889e234a419c7cf10664162a00c36106d22b429ffcb2f0c1e2ca29fec12d05ed4fee5688add06c228aa772d00b02e13b4e2aa855901c1032e92d84c8818f031c76984531d99031e22784651dc9000e0658003018d4fe601c93f8a29f453c81a53f980f2422c46953f788e23e8a9fac82727b94fce22d84631b694fc676784691b754fbe05280dea7db04c417b53eb80720144623937f00f12c6602080de960b092c1044adb95b62c1430a8b18a7d3437423c532fa65e0f729f3c14d001e03229f2c12315694f8e00f82a2a7c302b41514cf9879233e294fc30f253d4536122914ca07f169481f52f98b464be2802c5a520094d9e01f9366a0730c4481c530f8b3a4c3a920c713248142d611690b4a2ef)))) (q (q (ReplayFast.packedGroup 6 0x52762b289a9134e158c5f28405008a4e7625c945524ae14043a986c504663fec2cc84370a6d4826215949ca3ff4ecc2488497086208e4af08598a33f08cc11c939d0a6d329e11a848d0a6d326e28084ff04721d6424b427d8ac226cc2b28beb0ac62fd44da827d083e57eca3895bd0a012e8e125909096df56bc2cc427d8ac226cc2b28beb0ac62fd41e8841f2bf6489c9248ba316de12f4a388491092e08e405580ff2bc24264018827d17aa0f9458782631936116c6535099abc242643ac86c10922109c2cc4d278472141a681c49109261d548ff4cdf8a5e14c43aa920899b7077c8cf4cd78a6e08d42494ccd9a0611146714c858e161c3c2cc4c7f8c66404a63bccdf08b634c2637ca1109422fea628c0f7092d304e02984b125720fc243dc55f2b5521ae2dd86c10b31213e161908a8a87324c6478c130c8e15942b1854318a2213caff845f10f6345c36a84a310d6142a628c56319b6335c36a95f10a15213e2a18c8f1926213c68b84d918a212c442a88b720723332427cc9318ee219c42a84b118fd150e6498c8f0c8e15942a1884f191e324c6098c6f191e117c6498543190a31da2a1cc93191e304c66d854308be349a2a1cc93191e304c66d8d271926323c32385650a85349e2658d269827167c609560181fe00c2435c84d10d557fe6938d1b18ee57c6af884b0990b219c42a84b118fe132c64255fd909a20baafdc5650ac2158c5fa83f717d5107e1f1841e9073212c41c484f8946213c4368c76abaf1db432c531b8eda57128abc0a72091411626c8c5699eb0abc8224c778ac64c6a20fc41f18dd30f622f8ce4986f029c06f45438946213c43e85429827116caeb856508b6191c251441f992630f461b8cf518262084425881f201a15f42cd85650072455c647845b083e12940838c2718fe4aa463b55f7840e480261bc59b182600e44699157214630da67ac82510fa323c22d8543190930f66498c8f08b6166c2b285632bee013c02f83d5103e2094415885510fa0fc4258854319da33d42678c3cabef323c22d859b2bee207c1ea55f790aa12c4647845b2bee166c61e8043011a063c1ea882510fa21b42b1850d0a86349c2678d16987b323c22d900d083e15f463b8c7f187a40d401f8829104a1ea43c9887d0a8632149548c2718d607a4157831127cd57e615c82da986f116422e8445186d57de082859b2bee116c647515787b6455c2584c378afa34c461b8d0525523482afbc565094a575eaeb83d4896319742b08563096157d602e932490f715842b1865d0a8621ec25845438ac2150aaf9c0a70061150e38f85428967158c0cc850d096657c642a8866abdf21b441855ed8142029c809441f8aca15842f9841eabd700fc1eb9157096715842b181250965072e803809b052a072c3b955e98cc60b82968c5f3084548e62da8051103e4b443f99238abcf1c842d18618abcb127c5c455e3a9364b24809536d8d7e1d7a988c24700ea4db22f2c0b12621177e2f285df0b3157863628504abbf19bc17a5231838e48c48d655dd8ce219b43af55db8b7e09eaaecc4a92baf213441155d58cce19943af55d3848a0eb405d81f4a97f26c44d7806d00ea52fc54055d182ae05a48914ccb999608faae7c62d2b9b098c47055cb8d761ae42cc55c98ede0dec659464f8c52127c32755c78d66142436f55c58d7a1bbaae1c6bd2b830fdcadfd0992b7b08e424b55bb8bd64cc2816d30b205a4c0227ac1770a1213d2adcc3f7082556de080863f2b4a1252adac5e30bd23fcaad9c3f7249156c62b788a5000556be014843eab5b1af428255ab8b8a1d7aad4c15d02a2448c11f81d12351569e12d82d0ab4b4374168539f89d24e7c27047ef8aca0edc31687ef0581568e1e783cb08e956860b0820cab3f3c3474382ab1d8d567612283ad017607daacdc505256d56661bc8cb2ab2f1a74acac5590e75564e3aa874b0cb156462f085e71fe550760c59227205e422ca0e558f8ab21fb6355873a88ab1a74694414fa36e46e442287ec829311546454005829e00140a44485843e1212abac3cd2ae956366008c090a7e2b02ac5cb150a7e2a5aac4c03707b540e62d19038a90f1b04a43542b86c250aaa2ac6c128a9561e01c93d6a8db1c2ca3654578d82515a10bc6c9042d422e2e4908aa0030f3480048478aca211a256c3c509591f2612c87c8ab0b1aac19455839e020a04737558188c611246ec41f983f22922abac5c10b31367e6cf88bdaaea116c45e557faafe3756ac0845b08c63752ac0cddb08d23d1aabfcf5b1e9611746f1557d8c2e55ee81e83d49e8b11247a24e71850239c2abcd5711d91350e6a18ef4aaef148c0f0516588e245926fbc49b134d22f645e84631bed55ce6da82ad1cf955c6ab99570aaeb55d4225845d1f5555d670084451c1d55ce15782ab1b5d55c6aa38db2a93f527c817556f815a0e2409a81e0aadb06c411f556b96262c342848a36aad30e8456155678b7219023d8c7d50f6155961fb9226aac70174a9655618eaa1d64283955f846614ca97bd2f7103d55766da81e91c5d511e2e99446aab736b41548e62aab32a5457d83a115a9555e01f8e32aaab2c449c2d38516055516aa28f02aa97552c75a5553849e06eaaa8c1e91c6d54d6a9a8d668b87170c13b554f82ea05dc5cf554d807a4332aa5ce79055a36c26a1cdbb055a) (q (ReplayFast.packedGroup 6 0x9f426b84cd0a8610c42cc83850e9e158c1fc8497081603dc2f08c6e896321ec1c2827d0e8a08842b185ad0b5210545b68bcf098a12c43988bff0d421ab426d854d17fa2e2c60b8abd0756436c0a188db15021ef4045928714212db62a4921693671dc41c2487b870a15842b182ef17e9123e43d827d0cd20e143a7874d0ac2158c5fa83f7091d21ee13e8669070a1d3c3a58543084a21ec29993c7046609f434b869b0ac6521c5ff8bcf157a2e2c2a083ab199d21ee1c2874b0e9e09f43348543084a14e4398854d0d361a4c17787450442086c2b18bff179e2af45c58bfd0756436c46d87bd29f607d22a1c491194e404a247cd27092d0e16247838504fa13341fb8c9a891f0e141fb838504fa123c3348c9a891f158424789b513660e142a193b3092e08e413e8c9b213213442628bd48a8709f42d685a90815123e1c2848f0972337a247c38510f608d424792210a8521ee1c283f7092e12e4ab0438584fa15842b18bf5136226bc610838517fe1a5c38386a72766482c218859916da21ec24b4b6d8ac626c44d7827d070a2ffc35386970ac22fd461087072766482c21885990abe08d42468533279e134420543859842158c2b08bf504fa0e142128cdf09a211d21c2c563184215845fa827d179e2db466f84d107092db62b18c2116da30f45fd8bcf186a26bc4d8856117ea09f42af8431091613142d695d50b3130f62b18bfb179e128450880f70c1e15845fa827d092e1d542628d3109a215049e38abc986b15842b18bf50c7630d42128bcf094228441fc8c50986b15842b18bf507f2340a5b6cc210ac626bc4d8856117ea09f4319870b16da2af4a3681d5176a17848524c2586ea32ca5dacc850b3210c429a4b6d984230940f1856316962db45e782d90a8203040708c3496db158c5a58bb50ac22fd48bc8ff116da03ec147829f18c130962b1827d0ac22fd4610927b22ea13442628bce9843158c2b08bf50a9615345ff8abd18420eb45a54c2184fa158c2b08bf50a96153455e8549179e2ffc26b85390cf21d14110821b0e821cac46d87bd03ea307e2318c1b88ba339260bc27d18b2116c26b8c429827077c3898394973f0df4872470b8b5219622a1c2390abe1d7c1fb85070a521242262c4b118ed12ce4f084a1162112c622c8c3c883f116c3238ce287df09f42d68385870a34142228ce4870b112422d8cd285df1d3c3a695c084fb0fbc1c2827d083e324c2b184b109660f341fb83fb07f226bc64284df09ca329c29c854b0a92153409e8bff179e2af426284310866122c2cc82ef0cee572c5fe8681171605bc92a42ef8ac626bc91f8a81027a1d142af822104361d0416e812d28e600c45da804302de011c177841517162e7c34083ab06b24ed4396909b1ba913162b189af0436336c8098bb50eb24ecca2c9472896712c41c2827d096610cc9e844b384fa107c1c283ef081a158c64d89b1135e1394262870b09be15245e780430966125c87d875917f619dc250812d23ea2842259c0430ac626bc4d884b2898b010c9d98491092e10cc259c0f701fe48fc04644b187de0e1413e841f0abe158c1e884b1081a12e44d784c1097e4ecc2488497086614ac28f822f23e213a2258c3d107de0e1413e8543083e158c1fb83fb07f226bc64284bf276616642189013046a08bc11c80f701f614d42628549179e33342038b0d297e306c2228c1687df0e1413e841f0ac60f2c1f784b107ee0fec4d784c1097e0f9401893b3086603ec80944b18796158c25c89af098212fc1f284cb2766340c24b84332c010fbe1c2827d0a86107c64985650ac60fbc25984030962308468b8c1319e112c62b18385083e150c13e8c9307de12cc2018c9b07be2f3c2b28c2510ae12c460f8ced00a60fc4418886d0a1a066462684d91a36117c6904c258ac60e1420f854304fa324c1f784b30806326c1ef8bcf10d2142c28686cd184a18ec2dd85e1092e2fec11c80f70942566a612c563135e100c1e58c8519ae1b341f28563135e100c1e584310866166461291db0bd930962b189af079600c40ec906f291613645ff868117160bb4a5b95bd027512ce1e585631a56104c6128d1f09660fdc1fd83f918ae26bc64284d90096337c299843329390fbe2b28563080a10249248cf71a3e12c442b882d07de41642d89187194913162b188f914220fdc26291fe870b09f42a1841f0aca158c5f289a7135234d41c294d909720f949ce83fd080632146958c251a3e14bc2599044a9b30e1469a85651352269c2b18be504fa150c20f84b907ca4e741ff83fd080632146958c251a3e12cc62b84d90a6602bca4ec1d900610e1669a85630aca2f9413e841f1926105420685bd07fe0e12a2bc4a117d90e162b289a7135232142b18be5043647f425c84df09ca4f2c5ce85390a9604f455d8bf128ae336c29b838517660774018947302de0b7c5c454578aca152c5f889a7135232142b18be527962aec09e85490a7247f45ce84b9043618842939457087a1634a4e801902de2e2417b839929b22ecaa4ec5651352269c2b18be51ff600c4281815b0d7a2e243408beea8af15944d389a9190a158c5f293cb157604f425c821b002e009c21b859910d6515c33b817105ba0baca398bb29a6b15944d489a70ac62f9413e8543083e527425c84df09ca15240218bc7273a101c671845b1a69) (ReplayFast.packedGroup 6 0x18cca674ce58d7a140a671c1dd2b89337e250928c99af05fca0f4cd3a27e0012667c6c9287933361fb8c50917f0e7c16f906724de487242bc05110ad221645f911e90af09fc955482d85724f62342c5ff0a4a10fa303c0b10c060a8a008c4ed0b660f1436a865d10ae004400683f5106220ac41688a711222214303868490af19742d985a309da1b5425a885710aa1ddc45b93168f1b05d43c6942a83eb071c1d281f483ef14fc0fb4b9f8ede2e7a653c76b2889324e14f80fb2bc5323e85d86ae9913135c1064c778ad246f2639c66f05f531be3b192e298d713a49ea84e498c30b247e0421984960832088c2c3262621da085c10b0432044262cc3b502ea1f0262bca8514e6126c53c47e78fbe1f9a61ac7092155309614f82a1004e30d245ac3f72991087e131821e870f09dc13a858527c50aee40488b4843b0e7c10e42238ede309210fc3a30dfe0a3c15d821f04460e1c9378336901f0a7c05494aa85770e8c14786ff05761fa43f38803101e48d419b4c558faa2012626c36d042d310e3aa875d0e9e4f3c83c4c3d86ea1afc37b4c358b0a163417c94889217242c5c9836915d1242e1b18367160d24264858909006130b6230845f1c01309e09395e898431d64ab18350983f50a411f454f88b6153a60dc45d08d23bd260bcfad08c6116c6fe4bfd9faa112c7e44b6d96da55047de84571c212db67e68e1d08963f1255ec5850afa17b24d9c5890b0217b24d7c58b0b0617b2460c25d2b4d22fe8178e0690f7489c84582169093060ca1087f98d7e0d3a3fac2e706951d168e682088e8355cc76b472d807607a4064470b8b6a175a2a7c3d31bf2117422c8e208a87048c55a87f5104e0f6a262c5f50c3d0fc624f8b4687df4ce426f4385a3f6234a189c65d096d09f6237804901b908761ad82df0dfe1a0410e87f9062508963b88658843b1ffc406821c8443039c3cd421b8d7a13fa0eec6a10d2616620ecc38504fa15942b18be507de0fc455d822507fe0ff40ec8407080617342b2856117d626a44d38c850ac62f9433c822104361d0425c902f173a077453c84c50d361a5c349948717122fc45f7823302860eac934906f119214e490741dd897226a44d3818103ba14cc26d8251037507760ee923f217d13162b289a7135216642b18be50ac22fac25c902f173a173464286790e8a1d042628bef24d222fc46087ff117250ac16e854303be107c5d982df17121aac0b78bf109c20e9429c872a8a8726a44d38c850a6e14cc78d85390a960e645f88bb3074a1caa262c4b90abe1af491d8233205617ec29b41d987de0e142b2856117d626a44d3856317ca08941fe8c8507e22aec13e81d90d7a12e434986a5247643142cc8b89046629e40a185370a6610ac26d8c17178d07661f783850aca15845f589a9134e158c5f2822507fa32141ff827d0972131420a81d914f2431404580890e9a1d64506841f0a6615245e3865928ad131626b83e50a66107e0ee949c83b3158c2b2838517ca15845f584b9044a0ffc1f88abb1352269c10d8741082a107c0ee81df03b22ecc0188043010e01042708a0d0a7215242a58bc717e21314a78441f8ac615941c28be50ac22fac5f7854f24761d643a6948709720fbc4d489a7044a0ff464283f1157614cc29b85490a963c6c5e38bf10cb22fb4999841f0a85153e2b283850ac62f942b08beb097240bc5ce83ef1352269c11283fd190a0ffc1f88abb04fa19e43a287410466061429985370a72135c2a4854b082a2f1c3108bf1098e131439388d7100650ac16e83990a872ecc1d28cd0898f0104af94225870a15941f789a9134e158c5f2856117d608941f2939c844b0e142b283ef1352269c2b18be50ac22fac206822501124e72112c3ef070a15942b08beb1352269c205840d00da158c5f29227173a173413e86790e8a086c112874114f2131c2a186bd17de49a446488c10f6622e40d084b9273a04f402084e10a7215242a58bc717e2131439345438aca158c5f2856124ae2faa263c35d16151316231845b18590fc61c285650ac22fac2a683f0896309240dd43f187e20fbc2b283851352269c2b18be50ac22fac258804927964e741fe8c84896309f41f884dd0aca0e142b08beb07de26a44d3856317ca4f148828c8527950fc61c283f1191e11d42b1856517ca15845f584b10e264f2a258c565168e437463082ab18d50fc62b28385098a2f1a1f7cc8f04fa16a41f7864719110fbe1f783850aca15845f5827d0b5a12c42628bc7085a11fc4d489a70ac62f945f684a3109220ac2a180d90a9e4f1c2638031009e0ffc1f88c728a9f1d2c3aa870a8a8715942d485ad178e11fc9ef841489630fbc2be83850aca15845f593f7184e150c5e385510961150e13e85ad183d12c613e85ad0b5215f41f7838527ee309c2b2856117d62aec2588bed0a862fc42a78bc7083e306a2a1c3850aca09f42d6857d07de4fdc6138abb09622fb42b08beb0a3e14e45a387450442086c3a083ad0c2203043968d212bd63392258c2d918aa28321f7c27d0b5a0e142b2856117d619e43a2822104361d041f78bc708ea11e42a885390a9e02d455d8bf1091e0eb45a3448fa40e1caa1c2c38505de21ec1c28b6d0962123c1c28563179e150c4d789b110f648342188599186a26cc5fd45438962158c4d789b110f6123c1c2874f0e96))) (q (ReplayFast.packedGroup 6 0x24f62c9802f079e155c92989a105ee106474949318832425a42cc3cd07a249844be47f786aa0efa3f8c6bf0de5165eab98dbf05523a0a226c58105ba11343f887f70b26165c36686af05fa136c1e583d11da23be47818e35024e169496a893c8fef55cca7b802b0b1e156c92282a5209255123f8d5730056163cad394ff2a8912de11b875e889b1134890844d0b2e1b34a7b8593005e16041e5801d07a20bf4357871709c206dc0b881e307960f3c1e88ed11dc63be46708efe889b3abc22682ff1d85113692c802b0b1e0f3c1e88ee31df23bfc22681270cc6145425b885f10b21fdc41d82e3254e0e041528e828b2f165c49887f11fb63abc890c3cb07a225d418f84e09fb752943f8c93104b253dc01583c1079616241e683cf07a244847ed8ed11dc63be476e8f05024e169c3f8868b065622dc8798e6f0b6e1f2c99485f91d053f6e331865f1fb544869b384db1c6a4b54890536787963b442d28f02a5ab0f2c01f8ed0a24324c471a8123127b0f2c1e78ed11dc63b0c49e8dbf03d24e649b3493da9ee045c96a90fc92630b74ab983cb079e0f447688ee31df23b0c1d383a9060e4f046708f0509b63bfa2cbc3550b2e566cac1810d2ae600ac2c782a329ee551408b90fd05b6094432b83be8b2f0b74ab994f7126239bc2cb893d224243fc16193912a8924c6498893ca4b30f2c76847f18b4e197c3f88c2692630d5416e8261065a24c485ec6bf06991f66093838305c61f6485e483789063f1441b93009f4f059c2724e0b83a60e426fec3cb079e49647058fa708ae37f2ad3d4f700564f7aacdc10d224155ce2c985810b1e16244aa4e0b889e382aab0c9a305b553fe08682a29c1711a470554898be6113c30d545987960f3c23c5403850639ba9e5c5a528054b5e2d392d6a6331d4c3a586f298df1d9ca7f426d8b6e09b24e4c7530e6926de1e683cf299126ce2a5931889df13bc28d49ad8bd6102a113c3a3044d26ae1e583cf28de367a4d1c3cd079e4f424cad4591389263e1e583cf130f155423a410d85a60432484c54d27950436484810d130e248a3cfc76501d2127c31485d30f3d261e4b1802b003a155c06f496387960f3c23c8d9f134125661a0827a92970ea43408eca9293184476441f58c2235aa086c909136623f408681e30056007406d83cb079e252405e81f492934fcc4a580e912c609141e583cf05aa256424f862918de07d623c8948821b0b5447e80bb03c600ac00e80db048a14e49f983cf07a2261c4d589c901d2265408687970f6e574c0fa81c9131e336c4db499587960f3c24e84791345261e47e80bb048a14e49f99561130e26b44ca80e9093e071c1d09158930f02ec12287630c222374a448986aac30f441e78cdb03c6339e1e583cf19cd26ce47e82d52ac2078c015801d01b6164c2c0858f0b1225544dd89392ae60df489289b3137a25d42e983a71d8d55ce87e957300ea2442ab9c0bb1a7155860f1802b003a036c3b588fd0b2616042c78589077e094487e8955122224e405d954180ea34e2a7dc3cd07a205d40bb94f192fa530e93089b0a5131844944499784560efa484c8fd07960f444cb890929861a7426f54c380560074a788161298553c616a94f0a9f326f43b289baa9e343f44d994f892130b54484945106fa43f41e58589079a0f4426f90790821530ea618210a9b354cca9a87252a3d51462c9858107960f44270945109bd2426015801d05aa32cc3b789092987568c06f4909842253bc0b0801d005e009401583cb079e11f44758909134a25244d1890b21a552fe87e94f6a96f093487549978056007406d8996a95700bc1e5801d07a2138426f86a502e1527e1d38db2a6231d942e99310a6330f3c1e89318a93b12744d44997a7e60f2c1e7847d11d6265c48f82d51346127c4a4948b817636eaa44c0e9093e18a490a5487936a262c1d2944ca8b3248c29f89b4a8af05b4273545182da1abaa22c3cd07a250f60c08500a8531af4a3454278d3a5292a10c3cb079a26cc20553f38c7e0f341e7810109314fc6119822d04194f8e11782d08e7b3b1439e8f08a4bb0f2c1e7925d27ab11f44d053d18c6612429e5c1d5243d405e0809016a78b0dd435f834f069a08ec0c395290ebd4c6e2f5931aa76b093410651df86ee477a98bc24924994c4e565836914514c1e9f993f0a5e34bc471d83071c514bc618283111d414b8e1b991129d9b36e401e8ecca59702bc22052ab8a52139a946d4b328a14a1e9998b0ea4df0ff4364949ea4ab0d14a135235892a2212506c4a109362832910d2211dae1114774522188b6112476652178afa4b2a907cccf241b04e48174f4f889e3d3a903c18519c947fe35e94c2a3f71d643a786f6886b03ec21a51f5aa623b5c2ce8ed4a37b3c0436b8f04987b1dbc61e4aed962e0d9c5765175849256a40de513f81f202bc11f50db897a139285dc1850a05426635e86c906fd41563b59306a08b0a8c14f8ff18c020e527e4c5c50d7a10027e2c45d007a0f727d6c03d23f538462008585088138062ae851f09c9375671b83051d3934d61e683fd28a61662698c49d161534ae01f83dc9a4f03dc078843c9a43510c4fb4d1f9b62346e22e8eaa9a2f16842da932e9a0b16941ea4d039d661b5475b4cf787064bc414a4435886a404a233c03f08ce4e641ee4cf18a1205dc82a84f499db) (q (ReplayFast.packedGroup 6 0xe9c0d5451baa8635aa283c243048e23b2012c025138912661b18369172500ae06d9578804b126401280131d8500960098593005e00ac2c7810d0546141c4a183a3075a25b448c81d3245609341c8874b0eae0bdc659833b249a165c01281132ac24a32283c3a92ae5126624c89c50a0e248ca7b9573075a022c0099573124600ac00e88fd01b602ec6f74507937a1264a2889c5121226d43e087610a72155c4d085070a3626ea283c7712b31126624c89230a0e24244da45078a0e26ec3fe85808b13268ca4e4581934224442c985810056163c2c4801d05b224e487e88fd12aa037c05f95408ffb126449185572b451f663b88cb28a0f26f43e08499124627143b085070a72155c28d89a08f830f341e886b30d6a53c228dc6fd0ac2183c228851911122234454848513524fcc4db896719be23f2242c8451036126c20c848522fd141e24c9451124512664e2851b122226f44d0849911fa04344b389b7135203bc316850689330f0428384511376268c4d4862d0931141e3b0824329f614641e683cf07a21f044da8549243e14bc0e282330ea61bec283913513611f063b0824329f614641e683d10ac21bf40e48229281e22344be86b329850f0607480e70781146e0f18443135513be03694f6862b1d2c1df4013879a0f442778501002605cca22942924c2164c01785810b1e0f2c2c4801d122226f44be836109be138433c813d1fd2146c4e286ab02e225d4922898b05be4f3440087fb062a0e6c4aa451b80260f441e584ef288a0f342809469122250a44de84df24c213847f4813d0cf20f3c3a9852f04661c5c3b09451132a248c1218395290d13be009802b003a201c3e0884109de26ec28d899505b2036c92e451b80261f643e08841138a201c491851b12ea0eac1e883cb09c204f426f86790b2600bc1e78cdb13160be487f897d05be49dc40887fd062a0d5c49c44ef80261f643e08841138a146c4ba8519100e248c4d885630b2600bc1e783d108a21d8c2778cdb0a5e262c17c86fb21fe25f435b888e89df004c3ec87c1108227143b18451100e248c28d897507560f441e584df0cf214644d88563132a26d40e486fd218e236c468881b09de22223e0c7d90f82004c1e583d102ce13823e0c975137a004c1e583d109c224e41b294210fb2004c4d8880700560f2c1e683cf10e223f420689a3036e26a43e0849d27be4f52420c013284d201e3ec801307960f440b084e08fb326c4009880729561f62403c7d900260f2c1e884df049a1dbc1e583cd123d1f66488850913791f061e683d11e9a13b47a940ed87960f344d6401387960f3420680ed002600ac82440ed8f82078c07647c1879a004c01583cb27be10323a1c6630fb114761248209066b08cc0de40eba67e0f5a009c01301d60cd228dc3cb07a2146a28cc3b7093304344b344518c5218ac1e0c9a927e6259a19ad459134103ae1e583cd07a20cd407583c108ae12646fd4335879a0f4419a880708a2385c2768e04893313b46fa43c187960f341e783d119c103ae234844f01d50cd61e583cd07a23ed42768fa081d70f341e783d11c0613b470440139362004c075884081db155c49140eb879a51a41e783d10a0208cc3a9853703c6339c2aa89a080270f344d894690eb20f3c1e8850104721264119875310b20ed4a149261066a004ca7c892b137a078c22183cf07a214dc16e89a9137618a41ca851c80270cd44d8892b079a51a43ac83cf07a2140411c849904661d4c29b8859288a14e4488817307960f3c4da89a908323b3445e81c90ac2090c1da83c1002621d443c88430f8246e4074896705ae23f2009c1c904b2231428c8743024e4a4c423885f01d603b4009492b879a0f44280823328d21d4c42c82dd124624ac4ba82df072a262a495c22d0466494a278c16706f20c8219ac33509e226c248fc3bf0dd6102a3fbc7f70aae15644d247f7923e155449544f189e21fdc420c9230aae26823fbc4f10fee248c420893d0b2616042c78589137a27144cc8975075225524ccc16d0d4a441a49ec5930b021b34284891102c20924104910704661abc1bc81bc908313c42ac8922900f0f341e783d11f8613b47dd451b8d4a3e9a278c4f11332146c6de85930b02163c2c480c112a91fde3fb884108a2201a28dc93d0392142448886cd0a720f341e889a10aaa27143b08ded1082201c01e83d710521ea428d84db02ce25d43408f8d09da3de228dc6fd0b2616048838de90cf21abc39582fd11b6052c40d81250a3537b62c985810b1e16241d6895493330cd46f69459133137b61e583cf1b3d37a61e683d11c9a13b472844f1866a26c4278893c9b7b0f446f484ed1b7937a61e68db699c33e942768f9e900f0f2c1e683d1100d24f61e583cd079e0f444da8cdb0a92152c4c589a1138a0e943fb884108a2201e7b884ed1ed513c627889bd13522e7c4034871811653da420c3cd07a237a42768dec900f26dca5f44f1a8b2072428981e3066a14e401783cb003a0f442ae89bd1362268434e84e5021a259c5cf891102e2090c1bd953909e2127447e47f7879a0f3c1e88f7509da3df2278c419076e46ec31680ef1082211c43884f10a310cd6a3486b1079a0f4493094450e9a140411687f702e6216419a880704720f3c3ac849904661d4c29b8911136a26a449e89230486072408692b512cd) (ReplayFast.packedGroup 6 0xe8473d485990b2097c12e802b1e32057c16c89250c5623b442f9125042a54e41b688ff124e0d54489891b10c3098c0ba86b529d1216612e80290036036cab884f184ba3a2218bc2492b4100ae0af825f005a096c12e801b00560b6446b8861062e24b44b082630ec621647058393122a1bec3a584f111be25040c783ab028605c471f485991ae00ac18b89610ec6057c430892d04c60b6412f825b128e1bfc278885912820b7c78a44f182be24b4131862b076e096c10a84f1135e257448085d30d6a49946529222862f218446b815f04b60c5c3088ec9118a098c73a4317862e21840af825b04ba24fc4c9826306630a3c731431790c2235c0af825b062e24fc1318e6902be218401582d911ae0c5c49f826304be0974705892904b60e9caad8979022e085447e89af2a660aaca8b431784be09741c986fb1c160c5c195815f0c56096c3b18611066223e473a433182be0edc12f825b19a23c747988263066224d448988890a7e2344919486191ae097c12e88611c1624f448d8983128a0eb44a4486191ae21844c1894512062522430c15f11ae18ac1db825f04b6333c4848861125a25844808947129a1d8c37f856312222574359888b1186174c1b495c69223097c12d891090c3057c12e886113260a3c73d88611326097c42c83a106da0c840b6892890c3235c12f86111d92216443083a306da0c840b6891c91af00ac16c815f04ba24ec4e389571272098c4bf893d11ae263249ec25f04b609741c983910ea650b249cc25f04b6097449c898d1c1624941d68e689273057c12d825d051e0e8c7894933874624ae1478f2692470d341a5891f8e9a246611683be922f09348e5491186ea42f2484c25f04b64b8a481c983074625ea47ec25b1aa123e60af88c5075a098c48d48ed84ba39ea46fc15f0b2a160c2c8825b0b1625844818251173e13c41df895d0d5e25041b98681128a098c73b48d787462302462c25f04ba24b41d683a31266382c489402b938200ac4a8825f04ba0eb41d189891c162482015c9510052097400d802b02be097c12e8e0b131223061478e7a911f560c757487184fe39ba278c25f09e121861d283ad128d085612f837b0429217e42f8861128e0e9c48e486187360e7448a485f928225ac1d0891690b321644a0896b074625e242cc859073e0ea44a3485992c20e6c4c948078d3a1bd23ffc25d05523a020afc93712ca0b540af47fb8ed2196210ac6a50645057e4b2858b100e26e43fd87ff02be08544d7907906f625cc12f88479d7e211674a83071ded0856011825b00365454046837906fa0dcc10a85d31de508562ca825f0b0616442c5898112be2e4c4c8839b0429057e2ca825f0046160c014859104b6162c12e801b1fca546c0468251173e444c87585ed1d5621144af8b931a86057c06d484586be174c4a2898312f60e8c7c347fb91f225943fd849f134d21061ef840a90133a5475583011c65201e16989649003156c8b847ff84be09741c88393046a1d5446047fdaa6e34e23fdc1010c7e23023fbc53922e11f062ab816d29091ece2f590a48f5b153410647ab8ec61844394415f84be057c190472b8ba63aca0d0c24700ea06822fbc2df1d1917463b1928882830b642f6413f82ea090c35a8761076a1bf429f81c90ac21caca26848f11ae236c4688141027e200c461881b04522224a1592650dba425c8aa80910bee198c2e891448e27050c716431783be0c5a380c42524151b7e31c82d082bb004c127815d235249e4066811c8cff0db465945df851e18ac8b0864a8b2f1d4c3a689970729164e009918301a647322c7c63f2969001e32f80070d15162601f85a7253d1606009869d0ea656d46944519872a0e44300937c8a0f004c3b685eb223513d6ae3886109e913be52e861114bd114610380a723350f3e01f83ce889b1aec2e543d1807e04941e7d34107b50f36009870d0e22177a1e5c039207d0f066f58f8503d6393a18bc25f04ba1c4c1cc41a385de4292086c4a109362732076c76d255d004e0d1810d01da004a086c10d05b5068e0d188711221068ea7b81a3022e258a0d3c6bf06a1068e0c794be805f039c8cb95d2804b0944875401d8cfe19ec8a74013937a00740128013079a0f443e089b124c251144be891106c2068c16c94f9137611440178923034e1ecc46486df0ba624e20d3d4451222090c1e683d124c225f40ba8013062d00be4be89b3136a158428c87c10b2600bc0d3897505ee49144c5870105be237c404942a8347511448883cd07a249844be836102ea26cc4da801311fa091c0d187ab062f13bc0d441a391fa0f042b085190ffe1dfc2c093cd039a0b74922898a803b00944d98013079e00744da88fd034650844c789a3134226a420c8fbc83470094a10898f0b12268200ec871122200944d989b5004a007418b84ef089a141c355817700260f2c1e8858f0f561e540d1813d09ce155449188fd13420f0405e81088b1f141c0bb85630b03248c28c88fd03920f043bf444d89de0c5c012844d05b2248c49c89bb29f2511a226c3552a71007600e8974862f00740128975034f15641e583d10d56515a00ec91105fa009438b8013005e0074ab981a70ab215540b8946f062e050c1d38e52862f004c6fe87f6834f004ca7b806d06ce0f2c1e884df09c219e4226813d034e1eb43fd83168357))))) (q (q (q (ReplayFast.packedGroup 6 0xf643998dbd1add0f66617899d0ace2f544cf899b0ad62f1c2b48bcf1a5237a467e81e31bda13549b293a109a2047c01085690ad632446388c3f18f2320c01f83d9083a207c41487730f520fb40a38c75031e1004962857b0a0d37b62b38d11985e2f545a08d111852374c9af8c91055a318a67ecc2f15722d0469485670ad637b467e908305b2281c05d8c289bdb30bc55c84d527424b9461481eb187d37a62b38c2f17aa15ac2c684390cd2374e63c8515190136f66178d2919061e3c6de816114e536f60c785690eb603b49624d9b8a724d126b8c16d276935be617856717ba2f5429f8ab89a5314e49a69263192134462b3856b210633f663c8c81185e159c9b9478f987e1e3c64a43ef87de13a2673c05100a62f5a671cb150d022c4a670c01525d531ee0298c7a985f30bc670845f08a633f2670cd07088e344a617c5670ad6420c6178c3908c2344a617c45f08d630ba66fc5550d3a442a66dc52525551a563ac874f0c7618dc34a86f28b2f0db42cb94a7069e1d2c48c47f98ede24643fc4cd1802e007c056808d037255b2351c04123d91a5635186950b31331e3b895dc994b422c9134c858aaa4b1263dc4ed0332049428688671056215495e4bb58cbe168c39085f50d1a22dc803909519ed2dbe07d80ff129d2c162d384650e3e1de41ec4a5fa6660bea4c5c98b030a14024e6c5a90dd64e6a4e3cb830a762e3a4e2c6bd0de526f61568f109377135c20a49b7999e1002136c17502ee09b24dac28f2a0649c2479d1c911e526ce49681ba80c7019c03149b18bd2178c2cc49ad8a7e56724d5c0bd20ed26a634e876711d9269e3b59342934b250410549a392ea082a4d0c43f0bfe1ce24ccc26121e216fc0a4499786821b2a408cecb06123a3a199c81110060cca2a9c24d0ed607547fa85532231265607f80309327155439d499181a62c124c7c2490466082406680d312590c5e2a681d5062d263624f89e0931713fc91386c105ed26160ea8984931311bc7d190830e1e029c02493db01be42044c2c54d0432134c9e34001800200340a5458b8b1616fc2de806b006120ce05194a8890b14ec314848482bb1d8c307923282a305440ae45dd819e0472136c83304d9176e2ee856d0bb5260e01b92f293031704ad54013802645d24bfc01319c5077600981dc898f004c263497d80262ed24bdc013190925e6009939c90d7004c435441f8026107a3a2c0130e8925de009907e92eb004c8e64973802656d24b8c0132b9525be00995d092db004cad4496b802646824b4c0132b21259e009950c92cb004ca6b4963802651c24b0c0132765257e00991f292bb004c93c4957802649aa4aac0132351253e009923e929b004c8d24947802641aa4a2c01321ad250e00990b49283004c8f8493f8026414249ec013222924ee009906c9273004c84e493580263fca498c0131ff124b60098ff69253004c7fd4031802600c22ccc0130b31249e1cf9066924b30c45c9491d8ce21484264491b802640ac30081dc922b0c3c45387a521651ece3b687b292130f0c7e2803d22c5240e6d689031ce9241e2d29052920b36b4481c2ad1cc52406a8b8d5291ff045c23f4331866211e247ec03d07ad23e62f586bd266123d66e18e87055a3c323ffc57f0ffd17461d185d091e714ec49848378b4a20da478c76f278923be13f923891db1c1ca79427d814e09f23fac1830fe910d631b843491bf076468848d783b2331a461c1d918f5158600982b902be448a02ac56100a9222e9c184e890b30e94a2547ff8b0e52822cac3d31b351546a8c8c5089e303fc956433188fe154422042158b4a185a015c15f04ba00ac46f88c112a100ae009833110b213c406b895100561ffc12f825d1e32057c2ca85830052164412d858b05b21dac4c4904920ea0a3c1cd8b6f12e6524c10a885f135e55544459517118623f2278c95104ba55c4015825f1e32057c2788988918700ac3b5895110b2097c12e8f1902be263449d839b04c625dc33f897e8fff1ffc12f825d00563c644a388c307063a52461c25d1d011ffe0af825d22ce0cc442c88c301ae1ffa461c8c304be09740158f1923c22612461c25f04ba00ac78c88c311ae057c12e91671319235e16c833091870cc416c89568fff09743ff91d11ba5222e6fb899c90bf03dc809414f8832053a198c8df0056217c3b4885902be096c12e833111de23c4147839b11e619fc47a82631cc50cc649b88590056217c3b49075296e237c0af825b04ba222c46182630662057c131825f04b625744a78561039a235cacc894105be399246bc15f01ce0edc011801b011a235c48048c382be039c1aa83b704be096c476895d129e25142b081cd199e24244a688c3120123b61cd88ed2b3224244b448ed8736057c147802304ba006c04688ed0cfe241c03a8d5291db057c0738355076e097c12d837f12e22e4c4828ccf0ac20734123807512de14240bb92029117216446f802300362e7c10a8223011a222c4a2839b12d1222e0af825f04b6098c445894112020b7c03a8d709117057c147839b1116241246fc25f04ba00ac78c898891af091c3c683831115230e2848177048e01d490144f1851e13c2445c15f04b6097413180751add216642c895090bf57e40af485990b2097c12e802b1e32057c147898890b3254412f825d00563c644c4885904ba) (ReplayFast.packedGroup 6 0x4d4465642158296135c6434149992208f40a48c8b0296321c26b8c710b420fb401f83db18fa208c44f8c6d19fa191c22d86170752186a0a4cc83042a08f40a58c8711ca135c0a484070f1e320463a8c9118e234442d2803f25a5085610a814911ca4e4c16b8c5e91cb0fb411e4149982a320c64e8c8b047a05241418ce70296321c26d84d7187e260c3c5882911ca31c264ec23d042a327417e814b190e08ec2b482310ace15ac3758c65139a155426d84d71922320c0dd8c71258a113c2348c79210630a211ecc95047a31b216bc05d264d08f6661865d042a327417e814b190e0c446328c3f025a337463885a7047a322c20d8c29040e520464181b70daa3054ac38c91104a1c849aa423d99ba31c41888c3f193a319410a8ded103e20ac16b8c5f0b7e0ce499390f3002a08f26f6c5a7193a319410a82fd0296321cac38c15008606dc6548207185200f41ed42d79906330c16b823d080e37b216bc01505ae37b66888c74847b330c66e8c71062230fc64e8c650f1e0bf40a58c871906374c65482070aae30a460a823d046231f408e810708ba281a6e9cc152b0e209443688290f16207c41580390476063c86093a700a23444608807718ea30a4082935905ad34a6390903e99bb0c446228c3e998732043c7c14b190e12ac26684cf0f1d32fe9a88cc2996b009c1524215842a31a264ecc6d060e0c141f68c9498a7005490c4c1180a2304403b4c458296136464345b7990213b45eb43ed8296321c26d8c3e842b0d541f68215192a0c3463643d99a2257bc86a4215a756052e2db814b191616841ec8443042a0f5260cc3092261085610a8c6910421ddc0a58c8b18324cb46414c19842a31a441288a70296322c0a48c950dae35bc6944c11820e31f24cec99d007e00e4608499d988a00dc60c43ed98d230fc1858c6c865b320496e8c3e82970f641ef8dd302960cb420383ec906305b490043ed87b2110c6418c7117ae30540cf827f24fd0cb60a58c74800f0cb400342d78ad215ac6f4414b9ba60f641ef82150a7208ec2b482310eb6159c16b9351069e0fb40de939f0042052c4188c45196a066c531832d2bb63272418c2d726a231941f68dd310620c0461f4831829615a41ec83df0a72159c1f6939f023e374c2218c3f0336207601f92fd10391fde0cd9108829715a41ec83df0a72159c1f6939f0042047c00c8215046208ec0de82d726a2374c2218cdd197e314c180803f029a0f5c0f5882918661ea40a5937b13390fb61f683d907be501a1f6c2d7267216349ba87f707b10b5e64182d70a720f641ef84e109be0fb410a8c5f04b616fc11d875b10620d3c3358599025a0fac206825b07b20f7c29c805d008600c42178474906314e41ec83df09c2137c1f68c5f08863fa48ad8c8118e2319460a93ad0072216c9b443ed87b20f7c1f68c831a2232021f6c53909be13841ec84431056207c1f68cdd07aa169469643ed9056207c418885b042a1d6c11d826106a23fa41f583d9088637b41f68cb5197a0f541eb85711ff937b6418885b275a32026f4c5bd0801374e10a8c689b7b13b468892b92525267611e823b046208dc4ce42d78b520b5a6cdd33519dd2fde021817087df035c8c942d78a7215fc2d583ee842b16dc16b821507b2110c29c83d307de196c64a85a707aa20944538bf70d190b5e10a83d9088614e41ef82d718e213549d08c3f023e4e540a6499987be31c210ac2150b6f31c41ef83d8842b0bf42db83d30a72085427483ef0ad215ac88f89989a534be464849998b0e10340db910f05a6461a10ac3d305ae16dc130825b07b2110c3ab87511332052426a86690b521bac61f85990d5e444440e85ef0e2e190c4118c91113e085216bc5690ad616dc88f82610a721d5c3a884df09c226640a485a90dd6444420681b7221e0b5c8c34cd38aee40fa233c1eb08cd323e9b18440984700fc66945b787b20f7c29c84750b6e0f641ef85390ad2159c2b5847f082a102c053805f1c21053601f814d21620f5a2dbc3d907be110c29c85690ace308c9cf811f187e31c401f881d10521ea42db82fd272a05322dbc3d907be16dc3758539184616a49a68c8e9a2313b482c4c2f98be324463a8c711852320464188e709da4bda611c3d907be14e423f83d90b6e0c7c37583df0a721d5c3a8847526ea1ce490b4385820e0e123c7c5670ad21e3c99a8c8097f314545874313a5a2003c18945b79b361d443ab85390e66308c2b48567192a317c6488c3f0b4630bc12a871f19fa16dc63c8d29078e1f1c4138d1118ea36f463884d31902374c64184ed17f136f61ec844307a934461ec85391a2116de64a8c910e3e30bc2d1853907b2110c9af8c630b6e31d4201847f07de16349ba45b7878a16dc8768c6c9b3704f41ec8539290935be32e865f17ab2f546404d2987b214e42db8c751a23100c23a4cfd8be617d463c935f18c5332e2b4856719724cd467f4cc18ad2159c66093351a4532ee3468577214130be32d865d26723202611cc95191614e43ae87570ea231f4399865919221c7c3238c0897ab4d44632499fa06a00fc97e499d9996308c0cb8c52933732e465d8483196d23be47793dc8a0f03a4314861122550fb665e84ed196d0f661f68c2f07b2366c5c143ed985e0f645c18539046e35c46b743d98ace15a41ec93351a210f663a887570a72)) (q (ReplayFast.packedGroup 6 0x542c34683b504861d8402a902917e9079610a85a7007e0f6c40f900d013e007420385690ace07940f3823d04ae17d413382e3046e30aa171cc7d0ad2159c66592c31336120c6cd4267842a169c01f83db104a229c40f9095105200742e681270786052432f87a502462ad4a85868d0f960ed43b0826900aa4dbc7f5423d83ca08542d3803f07b6209445388290f52207c84a8149029608f432f87a50246220c171868d04864812005c42100160fca11ecbd503cf08542d3803f07b6209445388290f52207c42a801d0b9a049c04f806d0292049432e90312a4244f448a8f2f2a16090c38e902883cb0074257823d03ca0cbc38e81e704cd0cbe10a85a7007e0f6c41288a7029235bc3464267813e101c63e821518c64d7c665883718e9079612a82150b4e00fc1ed8825114e20a43d4881f212a049c63e81490abe197c3d28123156a220c19782e30d1a090c1da826703ca46b4484930d102908f6257823c83cf08542d3803f07b620a43d4881f10aa209400e85cd024e027c0368149024a1974818913d1e5e542c48a81e7205108f610a85a7007e0f6c40f90950cf2027c00e840718fa0524330875b106e1dcc8ad832b27ca332c9af823d195d12be10a85a7007e0f6c411889f10521e4c40f90951056401c33c856b013e0074203813d18fa0f4c0a485690abe17d404a8775208e0ab49ec903f07661bfc32286490192031415c80e703ce079424f918b17ca484c3ad84e527ca46bc9a88c98803b085401f8c8b0f0e12bc411889f003a4d7c11b82150b4231f46318c2919220cb63239046803b31e43ae87510cb2085401f8c8b0f0e12bc411889f10421ddc41487a90b422fa409e83c30292052c643856910d2175442b8bd704aa324467e8617003a320c64a94d1099a0cb242bc85710d331f464586471921215e3ae875118fa196410a803f19161e1c25788290f52207c4158be907a6027c0a4856b189e120c62f83f3179200049cb84788477085463e845d08b608dc61c4127842a00fc11d812719161e8e2d083da824f08ec10a803f024e0f5a3d0c14b190e34bc2668d18824f31f42b584432aaa17ac093478798fa085422d8c90824f049c63e809f0ad215acab5808b0f0b34c44f04127842a31f422e8126847708ec3c286cd0f0d1e164108777042a1e146458be921b11e1611d87850f0f20a43d48215007e04f40a4814b190e3254266832d031e320c2b4956a8f0b08ec41487a9042a00fc0a4814b190e325426686eb1902320c9488c688ee7327c9af8c968477052410a8d6f2a161b3433c85690cc2320c640956b26a2063c11d475b981e085433c8825114e20a440f9095007e0524679866119de4d4465b865f0f4a01549b7950a8cc3085409e83d323d116de82783d4896b493c5ed4215933231c404f8405042a1d442b4875b0812322c37784b50b6e34546758d130cc2342c3abc6d50b3e13b40088bd28cc3239463845b7896a31c404f84090ea208543ad86ef191615ac2db86471a6e1b54a9f8bda8b6f12d4638809f08121d4410a875b0dde1d7432c8c8b080a15a42b594d3180e1b5467d8d37179a34249a79365267613b469244b598e2027c2048c8b17d21d743a88659080a08540a585670ad62f146978cf31a3234b468683c50cba191c5e68d0126be4d3c21c8cb1186617bc15692c711364c3a20ec37b0de5085610a8c7087db313c2418661105d027e0a58c8707da30fc26d83ed187e3054641809f0292052c6438c951ade1b6426c952718e10fb660a8c830296321c09e83ed083a13349a88c9d1929107660a809f1906067c1f68c71006e04f40a48c81065a049489e87870f4215c42db93ae87db305401b8c83013e067c0a488e519024a443d1878510d2215c9d3423b8f4a319211bc14b190e159c2b5934884630b4c873409f813e320a093cc330ace15ac22184452761027e60a8c6907da049c25a809f04760fb425a8231187e0664543409f824e052c643809f09ae325204fcc69024e0fb425a8a810a1208ec118890d0ace2a0c2b58a79121e1acc0a4814b190e1d5c11b899d192a30fc63884cd0d560c6c9d285b7065a2a24636839518ca442402887a10f461d8453683830b421dcc9ab8785039a1b7420e8c11013e232a540c3ed096a08c42b48a81033230fc11dc31f192908c611d82312a3912d60a4814b190e08ec2b48231172630c40dd84db1929049e63483ed0292052c643823b0ad208c40938b93186206ec26c8c6907da05240938b930daa322c2b48c31047608c40dd81650296321c267813d1832374c6384127896a059c09346d3881a16f42f6412798d212d418c813d1ade05240a58c8709b205b460c8c6518e231b409380392b0e43342d3881f104a1b54369909510aa229c17193ad2526312c27a8a22896b35bc656867909ca052461f8c81006e0664092832d0f421e9c42a88bb096a4cac2768c750806322a656c6790296321c2679351064d32766328c3f18e206643d24c5b8afe17b2622c2d521cd0fb61bd83ec9833052c6438c81099e30fa1f6c6cd07da1bac0a48c951ade306461f9527188a31c260cc149047608c409e81990376296a1f6c7510eb61bbc1f681990296321c2668c8b0292135c6388c8107da168489e48e58296132c64347a58b4e30623c3c14910ae1e1c3c587a510524a441ed85a518b51e3e8888352847b) (q (ReplayFast.packedGroup 6 0x343602493869a170a942c682fa8c7b0ae40af863d0c7234260ee94389a0f17fc11b4d018b1a1b2a374c6e30dd208da67fc027031933f6856823699f719bc7f64cf392f6199c38a4cef805624d434f4ce799ce33bc7cd86d91f2133be36b86db1f2933ae124820899d300f465b4ce79e863cfc36a8f3a99bb029428c829e99a3028c06d4ccb80561da44b4873492b3171c4ac4cc9833e065c72f4cc781465192662c6c903161e1c4ab469f8d3e330e3b38734998309ec4ba8931042931f64ba82188f0708d4117820c879f08140ff821480f300e40288078801b0664ac483cf105200343c589828adb31f4719407980f24fe43c1856d25dd32feafe84a6997b063410a4cb98b6632de2d0932e996306e40d88786995f06e4656c1b1042932ae19c92b0912701442da889299470c3c7654ca18f0e037a64fc975042932760968030993304640898214891f072437e848e992f0164a184c95926a1cca648c97b18bd322e4969042990f02bc10a4c8392f614ba3d3c03b0f4e1e449f34c818262063263ec30f1ded31e639287231fb131d672284dd1eb931ce93d92c898e324a42804c6d819e00c20f2c1dd03c931a605780ab0eb9319633782f698c714b462fc5ff0881221e74082ab1de9216e1c782a490773bd477887251d7d15e61c782a6879b25ec06543c7879a08da189c5a30be60f1c28a865d110e15e441d885b0625312e27681250cba4aec6884c41890640b2216c95d00621324067841f085a02ca61fc37d186530ee77881eb1b7530e66d88eb103d638aa156ce851b820ab47844c338ede1bca618c1db03ae00c24aac047035a06cc3c3895501ba07ec2b44c2f815e10fa615c95d023930a60bf8214857b18ac15e4c1f82a6058c2b04c19849e03d410a4811902238b260ac86b28b5165e172859698233c6c23c4c0f897248225fac4b90a9249ea5f4c1c90ec60eb429f923322fa45524aac02b0f0e011c4aa80dc97af15841684bd58586181a032c06500c208525e9c23521023f8c31b8496979b04e433a92fe870b00e422e83849793167c7ff4bc580b6020402c8566956f0e2410a4ab589362d1a540c5a7228526960fd8214933b010c441499b8eca0d7c2e9921d204a1b7239bc7090e6d2666056821493031afca1b496d849a49424a3c43d087617fc2994941842a25d444149398d92062ca0e920f006225740ed8214922b245448dc91b033e0664715491b9aae066c6a34915aa223592005c00b198d018e0058062921f002c8f646a380161a8a486c00b130124260058cd091cb002c4d248e38016246a465c00b2bbd220e0058ee490d3002c89f485780164c5a009c00b002521260059254906f002c60f480f8016203a416c00b18e5205600588488fef002c9dc47a1801625b23c3c00b29651dd600595dc8ee7002caea475f80164db23aec00b206d1d6e00593be8ea3002c9e7471d801642da337c00b0cdd1be600590008cc3002c92646498016251a322c00b24b5162600589408ad7002c8f745698016451a2b3c00b2081157e00588e2895f002c87844218016416a20dc00b21350cbe005893885c7002c81542e180164192133c00b204108fe005901e847b002c805423b8016406211bc00b0ebd0856005823e8197002caee80ca83cf010c62041e592e21bca0a5c04126f5052600581fb1dc9049e24a91ea813f002c2fe891a80ab167c34593370bb1007600590dd0c0e180c058825d009211bc83893db27de1884693927b03be092c80092488017052c643809f042a0f4c63e800b003a02d401e841b080e324461f8c75099e20dc8518c79185e207c9af918b200e20b4631401d9852085400e85a51921007610a801d1916002c3c383d5104a229c60c8c3f0292052c6438c8309b6325432e92a2803b027c203823718fa085400e805d0f0e31d463c83d50906207c80692c30222318a00ec09f080e317c63a823718fa08543c38c7907aa413c627400b842a015401f800b04760f5c40f9007046e4d7c255809f003a101c1e98c63185e324461493d90572462a005c21518fa002c22d84451a0d002e10a8055013e0074203803f02920f5c40f8829105621543d4800b1a0233a49488d11275a331464f82d71971002e04f801d080e049c63a821500aa00fc1eb881f10aa40344158c7d09da120c0058f2e824f085401f83d7103e4034415801d013e101c63e8cf30906313c9618ca32bea32c202ac055013e00742038215007e31f40a4814b190e049c11e85a52146207c415900d04ce07942668cef19fe120c62785f30016108465081e7001e456c65e83390f421fdc66441e584ce085401f8c7d047a428c40f8055024e342469281e5197d099e10a803f18fa08f48518823113e20a43c9881f200e169402a8127082e08dc1338ab71876025482382ad27b2190c37c80c484cf052c64384cd190108f602a814b190e34dc2668d2283cb048c63e8055013e00742038cfb090605244159095201a313c0058cab03ca0b82005c5770aea002a0f3c123013e00742038cef18fa05244159095189e0b8465081e58656456a093cc7d042a052c643845b088a08ec69b84cd19fd015663e821503ca049c222823b00aa332a0f2c6790cc1049e0f28cc100ab08542d3803f07b6209445388290f52207c84a801d0b9a049c04f806d029215a42b3865f0f4a048c2c48ab51106) (ReplayFast.packedGroup 6 0x42bc2574a05939628242848a04a46334d4913522396862b542e98b44a43f3a4471783051d711df6467877d254d487627283270272297c2644b2795362cbc1d28b26a43308b410443c78eda0f1a5e2c01f1789266e35b899a865b16741964bb5860e2ed23a2c02b0e891e8612487a0a3ff525c9ff44fd8b8a13f20aec53b02b9263e015898e8bbb03c42ee47ff8b1a1ffa175c70d05d53b363b28ecc981f1c3c607516d8cd64ea239bc76b0e6d1fe61ba87f8939b0c6c4e6445188e2114283bc49f22d9150e3399076830b06148ff43098612150a017c245005d1e361da878c8023167c00841cb84ae072a8afc76522bd2bb624c8aeca42749bc913520f8d925072906c3a52461482e141941292bf00ac4af4957a8fa255a904c495211548169a38369245d438e24e924f14f214245f24fb7802e438a70ed2830205305e60b8fb71c3a11747e65203a8aa07e27a7d20308b63d3a901cf51088a3d6a8d4c45b21d93d268d48f48a3e74ccc99a4f7580563dd28f8c32523df4a842724909815224221b7c36f231947b627284e90a9a13222b6c56d1d553c967928478a3d311e422091d18a9211fa8e6c3071d35472e1a7947d1261472629b84cb0a6922864508618a35346a422c845f1e9546ee2c2801f1f8146b62ae852309c925aea3e896aa3533d6c7a384651ead4696ab5945b0a060ffca0c4f499ec63d2422d8f5685d70bac1c948a5a616229482546f18eda1bc20a9c153037908765798b1515d62c4c10e8afca3430ba41c85197a7823b0a5b2cb7516c22dcc5af821d16c945fe5758b1507562a5a8bec6a7127945d62c686011f4a08da8b3c9290a053dd649e8f74a2c723b40f05161815a0a9a8aac4e10c8a4e7a48ec91d09d1148629084e498ef31dc11b4c1999ae093c0328c191f81453e72782faa28f01947e051458bce16628a1c0cd01a600c26c8c4491b2144fe5998263164144d60fd9182a263422c207512b87f225f20b4c707046d055e0ab81690061448e6b294031e0133b66768658a243356413f8e68a2373e246f584691edd44667518ec7050a356288acea31cd20a047634e4d8ea63932889c42b08e9058e0b181530061379e22d84631bcd441e32c862f0c62077287ec4f7081943c63b691fb0cb143b62d2957b0c353ece7d98d7ea1b33daca2a8031085e166286bd08b0825431e2578276a17b03c4079894ea16f333c8459260a16b16142c686cb05c142ce2a6843a9ff71db432a86e5078d336e11b877519b63fea652cca5199d42c620990a1a06e06ea702c6311c094276015820f0422010c4ba509b883e14c284bc233016624c22c9c02b0b260832847c0cd01a641b2840d5ed080141feaf68ee4a0ef0e3409a82faa0eb0e5c0eb8c65072541b64988031042a04d41a9506b8196137a833ccff042930be20f8c2ea0cb05b43a247ef81de1fba82dc32724a20bea4a6c0d7049653f48c1811d0eb625322eac5a1211e1752701d1832122380a829ca5104c6298a65ec56919794146587853d152d413e00f8400a087150454b4da7807e369a7b5c1851ed534be3628d2e9cd70a0473550418c6a558a739c7690cb21d54739503780ce060420047cd8b6a1f3498250318e9a4c72816c031205708f432284e4a0531614200502588de3e8a810cfc508ba57626a9cd5305563562449c28311250aa6abc8dc505523a2280fc6072a893c96220852708fd3c8e057841f08813b9677289669e433c947918f20a0330f7c962500b80920f7c0714d51822e354265fc3ff0061313e6278483197d3ff62fc8ffca00339e41558ea29cc7398c1558e689fff169438f957c9ffb027424192df189d3fee2ff87149ff324b4018823d03793fde30082a09feb53f4aa94ff3807249f403b4905aa96146c13f89052a913fa67368e951db636f47764fdb8cbe3bda41cc601046d129e24193011072129a7ecceab1f875604a824f9d9b620abc7514e1b8712386a47ac28511e93cc614f8cff101d39567ce8f731caa1e947984fbd9e3a363c1418f989f773c041428d649f6b547ca9982af0ff93e9e27d84e4923b24742724fa58b761b2a7d0c06b12e93e7e3b487349f371dcc33783269f1b1b0c88e4f7d847208bc0de4e1f9c3e2e427bcc6c306a53dd630285989ee302b41524f6b897a140279fc7110e1a26c279dc3df09c93c9e3a890789e2b2944a6f8b729e272bf437f8b149dcb011c0df4ecd8ec23022692c5a72a123c421ccc3990e1a3492749c5a90ee61aba743c7730eea1392419c04710650f361e682369d0b029c302494d81e225325f4c61117d1397e3ac874f0de53946906903a9c9f08dc69bc2e11a6d3936302886a90bb3a7c788885d1df531760ad803090bb317442e92929c8b1c341cc4e3f8ea638fa4bbc0cd12ed38fe30286c29c3f2a140a18ac09c37085470bc13118c938263c380e29c0b18bc0ee948e99ff007c67f4e0380c610026fec429202537ee70d86d71c3d37de3b7875e9beb019413a4ded8d8608da6eec7670ebd374e97294809b431a0475b4d9b895e09ea6b7c341046d35367558ea709063aa24c5d05d131534de386859898ef31dc36285989a6338d4a308f049a5f0ff42e54d2da6fe01ea178c2f10732349638885989a0316146804cc9999235340cd8da09a47377436a8de09a3349249ae46c38d8e1b0c2cc4d15a56e273a689c41f0a69)))) (q (q (ReplayFast.packedGroup 6 0x341caa487d524c60b4c4a68b2123222a7413181130476050c71e48058c161b842f1832f12221a740ee809f0ede341c2f785eb26b21f5652489ef00ea35d46c38d8105b6498c04e82b907be0a4c6bf87db104e4f22305c32f2632397c9368d57149201d49ac89ee84c32d2c5998a490b9a0984873817905a620144f787d500ea0a22285cb570d9a2d2c28593ad10da5524412860b0c1e498c1ea83df1f651a464b0885e865f4eac3b7832f0d22432461e86f70d7635a49c18e071b3609dc20888f5803e0b0c68687ab91ea146a348c69114b64e5434e832f033e1a445c881f517291a469ca832f06ae0d8c348869d14ca25245344691865e0d8c9ca85e912221eac3488973277e37723d5c9110bd21eac478c75511e219ac9dfc94527734d6416d4949875225223d5c9110cf2173417186fb1e7e1eaa9d9c2390dbd1eae5428a8914da1eac1d487630c221ca46b585df11b229443f082d3056e041c4e753958ede0cbc98c8e5f0ebe4e549d8ca5b275f0d745bd48f789aa40ba197d3ab275e1a7447b832f09de3ad2197c32f275f23dc52d86f50bd61dbc37993191cbe1d7c2e686b116f64ebca5b8aa526b227ec03a80bb1a7a337c07053af82ea2e445ca87630c220aec5af82d313f601d46c342bb8c56098c32582bb066d4eb6703941f2b5923de47b93abab7617ac35f8c55a3c635a247dca8521a62a2247bc8fb11ee31529d4c0511ccd315654290d30d3a2a2247dc8f70d9a1bd46ab8eb726b20b6c288886d104a561c752840307be49245068eaa91ef0cbc98c8e5f0dea17a46ab891b00564d643b7875f046e1af447b8970850f0a1c62a833691ef17bc03a8eb711f6284447b89fd275213642678ea51d5a169cac3865d09da207c75387cb1c0e09a473353a9a6ae3f7a5b0c53f14290996134826516c14e9e75393a59b7a3ab29d0d2631d694e7682c8e66865f246c197939b89ba1052197c02b1aae01d42f486e10bc64d6416d939b0d222514197539b942e434c50d53998ede1fc29cbc4cf27254e563b7875f26d94e4e8178e0709fe14042e3941ea70f1db46b490c9187a0b5486353839ad243243b78c3d05a6431a3d5c3a90c221eac853864ca6ff28dc1ac8c3d15e54dee43d8275211609dc0c495e0a6eb28dc1b38b12a6e71d7c51b835915e54db61b1835714c549b63b7875f26da2906936836306ae2902936ca2b06b22b42438c8711ac92bd657a835924d92bd657a861115f103d607a944ea6df04d41cb536d947e2b3c1ae8b24a6d33b0c1868f04a6cf04c417c5365a6b203849b1c76f19652b6ea0b8adaa6bf49ec82e8c12a6b3094c3b783be94cf12641b28a66a6af319482e812d09c54d5625089faa6a33afc71983051d292066aae8eb88f4f258424843af8f4e20641d7534f9b8a07a471c534d9b5a07a4712534989ca147c27453459e7e0e4a9a1c45d1ee54cb686e849498d7222c6354c41a8922672004c0091881438e23f84790a4a317a7c8cf03265a36fa6fcc1e91c6930b67c98f910c8e3e0a2a7cdf90a9e30b26ffd0e31a2930b66168fb908c637fa9a0c659214a52d24fad44313e94cfe604933b9436127c5f842038086080c0fe890ea67340ac4455337953a071c59c444b88963f1a997c49b17114cb61578ec2a6573be43318e98a6531bbc3ba89b0a64f3bd46dd82af1d7d3f6e7ed8e94a63b05b43a242a9aae20aa25e5c58521e61b7a5e1cbcb178614245385317a62e370a978ced9060e3a42408d2f110214c5ea898dc4a57b506c95e530f8c8e3afa986ce7b1b664f64764530b8c7e533a434c2b902be08f4018886908ee133c89c53058bca1252980c0c105694bf61fc92f9884e166290cc23324314b5627492d509c94bde0208fb701bd0bc60eb82f0a5e7038caf69554a4cb038c67f8e08941b283493252358d4a1f0289cd2352115084e27682129c7f1d6471f4ae58af644e2516cb9314aa2e4c572836114594bbea00835d1669450601f9140a5d704c401852e386ba2eb2697cd2f12694b7e12d833f128128c64858a30a5bb4a8c0ee4a5586d22952635c4e509d231ac28f9362a5b7532c098c1350262085296ac52309914b4e683843e94cf0d5c53352c789320d6457b4bd194ea2f442848bdea58717ec2ff841b15794af67678c1b1b754ae695c92bb96aa0d9c1b28a2aa5732e4c575836914b549be37a8e5f24dd05a63b581689a0f17ec6834d098bf618ec68452378a9248da458d4b511614ade4b08c509f8b2e44af289fa9f5b3eb47e252b1928a3082957c75f1b353f263ac885f1f914ab60978bf6a55704b4a7a49399272097c66752a38c0217f43744a5586be29524e2c76f1389383623184491c194a7e9358606941b2834a718a16a527345425094d29cb33e1470981e91cb122c645882369cbb52d421e843b0e1e1ba270cce1903d23972948c38925b60bea946c5850afa163460846c78d8e461a944c72503de56c293fcfb728b549f61929279a8be222a93bc6c70d921b0c2138400a4df101c628526ba49218826d3c03d1b4d49965038bc7093e2f62930c3df168149763a9874b0ddd494692892c8a4b7179460992c8a4b3125c92ac7590eaa19dc4b047a783d21e9a59fcb45148a142459f525198264d72927c841168149367b581f898b7161c62d523f923a106a5d9c49f17652636588898d161548e64b084969413) (q (ReplayFast.packedGroup 6 0x1a943e08d612632397c54b898d0e022c3c47a88fb8c221d8c4d647018a921c0247acb1519be31ba0cec071033a3072478c2532121201635e86958d4a30ca0cecb11033a041434a8b030c2612cc7ad4695833a24dc51b83df020a178c2f486951b06263416d876f092a109c0f24695881a04140388eab131a041c34a83fb123605bc0ad80312bda36c2132c69518a106769ac89e0813f05bc62e4071813e01c495c819d1d5d08a6524807513dd0676114809f00e207e495c819d05b2105413283df1d561cde5a089ef093a2d1a114c07104522922305c2d5035721ec87340718356182c39b807106ca296a038c0711d5d1cde0d58a3680e3067404f80710c160b5439b836514aa21ec4924737aad62bac43d85f68d07348c6f24071835606740388413100a28da038c1ab033a28dc2f082d90c86273c6ab8eab020e01c432a8db11d6a1a0c53980e108be1854758855915111a0e75589cf1aae041c6d88683080611bc2488d4d14f11a0e2218eb51d56273c6ab81071b62296c2068ea521462094410886d10fa212c25184810d0613ac286468388861004a0581e30aae3a8c75883a90a8d182e34181ab813e06ac24c88c9013e1efc0d5ceaf033a027c30581ab0e6e067420988059ad219f616a908a835706ac39b819d013e0b644f0956b082a09941ef8b0b160612747ac8d830daa066463a41ab8e6e20140ce82d9013e06ac6b489150cfa4e4a402c09f16251cde04f873709322014464c36715d5201639b809f0f7f126458947379d5e08a60ce809f0452182e24c956b15d617dc143c2d510f508a60ce82d9013e06ac114860b050e44dc4fd42878b9a0b640158d5700ea064c32b86550e6e25a411b86b10d9227f4143826305aa27da39bce931b42286a305c19d013e0b648808d5684530674755809f05b206ac0158aeb162627841328b0b093a2c0c11487690aaa25a439c422999c608a2132c02b23b618cc1fb84971ed6103407d83e5006108a616c89e111ae179c2e6802b07be10341fb8b0b01d208a43648e512076514c69a82f90e221c72114cb150ec20b64a1a8af3043a0ed40ba926917ea2324587822903921f6454b41abaad644dc68a419d835629240d58b53013e06ac95c8eaf033a027c0d592b903f22b646b4939316aa174c39b8d84833b06ac5a9809f03564ae475781ab1656027c0d581f925720994a9c8b55135e44ec5ab86811ed236248498199033a0f7ca088b4f129a1efc54e42658356027c5aa81f915b227bc03a82470f3e0b6cad98b468357099452d82651722027c1328b930356174c24c860b1ec235a46c2892527261cde0cc8e470cfb134c20a460b8356027c24c8eaf013e06ac13289250c1654e45c989fb00ea091c3cf82db2b662e22305c9af09322e5430595491b0e4e4c03a8199095612e44fd8e49171e133c5f48f63154a25344e342658356027c132867d09320d94545467d84ca2a1404f81ab04ca19f46ab8075142e54e460493a10d02469c89d8eb68cfb099404f8c0684cb027c0d5826506ca126454342659d5e099439b94b70cfa288a39bceaf04ca23ea341c09f150d09960d58d5700ea0994a5b95390d0508ee089823a8d07275c33ec3a71d4518261ef91ce84cb027c132913b27362452132c1ab0e6e14246818d571d6e4e8403980750d0619f434083df1d6a286c4e189bf17fe3a9430483db103e1f2c169887b21ce09947334737813e434c60541ab95d6027c9ba8eaf013e2bac9ba81ab15d628dc5888737296e2a5c0a191a71606184c0608e491ba6378a39bcb1115d62c541d486111e8106ae04f8aeb26ea06aa2fbc5f714760d6c51745f786ce4b1a130c4d1081906ae04f81ab2ad61dac130907b12324412130d56b0356316c2fb8261162117de81d8e5120aa0be2130c76b04c21d5439a426195e61dac75a86131606155439b93570bee2bf20d5d13b1622338c58a86111ed1027e04f8aeb013e2b6413081ab21e1098604f81ab0dea1a749bf809f162a434c58841ab813e2bac40281ab26d21a7404f8261035620149b486e10bd6178c47a947d11e2238c28548f18dc251f42f485eb11e123d657a8f02900b06ac75747d5814a1ef616394ae8357027c575876f0356027c3ea869d0f791f560d58261013e28dc0cf85eb162207d458a47bda632397c9b941ab83561a7404f85eb162228dc0d586e70dc209842f185e9162a18446c381991c92136c7b1893709aa07747af8d0719062fe47a841ab813e28dc04f8aeb0bd21dbc379809f0d7a24dc4b893191cbe1d7c130880519be2c0ca5b85eb0b9a2c445798b0d152e184c0d5864d0faa4e120d5c8ad1166200c3de94ad03562bf429c8736900b355c0ce8193013e1dbc37986bd162a17a449b897104c217ac58887630c223aac2f58b110bc617343ea8b0b2aaa263431483df05a6094c325840d15c622cc20092b5038a018a3eac5eb26b212cc581842722dd098656c809f813e09848fd90c91d5e35a49368c3d1c0e10443b79383270e366c47a82da84c3027c1308eaf10e217ac9ac82db0586142e2858f028c172e443088b948a173a0c1558ec2865f28fc03a89e484c3027c1308eae813f027c6b491e3187a027e04f832f04c32cac1b18a48813f2014305832f013e1a742f184eb0bd6142c5a9409f9666292459589510dc21dbc2f185eb04c21a740ee809f0bde) (ReplayFast.packedGroup 6 0x1032192cc5d0c090a1e0bc86550cae00ac03885e70bc20a1c0bc81cd17f20c9430085ff1a8646444de860b11ad26f632a82d9258a367c6ff840309210c960bc85e1039a2fe4038871d064a1b2416a827711ae180c19481792322073438e86c90bc22fe416a82770cae01c465985e7005605bc4e18b031b3e100c26c897920a228dc0cf8da30db22c4a46bc51b120a20c60cf8a36864b163416c956b1f4a34544188325068e2414a8d95490c06464496280bf089236e2418c2d91a2a55ac32a816d1062180c8c892c51b3e02fc20184d909a61244885852f1bfe481470948318a36067c4de86d9150d07360e681790caa195c01580710bce1784143c5990cde0c8a0e6c69f02f2195432b8bf905b201c42c2883105c208dc63a840d1992073414391f0839b2fe40bc807105b2195c32a869f0b1a20c417082370c0231d4206858519920ffc275870f0abe341c46b802b02b605b40b7803101c202844df844308ea1b7c10b8539099e0bec281817319be2bcc57e89e115c62c3c54b8b15076a07340174cdfaa923ecca8483d51d1a4b9c7564cc9999205b4a0590812401332619291f105ce247263ac3df19660382418c58d0afa161432a865705b201c43a98c5d1eea0294686840d109e31d427b883109c931d60528d0d0b1a01c4ab591751f661fd47a792c511161f049004c5d85b2029c418832897f705e4755954b05b2180c8c88fc3140e36c40838d5697f301c435281790bd61bd25fac2d5053d247e27f891f0a012fa636c86db1e1d0e1e1618386974308dc48686ca96e3007c010957700c52bd600f81e100c92956731827f1aa528ee6a98d6a8a1f0384a5182d3230903ae075850e945f1dbc9ac83bf27c60b6a4e1d54922420abc69c827f1b5927064b88c32937b371c4de8e8a935b492416d4077807201da490c5a10b4a3d9a14cc29905b524662d485ec85c717f430082e28e57378469e82831b91170e24884950b851c068008eb48d3f3e7475a4689846a0b4225fc13105f507d6169819da1161032071c0a501c505e60ce807102f212fc34481f5150a2a1c2e9835f14c6165c53689190e023c320fac369033e0d746038ba70b2e2eec34f81f48d1312fc0bc819d0d122a143958a868d13245403889210d561a22490c4bf1d6a469c9314689833a12fc75a8d6902f21cec9cb8688923352dc88c83a114451a7ea5b956922311a3e03a82470f3d12fe0bc84bf0b521a3c2f685bd0d3e1032380ca850c222a22347c4bf0d5601c228fc3e101aa013225fc179097e2a14543868f1512184428f86d91e21147e25f8a850d1e2a24308869f02f2316c0388f4b12422094436850d09d62464272832509d21c0499a851f1e9e29ca48cca85151218440b6891914451a3e25f9539296e41544e7873b144629b405d8555074203846d944bf8d1e05e40ce89ad00e20ca40ad816f0d1e1a7c0bc89af033a355c25f807300ea3ad4931941108863ad420683f707fe00c44df951b1f66428c410884b0952184499d80cf05524d7423c49bf83564e4c16184cf2a9626e60538474935b0da40cf8c0703eb07d460544bf881a534c3dc86112a92422c034911f109e1254aa584bf014e23d60238c5c8f73302c2848bfe8d3f05e40ce85ab222255241ef92628d1f06740bc8c5b00e21cec19485550ab2133c0ad868f06d2067ca9c8c0721a22f6c07086131a891a3e03883230e763ad4344902f20aa0bea344d4d30c263212306c0710e761364194417980e205e460e44bf9992499a0bcc0710d4a397c25f817915121b342f1860d00e21a94194460d8a2221b44128a850c220674038816d02b605bc5119549127e18346b58f112b0e3b5a306c40307be136424b8a7318ae15047e844bf80e207ce35293190d3d05e603886a51cbe4c640ce860d0d1223d40bc835d1bee2e920bcc3df18121a9472f81790ede1bcc74386bd0e0105e691a8ac1075a090c3528e5f263204f40ad816f097e14e42a48c01039207cc3dc87af10061dbc379875f0d7a2e945d08bfb02f206841318a1705a62dc225fc9b923560f7c26f840d08fe029c01883ff07f626fc64784bf13611a262f185e919de01c2306c0710bd2178c677860c8ae31a3c2b886888c1b183447ad26311ea4e82306c0710d4a271430649219b0e3da4ac38f4a8c1b01c43528e5f2632067449086110c1a0d746fb8ba88c1b01c40ce89210c2218341ef86a51cbe26b427287010ede1dd24d6c071246a27041ef85e30bd21a9436682fd02b605bc4d689bf0ede07924dfc58d0856180c264954b22ca137a4d6c3df081a110c23a84cf22723ecc1ea8825114e1a3c75b4921a46a1a9472f93191242067c1ae89ad1bee2aaa4d6c3df08861a9436682fd1b2a36942d383d5104a229c34783ad1b1d2546904911e924348d41ef85e30bd21a9436682fd12a224846c38f691e960664a938e490cb6197c32e85991e5a3d7c99a84cf222525461ef86a50d9a0bf46c38f691e96561c2d38825114e1a3c48cc3ad1e811c0644592ab0649067651b819d162655ac03887010d56246436c8361033e066c6a78af3205e133c39d4919833a2c4451b956b00e2246458186131d69246638089118d56264a380cb1116262c543088eb50db20d840cf8cc915e623dc6d2419d833a2c443808b030c2628dc47ac19f1ad51c060ce8a37033e01c49ac89e11622))) (q (ReplayFast.packedGroup 6 0x178c03c801d005601c435293191cbe37dc135876f03ca0e1456c8b41260e55221c2c58d0d4a397c2f485e3182228ba135c5e30bd21dbc3528e5f26b21caa0fac071081a381c35f8694839b00740e6807915b207e4038840d0b7a17b42d4826b272607d419484cf08fe153c5a041f5803a07e403c840d15b207341358e0700e240ec1a2939321160b242de85ed03ea182c0b684cf0ace26e4287426b803a085c0bc41cd839a007403c8ad903f22af4038840d2afe16f41fb8b410bda11fc8f4859b0b52023c1359393099e0ca2135d51b1f6636c41c28d56839b01e400e8b5315b207e40158071081a16f41ff83f70bda166c2d481cd04d6381c4428279287e1b248fe860b008e133c66287ed077a33f2305c5a9065201c2135c1f92a92085ca8d8fb3156a0f545a0881f10463adc7338e79200e227c262871f1d6211c475488cf04c62cca0e6c0a511ea0ca203cc5eb003a07e456c860b00f2007420681f907ee2b64321957f04d62d04a08919126ba19f40e64079803a07e456c80790c170b5443d817880f301c400e86570caa07e456c85e70bc201e432189bf039b55240e685f51cf109ae00e840d03f20fdc2f085e715b2195c321802b00e21a6c2cc85ef039a221426a84cd18ba3d245a041cdaa92546c8d48fb280f3190c015860b014a085c0e685991e3617bc03c8179a5de0c945254079aa923ecc7a790ec803b09ac0388c1d02f201c452a826b00e205e403c801d2a8a097403d86c108063bbc3c5826517f51e2e16d9249131907ce3a88598803b05e403d807904d61b040bc8071277207cc28586a50652136400e849507be31d203dc8711d5d01e60bc807114aa05e47c8807102f21b041358eaf1da2359403c844326c901e678193b90572142c43880390b4a39bc469805100f220a4082878b00f65724721891499df16ac8884adb8d860d424e9c0c1017e274a3e7cc4727d61f3c05f93f491df019c4948c8084d705e47c881790d8209ac5fa88ef082a54e41ef8adb1e0531d656d95551f9923be0bc807111de295628d850a91df1b0416d81791d5e2fd47818c7511de11bc24a8a5491df1b040bc8bf518ea110c4778d6498eb0384a5b8ada91df3b4478088ef1cdd2fe6129811c84d71b0413585ab28ea444420181791d5e21c45fc8c510d8205e47778bfb87be55525fcc17910e21b0416d924914ab2634777426b82f23e440bc8eaf04d604146b28ed11e063bbc22d81f510e252e4737483185a64df2135c6c100e205e475782fd1e0609ac28547f38c7e20c2135c2db05722af4808912f10e239bc6b28051014a3b4401c8eef081a12cc581898d214616f4093881f0bda11c43f985a91dfe09ac782857516091b060bc80710d82146c52a954497eb3eec7574a5594aa1b0416c877105aa32cca05952d0449295636089bf8cae0b6416a8cb3281646124ded185082520c608082d08d8326f436081791d5e21c441849bd8d820b643b88c748d8310540bc8eaf10e20b6432b86c118ea20c60bc954505aa181c5b683df16051eae1ef80e08d8310340bc80711d5e21c43608f910cae32cc2f0865505b20384a0587ab080257b406d9201003249f23d5c2d90cae17842f38655042e1cae659802b06520c8c1df8e43255619bc17d822b23661662360c5e10bce195c32a81790ee61b0460b954518222c0a360c2d90cae32cc4df8915146d18163958d3b050a09fc6e841ab89ca13a427b94cc82f306ac5fc807102f255ac6b486c10f56146e16183870b2e0a848dd829e82f306ac360860502f24e4c28d87ab09a62fd228dc2c310f60e1a0bcc1ab1ad201c430286c102f2146c1f1802b0ee20b5432c893d28d6526a3d5c7ab2a95146eaa588310a351b060bc86c10c09241626883288d830b6403883df1a1a0384051816d065205b426b93b48c0b06ac20a43479b3e4b120e6c02b0b1a1b0472782a4835707342d48bf902f201c432b86550ee606ac1a3860505520b0c9928387003e235e2cb829e8c0b1784ab589052a363c6c8c889bc868f07342d4817905b200ac32b86550ee606ac2f0859900e2181446b834718ea10321a3d11f211657b408084951a0e0d1c1a485670641235e70395db081a007c686460b8586235c1c34605839a16a40bc802b0cae19543b98bf9035617842cc956b00e25524305860514aa0b5446b4605aad645d4302460b97f206acab581792a9207342d482d90cae19543b985e10c164004ab595492a3601c40528f1b1a1a10347d9845b258a11d42ab940b0802125446bc597252d182eaa485a90056195c32a87730bc216648ba9000835705e430581ab039a16a40bc802b0cae19543b985e10b322fec5fc821711ae3c6c659919119be367c20184dd09ae0f944bc89c3146e41440cf819b1a95337e5818cc9864a2f6a48dc0a718bd06ae0bc82d50355143603a8a06835707340bc82d90cae13ac5fc81ab10f632cc070844307be26fc6648bf52a923ecc2d283d5104a21b448d850c99932fd41928915150d317623a84e109ee341a5fac91b146d26fe07084db13724802192c36906be298a143cdff2589073614381790cae0b6403881cd1966390c19441cd82f22fe40e68287064a0b540d5860510622c4c36c8d6c8c0b2954aa443258bc2179c32a8657005601c4191866f0b320c94052917505ca2fd2192c2d900e20c943888c751992) (q (ReplayFast.packedGroup 6 0x19260548998842719241098b9306be2c9259ec0d901a224b258fc78724012bd609687f682f305e49fd4435886a413a56ec0a7268100be1d981c7005d2b465798aeb06b228da55bc02b220d2a567b28f690e463d8a306c38b0c19277e8468b1f021d274e4e98a950176277a1e3c76d00560f1c3fb4ab59ede3dec2278f88907320e49084ab38c6657b253bc0ab087d29c681e83dc94cf08e484b4a31952e0eb458a490b921628c452c836514ed29566408ab692cf259c23c4a2f851e48322e5c7530b9528b60ac81fb00c600c24e5c245139d270e1d08bc0937f0eb41d18ab28bef17dc5338a2c8f0b1e14581460b8c162b524dcc6030162324463b4967a3a24d7248ac5a52702428a483d0e90bad23d634b86a70b3106ae27284f90355238e17d92a1217503763c380dc90e302ac081486986464b3419445f78bee28b240bc4bb09c9201639088168f173d3c7a58f451e8d1d7e0158e4f0ea63dd433783928e57008457a46c196861a3c59e469594ea18e64e5849f14e1183630087148b3712bc8a3407d89b2105200ec13105ed001e00e8b9f000d01ee8de8eae800f01f400e8251077e1d3c03d802b000e41fc245c2a915b101ee03e801d2172094483483bf21d607043a5839700f6001c00e81bf02ce2bac9238ae509ba40dc208407d800e2b6400e9069005601f400381bf0d3e059c31c8aea80fb18340df807d014a093c77243038ee2429213cc181244e578413d415184ba238a0a7cae316062c2c0a78b0e80f709e403d407d84ba011c052892d0acd01ee1818abd003a06fc003906900f616e4a3a859b0b56054408282d30c821034245807c8c932b74568835b159d01f60c7816715d601f431ccaf306b62c4a03ecd571d4a3d3c03e4151860601eca3a85ab003a09440e0817d20fa0b6c985840c80f70c0c00e906904a207040be95db00f6183416882db037e08f483e89af000e04740a880471dca1774af692f31bd210347778c5b02ce0bdc31c407b800e2b64181801d04a206fc0e0817d0c1a192408e82db20d2576c83e89af000e4c9c03d878a8c73134c7f4460d845e4542302cfa51a0d143e1ff806a8607195c872801c84f32e7c00e407b84f2253a003c01d04a241a40e0817d000e2fd4aed807a800f007412881c102fa001c3b7830323f643249578d6886070074003802b0ede09440e0817d20d206fc2f595db0bd20c0c025896709ba08e498c8e5f0de625c414d82db29fa19247424303803a09440e0817d20d2576c00385eb0056143c18194fd05b50c0e0df825103821dbc2f185e90605143e2f4801d04a207040be90692bb6178c2f5876f20fa06fc772830305b6143c2c681e48a1f029c348948c860705f411c81e5129e18e414dc29b05a1001e00e8251038205f483481bf2172001c0b381611656084c1818d6920c637d41ef84d905a6038475a8eb1168211ac6d84303803a41a40038251038205f411c95db00e20c0c2d5840307be51d424b951b077b2d4c55a8b40860700740df907d000e059c12890691656084c0e0817d2bb600ac4a780712a92023c11c8fb3060636c423488e7007a20a43c980c5020a181416d4303803a06fc83e825120d207040be802b129e576c11c80a70c0a0b6c2ee8f4f1681084e1b283571669001e003801d20d23152003c01d04a207040be817b047241f483481bf2172576c015860d05b2316c0038403009604740a8951b12ce4f6c26c85dd09ba059c26982f70a620c0c3608d5d1ac6357c1098d668607143c7334007abb6094416c954918b6063c34a816705ee270c16c83bd2a121b046a88d5b1ada355436c8303000d1b0613f8e771cca1b641818b928d2b3eccaa481052a36116c6ab93a9120d183600e8251038205f483495db037e08e403882db0c1a16aca3a82d10c92270c34f460d803a01c4128907d20d207040be95db037e0b6c0158239129e181613c840c8a1f4e9c74643bda1d644ea13cc5bd08024c2c24a80b105a101c61288771077d007600e807115b101e631f901702025692038c07100f22fd2038c07900e2307400e8ad9077a00740fc807915b235a49bd82d313de09e45a9841507be2d042508eaa84f309e403c801d17ea2b6213cc07900e2307400e8079234e2d0416c89ef15b207e43b882d519664dec0708605039b02f454e40798a1e4d6403c8eef003a143c2f581cd08060b6c924822996a62ad493041cd8452143c2f485e3039a00ac038840d00d2447c8458e0704f2125435f8c6f0ede165c9578d0719e61bca287c079003a143c757460b968a0da4522450f95b20ef6524838586d22d52114c01d00f201ec56c41cd839a01e411485bf26f60b542f68cef0b5201c400e840d07fe381ca1f939309f213dc9bd82c9059600ac25c832902de133c3f690ad046e0ef4662886904cb305c5a0422980f2007403d821715ba28aca008eae83eb0354636407980f20074038840303ea17ac56c92610d4a0f7c98c8e5f04ca546c114876f05a61d7c873422980e201e400e81f515b2100c2f5926107be09941148d6084cb00ac1928265156a2d4a192c2db249228320fac079080616ac00e802b03f22b641ef8b4103ea2af4677886b2a9213fc268860d24c507d6913865703e909ae2318db083eb0b6400e82d519664dec070951b2a92118c5aa83251b610736402807080f307340fa81cd0bd2) (ReplayFast.packedGroup 6 0x31da70ed53312020aaca8f45cb8e6a172c5924de9953a2d5c1d28b389b2b38fc1a98239030e31fc6f444c3a6921394015840d0372020c04490d91b2a3a1421384c30b31365670e80ca9b2336446ca4e5ba68637ca70ace151cb607a47c4517599062afa8b7c54d2105459e0b6919aa2c3009c25e91669317489c4c5420581c208146505159864e3dbc90e5151a5e23ae28a3c2371f4a1052856c02b006242b406d513789c20c7c26f4a7181c2011c5384947928e14c2890c55509d127d689089f4a25b073c106512184c62e6a88fc0e701de27aa501c9d70742280a273cfb309cd44663ba8ba0998b0e9c6624a93874e0e6c5494d81802a00848274433886641b2338cd810ce231da889c49d1711443604189b287630ec4ad64bb397662ee2885d43b1e9d410e8218b14957f301455c8ac50a762afa883d2312ad5419e15391610152419a50aca15140e14ec50d51018a822a92874cf491ea22e4a872cde9081943869998391046a032a60fc22f0472307c0de50d385023bca865c7650ec62b2a4b8ceab1ac20a1477941e592e21bdc2f181e4861b3ac4762830d1e1542f61fc9238a17702ac91c50b994ce069a856c975027526862c689a08627114c18945078ec6141a84bd2471945392e72b8e4a92df00ac4b74e0d815a4a425dac45f1c190bc601682f0865b118c19646c585562ed207fc0ff23cd18e63628638853703e414d42cf8bfa0b3a631c0af18c5424e29c88ea993b097c64e508f8a72153a660c25b198104fe1af813ea103092c8474fff848a4562726c7591c9930462fe91748b27092c2c949a18b0a3042247c53f091d052611581488a0f127c28347cb814e2682313c4651ffd189631286270f9541fe5ab8b4f0a7e2a7283ec7a709260bb407d507b8f7a3dba83ad04f1bf9416e4538570a09f0fec74243f196a60fc44f743b1846608e41d85017a816056c0c68b1e8527025494d90cb052540061d583a715bd3fa61ce8ad29faf25d41074fcb81762a9266ac01719a93f060b5815900613eee9c594809cb30bdc9b782f49be30eb46f843c1878239627d9c20d039e07542644fa1825a4ff46c382f2869f299c1a74f9d817a2b527bdd25f20b53dbe1c582369ed34c143f94d499ed22d020cfc19b033e3522573c1f91a752a465488acf07422b9a09ac2f705ea04d48704f6d81762ca24eac0bf13a90b3e167944e9ed327bc2508b529ecf3f847f38fa1041d328e7b38e3b194638b271dc30d061638ea7b3cea31ecb3adc1888e2a9ec302247afc08300613d467558ef7061a3afa7a7c40b082a017c8864c03958614f46014f4ba25a15c27a4cfcb29c21b6436d8fd68da71b4c20a4f4582620bca655d213244e32ac6524df79d86518c71a4c05a97630126eecddd2a3d18e61fe84fe821b043431c463b87f218ec2484da9804e04ec260843e97cf08d461784928b87381c2e14a13892a422c6fb4a0f92c2404a505ca0b0a12283c250849d17e5283e50e849b141d282e50584a1093a2f9a505ca130936282a584ce33007636ea1e0cda907812c065b7901295ff04bc6384af1a55649e245fcb0916022bfc5788afb117e2ba2796c13700613b962da85a123ed19c633884fe9d2f093484e4e8581f6125a73fd5ed0d09399620f85369bfb00c407d8dfc9ca33afc0f78dba9c9700ac97484c69b173a5c1838efc98b3392c0cc8d8a90f31ea400245658aca03a462c8878945b08045164c0597ba14f46024e4985e619cc1cb4e479e7e0e526d4c1ed03de36a271ed4dd09d125be4b78de4936f314c69989b69c4709343a24d4b9a960e74a724e178a2a30126ffce9d1d8e0c1c7874df9a3f24f726fbc493092203fca964de5846a08bc1044de1a0ba13926c2c33b067a361425b82149bbb355c1838d511cca0a0c74e4dd39ba23b1a4cbd393132d374676186d51d9501562da80549b93273c53c849f150927de13189f69b4b4cfc340924a932b12cc58146418c8208da07dc0fb1329368ea7e824f023a42f40dd4da1a3e641ca6c7c131105909ce01582111fce3f840b5927304e625023a1c7431d85348e69185029b133a7473282831aa919062578640876302cc494409981320ec26c3c6732455361610a838d26cd34be3aa8d2e941328247e04d839b66041c75f478f8d861e3a6c0c74d1a4519362e9864c938f271c5ca4d7f80ea28a2344c02b05d60e444a286889aeb1c244654d699fda0bdc0bd81ba9acf4ff470b81ba9ac734f47624d5d84ee37d42a184ae9aaf35b478782831ced35466b683071aa908861db822096fb2e1c55183a516f9353e71b83111e1d35366a682f528ee232a6a6c39720ea08d4a3b801c8e873be47418ee30e863a621d7ce331b7603260f483ae812f4a6c06480971cfd352e562839f15613516272905d102134f68e68f0a9a773b0c78283071d312aee56089d7093e2aea69acb95154a0e945bf4d238ea61d6463b4cfda492381c3f94cf38fe6381c80b4c7598ea2e0a662cec51c5a07ac6d94c6f9bf236fa5c0cc6f1d7d2a9e5538b97074a2e0265ad43918ca204263ad355172131be77b83111c6531b68ad8e07081529c61008ca08c3729c430d485b815a216a1c5c601071632d4416453792f614da62ec45b08923db2483c0510b6a241a62ac1cd13dd2fee50380bb15712fd636c86db1c452c9649a87349333018c10a80a90061)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150c6a642eb85d616620bec02b049e022c0dd817b231e42fc614817d080201249ed89b3019e029440b83790a7a2044595840329920b645c1888710e34cbc5c8481782fa093c04590bf231e30a40dd817b080200ac02489b3014a0de429e88111656104c7038e1d15d514f67248d6888630abc6e1442f85520e1c7da440181163fd21ccc61526010aee10a81311c1905f626e817d011606fa10cceb11ce23c1a0bec4d709ba093c04590bf037605ec0be821922f600ac8a1421989ae086426e808b217e0aec83783790b5a0e6215dc37904320f7c26b8abf09ba022c85f82d906fa44ec5728c192a6a0b84784421989ba022c85f83df09ae134434e86ab20460864045918f049e42fc61481bb02f645b40b992850cf20b64877842f057610045c88aa516562dfc30983a11f2d10067848401174a2ee416f8e9a8803184c5aa8ad916662d2c2008b38885f2e0c5ec8b0317b62e6c5e78baf08030b7c4cd42bb85b2300c82883cd05762b0429e8c0085770d543b285d308022aac54e86b50c260aec1698a9e880314f45a783a70c263b221e6caa50a7a2e3a1ccc37d0d5d0b865888b030c1e2c5209dc239027603ea10fc53f161d00be12189ca8017280c170802f00560f34885800b25561dc410f83730caa319210fc7710bce17841bf833d0caa05567278af480170b8488585e70bc20f34017802b0ee20ee432a800b02c206bc0db8373163e10340aa84df08fe153c10f8abf1ac6254210fc4b912f644620aac2e1001606dc206802f079a442c16a83b902c206bc58f837302aa059432a87710bce178401584cf043e157423c90750732348c1ff842f129d0e66200801f0882317c2c69146843f05840d78b1f0a92304c407821f02aa05940b0802b0a4e099c0318b6f10e1087e1548d9f1681002e170910b005e0f3416a865507721dc41bf8ca50016079c2b5914b09ce01640ea906a80170b5401783cd06fe3294170910b033a19541dc87710bce1784015840d043e137c71e800b0992304c1cc8401136e0754031421f85aa00bc1e6837f194a0b842188557040e4af410f4431881a0b5401783cd06fe3294170910b0caa1dc42f385e10056335462995f708020e642ae84791386181c0fc88168733304c4bd8399086237b240bcd3b0f63142c59544e78406452a261c8471ac611648a842e180560b843b489fc879b17ac98f419da3160672170c4e509d200ac16a8771077228bc170837d06e60f3486d88170972445c0c09285127a020c04486590062101c4848787244a388c72684c30ab90f360158ced0bc219547438fa50b321c741e68d070e1e463c3d8840727a10b860178a2f0ee20b54273931b06fe483c36482e11955139e3b88ced0bd6139a517c5e70b5d139e017837f07721dc427284e919da19547438a2f10222494273855723da4bb492f4a2fa66a1e3483944e78ee200ac0178ced0caa3a1c2f385e107720b5427284e9145e103427387b10992157497e938b08f128be6fb90f921ee222c60b8f911651280e3b4802b13fb1cd44b4c9692b25270e8c886070551221e4438ebe92a33b145518b29075a2e1a273c37f0056139c4bd878d046e37b41a1880f1c7e10ac07082a918ee2d023d8c0cb28821322273c54d28da139a3c6d061067a304a1d7c6571a0d0e664a88d95092a324a10fd2c502df3e445a0402f80561dc41b683790f6200bc0b6824d09d2139440b816f0bc2179c32a83271ef64a840ff8e4f0d4643f20d1c6b5043d05be3b8802b0816196431794252ae900be3d8877106f20db416a802b034617842f390e707722c941d7813d063205bc3c690f701c2390c9008b1f19a21034a0880a702e60e64afd84750a7237c44fe8a3b005e288c5448a6d14a20914517402f80ea00ba4dfc9bf13862b2a4feca031cd227de4fe89f713c1280e4eb83ad140537c66f889ee8f1b0ebc0b7815b0056068c2f385e10ee20de43d88b250caa1e3423f90752322133c4dc82a913de39142038fb718e13916015816f02b641d44dc8319164a10341ff809f085e02bc2cc8e451be32b645248075134337a46ac478d82de00ac2f3878d12f22afc2ae854f16822fec55c8df117b91e360b787710bce19542f083ff013e10dc89b854f001612e427b8599157e1c7430082ad168110de267855d12f610da1d7c02b0346179c2f0877106f21ec4592865506da0dec16a84e909ca205c25c85990aba0ebc87b840d064e13dc72788e2875f110c27282fd2322268421385ff064e0aa416e92a107020e5c0e289ef075e2a741228a4903b253ac5aa878d16650ebe1d78ebe835744fc56c41a38f620de43b89593082a102c0d1910b0cb23e7c7db90f70c5e47a40d547b18ee233b43d8816d0f82093427484e50caa153400580cb23da4bb46f247b18ee233b41bc836d06f60b541dc86551cb6405c3d8834783f20aa43038479068d1ec61bc836d06f61dc41dc802b19da17842f386551cb6405c0b7815b0632305c78287b11d8647448c8907526ba3a6478186c51d05396e3b8836d06f63a1c7d2915899db1054205805f19d9379e77a84651d9d1ec601582d506da0ee43d890b51c9e1d4c9f047b196820aa46089066805f2bf458a8a97005e2b8a0d4c24700ea0a2c3d881a89a7f379c72d4c7795b229244f7807518aa37a469f4bb187420eb45d84221848e088221bce65086e) (ReplayFast.packedGroup 6 0x83a216c16f05fa013c05686eb0056046c2048115010e02048158d45293225020b7c0ad02de0dec9ac416fa2b603140168115022e0b64169890316524a7c9938493102d02b62048117257a00b408b816f005a045c5a082a905b202044d78087009e00b49628f6b0062489c5818bd905a60d3408d8115051a02b410a817317b62d9c5cd862b2a750d36016804f0812045408b80c5095a0d3430584fb253e124c993842d160513ee549810516062d043a08d4307aa2084425842d09021292216c04f05b210b2256c5a9005a03140158115022e013c16c834d18b648e45818b41264e10b65ed836918ad0ec61de8eee870b045c04389b11a0e0ec21a6c35526b10326a3e834d0cd61662062c11708124af2016c409022e11e438c8385005a0324062842d0bc612b427d452b92e6330a27dc04f0812046c08a84e515e240ac29587f9197912b60ee86e10dce341a216c02d0e32031404080c9010e4d741c28443009e102408d8115022e0b6462d8abd2596110410a808f004e06342168609111644ec1b682a9188207e47688d0b15b2369c1eb8369103e3be476e8b4d1692256c2568b50819316440148440818b00ac06295ad00b6021c2f485e321b10316913915b005a1c649ae8677070a110c02784090236045408b82d9157a021c9658441042a023c3f784cd09f6448416989c32ace2a4c43583bb06fe336c17e8381018a3b2471c80c91b89031608280c511fe3ae40648e2e91ff06ac6e540c59b4e0f5440f8829200e1e4c14a80c51b5d21ae613832916550a562fa82948fdf0b6455e89af070a102427f886b0b52139238cc5490cef102447f438585a619dc2048117070a0c7c16c8043022a19dc08b804f081200b4169838506f6020455e836d06320eec015918b023608f423f8479099e181c79182a9197a0e4427f86b10ea61cd4a768b55168e06ac5ab8b211bd23b3478e8f1f0e321fba1c2c04f26b211fc23c84cf0c0e247c1548c4115b20e146854e71a72646c427f4c41aa9625960fc8eae8cef013c204811b022a045c620402d822a0b64924849727a6462c2dc8637010e020433b89650b5251d4016802b006100b601681dc92cb0454043811b0102102416c926f135e40b233bc1150236020404389650eaa1d6402782d9188600ac8368031047a1914193867713620dfa613c04f05fa328c7ef8ca90aae4a024bfc047009e035c0b847c78bd225fa10fca97162a2c3425c821e84d3198c61382690f8d396e02c8102827708d409d4341868209da631c28328b911f686e847c8c830cfc1a0821518c6190272ac3e500991f3e78e87cf1ee508ee027823a9ca7156c39d4e4fa0f64112724c4b9157d3916238885e9c7f00ac7e04e198c020a8a6f7cfe721be203a6d5ce3f06a507ae0f58dab1c3107ae7298def03d63e3a6bac76728f235d46614e3da03e2db2386cf45003a074c3868b7d072d388e66e81d3252d3836239873a9be302948f54ded81ae3752692c3ff1a493756125808a8b831704a874da3809e0b641de83f703f13656033818c9adf191c4494d51867200726a6d219101e486433040858676021410a477d8a2a114c3be4d2592525312691c0f301ee40a46934d0b809e2922306c66f0c1a08da336d35d072117169a485e489ef13dc2e2866d0d95172ea3c85ca99db0dcc13b415382f6054a363c34b0d8e4472655cf7105a13296a278ff1101d31de78086471e0530a675e84491d913066991942f050650146ab4c078bc6541c20d4c03805616bc5924baf80a201da5b2d52b1d9d12dea9f8c06815f02bc5b284b68af302b425b86010af12e969968cfc8fc71f8c15a4b7da6fa33742c6801c952734947d84a9195222a4c7f48a8e8c83341c3204b79855e35625b2c52d087d0e2605681310712342a54dd05522c5263e6a183c117022a6a127c2cb1add0216056838926424d9a03fc13116f1013e4c7808500fe013c0b0824f022e1d124c7c98f009d022e6f2811c809f022c08b804e954f2ae44fed4c71581013e834804e923b0dcc8c6874d077d013e0458117009d187e6a88d5885d70e247a242bba02a0baa0bec5a30c3e40f481a404f800e00ac045817d049e063c16c8105022610542068e070b7a41e448e8167035e059411f87871c12253c221804f09e20df416982bb157a4df45d789fd154e3fcc51d8b2a954f3a4476c8ed70d8a39f24fed1511fe6354248ec08b0226093c0be841505b210342de90792056381c015818f250a06ec85f84e909ca24745d2837906fa0b4c1dd89fd1a8a2af428c87352552300c5488aa716fa47fc7908b6504c62dea601d2631ca92ebe75c8ff31ab12e9606780d512592e1e5c19101172901de03b803925b12de600e947718c92d2e6ea8ec68117022c5a54b5d9a862caa481cb2915d22d745bc826312052d2e0158da2955716f47014aa3803e40a2517c74d0ea64d848e047798b4e1de24fec1bb02fe1ffc6b449cb8dd648fa295c0af0a56323a4dbc92d129e06f20bec08b02f926ce015894e82fb001c4d98117136602140be807f049e05843a249b382fa263e0b0824f131e06ea4cdc9511e1a168c78749518b3e16747884871a3464b8215dc24f05b20dcc16983bb0575205e4388b8282fb05f40db802b02ca0f7c6d181af049e3822297cbdb22be2f1a1e6c3cd1705100693d90dd054a1c3c29742bb8576)) (q (ReplayFast.packedGroup 6 0x10a45f789b516e5255e1c08b5916ee30345d583a124e20a3c3fa88130fc21fac1cc91b717be10a45f942bd85b20af45768b1706ba26fa15ec7bf057a0d7458942bd86aa54e4158804f05a602040168aa1057a09d40bc8af70c220eb47cc82811e3910a664984288feb009c3fa81831a3a255c3a68a08885300c46fe842914ce30824dfcbbf0b2e2eaa158c2b1162612641ae89be95432f042cb8bac937f2e9c15ec59717750ac6589811702360204043802b09320ac48328a9c85630d5424c953900560b4c08b811b20ca0ac2113c62b0c22089a158c381009e0b645638aa1137e4c4c865828f0dfe18442ef828105621f9c15e4cb1810e020408b811b20c932ae37f8765251622a4468864b0dae1ca2621c599128a0a6a004cee31dba36fc77780091e0530ce69f911a895f33fc32443418ea61d342578340984f1d3419e8c6498471c8c3928f10980f106483b900f22bd1fc63b783750fe12fa603882da96c7098c5b14b51a19247ec9574a71847229c46508041231d2d360138017052e2f5a594d05b10492aae0f48a9c84630ce4118499f86aa001a002c1ed00090c3e187899e95370ee410a49c980ba096c0209391022e4ddc0d881b912fe42b47968214847708ec7dd49c586da37d24d7c6551d09268e0838d6e930b0664611497f99623eda095c04f05fa04ac408456998a6016400a8149040215a22ebc59d0bae468c8234973836a06bc58f495f80ca576a4adc24b010e02043a24941a8b624568b08cbe92071d344e4452b805614aa0f9c7310e5e1dcc0f948ff88b624522c5c235039e162a00cc02b0032008497689a291d7084497682f89107083c0e88e3e90d700ac7b3483787be18cc1fb840b092251542f385e125f120561b9825100391fbeaa281ea8f432fa4681474183de2a7239fc04f0036220a38cc67f1ef517ee02185fb01191a8e11a81d3195519de2a08b568bf706b43d045919b0a00720f5c21103d62a722bcc6470c3515ae82e927b2459002e16c800a885b08cc126842d041211de08b86a2885b016c11c8233049a20dc033856a825345c4094412b830a220a094c04f0036257c0b8812f05a632a40948cd502564114129888301ee314c16c811505c6137415483bd108e2caa0c2c01b005605644ae806704a6013c216801f03a23f5c4a0883709b2136c2ab83750676061496281f91b3e02c415441859f220612216c1590056006c1298031010230aa0c2cd3b1655019e0b6842d022e00ac129818500ce42720c2c42d05a6094c2b4805b00be074cad68184885b006c015815904a610b40668c2a885b006c015815912ba094c494913504290616027920f06fd04a60c290b706fd015600d82d315b2015411a80f101e6044c64e904505510156094801b00aa2bac01582d304a6013c16c823d110610b44af9143019a28b44bf8149022e37c48278413160615443aa8c43266640cc4c284c2885b006c094805515d6013c129823d110600ac16982d912be450c0668a2d12fe052408b840d2aaa1d6c26e8847030e1c32094c16d0056006c0ad895d025211dc66683f70e7e1d642fd949328b6495c2149071085a2b6223bc01b02da056c09480550056257418f825305b22b6423b81170e7613ecaaa82e114623e2227dd1950bba32fa23bcad90056094c08e802d0102027c39d842d07be210426f847709f2321a216ca9705b22c0c06082e1146237ca094c37b009e55ac169831906da2b647c8850b07763374a3d937d1a0215e202ac12902da01521c2cb110eca2c4a02ac12902b6015418f842d152e0e1457e81db15b228c4256c76b153510b6094805506322a5c1c28afd21de28c456c438587422b621a6c2d916210156094831f06f60bf4082834d09b2133c9c98385005a3b047658e691d8e19746e88054870b35647658e691d72014496b434d809e55ac76142e3a1ca1052094c02b0036094c027806702520dd41a682070226220a094c12903fb081c11d412984a6013c169802b00ce006c0fe8171110632a4094812b194a122a0fec01b04a6013c0ac81fd12ba32f41714067809e006c2678253205e0dfc3b792070d7a339410d817112ba019c26d9143023a00b4377434d809e55ac1a6434f901e0e3c2bc85fd27c10d367c88ad885c7094c0158c2a82df094c615401b82de006c1718ad88627386411b42e3802e011c025804305c6105200dc043008e0b4c00b816f2116006c7da82e385a6094c16c8aab07ee0aa415180b381662af2072d0e308f2039411b401b82de010c023825300362aac021804b0829031602781f88037006c00b8015009e0b8c35e86c901890b8e021804702de0fdca7e85030096011c00b84b9099e11fc21d88eb168105be021804b0819031604f837e81670a8c3008c06815b16d4189402d880e03140568375015a031435f8c33005a00ac08a80ad069a02cc75585e905b21a4c3529239102d02ce040802b010e031408d8115015a205401885e30d7e045c17e816f0dce07741718d07217202cc1a7918b0596076c9dd416f815a4e64062c02d018a00ac08d80ad069a013c2048115022e05bc2168385010e0204256902b197a00c40ed9096895b178c0ee82e32a962d021c2c0ad095a1a4c05686e70d7a00ac4d882e3070912b605689c5085b05bc17e80ad0236045408b804f0dd610b410d95ad131608cc408899d099e) (q (ReplayFast.packedGroup 6 0x24221832d068a38f45b6860707620dfc135943907490ec6221804f0056046c08a83b1092e18dc5f38755292608541cb842d086737a4761434580220db42ef8081080a002419683450886045c01582d3023604540438e3d16da16441d2875908660ec22efc117023604542e5c1850e7d164608b801105a600241968b6d0c0e02042028345088600ac1dd802d12b61fbc26b855d07c6172a1d8c2d907610e9616c849707610d161dd811705a6046c08a82d92a524a3c24b864116d90cb600882d301020cb41b68275068a013c008832d06f600242218117080a00ac1dd811b022a0204043802d05b20aa490181f907c648e41de8dbb20ca3afc1d285df15390d160278011065a0db40048443022e10141dd82d3023604540408087005a0b6430382b1299216441d28345077a2a7475f8dbb0bbf07bc7784345809e045408d811700220b4c0438081065a0db41588591080a181ca64800908860eec01682d9264e0e941a2459180ce35321d2c4d700560f8c4bc85cb0ab90d1674b8bb513fa030470784471c410cb60048443009e004408b840505a6046c08a808705b20cb41ba9227018a24941a2812b09ba135c4ad8cc50552181ca648aa7264d0d1604282a8865b0024221804f0022045c20283bb05a6046c08a8081010e00b416c837f068a0ac41359439092e0af4095881716b909ae02780870102045408d801105a6045c01683bb080a0024221837f068a0ac401582d90b5a137426b895b0d260aa491c83bd01630f0454e4009809e004420283bb005a09ac004832d06fe02c41a2c6bd271a086a058c04f00220b4c0408405010e002419681170236045415880b0865b0dd491390188013045c202802d1d863bbc7808dbf05b204147818c771f224a245a1800908da3bfa135c405005a493c08b8f9100220dec202832d04d60b4c040836d04ea04141d283451cd23aec75e8ebf189e10a63238ec8874b00441bd8405065a09ac169808106da09d408b81051b7636b46db8db9189e191c6e24345809e00441bd901909d61014196826b05a602041b68275020a0abc76f8ef51dd239d482c8483105e2134252432d822e10140168dc31d8e493c1578f0c857b19bc2c842b180563cc42578c3114aa4112135c11705a60b6430382a907be488a058c2a924c100460ec8eb5068a101413582b103b2045c08d81150102021c0168e8d1b62004475581051d4e02c47598647074a0cb2058ce67020a3acc7578e79057a097405880310c8a4e92008c46308d63d647aa8f4d1eae135c7ae801109963d4a1d2c8a310a212a21a2c1d9022e36c40ec802d068a0e1e75a8eb30c8e3aaa1a2c02d03b23a94490810520423aaa135c1d9022e046c08a8081010e00b4082825f04d610141a283872a960e9404792ea874b55fc8fa8eab1b623eb4752434583b209ac202811708f255fc1a281170d3d0d160168eb5068a3aaa135c1d9022e046c08a8081010e09ac1c38fd904d607640408087005a3acc755811502360e1c08b810505790e1e12f80b125d50d266518b9284d7076408b83491d6a09ac755434983b23aac0ec81172a9600b475a8841068b0b645a186471d650ac608d808105620b0c28d93150c920e1c1df9187068a0d243a5858527c23092158c2b1009e045c040811b03b20454043802d0852552c1d284430bbe101492745df88f2177c81d89648bbf096c09883450ac7321c01843a5822e0764aa583a5094f55fc5a043a5809e045c0ec954b08520ac40409529022a0b642028497244e0e92214c08127110e960fc83bd1ea90e6613d8587097d0af675a8db11d4e3aa432384a685630204016876f16a10766158802d06aa076460e8c3d057a4ebc016835503b2013c60e8a5b057b013c0ec802d187a4db4158c02d06aa07640278c1d187a2b420ecc355023643ac0ec804f150e013c0ec8a89009e0764524804f057a0d7c0ec8a63057a0ac41d683a30732013c08d8355077e1d2c1b2802b022a0204043802d074a30c41cb8597072a21244929582874b013c01581d9022e0b4c08d8081010e00b41d2906514410ac615e802b03b20b4c1aa811b022a0204043802d08520e9465882b088530efc3a58c31072e0e54424911487330b4c1aa887a85630d7c027802b022e0b4c1aa811b022a020404382d90562294c5128a6f14ca0a3c93889b50fea204c53d87e108520e6453a42b1809e174c536802d11be013c16982b114a10e961b2804f05b24ae45268a5d14ae174c46f82b0857b07640278a36856318443b2862b07461bfc65586d10bbd0766158836906c2076415e8afd0b2e2bca0ecc3552a720e94158836706d2013c08b82d30236020404382d9162a1bfc3b086b30ac64ae45768ae10c2218ac8bb85df03b223122b1c76106d21efc4898563153923163688caa8f7f045c08d8081010e4c72359c8c507464ae48328a8e8ac70b4c08b811b0102021c16c8a9716222b8c7eb8539044d0e96158836906aa54e42b183a1074a2b7a2b1c2d905620d54a9c82d30ac621ec1b0836915e5158e1b48b1506d22b641b48b1106d218445718b0d0c56158c3598caa857b0ac41b488c885631efc58983552a72302c16c80870102045408d811706aa0b4c15882bd2a7200ac1ae895716aa0d74015824306aa2e9c50483810fea26fa504c6110ec6078c917822711ba03045b449bf8702) (ReplayFast.packedGroup 6 0x282609191408ef31de49eb49fd8e4639824a6ccc719320812346c5a30d1a44cc47348dfa1ba181c6098d189143179460990dc8fdb1c842d185f5098a226c27dd007212a197c67b448b8b462284346434d88da496a15ace631ce9056619f8df4829f122c0a7834d02b20a34169802b16162b645718b150c2200244a68a31138602d415a448b829e0b6446f414f85a6056414682d90fda152c2aa9555029d056616c815911be27f43f6415989162b64585811702260154129815909f526fe73e82ab1d71237e17095551de9056616982530776122c08982d906f60dd403f88df0dd6056457544fb8a1628ec015804f05b226fcab583df11be035436984fb0b5240aa4fec48b15b22c2c08b8a3b00aa15544df850a8fdb00ac1dd82d3009e1cec3f68739186a1a9c34e837f0e0a3fdc56c91070a1526fe02782d92aaa2c0c71989bf033228e2495cafb2ab224aa4dfc49b23c126e68459185081d1f9e71980371ac11cfe015855d0b021a7466145cb9a722de46b5451984a6172a0acc2531022056439f42b5a36e1f9c15a439b85520ef20c2c9311931056617e802d00560b4c12982d906ea1bac4df801b02b206144ae80d7019a081c0fd88411372211c39d8d630a32498c76486eb081a134c6c5839b0b1a51b421f8c231c2e3ba21cdc6eb1b1617a437289b124720ebc1de89471dd20e6c1d48515176d26fe17e88111baa26e6089870c858305d413180e700ea365c3cc879510061f9419b8747058126961ae8263051117662d985d8933324d439c43bd877a0b6439b49978246197c9a5495792ae11247794977824a0c44813903892af255c7df496583320f424adc7210ae1255e2248ee6805300a462140818bfa0202496c5a5291120561bc8814906f00ac41b491d84a224723fac0230fe90e2e3a5838a922700248ca4149846a052246fc009234d232670c9198918b1d64613406180c231820ebc1d72341177600485dc90f708044d2486185fa32d2139d4ef04e50c262d3830890a30bf46a2484d84ba26e2424c25f20f921060238a2c8b8f171c4cb461b8b4a186a417c25d1331204e12589768feb005482747ef80563f5a3dfc02b1c8d0e2e3aa838a8f0700ac59246ff80564d1203bc5a52a4a01da374c59908563dd2371c64905451b469b886dc8d7b274c54e8f9d13b51ace21f90bb0871190622d8459088a3f1a113c763044d177e2698c708b231a842f486f488f714e423d8abe8ac700cc06d8fdc8a77155c3c1451d97260d7c5bd43af875e4b0a22ac41b000d10f60208c36850b0a14acf4437a1ee001a216c7250795108626e94da86c3108451e8af906c22c6a210c42125c62a32210c36906be29a21d8c043001202345e2804300123edc87c910f09b60ff48da83b105490ff665987d90e9e2f5c16d43b1a96e4d8ca779216874b0aa45a04347952a3d0c79e871f1e810d1601e8c4883b309240de81bf03b21472196d2111ee20822158c249005633ac92f8f61217d0a6e1be826a839f0924015820d042242fc05181cf00823d7a135c26b0492477c027802b037a06fc8fd86f52192022449682db0ede1bdc21086bb05360772135c04f0056092413586eb037a06fc044892d0bc6477ca0f85e905b61a4c621426b84d60ac42f185e90492477c8ad832d009e00ac124808301123fe461f86b918860b6a196c02b0112020c4ba824919590ac61be8f7c84d70df40df41d9809e00ac0208b3d27dd04ae58a853b1605046e05482cf1c32106a08ac491059e124a043ce6b1d490206163956680cf169c3464011a9263e6a004c0090022013c1dd811705a6046c08a8081010e00b416c840b2116019c1b683751272177c1a38f91182e2d0423c85c1057a465c5954067809e045c00881d9005a021c0408009081604ac135837b03f20ff4033895b153a0b4c84581ab0689019e027837b03f20b4c845802b07760b64033831f0632027c2d78c03011e0ac4221854f1b3e170421b42b18b5e00ac5a084790c0e0aec5a084790c0e47d416c8b53262e0ac475f8ef51dee3a043628e94856304147d681ab1bd23c5a135c1d9025600b4004802b022e02040828c17065a04ac0ec82b1074a013c00882d3005a0024205908b00560eec08b811b022a020404382d912b62a746e6826b0b820c9c098882d186232f21d2c01105a6045c01680090816422c18f895b153a06ac6e642b1822e0764008812b05620c7c761895b18de2a72158c009022e076460b812b005a2d0423c802b01020414158832d813e3bbc8fa8ed1011e3eb46df42b1805a0024205802b02360454040808709ca40ac27c856283b3013c008812b06f600b4004840b022e0b4c0ec811b022a020404382d9264e0aa41468607056211e46cf83f716ce2c0c5ec8bdb18ae18ac4308b9a8257013c00882d3005a0024205802b0776045c08d81150102021c1bf812b0552181c1588fc907fa4b74377412b809e045408d8117002200b41bf83bb010e0cb4a1c82bd02562caa196c1170022177c4ad8a9d05a600b4004840b21160cb41358345a69a39a2196c011009e0dfc371811b022a4b6c16c85df05a600b4004840b00560eec04080870c0e341c2e086e90ee60cb41fe83f91e46115410a8391197a33fc38a923708790cb601581dc84d711e46cf8b31163a098c56a40098022013c08b82d3022a0204043802d080a)))) (q (q (ReplayFast.packedGroup 6 0x3054a2d86e51579122e24586570caa0f7c02493ef0bc210242d585b901c24bb4003875f02da0c9c1b6882c8917122c1ef959501c1122e1ef8faf07be1274245802b080601242d583271dee0ca41bd836d0bda316c75f85bb0a8a25e431c88e309963bc45e08abe8a8b534cab58d151dea1c84289ca8917fe4c44605449d85ce260c24583df00560b9c20180490b5617ac2f0828728aa25e47b59227127a420c3b880e127de1d7c0b689ea821b04345058bd11786127c502448b85ce3bbc4c18ec31e0a3bbc1ef82e70812100c17e8f030092127424585ef0be617d481293ef1e51127602482ab27de3a0a245c5a30e42190c30c848b1136228c2ba865f0cba20ac43f8d650e423b7474c8ef9252a132c26984eb1dfe38d499a845f03da144c2a2410d8d2a043453d849d13a1107672684fe85cf10742d5840305ce1d3a176c63b27a217b2173c4030b560b9c31d93d114ad0b9e2d58049080610743ac802b08de09f4053816d064e0b9c17681391ed62584271854d0d0a41c420d85850d960eba3acc02b1d0a26bc1bd94748e9f01241948323109211bc05391668b730124467441d880631442dc85ab05b217b43a78759083927f6716872113f932fe7c48bdf8e3e3e125e4d38b203a2f5a395c72b04f52696073810f22ba46e23e8d5cf0fa22692056c25501592f061268bc08e8f2f8c5e48bde866f098c4708747066d32f63708d07184101a62e48069198132ee2378049014e01a42e4825b27b6037c40981191a46330214ec58d046608e449484bf053a0e5a65ac02b0d361ab449e4cb19fa21c847e94cad8cae0d54659418583fe034c0668184992b1cbc39882369887002461548838496470c01591431106084257cc7670d3a1604399497da0de2be42f485e312f92be620a841307c644aa3e3c2d50c0d06961218367034915f62bd857d0f8d2bde29c8abf15ee12e431c897a8ed30d7c861459b8ed2002c1f18c94866b08ac19a4527850239da292ca130a4a149c2cd4a5d84a205fc9d1478985061e2252ccb1b15f20d6c57744c98c8a13224f9ca59147e184c52e49358e721a9c49a49ed8a16031c96249eb905a0c9a4f1c02b127a453a479c9f313c627b447989ea8ce31634338446588ca116c7784b6193ae2d8450d466793ae433c50d46658cce199438e485590aa3cba3fbcc430fee009c63081308f871a7c38082f9814a48f2153c7b70f8504d602783b905a604d41ba833b195a134426b84dd205e42ac61a82f907ca0f7c38282a71c1207ac15480c4995b1a9c02783b905a604d41ba82d900121b4a09ac31b0cd64fb409a837f25461b8a0f5cf9103d532ae003802d05b5327e94990189927243c0034c6f8812001a630c2c5053d3156010882c989f156417cc66b049a1dac1df8c350636470c17c412982520efa409c11310253126015893c928b0ae40af894498870b1ca4d4c3f9c3a0ef261bc1af035a001a461d1bf10711b4646186d08443230c110488d9186471a3cdc8c30f351f0e46187c28f8b230c3e2477f91861dfa3a4c8c30e912226461888c8d53230c44446998d321aa44b04c27993a472a570c17f15c1274e331909e839b274c0e64c259a1627ba611c2bd102130862d487730b3130360158840980731545a04bf3817e2a7243dc05b00b221ea5f7c1171c952f961a18006972f0f7c1de4b859a72356c2348d6a965b47fc5968b850c2a2e5a5f0cd1b1d492f26ac990569783074c1064bbf8eaa1a148094bb7802a007c8864b7982c2073a258c249009e12c4041808919422a82158cceb03a20ac25accb59010d123e122848e932307247ff451f8012147a0abc24b02ae2644975832696ef237c1544b739d523ab428a8eb096d30e9c3894b6796ba3aaa522ca451b61021e0438ed496bb434c7364b599a3e29142348b459e1a0a0473a4a459b860a046d646c1948a2d1436089e896a3370caa88ec696630aa41f84b258596558a58ec00922952c5e004910e95ef48ec25c955e95db51dc3ba447da42211f2153c649054d25fe09a8f188f1b013c16d419f833e367228cc7531a6d0b3e4bf94e680ef066403b411b859e146416785fd058e4df408d45198dda0c6420d8af50e120c6409688c519f62bd43c6860c859f0c6409688c507720b3c1dd8aec859f0cec0428649225e0b14167865715790f1e32a83c682370c6412e811b06ea0ee428c8f451ff60b6a576cfed19f6195462d4ae18492327a009c17f0025283e97e8a0e95a725d46444aa184921d120bec31108d21c840be4267825a011c18c8266822b492430381148a1b143458148cf88de30da227c5a5089e4b3c4674a9585964612547c04b19510c4e6e38ecb055e3c4217fc2ff061638a203dc7a100f50b3e167831294eb17d430d40cb846a07540654a11979e284424e8be494df125c55d4a3d931636824f3ce390556389a4dfc9bf1dad260e1ef8a0c81f703ec249478980a2260c36a8788932f0ee448747898f12265a3ebc2ab0706279c521807515a502769e587d70139265e1418bc8914b1c7c22f8be0852b11a451e4037833200dc4cb41078c8e041c452409d85560e0c04e829494cf0a0c68b4a3d855e28f252bc37b0bd929567e78f2b1e6a3f343628f8294a70f7c0054a4d849a082251ec7210b4632ea0bec68d0aee05f251cd0491463045c4bf4a2d8a121e92510c0090119) (q (ReplayFast.packedGroup 6 0xdfc0c58931067e0d0c0c3908101a2029c05289ed03f21a547774bb789ba08040fd816108ee00ac0508b6f908210325a2c40d0232104a57fc02715fd0ff61248153009e07641fe4b4388a64b4258dc02b176d2c1e266813a960b19847a24aab878a167c82647ed860e1fb2302c58d0c0925f61578aaa9017202ca4845778c4e15dc582466da59619b22c1c02b12f915f62c1857c819708ac06545198e961462287c1890a1d0b3e08b82ce94cf00e4533415984660562363c04f0d8d162e119858a815f341c0574b01822e43da551ce3b1ec926062bd8aa28077369c01d40a981523182040c65501010bae11a82ea871308d41c447f580421fd20a4c0470291218691581d30ce60e4238cc24d0e3109a612a82688dd32604430434f80561ba212fc22b069d055612f81548deb1bd487445a18cde359a184c03f061115e62d0857895ef00546924ae9994a0852559ce1b1b1d29c65a28eb48d8f08bc53841f38b5207ca2c5c1d10b1517ee01585fa8b2305fc36342bb80560aea0f2c59103c92a8e2c390bc85d708ac175438984560e2212ec25d25b90b96172834a93f307a452245279d6e149c78742819c5638dc1408e2484b7096c2c3827b0b1a19ac7c649d18782153c55c44bf897e0c9a4d3cf6d13f1268e3af80bd018227924bed4790d2e45f249ec7070a96269a477c00912f923ae06680d301ee094c99986611c16154449888ee8def1dac82a91d90e691aee69988ea8d7303847c8401998de089435c8655003225c400c86b90caa18d4318918716cd006635c865500322c1c7a484dd196a24f44048ae88d732a8c16c8c6f0053104c2028045005600a44ca8785134643ea014c405008a0064014903100e200ac7db8a2128b6016c02e92c506a233247574029941a10144d6401998de307463780290dea47ec26e95d7000e002420280450056283463a89d11d0a08bc7be8a7300320d6461e8b9a8033135c26e8e2b0286006455c402998de1dbc0038009008a1bdc37a8c3d0d721aec81885ad21e60b6c5b3802915aa037c9934aa3880a001a53dc3c10422350c54e498f8422263a52bc0451441284e05294b092ab28344c1847490f7010417c887b12a9282e9f7850a8d531aa44544a058bfa180420d49eb8bc245124f4c655184127560d781b5042903ee01580fa82c731a40b14969805636045108831160124f62d6866b189100ee6da803b1c5d212600490908eaf4614a9686588de74a0c6434151846e43240a886f2887310e4551843a88972ed42258e208e8f2d0c16c89e88e6f03640264649ab660fc2292c3411426149423892d28c6f00ac4b490aa846319241a79044821b013c5f4408d821a135c26e873704220f7c0468f89109237ac7c2846b15710236046810d09ae0f7c31b87370012137410884d10812260cac983bd23ae0aa4484840104623b1239bc08d07be28e2086c009021909d619c8274821b0f7c0468637081228e475f89830e6e4c7c7c88313096a1b54763408d8c6e10240468ebf001243c44c1408d8c6e10244ea84dd09a61364673800907be10143a3808d206213fc25a8f771f163e247c087571f0d023631b840913aa137426c8009127a339c1ef8747080a134c022802b011a3edc4f58c71021a3e1249ec167127927ae31b840913aa137426c8ce707be1d1c20280090e76134c022802b003e01740418c71222a043458d8f8b0e3e3e223a3cf931f1e3e546168f8308be1c7c3a349d5880a0f7c2048ebf1d860d2426880090c6e10245068071141a0a1c81884fe934708d411788a3121d18de202924907be002420480450056268c04189d521f6124c24b86372ac630bc6578ebf222a26524eac9a3080a4924204802b1146002416d83bb2149268e20280090812011401589a322d627462498d09092d268e02289a323b628824d1cec30056011420283e3097a002464f8ebe897b326c4b184bd1d09262624880fb025a4952424c4d71091258694f82a892ab00ac72180a503f6080464e803119ba0b1411e46698f4e124c334866b02750d261948348929f11bc5e94275810606e413a82c9195e20141cc493d99ce492c874434999ce1bd41a448e3884e1e9a180ce2d1d460c0474748cf9d8e10c62188f0c91472dbc7be487f809e2552011c01500460084a518c2a909313741e0483198d2253a402c083011230c205ec0bd17e51d7e55c89d515391d667b482c319f91d3e592822488bb11747d646958e6e2acc6a4463b806a16744d1461988ee001a2bac2fd06fd151626b86d2891742bc3a84005800a1c8c7a542ad84222afc156444b976a112a23dd53308be54d2095c12b161d0bce1798d8705ed107617e8c2319450e2e5c08ef71c663bd475f88051dd90b9e845953484634d7423d4119883a05b424580cd022604641ef82d905ce102420180490b5600ac1938329046204c48a1849d29820e2c194804f05b20dec2a28575077a031477745759476279c28588870332315a2a2c04f05b238b475f8ec91d860ef462b81991aa50e2e16c87bd0716115455e8830883b0f7ca5192e50092122c08c8e0905ce262407185450056122c02784030b561364265832706520cec20e818c8a8b0f7ca5192e50092122c08c8e0905ce00ac071804f05b210242d5873b000e0dec1b685ed031a16ec57b873d077a3bc2245c48b02ce10241bc81be893b) (ReplayFast.packedGroup 6 0x2d02210cd63165507368e283e307be013c01591e50826564c32c9031121a160c3179575216240dc371842109b20aa42b58b41077a41fc54e88f32a2a073470942f386f20dcc128804f005614bc1ef83e50b72038467092ed0d8e4fbc0768c7f05e62b4c4088b2b13f62e0c88988868a5f1dc41bc837d0056002c29786a515ca485c4f48303082a102c8189491011228c448a46a58aaa18da297c00b0ee20de41be804f1472038420a852f0caa3a4a349c80f216a1b8a2fdc39d167514be2ac90c102c24fc227cc31b17990c9608b8041244a49fa17bc11705f107760fc8742830307740208409005a03841268a3901be4bb46708ca105b652dc7db85fb02fe06045cf915b18b60ff48a491ec83bb102495e802d064a218c42d85a903ba288402d805d00b20bdc27c86eb034d13e60158abd28ea13e456d836d06df0eec1dc82bc85ef218c0ee802d1f6e216c2d4840700560bdc55e8c15258a3bba17bc1dd005a43e442d86eb0d4a1a4c5c182f71fc9077642d81dd0a5e24642dd85a928ea444455e802b02fe0d441b78f79036e44ec62781f315720b3c1e0452f90b6077448c85bb010616a4a3a8abd18b6218c203802b0a5e48e43d3886510823a145f3823914ee36a41dd837920c24a72297c85b03ba19e42e68b9b16062f645ed835f0eca1ad436e88c7115e14ba0eec85b10c61bac3528b8303ba22b458141dd8d261a7435286e10dce1bac2d4802b081243fc0bf8351256216fc02e918b05924abc0ee8ae10e2225ec2ae8cd8915b2e6c1ab8eaa90cb228c91c485b90ca22b40b388631442016c01688ad162e3edc539885b10ca0bf420488b90d9a069c5818a0702da2ae45cd835d1e8e3d7479c8f5b0e42230c8b38dda918700f405d8cd32a9922e642d8eef080e4b14581922719923aaa42dc8ad005a079c42d80ed1cad22b64328863081200b4456836d06f6316c45c90f9132e0c9c17d81d320aa0b3c8d689d0917321941bc88ad86522192434c235045e3df4487486590ca218c204802d115a43e44cb886917ee139c0e984df20e6211c5c148ad90ca06dc434cb81170521967a88b8290c7010442dd32716810c9620383249013221c9a88b2a8f7703b4721426b82c209aa3dac1610ab2073a137c3fb0aa1082e125823501e203cc7e0820a802b005400f826f12d50b061ae82c08ebf28c491e472d8c02216a394cf912422142a14dc161053516462c8928e8d772bec5b18b988a6734ac414879303d21cb40079140860f07e410b817885eb21a417a4227962a2b8c1138afc80cf197c183872100cd13ce5e080ed236912ce2a089aa888b283c91c44018012343c45a83f717a64eda1cfc55517050a3e3af89a3134d0696a048eaa82ef009c00b8253188504ae55a8c5d1efe11147b940c78a72110c0bb812b296e1dac12691c1043a031c076820f03a24b4c8ee9092818f2b6429c8177025652dc10e91c1005609343b5844327e208443c387cb0e7643d4063869d118601242858b79234904ae0bb824d162a06942218539025651b40ea839f06aa0a3c0b0816b19250a3e6b88aeb049a110c5e0820b15b21aec30a840105aa0a3a200c35509662022147cad915fa2b8c94b828f1d110e7e0ea824d041a110c1cf8443122e03b43ec82e11e810e7e0ea8d7115d609341cf8917041a2bf40b593ef2665087612681d5122e03b410641a5962a110c09581770a720b645888763009e28dc22182e1126e075412580091ae22b6457583a9034a2c4c671840109e64e1416980f7276e42446f880cd01a623ac498821c89e70b64588901b12e5100645688ab10c622e427987290df614ca0d2c1d511de053c9ac4177a08614e454b9051034a110c0bb80e10ed623b4268908e834b110c0bb893d15d644a493d8afd073a2b6407084012af105de0278a37127a2b645758143074e1eec4d48a3709722c340bb8b1309e655ac43287b503491eee16c8b1115b2184c060804f146e090c383927b0a662bf40e281f10f761f84980828f12e70b4c57144f3895612e42798b0c838307040de8083106125a687c8fb7008a01740184841808625a23c7c3df0a9246223b6c55515f11d9e1298849029d161634e87670ab61612399c04f12e5088e2f582228b0b497439944358b0a10d227ccabd0f1d130e63985e482ab0c6409688c502a9124e5738b2a868732fc7c542238eda2adc98f420793061032076c02b01da028442080470402081c8e1895d03f6058423b8d0d0819061e1118bc281db27b410081fb02c211dc0b6802b040e011c10a80ed06fe062c498833f0686061c19d908101a2029c05284f90926211c4928a548927029c02386950926249450544939a760a1c96284930806130a27cc4f916fa3774ab58d3a96fb249463a912318fe1e1227cd515108e2baa076c20103f608544f6816108ee081c8e182230ede03b4ae28d95082503b627c84d3044627b410081fb02da00ac372895f0b5656541ef80ed08062f0c92c8bb71306205c1698d3b077a2df415a92631dbe3bec6de8e9e976f05b41118bc313da211c5db4bc382363e825dbc4f902da27b4aca86e501da0f7c5b7cb2d1de913e6111820103f608544f6816108ee081c26f8b6f19fe13e42064b6f840207ec0b0847700562dba4f6c20103f6058423b820702da011c26e8bb7042a27b43758414889b113412e49ed8056))) (q (ReplayFast.packedGroup 6 0x1aac1ef85bb0b5251d4139813f06360d542e686d300da3edc1dd875107721bec14f839108ee0a348f492492b7e55ac68a94d31e2a42a41db862b0fd21fac28987d30ec60a243a48263297a2e9a14fc38f0d120b6a0edc261063604fc2f0829f005616a428c839503b608d415d82d918260c7c17e814101ae1bac33c85cd05e6195c2c68603088a0db485a84eb07be1aac8c88475016a0be42668563055a0e941a98a97075e01d44eb43af9ab6351c6be814c874b38b462c819907ae35e46c6881f0cc621521a9c35313de0eb450d435386a60eb456c8075118d0d4e5ab8ba9162a0b045ba42ad855a2a2451183ad14910ab64e78a8714462a245418761091d0a7e0158e4105e509ce09f8261063616a42df827305860aea09fc2610dd616a409f81a3222109ce0a083df0339068e1b68c44827f1bac130814104e62af416a82d906da068c18f80d70cf217341ef86ab053e303c41b813f252e4a3209fc353055a2c041548ad913de2a741d2895316ae2ccc6f4813f169d0e965a48b350fa22c8a156c2ad06a7066471689e71bd10ab651d89a0853f2af43b882d906da55ac4208d15182207e48c880750ebe28ea0d1c27304c2050406b86eb06aa0db455e82d5053e1aac41b82ad034628ca156ca2314da2a2452889b51491068e5308a7f148e29f452781a314d50a7e375827304c22af416a877106da55ac60881f920a60ad2139c3bb04c2050418f802b0b520f7c34d86ab13d61664793848b0a921384294847484c30504375816903bb44ec0c1c6eb242e2b94334416987be00ac06b86eb0b5215543b590f5238230d44cc816919b216f42df837f06a6489c116823903064554a40847e831303842e54141831205042038a7301ae03845a0850d0b9505060c485bd0dd616a40a041898dd6062435592c5244e0dfa0c4c1dd09a206240c0840c8313035c55c81dd0dd64b1425c8c05244e1354268818905b22c0c20682d518da2c045a083c1055a373c08a89f483bb06244e680d7157200ac37585a903ba0c7c27083e5203213fc28089790ea608cc60283951d8a2ec45a041dd8dd64524a2a92c4831300ac06b86eb0b52133426b855d258a18e4a2a8f6b0a0208cc0c485371e36103426383a481af077406b86eb0ab200ac572921705e644ea0eec0d70dd616a40ee85ed00561bac17986dd242d077612680d70dd616fc1bf84f323864d6c939827301da4fc206bc31f04c2084406b86eb051609842f086690b1a0c7c6f292190422035c015831b05fa1bac1b68a4d12da07540e884cd05aa0a7c1548435075e140c0ee44358dd616a43658e4d0ca610ea145c5a903021512130c0d7063e1bac2d48261030217b4369804909ae162c9da4261863e0a2c21a88b907ee098464d44358bc2195c06b82d9063e0c6c126867f05aa09dc6708e2307c210d415a89bf110e1e14690826317361164a97916f0e7910d61de8b410dc615348418b6487c300ac0248ad2851709342d486eb0bc200ac179858d05b2035c18d82fd0516135c0ff84cd08ee103421a806305c60f8411c848d210e01845748dab09ee4b14ab581f91a2a3c542ca82b504c601d453144f78a161d0a1f0c6550cae2efc1e7871d17ca2e82145c5e100560bcc2c682d9063e4fc47d987871a1a138206bc31f28fe034406b80b507be0f8418f831b0dd60d5433c85cd0e6e155c2708475043a4d742208c5f07262af41d786570d6219fc16a90c709ee103403688c7056a27dca75862d20a6091c08487990fa60a2a316cb1316162b8c58a8f130c5a0edc3b086d0918f27bc461cad916422d1c59987d114911cde068855b238243d423a83af02d21102334c02b05e50f86015831f0b52230c39b840307c219a4236846f0421230e18f802d080e492416d88b9880e476c87d814b1bc91cde01585a9063e0c6c3758737081a16f436986330b52195c1798773084e11145838474915b279c71648659f8a2aec99f828f1b911946314865090c74c9c058485b9b920da492548418ee20db4302480f826a2732389cfa908923ee2371cde71de104ae095908318651b768e0855e8d8f0b546904491941a12440b486b28ca31d9432846b59f460472349c4431fc6367a2cacd930b2a364225fc36d097d0cce16f8333124d121624288b30c9d19de31595cc8563058415845218a4246b4700919c8c6f0c6457a425984b23a522c1c0ed0e6608ea257c4af1c31100615e8b4a8163084405842f38cae27a2147c3ab0e25073606680d3125210020d7c5830ff5059617981af0112059472a41af835e002c1bc837d06e6073420a81af00160de41be828f242e2b941b981cd06060bcc16a8251036e06c404186e315420aa454e840b25f640c486284cd08fe0ef41e0428f835e1dc41be837306f2002c0e685830cb107363b882510056178432a8c210ee63a4c2af86371f4a28bc2669285080e50f20d7c2f306f21dc41b9837d04a207342f086550812100c2d091c50cee3a4c0d791c507be013c0158b1b10222e1c1478dc107c60f941ef84cb0aba39944b08b2a8cef18dc26b8cca839b0f7c17982d504a207340db81b1011a12c43b883030cb218bc37182a908430ef454e8dbb1c6625f470a41cd85e60de416a877106e6094418181cc835f0f7c179837905aa1dc41b9837d04a206bc26e84d309b21ceca1e869305522a74210852f8cee) (q (ReplayFast.packedGroup 6 0xef20a8cc6f08121b941ba86eb0ede00ac2f584030a56076c169825321ce07cc0bb91832122393c0a782a9045205420f9c25305a60dec1ba8b9f08e6012408984cb043649942a6870d0aa20776408881716dd076e20185eb18de0dd45cf81db08e6012468693ef0996081405082db1ce233fa0edcc6f0dd6100c2f586e506f60dd43b782db2492060c4088b81166206a61638f6e83073f140bcd327165505a66ac8d47062235b20a8c01508122e7ca8d8ef5264e0ee41bd816902a213642f5852b080605345968a8f108d05a6993844324c105465c08b2a829b08440b5886a827f216c4c640e3a4d6130a06fc88726fa4c9a06ec01f002e2882062c78b014e55fa040c04901bd005606e8015018a008c2d494750bda2af4888800718de02042de802d1f6e060492491e9086e010412686a3121d037600a80c50046190c16c86570caa00ac3b989eb0bde03740038fb7080e038c221813b0c0604fc656923d08fe133448f814d03f22a747778ed11e063a0c6df861b0b4a025405b845c829b195c32a80dd01c60b640628023000e3edc09f8cad247a1dcc01589eb0276180c154413f8056195c32a877313d6031406e8023000e038c00a813b0c063abc38081f9018a0b6401180dd000e01b432a840701c6195c3b985a9005627ac47182d5033a085c4f785cd118504ee16c8fb708ea11e40a5805b00b20f3c91e40e381c603740a68d9f0cae19543b9802b0b52008c00384070f4e031400a85cd0276337c5818a7305b201b47558b9b140e2f1c3e886c68277038c06e814d1b3e008c0038407002a0314913813b02a21a7c09f415185b23edc48582d511ad04ee07180dd029a195c32a877305b200ac2d48023000e101c3d38015018a054416a819d02750546aa5813e829b00ac32b86550ee627ac3018d0701c6008c06e80c5002a05340a8954b094d05461548178829b1b24154813f0c1607e460b413f9d5e55fc59f413b8276551460b860a82770c1c1438d4281c7008c00380c505b24bda06ec02318dd00562f58015010103266a58d348103008c65540158102008c370801501ba03240c0800681bb0314011814b000d03261ef85e308f20ae40af86e10dce008c2d48cbd1a0e0b2c06440818bc6037420392490102008c15c815f0dce0efc1178bcb03c9020637086e7004602040a840dd8046001a062cb9f018a094401190eb0b52059c89d86650d5d03165cf80c5004601c2062c023037e022420480831efa013c01585a922220604a3a8251037a3fe44a182db17920b445a693e88047008c1bc80c50dd616a4a3a86eb018a44ec06e86eb018a00ac55e81f281bb1bac062802301ba0de489d40dda15616a4011804f018a1bac62d8abd28ea17b42dd85bd01ba038c3da86ab03021c1c36984dd231e3bc41e6881526a1038e015849081bb008c37585a9018a013c1ef80dd22761ed4369875f08fd03761bc8022818b0594011c0c505a6031437585a905b251d42f685bd18a22af401680230da63bbc5cb80d78a164df47c840c5804600ac06b80c505fa0c6c18f80dd0c86178417985ef01c6110c09d836d05aa068c09f850b1f22135c80e80331d863b447778f031d3238d447f8123075a053209fc1ab1cdd04ee36e83df08ea10ac213935d0a1604fa071c0d701c2035c01186b904ca008c062831f09ae07aa06ec6eb0b5217b4062831f01ae0ee4011836d01c604ec1f284d709a218e40f592e91cae063406e413b81c6060437585a90da5038e37585a90bda038c1dd8f27018a0c7c18d82fd01ae0ee401183df027613342a4848b02d2142c7c882f90da505a62218ec302d211c43698743071e11da0b4cf031da236fc71a85a50a6504ee37585a90bda038c1ef83bb018a2af4a3a831f0636008c06b813b182611f4285843282770f7c27083b906aa1734245813b09d644140b98eff268e2d840d4821e827f41fc77f413b87be13848aa912f21c1038e35580c580461bac2d480c52276316c2f69475157a05a42dd85bd0056124477740c58dd60dfc011802b01ae178417981830d4a157c36e80e1145e0cf426b8c17232e0e7a011c02b01ae04fc22180230d2e031416c89eb0dba135c07092bc818b038c2d486eb222204fc221818100461dac34b86ab00560dfc2f68f2728ea2af436992130d8616f4383872f09ba534c49286b30276203c06293510c261cf42238ee8827700ac248888703f1038e2d486eb222204fc221818100461dac34b86ab0056035c1dc837f0bda3c9ca3a8abd0da6484c36185bd0e1213741f289251fde038c15e811d09224d42011c6eb03ba04fc22180d700460b6407092bd00460b6406b813f088603842f0802b0b52135c268813b19062afc2258ef082830ef4058413b89ae0f94201802305b2035c09f844301c200ac34d89eb063e273437585a910821f1c5bb84bd077a29ea011c69b063e273409f844300561bac2d4818112322af42de81db07ca134431c956b00460504130813b1301050612992b71a4e1ad2011c6eb1232076c26886392ad60f940a085bd0b5204fc221818106da1a6c4e6802b01ae1e9c13082d304a6008c60983bb157e3c9c0fc84af0e790986a6989831a2a3bd430785128047094c1dd848b0046426a0edc6eb0b5204fc22181810da50506375813f08860a2a09fc26106da1bac0ed89190b7a05041308abd1226) (ReplayFast.packedGroup 6 0x174510804f1d7e4d44185806f1d55025651893de80df09d44b440379d9e087c03f8ecf01620254776806f1ac23bd400a8ef71d7e1c845c085a30b560b4c16a80fd080617b4a3a8eef0b7600dc0bc8a3c81630254776806f002a046499384cb0161025603780151dea12ac77b8d6103e63afa037cd610fce0ae4a8a82c31d020a24037828b1dda099477a8095210a104a04ad43309ae3bc4118877d1dc101be74082571dea38cc6dd8d4327b202543ed879105163bb41e481250ef601bc02980c31db630ec84284d728650a2e17e8bcd09a250ca144cef32a2a38cc3f38eef1d7e09cc26b84131de213448428e0703da3bb474a832b13a509ce75f8d611c66066477a8ef703e61b54002813684cb0b0c44342319976104a0bcc3bb07723dbc162836d0109056619c8c55261104de2658ef080ff00ac767813702f2087c0ac95151dde0f7c03f823104c32af412fc2db05464df40bb423180fe100c2d585e102ca181c118859901be480a118c403022a00540b28ccb00fe0eec5c0858d0c021c74118832702320db438c8389264e05048e4855c846342644924159843e0d041dc83bb03ba056411842298faa38641dd8236843f31bc4b84179826e05e410f801512e1087ea8d908b1dea3afc6b08ef70e42168c1948b8103e628f401b8eee83e738cc77689771ddd05e609b8ecf02f2005477a8ebf03e6087c3908ef6843f05e400a8b81110e087c08c83b907760db45ab8ebf1dea1cd4381925f1c6625f46dd421f802a221c7778b2f1996100c4c5878d043701fc49241f39d7e3bd400a8b811dee3bbc39085a303e600de71980371d2907ce6bb86c51af5077619c83b9077635720bcd0d72a2904de0158ecf080a10240228179026e07744438eef0436016c0f983bb00120b6c81886590a0a38140fc421b8812011409b81dd14421e340228165144107765b3859100ba288209bceef008a102409b81dd06ea0dec1be8a210776008446294cb0ddd077644381dd03e7013c0b282da83bb011420484051442016c00481f90a0a40c416d4137881204dc5b3417982f23b3a0edcef717024a620d3c4d1064d061e5c984d10daa3bda0bcc409005605e416c8187251e29744b4418785b22d9c48481838ee21ef432c417980120b6a09bc045251e017452e8a2082674d8c5cf8b00825304a423184611ec504a66f1845f1bbd03fe34f86db119d03960b083b0805b00b4018d3590bd60b6c01887f90bd217ac3b7802d077e08bc9b19359002a01fc5cf802b000e270421b8181251a2f2a018c015006203943f892a081cb0054094807f09c900c601680150bd617a42f1876f077e08ac9ac812900fe00ac79f839709ca0a64a33402d8252005403f837506f6378407e876f04a60b4c03f801506f60dd40948b9f03061394016840d0bd61b9401580311a0e17049944031805a103429585e90bc617ac372802b01fe077428f8ded0bba11d45b8803101ca044c32240ff916a212407b869101fe19148a18d9519321e1ca4a40fd8dca0dec1ba8129002a01fc3b7802b09ca41740c180fd140a0a84163932881fb04dc03f8129002a17ac2728375173e00ac1dc82db12be1fcc0bc81870266085416680fd139643e41714133805613940c38133293210320c3c4bb2b5a4ecc4d841798bd60b6c09b83750772257c3f9837b0252005403f8851173e101c7e28887030d04de1ba837b0252005403f85eb09ca41740c185e3046a04dc16d81a702f2163436f93ad25a905e603f801502520dd41bd85eb10a214ac5cf84e909ca41740c181370a461dbc0d38179165a0b6c372802b265218fc7e28ef482f3155c0f080dd01460aa40bc8b271ab1069e5028f7083071b943b7802b0dfe1efc79f823304be0b1c20d4179865e2b3a0a8c0ed290104a600a812906f60c8cae481790bd605420bcc76f077e08ac09693591c861fc498c8e5f072e20b20a8c01502520dec191812d0ede0efc115807f02a216340bc81810fe20bec38891b30bfa11520bcc58d08f24a3468391b30d7e0bd20a8c01502520dec01589b10afe2702094c151173e4d8c094914b000d0546094818306ea04a403f8b9f0ede0ee42c1815102f1061e4f28acf147e01d46b0412982524d620c1c183173e1dbc0c39363077e314c11681db24522bd454a81a683b71dbc1df822b173e4d8c66a87f1025a4ff463286730f7a0e5a0c3c12d00fe2e7c1ba81871fda35d4914905d18a63354a40858d09be576c372812d078e046c16d87f3266647a42ae41839fbe1fe4094884700fe2e7c3b783b902a3160c2f585e30bd20b6c0a88183081a0604273847e830717ac16d85e3080e381c843823d1b2a08540c187f31661060e163872d08a9054632495b305522834163884d08f104a603f876f005600b4129801b0bc610342c181291856380c267920680ff1dbc637837b00fe0544129858309b204a20a8c1db18de1bac20185eb00fe0dec2c182db24920544423818283b701fc0258c6f06f62e7c0c38ca882a317ac4c1407f82a231bc20486e506ea1bac2f5840303b607cc16990e700fe4fc4a62859280ff076c0f9876f04a6044c169873b06f60dd49ed94c900fe20441ef8205970e205c5968fd083e71eac12693f10f0e34320edc73b06f60dd45cf82110772076c16d924910ca218a0edc76f00560b4c0bb91832122393c4c782a9290a))))) (q (q (q (ReplayFast.packedGroup 6 0x39b465c867d1db508263a785cd041107b611285cd1dea564c16c86310c6a51ec0ee8ced1d023a541c987d71d7d072e0e581ed1d9d08267368b5d0e1507b6778803f000a0f6c412887d1dea119475f883b03da151a0e5cef1039613442e68ef11dea0b642dc8ee108a617cc1e98001000a190c776820911224b843858edb227239b2104c515201a4a9c2118e81011e060a0e5cef5000a0b643218ef704123b3c2dc81cb1dc1082677b813d007e2e042bb41cb8e3e17cc22986270c2e000444e87770bb6067e36a8eee829b135c19486f4817302e487683d31dea0b640a640b981723b3a0a6cb6508a2119204bc3550b9a40c499881bf033e025c52540b986aa0f4c2e69031026e13740a686f11e922d6a04bc6db1ddd015e00380218042102476780150c8636ec77a8ef7257a239c411889f19ea3afa010cef304ea0b543b886590c460b640b290a5264e01b43218dbb000a025c01089db00ae00f405c82771de900860108f4e812f001413a82d50ee21964317862305b205947db8183214a0ee4993806d0c8636ec584805700023afc71983d303d22a741ed8331041220a49a086930f26025a02bcacd125e276c5158ad7076e447c12389df134a1e543f2883f11c20afc243870b04da17e402b889103961dfa13acdbb04ea306c13a844300020b646dd87d90d790a2e36d8b6c84eb0b546dd8275264e40c4ac98643051600f4a9883dd1046227c7798ef51d56186c496856f0ae63b8438b8cb70baa43745b386cd0dae4a3c8c38ef7294e2b92145c6431d9e00047798ef50b3a0a2c44e877725c2101476d428b9dea412c144c6071dc109de2ce80011d9e04dc202856f10e23b6a13ac2d50c8636ec13a803d04ed09d613a827780023a047798ef50bae16c42da91871cd909d6a9883dd1046227c74090471de9099600a800b000d09661e9800084af375c2418dd884630c0417f8e2b060a3a32114cdbb1dea11ac778421f9d9e3bd475f8ef716ca4024694421b9fb61c843bc4205a11626f20f9c03907b5076e56c8611162906e66fc8002836b183419341a785b2498a0d1c7b91511061e549801523e9057e0c1839a829b02c47674137826e3b3c0a684dd01862f7c7c5414d9f121374061413789b23b3a091c11710f503f644387bb264d032e44393ef264d030e63c8cb081331724030407f87be2afa01bc05f193900162ce8ef48003000476780210b561024002803700fe05840da816701320ddc87386ed0b7e00ac16582c30836168437f897b0e5502660b28cee80ff0084002807f0132068c67740998056100c01185bf277a0dc429592492bb6134c00f86e50dda16ac26c816d07be3bc4458917480ff3bbc00280210046012c2df861d00fe211c2699393043501fe0968339195224fc1268b04806f00047678021000a008c77a8ebf006e3bdc39080990162030c547807e818703b426c840908060ee40a640998042001401180990163136439d40998042001477a8ebf0e4200dc01185ab077600b40b2837328ea33ec03fc847172900de0b38021005a0014010804b09b205b4011873b0232100c777802b0b560f7c01b8979157e3bc201bd32703f10086002802b006e10140db8eef0012012c510801f00b2016c010837b0096159c99385df03f1008601b8005009606dc51084dd0042007c004808d07763bbc202802b09a6139c8a5856907be31c4778873b043a4c9c4e38845118a1bbc0fc40379d7e0014a8a803700df04b418c833925fe161c13b82cb0776319201bc0052a2a01bc26e803680df221c993851b0b0500de6b08ef31dee211ca8a89511dea3a547ed8721006e01bc74085f509f6226c45b95e70ba61a1a037c4431dea0b0c92d83411dc2115c6dd8053814a08a201bcef50e423a5412c87ed1d020b0c4278edb00a616cc55585ef0be621dc77092c9069a49441c08ef10902394404c83f2800b31bc4b88b67162e13740b386f4800301fc15c815f1d9e00dc058800505860b24740805d080a01145108eef031e10247798edb0b6638cc75f806f1d561b6c0618eed09da4354433886f10561ea400083f48187241426886f480df01742028045144209e402784091de63b6c2d983c500de06e46578ef51d2a107c2ce85f502460e0c3e48cf90cb6132477640059d9e01fc01b80b10812101476d8b671cda3bbc0028e951b7a3bb406181a708122d9c77984051db63bbc7368e951b7a3bb41be81868187030c7778ef50012102477982d5034e28fc4f98187110e4c9c277858505f1030e202924900120114204818f077628844cb82d500b6069c7778ef3030e56b4268925d28721cd426583df01960812002ceef080a002405884091de63b6c0228005031e0eec51089970772016407e898b057a18f406140fd9d7e3bd41b6837b0636150c77b87350daa1c8460540059dde101405884091db638cc00284051db63bbc4c580c30d9a0dd482e83d91dd9030e77981db030e2e4c2d6866b1dda174c4a286af09da1fec5c640059d7e1024779831b1dee1b546258005026e3bb2058c40901622d9c77780b105fa38cc022840517024d442d6866b128a030c1dd8a210772016415e40c38cd6251476d8e6d05fa063c0dc80c30ac2532c0428bd681873afc77a82b9023e04e40988eed058a34447408887106a17d43d487dd20060a441ce8146816338cc02282b902be) (ReplayFast.packedGroup 6 0x3d4154816f0779045e0e78767026a045c268800900ee094c848841307be0ef44428fb4826b002420a4117822e07ec00481cf009e04d4129811d01e6424401581770ece0dfc1dd82911f6a2d041ef919102de0a642d792771a0d04d60049183026a073c12982d306ea37d209ac261026a45fc00481cf06ea10bc5ab8a9d07562caa130c009039e01dc76382610c8e3ef43b3426180120b641304135801204d414f8253212201dc154860907790a7e00480a917f104d682a80092306073c09a90ee85330024207429180ee00241364289804626ea13fc0cd00122bdc4094027804e47ac178427da42217f441c4277ab162c3a13ac4b717b509ce069818518f909b63fe84632a6509a611e8150813b35b40398ecb1cee09fc75b8f111d160aac2fa8d5705fa0c64750838304da04640768a931db20f0c04e8eeb04e60b6403b90a308b6207c41383cb212a1c941348f0b1dfa4b0c9544273814e0aac2fa919b08a2110c2168f0a84db35b47888e8b1b8e23a477b4261aa3e2c42114c45b0af106be5018015035d08960b2807084432c04003421b82ca0dfa104c3051aa9080623a891b08fd07b69228c4f0e7504e6383854b2155045e0e7811705520b64015813905a60dec1304139822e00241b6842f0ecd045e08b800911e1045e03b83bd03da0c6408b80150056147c09c8f3a82df0f7c8f44139801204e40b741ed822e005419380090056094c00d811d02b6257208bc117001201dc56c95330ffa118c00492610829045e00480070012460c06fc25305a6271205cc009082501de100800107a6073c0048d611dea00e403b92bd022e008c77b82d3005a037c05c8d291d7d045e10080770012460ca8a820100020f4c004825305a601944dc4077840200041e9800900ee045ca8a4077839e008c100800103da38cc77a80091ac204145c080771ddd07b60e7820100463bdc00080091ac200e477a81ed06323afc17e821a8403073c0048d61009e094c169814f00aa03dc8488df11c66221c51581991ddd02e62f985f5017107ee00482d321ad07b62c181cf8012001a08bc2d32261037e06f800107a60b4c99381172262545206fc2d305b22af406f4107a016105201acec9011a07b420981ed1d8e073c6d9808d1ab23afc31d8e6908c6191c6c181fb006a167410081071d7a11b43a34201909e551a0fdc1cf1b6607b4763808d1ab23b142358ebf0826360c323863b1cd212a44298793119a213c73d41cf83da023420981cf09ae13640fd41cf83da3b1c75f86471d8602346ac8ec50402117c1ef81cf05b22f620e7c08d07be13742688e2d033229cc0e790bf17b209f455c85311ce63012100cebf1d8a117c0f68ec70c8e3b2c6e9873b0e3e0f7c5f1931f114907ee7658ec71d8602346ac8e2d06921e249598e69210a3a3a0f6cec3011a35642018ebb03da3b1426c84cb1c5a31ec76041ed9d7e117c29c83df002a3b2c39d871f17b9072e0218117178a28840b081ad03662c7a088c065022106e6161834100a505d61de8004827717ac8784123a06200ac8c983e907be1f0406886ad1282048a062c4430189048e0b6802b0aae1f04068840b08ea138434d805f25fa384426084c6818b0b640628b192afd026e1c48326812f0eec1bc837318c9015e290855c800b0014779817500ae025c16c8015110e03f40528b8102460f4c0408119000211cc706809b15dd048e16a813b012e005402b82d901fa221c06f86070bde2d945498ecf0fce190c1ee8823113e3bd409186168277025c443817500ae102451c82d50c0e059409d4175a64e025a02bc057012e0b6444380070fb20be2061d391000d026e0618342812f2b6404d809700020f4c0a6c0150015048e77b81218e423afa04dc0971d562b642f58b5506d201c45244097800a3bca010c87f001b08040fd8476800b00346dd85cd0042358401a8ef5000a190c9938ebf012e38cc0f4809b183605f46958a6703723bdc30d88291cda15cc674897100ea0f4443c82091dd902e61448e80813700047678ebf05aa3bd400286430136225444f80b910761c8426b8ef681733afc0068dbb012e38cc0f493270042358401a8ef5000a190c2b782290996135c1c54097801a025c95e84d90451025e006932705aa3bd40028643012e000409b856f113a1ddc04dd2e10e163b6c8458e6c812f3afc00693271b7600846b08ef5000a190c4698823113e33d42b78ef709b620ea006cef50b9a190c0068e33012e3aac04d81231d0217d444380b8813717340068e33000e025e16c80ed01c2502c0f391a6801b3bd42e68643027a072c04b814d1d9e00fc006844308e23b842f9861b024235840f6809a824328c40c18886801b0b642e6813d0396025c0a68ecf000a28e407081e3001a3bba04dc5cd1ac204f40e58097029a3b3c01f83c3016a00143218e6d2a2a095402888930f9a482c385890714ce05d415c822111322d9430381210ef6026c740400d9ac204f44b2800d130a3bb4a8a8b81041313e49a8414d88e6135c51c8b8104e63bba04bc1cb027a173404b814d1d9d025e04b85cd1d560014321803f044a110c69588210eee0822112c3d300823bd416c8643087a4fbc5b290090196186a04bc5cd1d5625c404b8ecf044a110c5b2877115b9025e0e5813d05b2012423980cb012d08966b08643027a1f9c0028197120e)) (q (ReplayFast.packedGroup 6 0x33403b800905b25554034847a80ab00441fd8882804f0154013408b8022073c039c54d043901561f78010804f00441258009004e53f48c1811d0eb600ac0788fc10115009e008824b039e002416c80d3019a044c169802700d2479405c801b06ea33ba013c011039e009c0a7807700560ef4027800905b209fc5e78055257e00b4acb813880ab002416982d92246035c0168abc804f004412581cf01da002402a8413026a0fec1f183e107ee0fe41fd80110496044c0e780cd01da034c1aa800905b200ac0348975228609cc16983bb041a04c4013878302ae153440888bf165a54ca02ac0110496044c0e780ed05b2008c015898100aa00b462d85ed07c640ac8f640558022092c00481cd2121006e004840c802301cc07a801b05a60154239819d039e013c039802d00220dfc02a80f50036002416982d9157a4df462d802b019e0354129809d15ee24e204ec02b01ea11cc05981f5013a073c01181130193073c027826902622042059c1cf0046013c0798c532671027602789250f6100460e780f5003601cc011805508e62a4c238800905a60b640168abd26fa316c01585cd0886004403b810506da155404e80b303ae07d428780c9056a28ec4df8baf03e6208442584a9039e0ad42e6835500ee03bc5d487630c223b247448ee9022e0eb47fe84f51551045e5d683ad155d03be15a804f04c63c5428540c9809e0b640fc8d0b16aa2ccc76681ab1fd502ce2a4802b01ea033c0e78253097e08f404f81e100c6244a04ec11301e9015607a801b05a60b64039802d157a4df40e78023019e015404e80b3039e008c07a8119005600240648af7013e13a2064c73d009e07e477f40b3839e03d42c19484813b002416982d900e600b48458cef081901ce07a801b019e015400482d3002201cc173900b053101ce07a801b001211cc20a401b80120b4c00880f500e602cc07b94a31be20814077855d2666006ca8f8e1d1bd1006e03980ef0aba073c05980f701ea54044c082d9005a17b42d581171932027400d84cf22ca467a04ec253016603dc07a81cf00e603bc16c802d18b60b4c6f8855d2666027425f936710222cb40648ec8822f027407a8833235903be05980f500120b4ca51820500e6015400882d92a6a3b140168abd01ee00b407a82d31be21cf40779071266637a2077c0772992368c77f40b3805603bc02a81cf00120b4c00880f500ee0b64a5183bd040a1cf4a9a80a50166097a077c07705b22a9c0278c57048601cc02a81cf00120b4c12980f50aba02740bb802b005a09d462d8abd1d9a4fdc97283bd04be044c08b8a3b0a164ccc17e836d097e066428481a714be133c0778bdd10b221720bbc2d900e6002416980110826422c09cd2632a6501ce09c876b00e605dc113873a82ef03d43b5809d28f21cd473f885e813b073c004828880e7094c07a92e500aa0b4c03b83bd013a045c03986ab0f0e12b464c409d986a4a5c39e407381ea420c0e7800905a6528c102950125ca1dac027873f022e0db403986ab284a0634697873480e7073c129811706da0bf402782d900ee315c1de8aa701ea044c00482d329460814a8087170022008c62d8abd20aa097c51d82b500e603bc0bb8187137e0f5c41288a7097e1aec267809d074254847604117809e0b6403b8c57077a2a9c07a81fd022d05de0e78023009e0b6403b8c57154e03d426c8119022f2da440b40ef839e008c03b82d9154e03d4a978c29137e0e9c08c881680ab14e4077811701de03d41698539039e30d494b876b0022015439d873904c2008c10081fb039e1cec01184430012387493040ef8a720b4c07a82d901de05dc0678193153e2b045628611046e49044648933156108de0278193144603d40bb80cf0886073c00480ef077614e4169801100ee0b64082807f046d064e07a8177019e110c0e7800901de0eec29c82d3002201dc02782d9020a064c03f9347046f11d43038a3b137e01cc1eb8821109612942408c5f2786110411b92c3068238720c9c0090a720b4c92088c903260eb413b94d9006a422c14c4277839e008c764871f1d95064e5de8b75074223020bbc011039e0024077802b01ea0b4c16c8abf24c6528c10295331d92008c0168abd1e22097c3919333177a0e8456240efa0fe2a740bb853905a6064c92080ee83270ef403b40ef80120b4c07a80b5020a30945a38b21266e37a412183b701de3564761819903260a9c0f841778f1e14ba08bc0f500120b4c0e78c35252e1dac00880772946081439d8023044e30fa008c1770022031c58140558e0e42aa008c07705b205dcaaa80f701ea073c56c82d31be20eec39e81cf00aa01dc0bb82d92aaa045c07a804f146e2a5c58a8b6915d6524c66681cf29260db41bd801110be57b46288685174105de08b80f5039e094c16981f70776098413b8adf01ee37c40e780cf088600240828a3b0e7a11cc292817684ef07dc0e783bb04c21e3c13b426181ea0984a3c8e450e7509862aa822781ee00ac4c08934822f1c5c08b827720860b6407a82d303ee03dc6f893330f1e0b8456a892b15c507de0a781ce822f03d40e78117014a0b4c30394af10be053a0bbc187137e505415a411785a60b6458887630e2e03d405a804f146e2a5c56c81db04860eb411381f7250d03d60158009022e01dc16c8253005a05dc848811d157a) (q (ReplayFast.packedGroup 6 0x16c330874d12d60bea062c015081200140c08407018a0bf4a1980eb93162bc2062c4091d9e03140e180050302110caab83dd103e20ac77b8e331db604b407584eb20b239b2096c4091d9e03140e180050302110caab83dd104a229c40f882b1dee38cc7778edb01d639b482c8af11dee3f6c74a8a2d0d1503ae2048ecf05ae456c74a832b061103162048ecf1d56555c2b680050302110c77b8e331dde066c18786d9023e4334075865b09d6222a038c847170204b40a8402f80e2179c2f088f900ae0014637800701ba101c3ec86570caa00549ef922706ee0f2401785f70652010c11384cf08fe153c6648252805f001c3ec80dd27be0014062802f077a2ae45e3808b2a9602ec3108256805f1f6406e93df21c611e4946834f082e1c045ab8a9d019a00bc5248b4f16662d1c0e485652301015e176805702b60f147be90fb080e0c0a1e2c16500ad0ec60a6841485db015c0ad8165037d0b8e4fc9114854357b49ef405780ae0c0a132c1f5258a068c0fc80bf0c2a371202bc0570046179c0ad87b30c661dc416a826508064f4408a83af05520f9415083c5249a37dc5958f9b05d909960a6805780ae056c637801509d1015e637815b0c661fd400381fd01ba101c3ec814b0cae00549e88e8718d60ec40d78056825304a400c415b8ee218cc32c80150bce17843d987f5044a0f1c003815504ca100c02593d111be0b8c1d782a907ae056c24942658c6619643fa822504ca0f1e0218a208763179c1e483c7084e100c23c42ed86da0ee41e483270bce17847d28605216a278c17683b1097d0e6e7f08def21f60e6a211c4790de63c9220fc60f02ba429c326441ba4422d9220cc24f1b350fd6adc823687e708dc404402b80563d82004c0091da50626004818881fb002407e40cb8012032a1f8c02b12810fbe004886481030024040413f801204fa1f0c00910d10c96015832487b300ac3b643d780562bfa0e0c02b0381081e004820687a300244aa43cd80122cc20b1c02b02c50f2e0158988879300ac4f54029801200a21e3c02b11c50f1601584bc878300ac45143b78012284a1d8c00928810ebe00485b8874b00ac41843a1805620121cfc0090d290e3e0048bc8871700244d6438980122d8214ec02b05390e0e00487c286ef00ac3384371801214321a9c02b0b350d360048c9e86930024360434380562b8219ec00918050cc60158698865f00ac28c432380121af2009c02b00250c2e01584448603002453742ff8056266217cc02b0d650bd6004898285e7002450842f18012265a173c0090ac50b8e01589ae85b7002472d42d9805636aa169c02b136d0b3600484e6805f002401742bf8012199a15dc0091429079601581e4855b00ac68942ab805641d2153c0091a910a8e0048f4e850f002414342a180563a1214fc00918e90a660048dc8852300246d2409f8056027a144c009271509fe0048b1e84ef00245fd427580564bf2139c02b167909be01588f484d30024670426380124342130c0091a41097e00484b484a700243c242038012080a125c0092815090e004933e846f00245064227805631c2105c0091f8908160048aba83fb002487c41fb801226520fbc02b192107d60048d1483e7002468641e7801226320e7c02b190507360158c8a8357002466841a78012079a0c9c0092021061e0048908830b00249f74177805623920abc00908a1053e0158580827300248cd413580120fc2095c02b098d0476015841e822f00ac4ba411380124bb2082c02b12c5040e015945a81ef002490040f58012490a079c02b0b1103c60048e4281df002480e40e1805624c206dc00901b5037e00480e081af002416d40d58012040a069c00913f5033e00489dc819b00244f740c9801227c205cc009140102ce0048a18813b002450b408b8012281a03bc00913c1018e00489ce80ab00244eb404f801227fa013c0091439006e00489d88023286c004c0110496073c004801b212203b401381d50f59009e008824b0012006c84880cd039e03b406980f7009e009c221855100aa07fc01586f909ca008c09a4055804e110c008824b0012424413781cf01da164a00dc04f004e110c03b805502260ef400d908300c6184c04e86410116111c7d5409d804e004403b844300aa0ef403186130936044c00d90830056013c0e782d90ab207fc0c28bf102562e741d4881705a607dc06f8b6b04c63c82045c04f004e01dc32087128037004402a80cd01a600ac02780270886092c00d40638022018c2ac855305b22fb402a804f004e110c03b8c01210610643208fa908be3eaa031c2d917da009c221805524c6022c600908308323ba200dc1d50a9a251c37c801a80ab013c01384430022092c004811d0a9e367c07890b2809f0044125800907ca013ca7e9183023a1d6c01580f11f821d12027c02b0022092c01384430226073c07680550046013c2718645019a100c1f183e505b212748a182d301160eec7d9826f15d9013e00880270886073c02a8023023203341f2804f129a00ac498802d06fd0156013844307ca0044125800905b2104c02a85590996135c04e80cd03fe00ac03181132286055c03480c9165a54cc575409d8012104c0088027088601dc16c8ba32aaa221414840558022092c0048055023a00ac10540558012104c1f280550022009c221824b0226) (ReplayFast.packedGroup 6 0x90a0cec005046d066e002820a832700141024189800a316a0c2c00503f5060e0028ecc82eb00140f34171800a064a09ac005026905960028abc82bf0014a694155800a498a06bc00501ad05360028bec82830014545413b800a2b02097c005180104b60028a84813b001404e4129800a2e42091c00514c903ee0028a24804f001401340c1800a2ee2055c0051559022e0028baa80d700145644061800a2b1a02bc0051811014e82a876b06e6232a025c041059e07fc178402f81f604bc1e54005800a00bc02b80530ee21964317806102ca012c01791a700090186003800507be001401787710cb218bc02b805300c208ac119842280c300bc00280530ee219643178057009600140298479005e1dc432c863105aa015c12880830156202a025c0dd02dd00be1128015000a294c002805318de11fc29c82d508f2181c0d7802f0ee200542f585e10bce012c02b91d1000e067462080dd03fa01840b781f7191e0904115822d0c0a3cec1cb834b138604f416e8a9d15b22d5c5aa947306d2290a030c00500a6182401785eb0bc2012c02b80dd03fa461c00a865702de0b6c64786051e76010c079899d01c20b940f0404b800a014c8c9400b801654ca00cc1c91db21c8476b400b8e42355a002c00b00a6050400c82a9000a01842e54005828200141b88a7280332d04002c1410016014c02b801901ba057c00240198032015c00582d5000a0c3c035401980ae002c16a81af0282012c00c805306ea09949138005211601ae0ba82528097012c091805316d9018606e818280972d040298f908017002c02584d90251012e00581290b56012c0b38123000a178426981cf0032008c1a9816d00fe04ec5398ab900ae094c16a836d1d8a0ef41308b9b075a0b04008404b801604a400c84030096001402983b900c208f40b282d5073605c2030c019001604a42f5821b0772048c2f085ab0caa195c0aa82350472018416c82c515d1002e002805704a604a420185eb0bc2002c02986570caa0064011812307ca0304045877509960f241a98141025a2db45398eff00d60aec03a8d6480d7195c00c81230e1e14d4156871d046608d40358fa5049e0d020a0c165003104ee029844a8117030400c816500ae00142f58129001604b40458129000a015c2f5812d0032008c32b86550cde34c40298f9b1f222caa045c12300a62db453985eb00ae00141e4808b0e3a1804aa283bc8117048c0298b6d000a097c00c83550b8e3c0c04582f306e2091c6788d411b320fb46b940c182520f9420185eb0cae195400c8023244e0c0c10d83c9018213fc2808753053a0c9a060c0190252178401184cb06a6059400c85eb0252100c913821b0caa195c181800500ae094c00580230246014c38c814103d6392418981890182066403a89fd002104a60a680188017002c00cc12300a6001402b8019117a3f0c09d825f18de0a2c094401980ae001412980190276097c1b4822514e500660038057000a048c02987d90032101c045827704ae2f1a00cc019030a015c3b886590c6252420c2c00500ae0b541308253035e1dc447c802f04be001c32c9041042e1da45cd412380ae048a0bac05304d9048e0ba80530f8e0aa2029c22300a6048c3ec8225160104c60d981ad04fd048e0c2813100a628c40cd81232091066e04a8052830b04c410d818502ca564c8188053146207f40a5940d03064d6c91593de830b014c5188a53209104c6005805282333e6c25f400b804610240054053800e014c011800500ae179c2f085eb02ca0b5452983b1009204640c28131050e142c1de413184364264907832f0e39020620c82d080a7105416a8771000e001481890a500a60f7c0408269073e1d5c70e825281ab34e422b8d5e815702ac06a412d87be0a1a060ca7314462ed40608e208253255c5fe8dc2821b035c086831b000e19ac02d80150252307c0984129800e079c09a8299025a0f347c8869f0586066c140410d80b60c8401182f5021a1054205805f06f2052a086c237079a11e408183d721b9016e02d801505ea1052081c237251a0f3202dc01509ba136c1e8823708fe029c2058c0d27bd0166a1d82a2808b035c09a8407249100a602e82c3262a043406e40219d4a001c75a8eab07160f7c20480591d5e1b340108405005211247544021808a2fbc05387d9004207341f0814b00b610ca02cc40900b20f7c00c812908c6135c11340598d9a0164202840905ea0f0492484972ac60f7c0fd802908c6291202cceaf14ae016c02c810308670d3432982f4820703742028045081240c402b84330206110c143438b800e0e2c02b840920624cc41ef825e8867101402280dd020640621c5c2f5080a0e2a216c3df01eb03d402b825e885701240c2414f829e220219ec0df1b7509de05e827706790f7634e8cc3005a497214ec18b05390f5e609866c878b253c9ed426781da099a0ecc16103b107360b081cc8713001406b437782c21cca101c16104050a76116829c869f0584258425b8afe096a187d28f23c90c2624f8c06860715fc1bb417d855e05f2180c273079d0bb61c4958d0602090c24f853f17d50b5e2e98b5481732ecc05c426b8eca192a113c68317ea37ea0e4c0351d71070e09d826a82b7338c57541318112020c52e825102620c5449d412d83fa0374020822102964e441f0824d1966)))) (q (q (ReplayFast.packedGroup 6 0x39e0498b95165602441aa81290042034c31580e7203645dc90a88a916fe2a943f28cb303a642a43a591d481d72e4c595812901262e54308809106aa00840698aeb0a3a12643268a5b115209440bf880d077e1d348c6911d05920b0c16e8215038a03ac5bf885726662a9447d8b8e81d70e8c93a40e58c22440c3cb409395d602441aa802507ba126452d4091965604a40108aeb0122019c443932702e2029477a95150c22008c37b8b948123024452d806715d601b409480d31656024c5c480e517260dfc988956517150396595812900420f748e98b948127034c1238129004218a4347908d17261e741ee88b326d62e52048c06715d601b4094802101a60df41b980d71726174c0488b890ca21e7c45982450f3a2a9408580b5056102460808caf07422e92033c003000d0086069819b00ce00845c981e107b20f7c3c78b9508ea2e3c2ab80911549019e0108b930ede066c0f080d3084e10945c7806710e621d440d87af10061fac0498b8b07b20f7c0f28b9506aa0df41ba87630dfa296caa78b7b15d60ed435b8337034222245af813d0c4649240808cfd1d0e0fe41dc825d2671024e069819b00ce21d43f595b32aca2d7c575867716f5019e0108b93033607842128b8f084e105c3b783dd172a4604552824d012614e41ef806703ca464c07691c3273d024e0cd81e1084a2e3c20b802117260f745ca9181154a1bf43b78517095632cc1ef91930b060992033d5c305de15f4082402181a607840cd878f03360784366806707ee4f4c1ef95651ed610340158a5b06fe0082033c1e107be024c0728557232611d4033915281cb2e3c0f083df154a2cac47d8b95130e473c2aa80a701ee0a249cf40939716296c9888aea812323ec595408f8fe6035a028cc4700a234b201fc9571e1900de1118ad48043000c01093b115d5008600183590006298c1b18af2801f11d4095847e80073aac0108eb508b6023c1e98015070e102c11e8eb3001e02246338eb5004200dc715803f1d5e02440ec80ef109e0e0c6d882e30005024675a8e790e0229d2047c037001e063c715802107a63adc3d28e8d011e0bf4048840701d60602048c0371c560084007818f007e3ad42d283db104a21b40488eae811f003c0c78021006e38ac01f8eb50b4a0f6c412886d1d5e023c048c7a10a21023e01b8e2b0042003c0c78eb70f4a3a3475a85a5227a3ab433a825f023e020c01f83db103e20ac1e9840703023a9c44584eb04f24e72007c021006e38ac01f8eb50b4a0f6c40f882b07a6003c6d8814b2722017c7558e671d4e102c75191af002a120455183290335003e01080371c563ad41e98be11d5e023c65180151d6602d463380e50d3e000e01f85a507b6208442588290f261ea41e9806d254a0d14001800f012602440a3819503221dfc3e287951086043c3238229081617c41f58489094503960728e2a811f00dc75a808f004238ac75b817d1d45023e01080371c563ad42d2808f099a3ab4092914101cb07a4751408f87a62f8405a8e2b1d6a16947588c3908ce003c34f8344806f3abc0108043011e3ad42d28b171442017c01b8e671d4e0f5440f8825104620ac453887d113e34440728ead09aa3adc5e28db1052a3a8a072c2fd163a0b340f180e5068e151c186408f9d6a00842d2803707aa207c806808302ae05040d981ad00860b4c0e084db09aa023c7548eb116e62d0a01bc02107a600dcabf415782c20e0a0a0c141004216941ea8823113e020c97a83a51d51050675b87211d4504de8c881808263022c1ae814082432f0486e40718572035a033c03d040a485c0538b79062e11c421f403dab2a154ca5b824d007a42ac87a806710020ebc06c80ed040244b41554067a38243d42a9876b049a1f2c057820e806f0f4c033400d801a03147798ef7006e3b3c77786d51dea00042cf84051db6176444b88a7050100de01b800d1dee03140cf8ef2806f00347198ef7150220944538ef5170204842b8400d806e00340a540678836055c232400d80e2019c7768eef1dee169c02e805f001a39b476d94a31a22110c2db403780ce3bb477780710082063c0db81b3035a21fc3c384431dee3aac36c865d0b4e0f5441288a710da1a2c86a81a5006e3b6a033c00d0262003477b80710b4e4ab426781371d560b3c18c8ef508863a5475f8067260622ea09bc2fd1dde01c477b86d91de23bd4232871f16523412006c161001901c677b8ecf000204dc204840513363bbc7798edb0daa176444b88a70ae20bf47a881b700e10a060468b8112b505e61c491c121ea4d440bc888684ef125406b426f83460fdc0d7426d88f20672132c55709c103ee514861101f509867e580d284bf38ac010881d2212110c0c08920821b0de41fe403d8aaa152c086855909ae136c2f785e50e2e037c1548a9d03ce36ec7678e15007a11a481f410d8d4e1cbc398869704de243417c4005800a043202dc00500b5040e0028102808b00140224257800a0bb205cc0050171094e00283f2848700141fa4241800a0fba09fc005027d06060028180847b00145884207800a081a11bc00516a508b600283d0844f00143c64225800a0d32111c0050691086e0028e1e8417001417a4205800a0a6a0fdc0052b1907de002838483d7001417041e7800a0a9a0f0c005053d073e0028298839b001414841af800a) (q (ReplayFast.packedGroup 6 0xa22057c3210462008202ec01d0046024402e93910266035c0128251059206f452e839919ae0c845724047803a008c04880470226037c13480af2722035c12d801305f6170c1908252815f008c45687011476065c0df803c814f02bc06180af014e024426b8047037e009419a8a5d1efa2c94014840509a22de429885c30e7a095c44340af814e02442d684d7008e0eec06b82cb0ee602bc1b98b9f06f2170c3578021041605e2057c1b90a16029c4569391147606641ef803c814f1374048c0d70046007416582c9010304141dd83b901b5011e0408047014e024402e93df00824e4406b824904e6045c16482148123035c16482cb008e0074040846f015e2f544cf870107760ee406c80db0ee6038419f824f04e208542ff852d01221c52070ce07081d036e20e81190041036600a85bf083a0564193802081a7017401583c6816b492406b40af97aa008c154408181ae0b241658bd50552029c8ab80df04d2008c003824d12b20eec04080af0d0a0832023cbd5055100f601e8a728047008c2c18047029208ec1268618808f05841288c3704fd008e0b680df00460c7c4c9837b06da0ddc02380db012a029c07780d719e6012c07e8237019a2b645248b55012f1a3c5a3404b82ea064c0e78135035e0eb451d8ec900ea00ce308809c8047072c003401d803a077c0e980332ade028c9ef8007045608cc13f900b0046012c4084023804200740e980a327be001c0ef80332ade08ac119827f064e008c083403381ce00740e980a327be001c115823304fe402c11a803301ae025c3aa82d1016a125c70385970042012c20e40b5803a08d40e9822b046609fc12580a320164f7c07380970eaa0e3406b82d1217e418c2cb802104824d42052c3ab0ba62d6a04bc01d03be028c115803301ae08d40e9824b27be001c040863f27860e4c119827f217e037c173900b08ea035c16580df08e212543ff8945012e0f9c12080e4812f005404b4033803a074c05193df0776001a00ec01d000e00cc1268cb308ee1d2c0ec839680670074003822105ee094418a8396803b00cc00e80a120160254025801d00ca028499991b301ae04042208033045e08e413f809505ce402c0dd8097812e142c4568887147606640e74097826a087a00ec033003a03c41338390803b025c01980df0886025400e80a500460ee410a80b50b2e0cec0c58021232e406420a40b5812a0a248b68391076e012a052c01d012e0294010836d0066025406b80b5072e1d541688e07168902d601982890496007404b80a500420db41dc8215031a0eec06b8327076e3e9c0d440a585fa20441bf833b1535025e019809505120de4128837306ee008405288110a7a1f5404b40a586f20dcc128802325b600cc04a839100930edc20a4033803a039c05a824d09e603b429c8033051a012401080a506e60eec08887d500ca10745598301195e19e401183950df6034c0fb81eb15b22c5439383a90fc5034e0aa9532814b01240108033014a03b4279824d003a11dc1bf8065079e021419f818b01c220448cb80d900464b14ab581250079019616280d6809300cc06b82c509e6155c019824d09e60f3c1bc847701da10ac02483270097008c20a404982260de41b68269031a10ac1dd80d703520c6c7d34033849a012c1bc836d01ae13cc23b8e0b0636075c9158755236600cc1e782d100ca32049c984cb20c500ce080856127ee00cc06c8049033a221c10f404ba4561d2c06b87551c1603b4279824d00420af4080804b002a2e042ab819c80970074279922b0e9609343aa8e0b057a039c06b8101004203b40258b81039a04d40d783a91d95012e076824d1912043c2ab83730096105200ec76f023e0dd41be837b0b06034c12684f3005a03ec70588610242007429d811281f7035c23b858300421f541628ab3079e155c0898269031a090c9a840d3823e0dec2c1802106fa0dd43b78289012a048406b83b90faa00b40b882c507ba2acc609919701a603ec5b48a97024b2d2ca8f8c630412351a07dc12d01d603eca998a1e81a72a740698a4882430dec01083750ede00b41c8916d0dd1047e3b78cb3173e088207dc0eb01f5043ea6585570225041665180f786520082075c063151223ec54140e78e12002485540e5aa2a221c56c40d3851e2d5a068c597004101a601e8a730aae01a40e7812d00c6292451b8a79000218a41e98475082e41dc41f88a926d6457c0694069807a29cc1f48557049a039406880d72492040424a8069181a04843f940e5807a464c539403d807a04b205ec4a10ec615041d684b31166236c8b9403d80c6128405e80d701ce2a242a98a8301ca018c51b830914f200f424a40e781ca29243098063017e12840738a370c9a22ac3ef80eb14da0e8c15b40eba6660a3415940e79492018c0758a8301ce29e2075c44301ca1b34524861300c602fc25080eb01ae28d42e984951faa36ec0b2907081d7110c0728a4900c6128406b8a37083e0e8c1d48a6d0042165c3ac40e581ca2a1a073c7630c261212072ca4901a6184c03180bf2b9200841d482b70fc223640ae80931505034e5439597151102f622180bd0679024e12681d50a9a0874003847703fa03740bb40918aaa264c35382fe80432cac0488355025200840698093172a039c5af80eb15d62e7c9b18a5b154a09848a683ad01c9) (ReplayFast.packedGroup 6 0x448c08c800080d302441dc80d705920b2c040803f9912028c0f9403786f20dec1b680bb0122078c06b896f0422293421781d100d23f7406b82b9058e18fc16591232a661ff448080372a7a40242218292806f54cc31f803d0b1e00dc01f8c6301a902ee01a83d301ae02ec1d783b719e600040e780f5026902ee2178237153a2d442e98a4b019201d46a381e91a7102e676a8e9d141238da054d1ef064d02860008cfd0339027e1bc802081370de40024085858a0212049c8f703f101e600a8005036e0224335807901ae297440a8077253a25fc72c80f902022b943a983f1292101e61be800480ef0b141758cae80db06dc041808905fa2c944ac928f21e6417c164857b0b0e32bc20e86af023a32548aa406989ae020202dc1fd17ee01648c98180809b00840fe8015080e00b40c488111316222a025cc1d004101062008020800b2b6406b82b900962a5c126823d000a076c02d876300820134ae48093005a00845878c3d075248cc57988d1101a249c57e81d3003a02441078ec71be6080c26c80db0b950136020804b152e093456c8005009a2bf40e9801d0122494c10784db02b60c4a026cad901ae011c11e800503b601dc02d876307020e8c2e88f9311b255ac457864f16160fdc03c404195b2035c11e800503b6012c54b807700b61d8c29c804d15fa3c4c1d983a300822c4c7c9956b2b6605d458586290c9e223445586cf26a501060258a970a72031c581804d15fa0f7c06b823d000a076c02d80410d9a57243b78093005a00845878c3d0c7a2bcc56888cb05be0ccc79b8ee51e65016e0028b14809b00748da404b80ee003c56c4005800a061402594b7009a0f741bf805b15b255ac02390890ab230d202dcad901ae093402bc0210a163e44162808501da465a026d58f000a0614025c323067900164888005296e156c7298ca703da2b641ee8c4f0e0a011c1bf8ccf0095001603b8a97000a2b62020c06300d20102025d56b0e51010650f800f1455007e1b68020801f003c00381e3000a003c020804b0176011c122804d01961ff400f404d83c60014007804100960aa406b804d21ba0394136404d8082003c20a81e3000a012c15483b907761034016801502ca062406b8065009a046c2e58f91048a0a5c609805707ee007c03a805b07f6027c4d9837e80b741a4075815e80af47a40ce404d858e013420e80810042165c193809b035213f4174882e8097001c00e80230772015c20a840d005a059406b85bd24220394850804a80af0f7c06f4041a9160074020802d02ca48444434041a916078c02d401f817a08f2007c057001e02ec6dd801f001e01b400280bb048a078c00e804127be06ac05080a9177a2fc41d981c701d21e6c0b9821504a22c02054c0bb02161e74459804703c64dac06b8623071d007e03680bb001e042c3cb87b7000a011c12281e3029a03a40888dbb01be007402093df018245a406b8539071e1d5490d400f800a02ec02b81af075a003c06180b8801f001402b81af075a067405d8047048a078c0ba800f093e18443b188fb17d6007c46e8a710a72032c00a822d08fe008c9a4400f838e001402b81af075a067403680bb048a078c0a680e902121e5c3db916903e214e40fd813d07be48dc23f824b001d015e02b838101ca035a02bc0b5000a02ec023824503c6015c06b863f054202f46d98a45075a10c405485d3181502f605e8b14816b101c05a405780ae03041d680c3803a36ca054c1e306f6030c00fc0951b65001600281e30ed6415406c94790e6a03ec01182a90dee02a4396801f0eba0f1a07dc1050102019404a82a881b3001482a876b03c6240c39d80070772012406c801700120aa200bc3b90ed61cd4a3c890320aa1bdc054872d01f6005c11f89d501fd03663b587350e0a4154394873b28f2240c1ee818f00ea066406c82a90dee02a407d8cd5099e55ac488948300b90366011827d115901262e5827d1475001600a81e301b200148928021009202540124049874e3b1c0c781e3008e001ca8f8d59044e0ddc15c8e2d028a014402482b4800b078c06c8015000a016a07ac50b14760664456405b910e0bdc0244005802a078c00281cf025a016c01083a708523b1a002c01503c6001402d802104762da202dc331054257b40834005800a016c5b4802081b3005405d82a92916045c06c840b022a082a06cc69d1f22047c00a8119080a1aac8e7802101ea2da402c80d8823f182401e4119882a104c11283f70415045e892949f0041044e35580208223015c1d680bb03c607ec4c8812e821f058404840b189ba02c207fc911007903f61bd802081f7020420e905520c206d401040cb8196100c20480fb01ad032e1e9800115b20f7c1f280ca81f7492410340f1847a04c41b4835f0245002e005951e81df059c01040e78c524cf4807883c817b184406b8077017602f447d850716062c3c8bc8b0a81cb011cadb40db808e1f3a06cc0ff1f21030e1d38020806700cc00840af82da0082053c9110041024600e896c808f05c402382a880bb067499340478122011c1dc80d705920eec165877300ba005405389c90829017618d8d50808f00749c78091004602bc335805d002a029c8fa801d137e1c044568047088628ec0cb88d310521e0406182fd10f2078c14482fb06560a141b540c3803a008c839935b04ca))) (q (ReplayFast.packedGroup 6 0xae01780cb002a001c0c0804500620944028802b018a003463484788063001c022800301ba07f401880c501a60c1c777402f800e010440394b7006a00bc02d4041800e08dc56c80790082012c5aa85d300060224041835f166603441a18de91d8d01e656c80071492000c1ae8369166630f45aa407782762b1456186110db63c32032c06508f100be0008003162e001406e8a71222a01dc017811309b6248c10c872506c101de538899b00f6149c39085711176209c03b808707aa110c09c8b5880ef10b412c407385fa0212010c09b004101be054802080af035c17e8056809b0bf4026406d85fa4222029c2fd00a501a6086802080cb058c010405f85fa2962009c01301ad016eac2802080a3054c010404385fa0b32020c0d7183e008201fc2fd1ad100ee17e8212807331340104037ab66035a01ad125004100be18e802080170bf4a3c805310210006005800105fa0ee401a803701ba07f4002803902a203cc02181a700b6137402f83df07c609645e9802f041500e601b800503fa01cc1dc82fd0072052c23b805f03fe00ec9cf9099064900ee02f8259078a325c1054039806e00140fe80dd07760ee417e896d1bca51fc01c90dd0fee014201cc2fd0552079c12c94d526a100de0d88b790aae0d3a01ac00b00020bf401a81b7163900d6005803501ba4f7c06b800b007e00d400281fd01ba0eec1dc800105fa010401d82c50f7a10741b78e87232e01948e7803700d211e44b3935104ea1a8401c83a904dd01a617e844d06fe00e491383a9034500de7168ec9006e086a032c0dd11420146093806c80770ae401d91f505521fcc54e881907b6207c4119007113e4c341d5934f25ea014422184c51c4e25f46d74051953a00f403481430dd2397471840418572002c01f803b07760ee400082fd008e2c9403282c905862a7411b8041243e1e8c40f9007261a4d3c3239350807f002c202808d07be00fc06b403580160254113800100160dcc028885106fa0bf401a807700f20aa4034403585720004005837300a2214401d803506fa2d2c90f87a3103e401c03791cf00da023c0808187014501be17e921700de061c89782a5074232ba037c2a9153a08dc98680a5200101b60ce935080a3002c202808d07be089c01fd24900ba108201ac3b900162c6c1be83730776000417e8047164a4a3c03282c900da09ec6cd841d011a2b9438489c900d22a42005c00b006a03b402883b9007e1052028c00b006a03b400082fd102201940288005006a002c07683bb07720dcc0374035801600d49cd89bb042100d6005807305620ee4000803500fa01fc20a4085899e46d4839407f87be0f9426984d910d61fbc7f384f107fe082c21c8e6d1dea3bcc77b8eed1de202b47704035801601cc15883b900020bf403280051022187c0b580350822449c703809925bd00d6408959505620f7c01a84d91a7a0aec03a803c80fb0144002405998ee3bba01cca9d07562d5a005c00b00fa00e2005c03900b20004005800513760146a8f8d4f02d2355c14183111c49002e1dd83b900b2000417e818f231e0dcc85f806f25b6014406b82b9001645fc8778a9080df06ec0bd90bf231e000417e8811083a14f416380d680730164000803906fa0dd40a7800500de547c011809280df54d417e805120ba15ac03f84e08073016401c806f01ae0014a8f95332246000417e837f010a008c66787fd055e07e2037c03900b2035c1b9818f00020bf415c800b06ee01bc049d535085e1d043fe403980b2000401c800500a2035c042c00529b2448c00082fd06fe0ee40428e1d03f22d5c61a908880730164000803901ad0146028951e8073063c17e82b9001600e4037d17f186a2a4201cd18f05fa24741dc803925b601465a58d89060a014201cc3b9037605ec85f918f05fa24741dd8c19083a0b1c29e400baa3e07246ac80390015016602c807d00b2000417e806513762042032c1dd05920b2c1b7405980de019400082fd0b060162040cec91cf6113c75e406580ca01be1ba91e280cb011c000805900de01948348005010210444278237014213540498f011e0636fc7418ed12656173c80240a1846e0b5c6ff408189ba134c01a80b107be187c69d8d63205e068c15f80750756288a032ce070822137401a82fd0e76358c03f935f1a95016600082fd00b20dfc19c919702324d4202cc3b9008e0bf485f81bb06e62c6c6fa88d520c60b0c1c88b4b006a08dc54e8a910ba617ea028cd470506389201bd30f1d8d000601080010135002e7638d5900a239a2000c02106da002c01b8059034e017c06b83d309b2134c1ef924900020284071822c806f00841bc800b006e01949bc814a80cb0194048800b004200dc1bc80dd0772035c4b7808105520cb486e812702064c9a040c09103c600848fa836d06f608dc01080a906360b5c05c40658042002c040803706f203749ef837b01ae01a41dd82a9058e3e6c03294230616259a040c37906f600dc06e93df00d20aa4032808081472284093408186f203749ef82a900ba049c450831b0b8901a611b8a9d05ae2d4201bc0d707a61014924820b0001002e010836d006e0c6418f802300d20384a9987fd2a4636240058d570cbe1a32034c03702da00d41b68037004610bc54e91e30ffa07bc26c9534806f105401b837906f60db405d83d300d2) (q (ReplayFast.packedGroup 5 0x19c00c8003008e00341b3835b06ca018c48e80ce800b019c00c8003008e00340028b9f16260d5c48e804e800b000c006806306c60012001c019001e007c00680210d9a001c0018365000a020c012800500be004c54c40218032003c00f800d0042001c0018083173e2c4c1ab80251596004c5d640218032003c00f800d000e0014001835706c6008454694b7144d008600f802d187a201c534401f801a00840118007003e08f2011c0210032003c0068029000e08f4001808306ae008c0e180130115008e030802d004500a6010800d025a001c00283630005008e0308c3d0155008600c89490019006600c80cc803f0d9400140198042000400a800d0776007c00c8b5728f2415459c80230052002c1b9805302c22ccc54e82df073a3a3a014cad916aa08dc2ba8a4903f21a3cab28b46804737dc31b8d3a8043007c006800700062d541b28ad8803f0064006802d0002001c4038c3d00062b7c1ab8b368033003400c801f0772000400a818900420dcc011803f1022058454e83ab1d961a045aa40238002005400681b7008a2e02010c00d0032007c00080150056173411b857503f25594913813507d6039c5a3401f80e200340038003257600ec1288083011229740bf83bf0026008c3a68a9d06a2309c1d5802918d207246d980b701010066006802d173e000461e80071482000a006c00d0002005401780fd02ca032c2e6801f013e006401080310023415400840318e5200440fa89030e761554037800900ba133ca414021801e008482a80311589008600f80cb006a008404f801f001e032c03780230552437413b813700ba172c0538d7e803300cc00c809d0c223b241d683a300aa00c401b4019801e006409d80af012201ba00cc00f0e2e060c00c83c30056011c5498611191a3b247888e7507461c6c367867b04aa00dc00e8dc5017e23f440f86250d5209aa01bc035156100ce059800f0066007418980370062018201bc6111d92371439180bf1e122f6c2ab82628067003c0198061006b02bc03740338c223b241d18bba805f0034000801501fa027c01080cd005e2d5c39d80cb014e00245a0803d030201d45c2402f819a2d54017802a806302bc048402f83f208dc01b8097149100ae7818ec30e423c12006c02b000e0034041802f019600540c080f700460192017c047000e022401a8003009600bc077888f14e201a4019800f00ed00be11e8b13005e1b6c0ed8f0c805f016411e400d8056001c00180dd005e0054016818102ca02d409f800d02dd00be00280070006011c4478a71009600c4308802f296e088488a82af148900c60af821701e100be1b080390345) (ReplayFast.packedGroup 4 0xe00140018019000200b40068949002e009a003c0190006000400a800d0012063c003800b0032000c0008015001a00241b98007031e00140658a93008e006c1d38e69039221445d78377036e172a004c0050006000400a80110006003400c8001005a15d40028165008e1ca403681f4800b001400b80090032000c0008015001a003c009818f000e002c0354013800a005c0048019000600040168165002a0034023857500264154394806d02bd005e00c8003000200544a5800c801300640018001002a0034004818f000e002c00c800d0012001c0078949158900260068019000600044a4802d02ca005402385750026415439d872900da321400480bf0c263712009c01900060034000802d0aea003c1dc8047158a015c00981a2800b001400c8003000200b400683b9008e003c03080070aea015c0af801380da333c817801d00e60242002c00d0032000c0008949002a00b40078005031e001c565800b8016005c1bb82a8800f000c1b98001005a062400a800d02c2043c9608810800b0064007800d000600044a48015005a0014546803d1ca6289a002c003001a0064000802d12922c4c00a80cb077601d4002890320aa1cec0248043009a0602002c003000200b46054003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38351 : (runProg 6 (evenMask 217) (s38351,get4 s38351 0) p38351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h18 h48 h82 h84 h86 h88 h94 h96 h100 h104 h106 h108 h112 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s38351 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z708,(R (R Z4845 u48 48) u112 112),Z708,Z708⟩,⟨Z1817,(R (R Z5863 u48 48) u112 112),Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R Z6999 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3756,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z979,(R (R Z5043 u48 48) u112 112),Z979,Z979⟩,⟨Z1977,(R (R Z6212 u18 18) u82 82),Z1977,Z1977⟩,⟨Z2978,(R (R (R Z7195 u18 18) u82 82) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z346 79),(R Z4058 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1291,(R Z5280 u84 84),Z1291,Z1291⟩,⟨(R Z2237 u108 108),(R Z6612 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4462,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1447,Z5529,Z1447,Z1447⟩,⟨(R u113 Z2528 113),Z6821,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,(R (R Z7712 u94 94) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z734 15),Z4909,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1894,(R Z6011 u108 108),Z1894,Z1894⟩,⟨Z2779,(R Z7032 u118 118),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z221 65),Z3814,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1071 u86 86),Z5100,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2046,Z6272,Z2046,Z2046⟩,⟨(R u106 Z3005 106),(R (R Z7226 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4174 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R (R Z5323 u48 48) u86 86) u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2327,(R Z6667 u118 118),Z2327,Z2327⟩,⟨Z3195,(R Z7360 u118 118),Z3195,Z3195⟩⟩,⟨⟨Z586,(R (R Z4608 u48 48) u112 112),Z586,Z586⟩,⟨Z1508,Z5640,Z1508,Z1508⟩,⟨(R u49 Z2544 49),(R (R Z6876 u108 108) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,(R Z7739 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z758,(R Z4939 u86 86),Z758,Z758⟩,⟨Z1923,Z6108,Z1923,Z1923⟩,⟨Z2855,(R Z7063 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z267,Z3859,Z267,Z267⟩,⟨(R Z1154 u24 24),(R (R Z5187 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2116 106),(R Z6444 u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3056 127),(R (R (R Z7242 u18 18) u82 82) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z470,(R Z4258 u86 86),Z470,Z470⟩,⟨Z1376,(R (R (R Z5386 u48 48) u86 86) u112 112),Z1376,Z1376⟩,⟨Z2368,(R Z6726 u108 108),Z2368,Z2368⟩,⟨(R u63 Z3235 63),(R (R Z7641 u94 94) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4718 u48 48) u112 112),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1659,Z5707,Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R (R Z6913 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R (R Z7801 u104 104) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z917,Z4983,Z917,Z917⟩,⟨Z1939,(R (R Z6175 u18 18) u82 82),Z1939,Z1939⟩,⟨(R u49 Z2930 49),(R Z7168 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3881,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1259,(R Z5208 u84 84),Z1259,Z1259⟩,⟨(R (R u106 Z2184 106) u108 108),Z6556,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3099,(R (R (R Z7265 u18 18) u82 82) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u106 Z498 106),(R Z4310 u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1404,(R (R Z5439 u48 48) u112 112),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7679 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z669,(R (R (R Z4780 u48 48) u84 84) u112 112),Z669,Z669⟩,⟨(R u100 Z1751 100),Z5815,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u100 Z2679 100),Z6979,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3579,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z718 u94 94),Z4874,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u100 Z1860 100),(R (R Z5870 u48 48) u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2757,Z7010,Z2757,Z2757⟩⟩,⟨⟨(R u100 Z182 100),Z3769,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z995 u24 24),(R (R Z5053 u48 48) u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2003,(R (R Z6223 u18 18) u82 82),Z2003,Z2003⟩,⟨(R Z2988 u42 42),(R (R (R Z7200 u18 18) u82 82) u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z374 u24 24),Z4086,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1298,(R Z5284 u84 84),Z1298,Z1298⟩,⟨Z2252,Z6628,Z2252,Z2252⟩,⟨(R u127 Z3154 127),(R (R (R Z7288 u18 18) u82 82) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4498 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R (R Z5562 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2532 113),Z6828,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,(R (R (R Z7716 u94 94) u104 104) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z741 15),Z4920,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1901,(R (R Z6036 u18 18) u82 82),Z1901,Z1901⟩,⟨(R u63 Z2814 63),(R (R Z7040 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1084,Z5121,Z1084,Z1084⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z6288 u118 118),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨Z3009,(R (R Z7230 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z434 65),Z4186,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5331 u86 86),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2338,(R Z6676 u108 108),Z2338,Z2338⟩,⟨Z3199,(R Z7463 u108 108),Z3199,Z3199⟩⟩,⟨⟨Z590,(R (R Z4636 u48 48) u112 112),Z590,Z590⟩,⟨Z1518,(R (R Z5649 u48 48) u112 112),Z1518,Z1518⟩,⟨(R u113 Z2569 113),(R Z6894 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,Z7744,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z785 79),(R (R (R Z4948 u48 48) u86 86) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1927,Z6140,Z1927,Z1927⟩,⟨Z2873,(R Z7116 u118 118),Z2873,Z2873⟩⟩,⟨⟨Z272,Z3863,Z272,Z272⟩,⟨(R u88 Z1161 88),Z5191,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,Z6472,Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R (R (R (R Z7246 u18 18) u82 82) u94 94) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4280 u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1387,(R Z5395 u86 86),Z1387,Z1387⟩,⟨(R u106 Z2379 106),(R Z6741 u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3247 63),Z7648,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4728,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5793,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6920,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,(R Z7815 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z926,Z4990,Z926,Z926⟩,⟨Z1943,(R (R Z6188 u18 18) u82 82),Z1943,Z1943⟩,⟨(R u113 Z2946 113),(R (R (R Z7177 u18 18) u82 82) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1267,(R Z5226 u84 84),Z1267,Z1267⟩,⟨(R (R u106 Z2188 106) u108 108),Z6572,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3110,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3110,Z3110⟩⟩,⟨⟨Z502,Z4370,Z502,Z502⟩,⟨Z1414,Z5479,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6761 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7687 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z688,(R Z4790 u86 86),Z688,Z688⟩,⟨(R u106 Z1756 106),Z5826,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u100 Z2687 100),(R Z6983 u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z722 u94 94),(R (R Z4890 u48 48) u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5960,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2768,(R (R Z7017 u104 104) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z195 1),Z3793,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1045,(R Z5059 u84 84),Z1045,Z1045⟩,⟨(R Z2024 u104 104),(R (R (R Z6228 u18 18) u82 82) u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2992,(R (R Z7217 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4108 u48 48) u112 112),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1307,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1307,Z1307⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),(R Z6643 u104 104),(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,⟨(R u127 Z3165 127),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z569,Z4506,Z569,Z569⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5581 u48 48) u112 112),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2536 113),Z6840,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,(R (R Z7724 u94 94) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z746 79),(R Z4928 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,Z6080,Z1911,Z1911⟩,⟨(R u127 Z2837 127),(R (R Z7045 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z5134 u48 48) u112 112),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2104 u42 42),(R Z6332 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3018,(R (R Z7234 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),(R Z4204 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R Z5343 u86 86),Z1356,Z1356⟩,⟨Z2343,(R Z6695 u118 118),Z2343,Z2343⟩,⟨Z3215,(R (R Z7586 u94 94) u118 118),Z3215,Z3215⟩⟩,⟨⟨Z599,(R (R Z4680 u48 48) u112 112),Z599,Z599⟩,⟨Z1525,Z5679,Z1525,Z1525⟩,⟨Z2594,(R (R Z6905 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3436,(R (R Z7752 u104 104) u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3694,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z4962 u48 48) u112 112),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1931,(R Z6151 u108 108),Z1931,Z1931⟩,⟨(R Z2884 u24 24),(R Z7122 u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z282,Z3873,Z282,Z282⟩,⟨(R Z1181 u95 95),(R (R Z5195 u84 84) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2170 106),(R (R Z6527 u94 94) u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3080,(R (R (R Z7252 u18 18) u82 82) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z486,(R (R (R Z4298 u48 48) u86 86) u112 112),Z486,Z486⟩,⟨(R Z1392 u95 95),(R Z5410 u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2383,(R (R Z6748 u18 18) u82 82),Z2383,Z2383⟩,⟨(R u127 Z3251 127),(R Z7665 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4748,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5804,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2662,Z6929,Z2662,Z2662⟩,⟨Z3508,(R (R Z7828 u104 104) u118 118),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z153,Z3735,Z153,Z153⟩,⟨Z961,Z5021,Z961,Z961⟩,⟨Z1959,(R (R Z6196 u18 18) u82 82),Z1959,Z1959⟩,⟨(R u113 Z2955 113),(R (R Z7184 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3986 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,(R Z5238 u84 84),Z1280,Z1280⟩,⟨Z2193,(R Z6583 u108 108),Z2193,Z2193⟩,⟨Z3119,(R (R (R Z7274 u18 18) u82 82) u104 104),Z3119,Z3119⟩⟩,⟨⟨Z506,Z4402,Z506,Z506⟩,⟨Z1424,(R (R Z5503 u48 48) u112 112),Z1424,Z1424⟩,⟨(R u49 Z2511 49),Z6766,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7691 u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z692,(R Z4797 u86 86),Z692,Z692⟩,⟨(R Z1787 u36 36),(R (R Z5834 u48 48) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2701 49),(R Z6988 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3603,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z728 15),(R (R Z4899 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1873,Z5992,Z1873,Z1873⟩,⟨Z2775,(R Z7027 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z206 1),Z3799,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1064,(R Z5072 u84 84),Z1064,Z1064⟩,⟨Z2029,Z6244,Z2029,Z2029⟩,⟨Z2998,(R (R (R Z7222 u18 18) u82 82) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u88 Z393 88),Z4136,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1317,(R Z5311 u84 84),Z1317,Z1317⟩,⟨Z2317,(R Z6656 u108 108),Z2317,Z2317⟩,⟨Z3182,(R (R Z7348 u94 94) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z580,Z4600,Z580,Z580⟩,⟨(R Z1499 u95 95),Z5589,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2540 113),(R Z6858 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3394,(R (R Z7730 u94 94) u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z751 79),(R Z4934 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1918,(R Z6096 u118 118),Z1918,Z1918⟩,⟨(R u127 Z2847 127),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z260,Z3847,Z260,Z260⟩,⟨Z1129,(R (R Z5161 u48 48) u112 112),Z1129,Z1129⟩,⟨(R u106 Z2110 106),Z6420,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3045 127),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4240 u48 48) u84 84) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1369,Z1369⟩,⟨Z2348,(R (R Z6714 u18 18) u82 82),Z2348,Z2348⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7636 u94 94) u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z608,(R (R Z4710 u48 48) u112 112),Z608,Z608⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5702 u48 48) u112 112),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2621 113),(R (R Z6909 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3454,(R Z7764 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4970,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1935,(R Z6163 u118 118),Z1935,Z1935⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7154 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z291,Z3877,Z291,Z291⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u106 Z2180 106),Z6548,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3087,(R (R Z7256 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u106 Z492 106),(R Z4304 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1397,(R Z5415 u86 86),Z1397,Z1397⟩,⟨(R u106 Z2393 106),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3257 127),(R Z7670 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4767,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1735 u36 36),(R (R Z5811 u48 48) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2671 u36 36),Z6974,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3521,(R (R Z7832 u104 104) u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3741,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z966 u84 84),(R (R Z5032 u48 48) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z6204 u18 18) u82 82),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2965,(R (R Z7190 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4034 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1286,(R Z5246 u84 84),Z1286,Z1286⟩,⟨Z2230,(R Z6596 u118 118),Z2230,Z2230⟩,⟨(R Z3123 u108 108),(R (R (R Z7278 u18 18) u82 82) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4418,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 Z1432 96),Z5512,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u49 Z2524 49),(R Z6807 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z7704 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z697,Z4817,Z697,Z697⟩,⟨(R u100 Z1797 100),Z5856,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2719 49),(R Z6994 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z710,Z4848,Z710,Z710⟩,⟨(R u100 Z1847 100),(R (R Z5864 u48 48) u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2745 113),Z7001,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3763,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z980,(R (R Z5047 u48 48) u112 112),Z980,Z980⟩,⟨Z1978,(R (R (R Z6216 u18 18) u82 82) u108 108),Z1978,Z1978⟩,⟨Z2980,(R (R (R Z7197 u18 18) u82 82) u108 108),Z2980,Z2980⟩⟩,⟨⟨Z349,(R Z4060 u86 86),Z349,Z349⟩,⟨Z1292,(R (R (R Z5281 u48 48) u84 84) u112 112),Z1292,Z1292⟩,⟨(R Z2238 u108 108),Z6619,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4466,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,(R (R Z5555 u48 48) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2529 113),(R Z6822 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,(R (R (R Z7713 u94 94) u104 104) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z735 15),(R (R Z4917 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1896,(R Z6012 u108 108),Z1896,Z1896⟩,⟨Z2806,Z7035,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z225 65),Z3816,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1072 u86 86),Z5106,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2051 u36 36) u48 48),(R Z6276 u108 108),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z3006,(R (R (R Z7227 u18 18) u82 82) u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4176 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5325 u86 86),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2328,(R Z6668 u118 118),Z2328,Z2328⟩,⟨Z3196,(R Z7375 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z587,Z4612,Z587,Z587⟩,⟨Z1509,(R (R Z5643 u48 48) u112 112),Z1509,Z1509⟩,⟨(R u49 Z2546 49),Z6880,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3413,(R Z7741 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z759 15),(R Z4940 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1924,Z6131,Z1924,Z1924⟩,⟨Z2859,Z7064,Z2859,Z2859⟩⟩,⟨⟨Z268,Z3860,Z268,Z268⟩,⟨(R u88 Z1156 88),(R (R Z5188 u48 48) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2119 106),Z6448,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3057 127),(R (R (R (R Z7243 u18 18) u82 82) u94 94) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z471,(R Z4260 u86 86),Z471,Z471⟩,⟨Z1377,(R Z5387 u86 86),Z1377,Z1377⟩,⟨(R (R Z2369 u42 42) u48 48),Z6728,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u63 Z3238 63),(R Z7642 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4719 u48 48) u112 112),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5790,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,(R Z7806 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z922,(R (R Z4987 u48 48) u112 112),Z922,Z922⟩,⟨Z1940,(R (R Z6176 u18 18) u82 82),Z1940,Z1940⟩,⟨(R u49 Z2932 49),(R (R Z7173 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3882,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1260,(R (R (R Z5218 u48 48) u84 84) u112 112),Z1260,Z1260⟩,⟨(R (R u106 Z2185 106) u108 108),Z6559,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3101,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z499,(R Z4312 u86 86),Z499,Z499⟩,⟨Z1408,Z5445,Z1408,Z1408⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6758 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7683 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z671,(R Z4784 u86 86),Z671,Z671⟩,⟨(R u106 (R u100 Z1752 100) 106),Z5816,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u100 Z2681 100),(R Z6980 u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3587,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z719,Z4877,Z719,Z719⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R Z5871 u48 48) u112 112),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2764,(R Z7011 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u100 Z185 100),Z3771,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z996 u18 18) u24 24),Z5054,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2015,(R (R Z6224 u18 18) u82 82),Z2015,Z2015⟩,⟨(R Z2989 u42 42),(R (R Z7201 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z376 u24 24),Z4088,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1300,(R (R (R Z5288 u48 48) u84 84) u112 112),Z1300,Z1300⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),(R Z6632 u104 104),(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨(R u127 Z3162 127),(R (R Z7289 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4500 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R (R Z5573 u48 48) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2533 113),(R Z6829 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,(R (R Z7717 u94 94) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z742 79),(R (R Z4921 u84 84) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1905,Z6052,Z1905,Z1905⟩,⟨(R u63 Z2815 63),(R (R Z7041 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3827,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1085,(R (R Z5123 u48 48) u112 112),Z1085,Z1085⟩,⟨Z2083,Z6292,Z2083,Z2083⟩,⟨(R u106 Z3010 106),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4188,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1341,Z1341⟩,⟨Z2339,(R Z6679 u108 108),Z2339,Z2339⟩,⟨Z3200,(R (R Z7469 u104 104) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z591,Z4640,Z591,Z591⟩,⟨Z1519,Z5650,Z1519,Z1519⟩,⟨(R u113 Z2570 113),(R Z6896 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3432,(R Z7746 u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z786 79),(R Z4950 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1928,(R Z6144 u104 104),Z1928,Z1928⟩,⟨(R Z2881 u24 24),(R Z7118 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z273,Z3864,Z273,Z273⟩,⟨(R u88 Z1162 88),Z5192,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2167 106),(R Z6476 u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3068,(R (R (R Z7247 u18 18) u82 82) u94 94),Z3068,Z3068⟩⟩,⟨⟨(R Z483 u42 42),(R Z4284 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1388 u95 95),(R (R (R Z5404 u48 48) u86 86) u112 112),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u106 Z2380 106),Z6744,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3248 127),(R Z7650 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4742,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5794,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z6922,Z2645,Z2645⟩,⟨Z3467,(R (R Z7824 u104 104) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3727,Z139,Z139⟩,⟨Z940,Z4994,Z940,Z940⟩,⟨Z1944,(R (R (R Z6191 u18 18) u82 82) u94 94),Z1944,Z1944⟩,⟨(R u113 Z2947 113),(R (R Z7178 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3886,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1268,(R (R (R Z5231 u48 48) u84 84) u112 112),Z1268,Z1268⟩,⟨Z2189,(R Z6576 u104 104),Z2189,Z2189⟩,⟨Z3112,(R (R Z7271 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u106 Z503 106),Z4374,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1415 u32 32),(R (R Z5484 u48 48) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7688 u94 94),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z689,(R Z4791 u86 86),Z689,Z689⟩,⟨Z1765,(R (R Z5828 u48 48) u112 112),Z1765,Z1765⟩,⟨(R u100 Z2690 100),(R (R Z6985 u94 94) u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z723 u94 94),Z4891,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R Z5963 u18 18) u82 82),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2769,(R Z7018 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z199 1),Z3794,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1046,(R Z5061 u84 84),Z1046,Z1046⟩,⟨(R Z2025 u104 104),(R (R Z6231 u18 18) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z2994 106),(R (R Z7219 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4122 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1310 u18 18),(R (R (R Z5308 u48 48) u84 84) u112 112),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2295,(R (R Z6648 u104 104) u118 118),Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R Z7296 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z574,Z4510,Z574,Z574⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5582 u48 48) u112 112),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2537 113),(R Z6841 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,(R (R (R Z7725 u94 94) u108 108) u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨(R u79 Z747 79),(R Z4929 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,(R Z6084 u108 108),Z1912,Z1912⟩,⟨(R u127 Z2840 127),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z244,Z3831,Z244,Z244⟩,⟨(R (R Z1099 u18 18) u24 24),Z5136,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R Z2105 u42 42),Z6348,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3024 63),(R (R Z7235 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4206 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1362,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1362,Z1362⟩,⟨Z2344,(R Z6696 u118 118),Z2344,Z2344⟩,⟨(R Z3224 u118 118),(R Z7595 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z602,(R (R Z4694 u48 48) u112 112),Z602,Z602⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5683 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R (R (R Z6906 u18 18) u82 82) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3437,(R Z7753 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3696,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4963,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1932,(R Z6152 u108 108),Z1932,Z1932⟩,⟨(R Z2885 u24 24),(R (R Z7123 u94 94) u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z284,Z3874,Z284,Z284⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5196 u84 84) u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u106 Z2171 106),Z6539,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3083,(R (R Z7253 u18 18) u82 82),Z3083,Z3083⟩⟩,⟨⟨Z488,(R (R (R Z4299 u48 48) u86 86) u112 112),Z488,Z488⟩,⟨(R Z1393 u95 95),(R (R (R Z5412 u48 48) u86 86) u112 112),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2384,(R (R Z6749 u18 18) u82 82),Z2384,Z2384⟩,⟨(R u127 Z3253 127),(R Z7667 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4751 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,Z5805,Z1712,Z1712⟩,⟨Z2665,(R Z6939 u104 104),Z2665,Z2665⟩,⟨Z3510,(R Z7829 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z155,Z3737,Z155,Z155⟩,⟨Z963,(R (R Z5025 u48 48) u112 112),Z963,Z963⟩,⟨Z1968,(R (R Z6199 u18 18) u82 82),Z1968,Z1968⟩,⟨(R u113 Z2956 113),(R (R Z7185 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3994,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1282,(R (R (R Z5243 u48 48) u84 84) u112 112),Z1282,Z1282⟩,⟨Z2212,(R Z6584 u108 108),Z2212,Z2212⟩,⟨(R Z3120 u108 108),(R (R (R Z7275 u18 18) u82 82) u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z512,(R (R Z4406 u48 48) u112 112),Z512,Z512⟩,⟨(R u96 Z1426 96),(R (R Z5504 u48 48) u112 112),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u49 Z2514 49),(R Z6774 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R (R Z7695 u94 94) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z694,(R Z4798 u86 86),Z694,Z694⟩,⟨(R Z1788 u36 36),Z5835,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2706 49),(R (R Z6990 u94 94) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z730 15),(R (R Z4900 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1885,Z5999,Z1885,Z1885⟩,⟨Z2776,(R Z7028 u108 108),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z211 1),Z3810,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1065,(R Z5074 u86 86),Z1065,Z1065⟩,⟨Z2033,Z6255,Z2033,Z2033⟩,⟨(R u106 Z3001 106),(R (R Z7223 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u88 Z396 88),Z4138,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1318,(R Z5312 u84 84),Z1318,Z1318⟩,⟨Z2318,Z6659,Z2318,Z2318⟩,⟨Z3184,(R Z7349 u94 94),Z3184,Z3184⟩⟩,⟨⟨Z581,(R (R Z4605 u48 48) u112 112),Z581,Z581⟩,⟨Z1505,(R (R Z5621 u48 48) u112 112),Z1505,Z1505⟩,⟨Z2541,(R Z6861 u118 118),Z2541,Z2541⟩,⟨Z3395,(R Z7731 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z753 79),(R Z4935 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1919,Z6100,Z1919,Z1919⟩,⟨(R u127 Z2849 127),(R (R Z7052 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z261,Z3848,Z261,Z261⟩,⟨(R Z1150 u24 24),(R (R Z5168 u48 48) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2112 106),(R Z6424 u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3049 127),(R (R (R Z7239 u18 18) u82 82) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,(R Z4242 u84 84),Z455,Z455⟩,⟨Z1370,(R Z5361 u86 86),Z1370,Z1370⟩,⟨Z2356,Z6715,Z2356,Z2356⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7638 u94 94) u108 108),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4712 u48 48) u112 112),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5703 u48 48) u112 112),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2622 113),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3455,(R Z7774 u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4975 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1936,(R Z6164 u118 118),Z1936,Z1936⟩,⟨Z2912,(R (R Z7156 u104 104) u118 118),Z2912,Z2912⟩⟩,⟨⟨(R Z294 u86 86),Z3878,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5205 u84 84) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2181 106),(R Z6551 u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3091,(R (R (R Z7258 u18 18) u82 82) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u106 Z495 106),(R Z4305 u86 86),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1398,(R Z5417 u86 86),Z1398,Z1398⟩,⟨Z2394,(R (R Z6754 u18 18) u82 82),Z2394,Z2394⟩,⟨(R u127 Z3258 127),(R (R Z7671 u104 104) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4768 u84 84) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5812 u48 48) u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2672 u36 36),(R Z6975 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3524,(R Z7836 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3745,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z967 u84 84),Z5033,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R (R Z6207 u18 18) u82 82) u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2966,(R (R (R Z7191 u18 18) u82 82) u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4035 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,(R Z5249 u84 84),Z1287,Z1287⟩,⟨Z2231,Z6600,Z2231,Z2231⟩,⟨Z3124,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z539 79),Z4422,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 Z1433 96),(R (R Z5517 u48 48) u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 Z2525 113),(R Z6811 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R (R Z7705 u94 94) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z702,(R (R Z4822 u48 48) u112 112),Z702,Z702⟩,⟨(R u100 Z1798 100),(R (R Z5857 u48 48) u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2738 113),Z6995,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3577,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z712,Z4870,Z712,Z712⟩,⟨(R u100 Z1848 100),(R (R Z5865 u48 48) u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2750 u118 118),(R Z7007 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z178,Z3765,Z178,Z178⟩,⟨Z990,(R (R Z5051 u48 48) u112 112),Z990,Z990⟩,⟨Z2001,(R (R Z6219 u18 18) u82 82),Z2001,Z2001⟩,⟨(R Z2986 u42 42),(R (R Z7198 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z353,Z4066,Z353,Z353⟩,⟨Z1294,(R Z5282 u84 84),Z1294,Z1294⟩,⟨(R Z2240 u108 108),(R Z6623 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4478,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,Z5556,Z1470,Z1470⟩,⟨(R u113 Z2530 113),Z6826,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R (R Z7714 u94 94) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z737 15),Z4918,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1899,Z6019,Z1899,Z1899⟩,⟨(R u63 Z2808 63),(R (R Z7037 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3817,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1074 u86 86),(R (R Z5111 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2052 u36 36) u48 48),Z6283,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u106 Z3007 106),(R (R Z7228 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4178,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1338 u82 82),(R Z5327 u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2329,Z6672,Z2329,Z2329⟩,⟨Z3197,(R (R Z7381 u104 104) u118 118),Z3197,Z3197⟩⟩,⟨⟨Z588,Z4620,Z588,Z588⟩,⟨Z1510,(R (R Z5647 u48 48) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2547 49),(R Z6883 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,Z7742,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3686,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z760 15),(R Z4943 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1925,Z6132,Z1925,Z1925⟩,⟨Z2862,(R Z7111 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z270,Z3861,Z270,Z270⟩,⟨(R u88 Z1158 88),(R (R Z5189 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2121,Z6464,Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R (R (R Z7244 u18 18) u82 82) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z476,(R Z4262 u86 86),Z476,Z476⟩,⟨Z1381,(R Z5388 u86 86),Z1381,Z1381⟩,⟨(R Z2373 u42 42),(R Z6729 u118 118),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3239 63),Z7644,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z618,(R (R Z4720 u48 48) u112 112),Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5791,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3463,(R (R Z7810 u108 108) u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z924,Z4988,Z924,Z924⟩,⟨Z1941,(R (R Z6184 u18 18) u82 82),Z1941,Z1941⟩,⟨(R u113 Z2940 113),(R (R Z7175 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3883,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1262,(R Z5222 u84 84),Z1262,Z1262⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6563 u118 118),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3106,(R (R Z7268 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4354 u48 48) u112 112),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1409,(R (R Z5450 u48 48) u112 112),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),Z7684,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z676,(R Z4785 u86 86),Z676,Z676⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R Z5824 u48 48) u112 112),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2684,Z6981,Z2684,Z2684⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z720 u94 94),(R (R Z4879 u48 48) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5872,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2766,Z7012,Z2766,Z2766⟩⟩,⟨⟨(R Z188 u84 84),Z3773,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1023,Z5056,Z1023,Z1023⟩,⟨Z2016,(R (R (R Z6225 u18 18) u82 82) u118 118),Z2016,Z2016⟩,⟨(R Z2990 u42 42),(R (R Z7215 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4105 u48 48) u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1301,(R (R (R Z5299 u48 48) u84 84) u112 112),Z1301,Z1301⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R Z6636 u104 104) u108 108),(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,⟨(R u127 Z3163 127),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z562,Z4502,Z562,Z562⟩,⟨Z1492,Z5574,Z1492,Z1492⟩,⟨(R u113 Z2534 113),(R Z6833 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3370,(R Z7722 u94 94),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z743 79),(R Z4923 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1906,Z6063,Z1906,Z1906⟩,⟨(R u63 Z2826 63),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3828,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1086,Z5124,Z1086,Z1086⟩,⟨Z2096,Z6300,Z2096,Z2096⟩,⟨(R u106 Z3011 106),(R (R Z7232 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4190 u84 84) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R Z5337 u86 86),Z1343,Z1343⟩,⟨Z2341,(R (R Z6684 u108 108) u118 118),Z2341,Z2341⟩,⟨Z3201,(R Z7576 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z593,Z4648,Z593,Z593⟩,⟨Z1520,Z5652,Z1520,Z1520⟩,⟨(R u113 Z2575 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3433,(R (R Z7749 u104 104) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3691,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4952,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1929,Z6147,Z1929,Z1929⟩,⟨(R Z2882 u24 24),(R Z7119 u94 94),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z275,Z3866,Z275,Z275⟩,⟨(R u88 Z1165 88),(R (R Z5193 u84 84) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2168 106),(R (R Z6515 u94 94) u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3071,(R (R Z7249 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z484 u42 42),(R Z4290 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1389 u95 95),(R Z5406 u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u106 Z2381 106),(R Z6746 u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3249 127),(R Z7653 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4743,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5802,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R Z6927 u108 108),Z2647,Z2647⟩,⟨Z3498,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3729,Z141,Z141⟩,⟨Z941,(R (R Z4998 u48 48) u112 112),Z941,Z941⟩,⟨Z1955,(R (R (R Z6192 u18 18) u82 82) u94 94),Z1955,Z1955⟩,⟨(R u113 Z2952 113),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3980,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1271,(R Z5232 u84 84),Z1271,Z1271⟩,⟨Z2191,Z6579,Z2191,Z2191⟩,⟨Z3115,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u106 Z504 106),Z4376,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u96 Z1421 96),(R (R Z5495 u48 48) u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2509 49),(R (R Z6763 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),(R Z7689 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z690,(R Z4794 u86 86),Z690,Z690⟩,⟨Z1783,(R (R Z5832 u48 48) u112 112),Z1783,Z1783⟩,⟨(R Z2695 u84 84),(R Z6986 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z726 15),(R (R Z4894 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R Z5964 u18 18) u82 82),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2773,(R (R Z7020 u104 104) u118 118),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z200 1),Z3795,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1048,(R Z5064 u84 84),Z1048,Z1048⟩,⟨(R Z2027 u104 104),(R (R Z6232 u18 18) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2995,(R (R (R Z7220 u18 18) u82 82) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u88 Z385 88),(R Z4126 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1311,(R (R (R Z5309 u48 48) u84 84) u112 112),Z1311,Z1311⟩,⟨Z2300,(R Z6652 u104 104),Z2300,Z2300⟩,⟨Z3175,(R Z7321 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z578,Z4512,Z578,Z578⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5583 u48 48) u112 112),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2538 113),(R Z6846 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,(R (R Z7726 u94 94) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z748 79),(R Z4932 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1913,Z6087,Z1913,Z1913⟩,⟨(R u127 Z2841 127),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z247,Z3832,Z247,Z247⟩,⟨(R Z1100 u24 24),Z5157,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2107 u42 42),Z6412,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3025 63),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4234 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,(R Z5350 u86 86),Z1364,Z1364⟩,⟨Z2345,(R Z6703 u118 118),Z2345,Z2345⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7613 u104 104) u108 108),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z603,(R (R Z4696 u48 48) u112 112),Z603,Z603⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5694 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R (R Z6907 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3439,(R Z7757 u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3697,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4966,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1933,Z6156,Z1933,Z1933⟩,⟨(R u88 Z2892 88),(R (R Z7126 u94 94) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z286,Z3875,Z286,Z286⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5199 u84 84) u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u106 Z2172 106),Z6540,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3085,(R (R Z7254 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u106 Z489 106),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1394,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1394,Z1394⟩,⟨(R u106 Z2391 106),(R (R Z6751 u18 18) u82 82),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3254 127),(R (R Z7668 u104 104) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4754,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z5807 u48 48) u112 112),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R Z2668 u36 36),Z6972,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3512,(R (R Z7830 u104 104) u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z158,Z3738,Z158,Z158⟩,⟨(R Z964 u84 84),Z5026,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6200 u18 18) u82 82),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2958 113),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3998,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1283,(R Z5244 u84 84),Z1283,Z1283⟩,⟨Z2214,Z6587,Z2214,Z2214⟩,⟨(R Z3121 u108 108),(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4408 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1427 96),(R (R Z5505 u48 48) u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2515 49),Z6781,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R Z7697 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z695,Z4804,Z695,Z695⟩,⟨(R Z1789 u36 36),(R (R Z5853 u48 48) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2707 49),Z6992,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z731 15),Z4901,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1886,Z6000,Z1886,Z1886⟩,⟨Z2777,(R (R Z7029 u108 108) u118 118),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z213 1),Z3811,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1069,(R (R (R Z5084 u48 48) u86 86) u112 112),Z1069,Z1069⟩,⟨Z2034,Z6256,Z2034,Z2034⟩,⟨(R u106 Z3003 106),(R (R Z7224 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z401 u104 104),Z4142,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1324,(R Z5318 u86 86),Z1324,Z1324⟩,⟨Z2319,Z6660,Z2319,Z2319⟩,⟨Z3188,(R (R Z7351 u94 94) u118 118),Z3188,Z3188⟩⟩,⟨⟨Z583,(R (R Z4606 u48 48) u112 112),Z583,Z583⟩,⟨Z1506,(R (R Z5628 u48 48) u112 112),Z1506,Z1506⟩,⟨(R u49 Z2542 49),(R (R Z6864 u104 104) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,(R (R Z7732 u94 94) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z755 79),(R Z4936 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1920,(R (R Z6103 u18 18) u82 82),Z1920,Z1920⟩,⟨(R u127 Z2850 127),Z7056,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z262,Z3854,Z262,Z262⟩,⟨(R Z1151 u24 24),(R (R Z5179 u48 48) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2113 106),Z6428,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3050 127),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,(R Z4248 u84 84),Z459,Z459⟩,⟨Z1371,(R Z5382 u86 86),Z1371,Z1371⟩,⟨Z2357,Z6719,Z2357,Z2357⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7639 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4716 u48 48) u112 112),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u96 (R u88 Z1652 88) 96),(R (R Z5704 u48 48) u112 112),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u113 Z2623 113),(R (R Z6911 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,(R (R Z7798 u104 104) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3704,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4976,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1937,Z6168,Z1937,Z1937⟩,⟨(R u49 Z2920 49),(R Z7163 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z295,Z3879,Z295,Z295⟩,⟨Z1235,(R (R Z5206 u84 84) u86 86),Z1235,Z1235⟩,⟨(R u106 Z2182 106),(R Z6552 u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3093,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z496,(R Z4306 u86 86),Z496,Z496⟩,⟨Z1402,Z5422,Z1402,Z1402⟩,⟨(R Z2398 u112 112),(R (R Z6755 u18 18) u82 82),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3260 127),(R Z7672 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4771 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1737 u42 42),(R (R Z5813 u48 48) u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2673 u36 36),(R Z6977 u108 108),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3525⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3746,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z969,Z5034,Z969,Z969⟩,⟨(R Z1975 u118 118),(R (R (R Z6208 u18 18) u82 82) u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2969,(R (R Z7192 u18 18) u82 82),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4036 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1288,(R (R (R Z5254 u48 48) u84 84) u112 112),Z1288,Z1288⟩,⟨Z2235,(R Z6604 u104 104),Z2235,Z2235⟩,⟨(R u63 Z3127 63),(R (R Z7282 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4456 u48 48) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u96 Z1439 96),Z5523,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2526 113),Z6812,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R Z7706 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z704,(R (R Z4834 u48 48) u112 112),Z704,Z704⟩,⟨(R u100 Z1799 100),(R (R Z5858 u48 48) u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2739 113),(R Z6996 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z715,(R (R Z4872 u48 48) u112 112),Z715,Z715⟩,⟨(R u100 Z1854 100),(R (R Z5869 u48 48) u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2755,(R Z7009 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u100 Z180 100),Z3767,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5052 u48 48) u112 112),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2002,(R (R Z6220 u18 18) u82 82),Z2002,Z2002⟩,⟨Z2987,(R (R Z7199 u18 18) u82 82),Z2987,Z2987⟩⟩,⟨⟨Z366,Z4070,Z366,Z366⟩,⟨Z1295,(R Z5283 u84 84),Z1295,Z1295⟩,⟨Z2241,(R Z6624 u118 118),Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R (R Z7287 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4484,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,Z5558,Z1471,Z1471⟩,⟨(R u113 Z2531 113),(R Z6827 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3355,(R (R Z7715 u94 94) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z738 15),Z4919,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1900,(R (R Z6035 u18 18) u82 82),Z1900,Z1900⟩,⟨(R u63 Z2811 63),(R (R Z7038 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1075,Z5112,Z1075,Z1075⟩,⟨(R Z2053 u36 36),(R Z6287 u118 118),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u106 Z3008 106),(R (R Z7229 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4182,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5328 u86 86),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2330,(R Z6675 u108 108),Z2330,Z2330⟩,⟨Z3198,(R (R Z7442 u94 94) u118 118),Z3198,Z3198⟩⟩,⟨⟨Z589,(R (R Z4634 u48 48) u112 112),Z589,Z589⟩,⟨Z1517,(R (R Z5648 u48 48) u112 112),Z1517,Z1517⟩,⟨(R u49 Z2549 49),(R (R Z6884 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R Z7743 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z763 15),(R Z4944 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1926,Z6136,Z1926,Z1926⟩,⟨Z2871,Z7115,Z2871,Z2871⟩⟩,⟨⟨Z271,Z3862,Z271,Z271⟩,⟨(R u88 Z1159 88),Z5190,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2122,(R Z6467 u104 104),Z2122,Z2122⟩,⟨(R u127 Z3062 127),(R (R (R Z7245 u18 18) u82 82) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4266 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1382,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1382,Z1382⟩,⟨(R (R Z2374 u42 42) u48 48),(R (R Z6731 u18 18) u82 82),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u63 Z3241 63),(R Z7645 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4726,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5792 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6916 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,(R Z7813 u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3725,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z925,Z4989,Z925,Z925⟩,⟨Z1942,(R (R Z6185 u18 18) u82 82),Z1942,Z1942⟩,⟨(R u113 Z2943 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3884,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1264,(R Z5223 u84 84),Z1264,Z1264⟩,⟨(R u106 Z2187 106),(R Z6564 u118 118),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3108,(R (R Z7269 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4356 u48 48) u112 112),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1410,(R (R Z5477 u48 48) u112 112),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6760 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7685 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z682,(R Z4787 u86 86),Z682,Z682⟩,⟨(R u106 Z1755 106),Z5825,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u100 Z2685 100),(R Z6982 u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z721 u94 94),Z4881,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5918,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2767,(R Z7014 u118 118),Z2767,Z2767⟩⟩,⟨⟨Z194,Z3774,Z194,Z194⟩,⟨Z1025,(R (R Z5057 u84 84) u86 86),Z1025,Z1025⟩,⟨Z2019,(R (R (R Z6227 u18 18) u82 82) u118 118),Z2019,Z2019⟩,⟨(R Z2991 u42 42),(R (R (R Z7216 u18 18) u82 82) u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4107 u48 48) u112 112),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1304,(R (R (R Z5303 u48 48) u84 84) u112 112),Z1304,Z1304⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6640 u104 104),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z565,Z4504,Z565,Z565⟩,⟨Z1493,(R (R Z5577 u48 48) u112 112),Z1493,Z1493⟩,⟨(R u113 Z2535 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R (R Z7723 u94 94) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z744 79),(R Z4924 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1907,(R Z6076 u104 104),Z1907,Z1907⟩,⟨(R u127 Z2834 127),(R (R Z7043 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3829,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1096,Z5125,Z1096,Z1096⟩,⟨Z2102,Z6328,Z2102,Z2102⟩,⟨Z3013,(R (R (R Z7233 u18 18) u82 82) u108 108),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4191 u84 84) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R Z5339 u86 86),Z1355,Z1355⟩,⟨Z2342,(R Z6688 u108 108),Z2342,Z2342⟩,⟨Z3209,(R (R Z7581 u94 94) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z594,(R (R Z4678 u48 48) u112 112),Z594,Z594⟩,⟨(R Z1521 u32 32),(R (R Z5676 u48 48) u112 112),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6902 u18 18) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3434,(R Z7750 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3692,Z88,Z88⟩,⟨(R u79 Z789 79),Z4958,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1930,Z6148,Z1930,Z1930⟩,⟨(R Z2883 u24 24),(R (R Z7121 u94 94) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z277,Z3868,Z277,Z277⟩,⟨Z1171,(R (R Z5194 u84 84) u86 86),Z1171,Z1171⟩,⟨(R u106 Z2169 106),(R Z6519 u94 94),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3074,(R (R (R Z7250 u18 18) u82 82) u104 104),Z3074,Z3074⟩⟩,⟨⟨(R Z485 u42 42),(R Z4294 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1390 u95 95),(R (R (R Z5408 u48 48) u86 86) u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2382,Z6747,Z2382,Z2382⟩,⟨(R u127 Z3250 127),(R Z7660 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4747 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5803 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2654,Z6928,Z2654,Z2654⟩,⟨Z3505,(R (R Z7826 u104 104) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z147,Z3732,Z147,Z147⟩,⟨Z960,Z4999,Z960,Z960⟩,⟨Z1957,(R (R Z6195 u18 18) u82 82),Z1957,Z1957⟩,⟨(R u113 Z2953 113),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3982 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,(R Z5234 u84 84),Z1274,Z1274⟩,⟨Z2192,Z6580,Z2192,Z2192⟩,⟨(R Z3118 u108 108),(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u106 Z505 106),Z4398,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1423,(R (R Z5499 u48 48) u112 112),Z1423,Z1423⟩,⟨(R u49 Z2510 49),Z6764,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7690 u94 94) u104 104),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z691,(R (R (R Z4795 u48 48) u86 86) u112 112),Z691,Z691⟩,⟨(R Z1786 u36 36),(R (R Z5833 u48 48) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,(R (R Z6987 u94 94) u108 108),Z2700,Z2700⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z727 15),(R (R Z4898 u48 48) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,Z5991,Z1871,Z1871⟩,⟨Z2774,(R Z7025 u118 118),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z201 1),Z3797,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1063,(R (R (R Z5069 u48 48) u84 84) u112 112),Z1063,Z1063⟩,⟨(R Z2028 u104 104),Z6236,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z2997 106),(R (R Z7221 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u88 Z391 88),Z4134,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1312 u18 18),(R Z5310 u84 84),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2316,(R Z6655 u108 108),Z2316,Z2316⟩,⟨Z3177,(R Z7343 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z579,Z4592,Z579,Z579⟩,⟨(R (R Z1497 u94 94) u95 95),Z5585,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2539 113),(R Z6856 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3393,(R (R Z7728 u94 94) u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z750 79),(R (R (R Z4933 u48 48) u84 84) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1917,(R Z6095 u118 118),Z1917,Z1917⟩,⟨(R u127 Z2846 127),(R (R Z7050 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z258,Z3842,Z258,Z258⟩,⟨(R (R Z1102 u18 18) u24 24),Z5160,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2108 u42 42),Z6416,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3037 63),(R (R Z7237 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,(R Z5351 u86 86),Z1366,Z1366⟩,⟨Z2347,(R Z6712 u118 118),Z2347,Z2347⟩,⟨(R Z3226 u94 94),(R Z7630 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z605,Z4700,Z605,Z605⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5701,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z6908 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R (R Z7761 u108 108) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3699,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4967,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1934,Z6159,Z1934,Z1934⟩,⟨(R u88 Z2903 88),(R (R Z7153 u104 104) u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z288,Z3876,Z288,Z288⟩,⟨(R u88 Z1218 88),(R (R Z5200 u84 84) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2179 106),Z6547,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3086,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z491,(R Z4302 u86 86),Z491,Z491⟩,⟨Z1396,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1396,Z1396⟩,⟨(R u106 Z2392 106),(R (R Z6752 u18 18) u82 82),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3255 127),(R Z7669 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4764 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5809,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R Z2670 u36 36),Z6973,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3517,(R Z7831 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3739,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z965 u84 84),Z5027,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1972 u104 104),(R (R Z6203 u18 18) u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2961,(R (R Z7187 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4033 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1285,(R Z5245 u84 84),Z1285,Z1285⟩,⟨Z2229,Z6591,Z2229,Z2229⟩,⟨(R Z3122 u108 108),(R (R (R Z7277 u18 18) u82 82) u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4410,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1430,Z5506,Z1430,Z1430⟩,⟨(R u49 Z2518 49),(R Z6786 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R (R Z7698 u94 94) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z696,(R (R Z4809 u48 48) u112 112),Z696,Z696⟩,⟨(R u100 Z1796 100),Z5855,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2712 49),Z6993,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z732 15),(R Z4904 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1892,Z6007,Z1892,Z1892⟩,⟨Z2778,(R Z7030 u108 108),Z2778,Z2778⟩⟩,⟨⟨Z218,Z3813,Z218,Z218⟩,⟨(R Z1070 u86 86),(R (R Z5098 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2040,Z6264,Z2040,Z2040⟩,⟨Z3004,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3004,Z3004⟩⟩,⟨⟨Z406,Z4156,Z406,Z406⟩,⟨Z1330,(R Z5319 u86 86),Z1330,Z1330⟩,⟨Z2326,Z6663,Z2326,Z2326⟩,⟨Z3194,(R Z7352 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z585,(R (R Z4607 u48 48) u112 112),Z585,Z585⟩,⟨Z1507,(R (R Z5639 u48 48) u112 112),Z1507,Z1507⟩,⟨(R u49 Z2543 49),(R (R Z6867 u104 104) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,Z7733,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4938 u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1922,(R (R Z6104 u18 18) u82 82),Z1922,Z1922⟩,⟨(R u127 Z2852 127),(R Z7057 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z263,Z3858,Z263,Z263⟩,⟨(R Z1153 u24 24),(R (R Z5183 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2115 106),(R Z6432 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3051 127),(R (R (R (R Z7241 u18 18) u82 82) u94 94) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z460,(R Z4250 u84 84),Z460,Z460⟩,⟨Z1375,(R Z5384 u86 86),Z1375,Z1375⟩,⟨Z2358,(R Z6720 u94 94),Z2358,Z2358⟩,⟨(R u63 Z3234 63),(R Z7640 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4717 u48 48) u112 112),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5705,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2624 113),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R Z7800 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3706,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4978,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1938,(R (R Z6172 u18 18) u82 82),Z1938,Z1938⟩,⟨(R u49 Z2921 49),(R (R Z7165 u108 108) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3880,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1236,(R (R Z5207 u84 84) u86 86),Z1236,Z1236⟩,⟨(R (R u106 Z2183 106) u108 108),Z6555,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3096,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3096,Z3096⟩⟩,⟨⟨Z497,(R Z4308 u86 86),Z497,Z497⟩,⟨Z1403,(R (R Z5427 u48 48) u112 112),Z1403,Z1403⟩,⟨Z2401,(R (R Z6756 u18 18) u82 82),Z2401,Z2401⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7676 u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4775 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 (R u100 Z1749 100) 106),Z5814,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨Z2678,Z6978,Z2678,Z2678⟩,Z3528⟩⟩,⟨⟨⟨Z172,Z3747,Z172,Z172⟩,⟨Z978,Z5035,Z978,Z978⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z6211 u18 18) u82 82),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2976,(R (R Z7194 u18 18) u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z344 79),Z4050,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1289,(R Z5279 u84 84),Z1289,Z1289⟩,⟨(R Z2236 u108 108),Z6608,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4458,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1444 u84 84),(R (R Z5528 u48 48) u112 112),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2527 113),Z6819,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,(R (R Z7710 u94 94) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z706,Z4836,Z706,Z706⟩,⟨(R u100 Z1800 100),(R (R Z5859 u48 48) u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2743 113),Z6997,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38351 ok38351)
