import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s27802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342709) (lf 936849883469054008) (lf 57349)) (node (lf 1548459) (lf 6863008534118911098904) (lf 1548459) (lf 1548459)) (node (lf 1108007568553951382) (lf 136352864600176) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283577) (lf 129755190755416) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13624254603) (lf 10469531676) (lf 8707800059272789360708) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 6863008536317934354460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 14965997576) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 1044938474622779400) (lf 2105567) (lf 2105567))) (node (node (lf 5838675991) (lf 136352529055808) (lf 5838675991) (lf 5838675991)) (node (lf 11806208975238779568160) (lf 138546787516462) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16712016073) (lf 1062954526829281322) (lf 16712016073) (lf 16712016073)) (node (lf 3178789) (lf 8707800028486463782924) (lf 3178789) (lf 3178789))) (node (node (lf 188431) (lf 1008906378532012048) (lf 188431) (lf 188431)) (node (lf 8634058124478159274122) (lf 1116992771199991862) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 945864779774967878) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3211601) (lf 936842186887659562) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204359) (lf 3441023) (lf 7748515319844572790844) (lf 1204359)) (node (lf 63225878437907) (lf 83570400428056) (lf 63225878437907) (lf 63225878437907)) (node (lf 67626072694859) (lf 138553095848026) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599019) (lf 1099005865245966440) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537246853) (lf 12080930880) (lf 9003074068540780544074) (lf 10537246853)) (node (lf 16711622809) (lf 13423050780) (lf 16711622809) (lf 16711622809)) (node (lf 7315726437) (lf 882782499154460684) (lf 7315726437) (lf 7315726437)) (node (lf 8658067521) (lf 1062963868517138440) (lf 8658067521) (lf 8658067521))) (node (node (lf 31338296188937) (lf 1008919579315667022) (lf 31338296188937) (lf 31338296188937)) (node (lf 1459221259480481796) (lf 1135009372759359546) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 882810542673657912) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 6936804525309719674918) (lf 3457327) (lf 3457327))) (node (node (lf 8191210140627507527822) (lf 13825064976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8191291231262545068174) (lf 9298276008120105762874) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028021) (lf 1004418179181199434) (lf 139104933028021) (lf 139104933028021)) (node (lf 3211609) (lf 8560136024794692288562) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1155205) (lf 117658683621392) (lf 8707773033276978577468) (lf 1155205)) (node (lf 8929043885775664726162) (lf 8043708241229526974488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1567305453124927516) (lf 1008919573745631310) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889558077) (lf 76971988058120) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10035389081661512728584) (lf 837769597188259894) (lf 1044950569250947154) (lf 10035389081661512728584)) (node (lf 9224227824150620029098) (lf 8265123215508996046876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1099008067021611204) (lf 860290894061338662) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3252619) (lf 7231925394598193938444) (lf 3252619) (lf 3252619))) (node (node (lf 6107127827) (lf 136350381572208) (lf 6107127827) (lf 6107127827)) (node (lf 127008023060679) (lf 14631207002) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211047) (lf 105015977672764) (lf 7584211047) (lf 7584211047)) (node (lf 3277117) (lf 9002893904764476096550) (lf 3277117) (lf 3277117))) (node (node (lf 1368227) (lf 702645107840745496) (lf 1368227) (lf 1368227)) (node (lf 15034097864) (lf 1135020364117164096) (lf 15034097864) (lf 15034097864)) (node (lf 16712130803) (lf 114355115524159) (lf 16712130803) (lf 16712130803)) (node (lf 3440993) (lf 1062947375842787378) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13745036271623) (lf 13087473688) (lf 1098981670956793916) (lf 13745036271623)) (node (lf 65424767508519) (lf 98966515859484) (lf 65424767508519) (lf 65424767508519)) (node (lf 70925010313305) (lf 12818571352) (lf 70925010313305) (lf 70925010313305)) (node (lf 1153060609606975676) (lf 1062947375842476040) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1482899) (lf 12483584058) (lf 1482899) (lf 1482899)) (node (lf 12685107357) (lf 524334) (lf 12685107357) (lf 12685107357)) (node (lf 15503777959) (lf 1099000915765919782) (lf 15503777959) (lf 15503777959)) (node (lf 3326221) (lf 9002857861673805905932) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569869) (lf 10469212176) (lf 51131384569869) (lf 51131384569869)) (node (lf 127557309112518) (lf 12214337590) (lf 127557309112518) (lf 127557309112518)) (node (lf 13577380161132188991568) (lf 107764958036036) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3211591) (lf 7231925411090868355114) (lf 3211591) (lf 3211591))) (node (node (lf 1515687) (lf 963853888912736280) (lf 1515687) (lf 1515687)) (node (lf 2007251) (lf 16644636792) (lf 2007251) (lf 2007251)) (node (lf 70926621122617) (lf 122609640112210) (lf 70926621122617) (lf 70926621122617)) (node (lf 3342697) (lf 9002857885863061717048) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 90119) (lf 3449251) (lf 9002947957855609290808) (lf 90119)) (node (lf 1941693) (lf 8264961083723387158552) (lf 1941693) (lf 1941693)) (node (lf 53332287348761) (lf 123159127523406) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121531563521933496) (lf 134148203995224) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 13624369291) (lf 1008913529384468508) (lf 1098986069003305028) (lf 13624369291)) (node (lf 66524279136281) (lf 900822190524940316) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 127556167467016) (lf 1876131) (lf 1876131)) (node (lf 2056415) (lf 909834881834975240) (lf 2056415) (lf 2056415))) (node (node (lf 10268893319) (lf 13423370352) (lf 10268893319) (lf 10268893319)) (node (lf 11806492703664705568800) (lf 109963378065462) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255283307) (lf 846774592856358962) (lf 8255283307) (lf 8255283307)) (node (lf 3309861) (lf 1062926485121859596) (lf 3309861) (lf 3309861))) (node (node (lf 1319063) (lf 13422297104) (lf 1319063) (lf 1319063)) (node (lf 43435743043599) (lf 1008908577555349562) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250681444) (lf 108858027245638) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3342673) (lf 1044928579018391594) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335435) (lf 10939293712) (lf 8707746011679214305340) (lf 1335435)) (node (lf 1378164162030886930) (lf 963880281621315608) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 120410684874907) (lf 16643981424) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 1099008059235991647) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154239499) (lf 1474723) (lf 9002956978249003581520) (lf 3154239499)) (node (lf 67624059232307) (lf 1135017067730141212) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852630117) (lf 76971720040460) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 134148203970568) (lf 8657969249) (lf 8657969249))) (node (node (lf 10330573015638421454856) (lf 117658683834454) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 13490495621) (lf 123157382692928) (lf 13490495621) (lf 13490495621)) (node (lf 1941613) (lf 105015709204536) (lf 1941613) (lf 1941613)) (node (lf 3195187) (lf 8707691956389057855526) (lf 3195187) (lf 3195187))) (node (node (lf 4362346525) (lf 917520) (lf 4362346525) (lf 4362346525)) (node (lf 1712209) (lf 136352864600128) (lf 1712209) (lf 1712209)) (node (lf 16980549861) (lf 122609103208522) (lf 16980549861) (lf 16980549861)) (node (lf 3342681) (lf 8560172053591711318066) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1006706695) (lf 136350381572112) (lf 936852082760745020) (lf 1006706695)) (node (lf 12416622771) (lf 8043744270026546003992) (lf 12416622771) (lf 12416622771)) (node (lf 1567320846489067548) (lf 981902374027870294) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68726792364093) (lf 846767993437601800) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570256915) (lf 109964250497078) (lf 1062977062656868440) (lf 5570256915)) (node (lf 1548349) (lf 9298275991627431346204) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 1004410480183771174) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 9002812825677532119052) (lf 3326211) (lf 3326211))) (node (node (lf 12550643867) (lf 98966247243792) (lf 12550643867) (lf 12550643867)) (node (lf 118211393151111) (lf 16912908412) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943823) (lf 891820491177246788) (lf 16040943823) (lf 16040943823)) (node (lf 3440961) (lf 7748569350945473429542) (lf 3440961) (lf 3440961))) (node (node (lf 2392164) (lf 702645109048705048) (lf 2392164) (lf 2392164)) (node (lf 12470512453668972421186) (lf 1117010363385823296) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880279) (lf 122609505894480) (lf 16577880279) (lf 16577880279)) (node (lf 3539297) (lf 8707908135768241799218) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1188963496369373188) (lf 1008913529116033048) (lf 891820484265033796) (lf 1188963496369373188)) (node (lf 65424633159703) (lf 85769423536156) (lf 65424633159703) (lf 65424633159703)) (node (lf 106390194929471083827036192) (lf 105014769303560) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1056887) (lf 936849882931986440) (lf 1056887) (lf 1056887))) (node (node (lf 12147957893) (lf 1008908582051905594) (lf 12147957893) (lf 12147957893)) (node (lf 16980091061) (lf 138551887888430) (lf 16980091061) (lf 16980091061)) (node (lf 66528037642341) (lf 882798991828877354) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522833) (lf 8560172032700990390284) (lf 3522833) (lf 3522833))) (node (node (lf 12684861595) (lf 136347495284752) (lf 12684861595) (lf 12684861595)) (node (lf 12175256455500754599946) (lf 1135007169977516086) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679219) (lf 107758515617860) (lf 7852679219) (lf 7852679219)) (node (lf 3342663) (lf 828755795830571050) (lf 3342663) (lf 3342663))) (node (node (lf 15570763942) (lf 819754098428919832) (lf 15570763942) (lf 15570763942)) (node (lf 48934106587207) (lf 113263120351310) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926621024345) (lf 1062972121699680338) (lf 70926621024345) (lf 70926621024345)) (node (lf 3260781) (lf 882806687940509752) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 1062950674377670712) (lf 548883)) (node (lf 61026049810471) (lf 102264782405656) (lf 61026049810471) (lf 61026049810471)) (node (lf 1549291054346977304) (lf 119861129461846) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8389615731) (lf 127558314950748) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944059559947) (lf 13423370286) (lf 9002947965552190685254) (lf 15944059559947)) (node (lf 12416639157) (lf 9150422815860589019164) (lf 12416639157) (lf 12416639157)) (node (lf 1892515) (lf 129749620613128) (lf 1892515) (lf 1892515)) (node (lf 2023615) (lf 1098986069003108360) (lf 2023615) (lf 2023615))) (node (node (lf 14429642899) (lf 14631067738) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 1116992775226589238) (lf 680003) (lf 680003)) (node (lf 8255266859) (lf 936846585403932722) (lf 8255266859) (lf 8255266859)) (node (lf 3309863) (lf 8707908114877520871436) (lf 3309863) (lf 3309863))) (node (node (lf 1269911) (lf 136347495432208) (lf 1269911) (lf 1269911)) (node (lf 131405666967755) (lf 1135017069743407162) (lf 131405666967755) (lf 131405666967755)) (node (lf 1675407239156768868) (lf 1044957722384859206) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3277139) (lf 6936804531906789441586) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7158066364012550996100) (lf 89620666875920) (lf 891816086218522684) (lf 7158066364012550996100)) (node (lf 102816485367955) (lf 113259898847256) (lf 102816485367955) (lf 102816485367955)) (node (lf 1126021967331868826) (lf 8265105228598277226574) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9298289549712696230074) (lf 828739301008310280) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706439) (lf 119859855130714) (lf 1098992666073038928) (lf 13892706439)) (node (lf 32439015923739) (lf 123155772080156) (lf 32439015923739) (lf 32439015923739)) (node (lf 958565) (lf 1044940126306500620) (lf 958565) (lf 958565)) (node (lf 17249050849) (lf 6936723446222775697420) (lf 17249050849) (lf 17249050849))) (node (node (lf 12416393367) (lf 1008926176385433690) (lf 12416393367) (lf 12416393367)) (node (lf 56630687948871) (lf 1638580) (lf 56630687948871) (lf 56630687948871)) (node (lf 1639371844329750628) (lf 1044940129259290680) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359031) (lf 7674692302657953431590) (lf 3359031) (lf 3359031))) (node (node (lf 6509830169) (lf 1117005965339246608) (lf 6509830169) (lf 6509830169)) (node (lf 62128917192721) (lf 14630469696) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298276040563618513076) (lf 1044957722653294666) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3178845) (lf 9002902918560800620594) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2617434119) (lf 819744752580083736) (lf 945859281747066940) (lf 2617434119)) (node (lf 12685090997) (lf 8265123213309972791320) (lf 12685090997) (lf 12685090997)) (node (lf 778327) (lf 1117010363386036310) (lf 778327) (lf 778327)) (node (lf 114852675792889672121417788) (lf 936842186350477320) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1466515) (lf 963870386754863158) (lf 1099008059235991644) (lf 1466515)) (node (lf 68723839311901) (lf 13423247406) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 105014501244966) (lf 16040927463) (lf 16040927463)) (node (lf 3227913) (lf 8560117989505461846028) (lf 3227913) (lf 3227913))) (node (node (lf 12550627467) (lf 10200743952) (lf 12550627467) (lf 12550627467)) (node (lf 8486466154191170060422) (lf 1008926175378800730) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856946257) (lf 909834883244310596) (lf 62129856946257) (lf 62129856946257)) (node (lf 3547567) (lf 8707800042780114944038) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 7895909108658213191704) (lf 1368103) (lf 1368103)) (node (lf 102158438020456222074355730) (lf 136347495825472) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577650871) (lf 1062963868517261392) (lf 16577650871) (lf 16577650871)) (node (lf 3260771) (lf 7305757431078695960632) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1812045835) (lf 1116999920173121560) (lf 7674755369545411149892) (lf 1812045835)) (node (lf 135802102669491) (lf 98966516006940) (lf 135802102669491) (lf 135802102669491)) (node (lf 1153045214564843680) (lf 107758515421192) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1007711) (lf 1062950674377408520) (lf 1007711) (lf 1007711))) (node (node (lf 1286277) (lf 1116994973108994106) (lf 1286277) (lf 1286277)) (node (lf 1564735) (lf 917550) (lf 1564735) (lf 1564735)) (node (lf 1621361844068098150) (lf 936842187357421610) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3391773) (lf 8560181039900245147660) (lf 3391773) (lf 3391773))) (node (node (lf 846764701413228684) (lf 12080119824) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 129207314800843) (lf 117659958689846) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 1044957722250641476) (lf 16846332147) (lf 16846332147)) (node (lf 3260747) (lf 7453331375972059414570) (lf 3260747) (lf 3260747))) (node (node (lf 1342104577880973322) (lf 12080840728) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 65426781003847) (lf 1117010368754810966) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943288) (lf 6174736447) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 3375473) (lf 9002893914660080746552) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 8707908139066776682552) (lf 1204357)) (node (lf 11142328850567594819598) (lf 10201071640) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133398278219) (lf 138552827412566) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332443) (lf 134155384815708) (lf 8255332443) (lf 8255332443))) (node (node (lf 1206980094371930122) (lf 100067639058486) (lf 1062960569982320714) (lf 1206980094371930122)) (node (lf 16711622839) (lf 963856087936139292) (lf 16711622839) (lf 16711622839)) (node (lf 1990851) (lf 860280996711710732) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 945870276460675080) (lf 2105473) (lf 2105473))) (node (node (lf 7896026202252887867526) (lf 16644595832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1728707) (lf 12483723322) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 1062972119552196658) (lf 15906726091) (lf 15906726091)) (node (lf 3326251) (lf 6936777503711955402790) (lf 3326251) (lf 3326251))) (node (node (lf 1237135) (lf 123158724870160) (lf 1237135) (lf 1237135)) (node (lf 131405532717255) (lf 138550948364346) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549875) (lf 1098987168514957382) (lf 16980549875) (lf 16980549875)) (node (lf 3424599) (lf 9002839868166017318962) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 10939269136) (lf 9002902924058358759484) (lf 4630585349)) (node (lf 133603213631667) (lf 10201464856) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555816989) (lf 8265123242996786741326) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019293) (lf 909804095508938760) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 44531361882121) (lf 12080513091) (lf 8707908152260916215888) (lf 44531361882121)) (node (lf 103916399648939) (lf 7896134290838605381660) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638241477) (lf 1098983321835044876) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 8707610877302113878028) (lf 3187075) (lf 3187075))) (node (node (lf 1946378259) (lf 123158389456992) (lf 1946378259) (lf 1946378259)) (node (lf 12027736550504384708614) (lf 13423247472) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484331) (lf 882810542942093372) (lf 16980484331) (lf 16980484331)) (node (lf 3277113) (lf 8707709970787567370278) (lf 3277113) (lf 3277113))) (node (node (lf 10805813401) (lf 1135024762163740688) (lf 10805813401) (lf 10805813401)) (node (lf 123159329751240) (lf 16912449600) (lf 123159329751240) (lf 123159329751240)) (node (lf 8121147447) (lf 1098989372571549770) (lf 8121147447) (lf 8121147447)) (node (lf 3342685) (lf 8560226096787239862322) (lf 3342685) (lf 3342685)))) (node (node (node (lf 11208417415) (lf 107212584779800) (lf 1062952873400926268) (lf 11208417415)) (node (lf 1499191) (lf 9150593950447406153752) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 1117015860944175200) (lf 1827031) (lf 1827031)) (node (lf 141304224719037) (lf 882803388063301640) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537345171) (lf 1116992774085738550) (lf 10537345171) (lf 10537345171)) (node (lf 1423205656265465884) (lf 138550545711150) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16040911047) (lf 1044940128051331110) (lf 16040911047) (lf 16040911047)) (node (lf 3195149) (lf 7305757406889440149516) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 83570400100368) (lf 1286173) (lf 1286173)) (node (lf 128107132035271) (lf 102266795671606) (lf 128107132035271) (lf 128107132035271)) (node (lf 13577380161132323242088) (lf 1004417079266902084) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260741) (lf 1062940778773020710) (lf 3260741) (lf 3260741))) (node (node (lf 12282290311) (lf 9150287705672744402968) (lf 12282290311) (lf 12282290311)) (node (lf 16309248211) (lf 14362935382) (lf 16309248211) (lf 16309248211)) (node (lf 66528440393785) (lf 115461539430482) (lf 66528440393785) (lf 66528440393785)) (node (lf 3211625) (lf 846777890921480248) (lf 3211625) (lf 3211625)))) (node (node (node (lf 5033517067) (lf 837759151358033948) (lf 7748569367438147846212) (lf 5033517067)) (node (lf 7010591510958326464662) (lf 981883685282988060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876647) (lf 114355585286152) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 936852081955274760) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237015) (lf 117658683621440) (lf 1237015) (lf 1237015)) (node (lf 516143) (lf 1008923970718318638) (lf 516143) (lf 516143)) (node (lf 15638257865) (lf 105014769713194) (lf 15638257865) (lf 15638257865)) (node (lf 3359007) (lf 7748569336651822268428) (lf 3359007) (lf 3359007))) (node (node (lf 778273) (lf 123157382692880) (lf 778273) (lf 778273)) (node (lf 1053962173398212802) (lf 8265069186607118663734) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880243) (lf 1098986074036666436) (lf 16577880243) (lf 16577880243)) (node (lf 3457359) (lf 882798991359115306) (lf 3457359) (lf 3457359))) (node (node (lf 15772115115) (lf 1008905282778824728) (lf 15772115115) (lf 15772115115)) (node (lf 103367511432038939215052822) (lf 1135026966287581274) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955257345633878072) (lf 127556167467096) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3539313) (lf 9002902921859335503928) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 936849883737489464) (lf 90117)) (node (lf 1400973) (lf 900819991233216536) (lf 1400973) (lf 1400973)) (node (lf 1108007568553853078) (lf 1135043458961997944) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284712) (lf 129749620613208) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 11476787339) (lf 963877533110681628) (lf 9002947964452679057476) (lf 11476787339)) (node (lf 1515577) (lf 819740898383806492) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 12818546696) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 1062952873400696840) (lf 2105535) (lf 2105535))) (node (node (lf 3691175955) (lf 123158725419104) (lf 3691175955) (lf 3691175955)) (node (lf 11806492703664705601592) (lf 1135043453861691438) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1117020816129425608) (lf 1062972119015325738) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195173) (lf 9002947933666353479692) (lf 3195173) (lf 3195173))) (node (node (lf 778255) (lf 1116992771199516688) (lf 778255) (lf 778255)) (node (lf 1695823) (lf 109963645550650) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 108864469663814) (lf 2007157) (lf 2007157)) (node (lf 3244369) (lf 8560226092389193351210) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335431) (lf 3473791) (lf 882808886963765308) (lf 1335431)) (node (lf 1378133375436873746) (lf 1116976278525181976) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 104576584825608357357961242) (lf 15033303136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 1099005860212703327) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771370446980) (lf 12080144448) (lf 945870276863344720) (lf 85771370446980)) (node (lf 1116994424628740248) (lf 981894680399265820) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7852597349) (lf 909832137485139980) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 1098992666072973320) (lf 8658034801) (lf 8658034801))) (node (node (lf 48930482233353) (lf 113260637323342) (lf 48930482233353) (lf 48930482233353)) (node (lf 1459221259480481796) (lf 13423247424) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 882806688410271800) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 7231952430489609371686) (lf 3506479) (lf 3506479))) (node (node (lf 1318945) (lf 14362001424) (lf 1318945) (lf 1318945)) (node (lf 8781650092566125297806) (lf 1638464) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712114405) (lf 111056580591679) (lf 16712114405) (lf 16712114405)) (node (lf 3227993) (lf 8707709977384637136946) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221601413) (lf 123156241842192) (lf 9002920938456868274236) (lf 13221601413)) (node (lf 8929061900174174208146) (lf 8265069170114444247064) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12839492374438441861148) (lf 9150593980134220103758) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366109) (lf 1044912086343319560) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1204243) (lf 100066497396790) (lf 127550328897624) (lf 1204243)) (node (lf 9224227824150620029082) (lf 9150566931048665137180) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 846767995786592294) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 7674647252368028483596) (lf 3285391) (lf 3285391))) (node (node (lf 3959644171) (lf 136352529055856) (lf 3959644171) (lf 3959644171)) (node (lf 118210990497927) (lf 15033860192) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211023) (lf 103360469106748) (lf 7584211023) (lf 7584211023)) (node (lf 3350935) (lf 7674737338654227218470) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 810733705034432536) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 981902372551442496) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 122609505861712) (lf 16712130791) (lf 16712130791)) (node (lf 3473761) (lf 1098976173398622258) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13745036271621) (lf 963859940656201752) (lf 8707908141265799938108) (lf 13745036271621)) (node (lf 65424767508503) (lf 85766202310684) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332555800609) (lf 127558314950719) (lf 53332555800609) (lf 53332555800609)) (node (lf 1153060609606910140) (lf 1098976173398310920) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10537345157) (lf 927843788759089210) (lf 10537345157) (lf 10537345157)) (node (lf 16980091067) (lf 138546787123246) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266164902) (lf 1004400584847409194) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375377) (lf 7305793435686459179020) (lf 3375377) (lf 3375377))) (node (node (lf 10478164998020239958042) (lf 1008892084880637968) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 127557309112516) (lf 927841584031465526) (lf 127557309112516) (lf 127557309112516)) (node (lf 1990771) (lf 107758515585092) (lf 1990771) (lf 1990771)) (node (lf 3227975) (lf 9002812842170206535722) (lf 3227975) (lf 3227975))) (node (node (lf 1908903) (lf 1008889885857529880) (lf 1908903) (lf 1908903)) (node (lf 2007237) (lf 16913072252) (lf 2007237) (lf 2007237)) (node (lf 66528306077785) (lf 1044950569250971730) (lf 66528306077785) (lf 66528306077785)) (node (lf 3178861) (lf 7305793459875714990136) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 155655) (lf 3506553) (lf 945857082723811384) (lf 155655)) (node (lf 1941645) (lf 819738702581776408) (lf 1941645) (lf 1941645)) (node (lf 66526426882073) (lf 13825343566) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315186360) (lf 134155384815704) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13624500363) (lf 89620667564060) (lf 8707908145663846449220) (lf 13624500363)) (node (lf 66524816023577) (lf 102265050841116) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925351) (lf 127550328922120) (lf 1925351) (lf 1925351)) (node (lf 2056383) (lf 107758045659144) (lf 2056383) (lf 2056383))) (node (node (lf 12282175639) (lf 136352865214584) (lf 12282175639) (lf 12282175639)) (node (lf 565315) (lf 12215287862) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 882810542271004722) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 1098955282677694476) (lf 3326245) (lf 3326245))) (node (node (lf 1319055) (lf 524304) (lf 1319055) (lf 1319055)) (node (lf 100949364644900102929465358) (lf 102262098100282) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1675407239156768882) (lf 122608834805830) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3162451) (lf 8707908131370195288106) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1597579) (lf 1335363) (lf 9002893916859104002108) (lf 1597579)) (node (lf 102816619602099) (lf 1008916277895102488) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407855771) (lf 16912449648) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 1099008066416705644) (lf 16846250203) (lf 16846250203))) (node (node (lf 3154239495) (lf 1474627) (lf 114355384025168) (lf 3154239495)) (node (lf 33539064422427) (lf 113260167282716) (lf 33539064422427) (lf 33539064422427)) (node (lf 7315693637) (lf 105012756414476) (lf 7315693637) (lf 7315693637)) (node (lf 8657969217) (lf 1062977062656868360) (lf 8657969217) (lf 8657969217))) (node (node (lf 10330573028833030774806) (lf 1117010366271782998) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 15369543813) (lf 12080513088) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930667) (lf 101161445818424) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227955) (lf 7231970444888118886438) (lf 3227955) (lf 3227955))) (node (node (lf 6509830173) (lf 16643981328) (lf 6509830173) (lf 6509830173)) (node (lf 62128917192783) (lf 138551887888448) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104664461493) (lf 111057050501194) (lf 139104664461493) (lf 139104664461493)) (node (lf 3391835) (lf 8707746006181656166450) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1543577607) (lf 138551552344080) (lf 8560226102284798001212) (lf 1543577607)) (node (lf 12685058227) (lf 8265105198911463276568) (lf 12685058227) (lf 12685058227)) (node (lf 1826911) (lf 9150566962934502342742) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419804) (lf 936839987327189000) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570453523) (lf 12215148598) (lf 1099008059235991640) (lf 5570453523)) (node (lf 35738222026781) (lf 100067638165550) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 891817740720455718) (lf 7047274535) (lf 7047274535)) (node (lf 3383707) (lf 7231952416195958210572) (lf 3383707) (lf 3383707))) (node (node (lf 14698127515) (lf 819738698689216528) (lf 14698127515) (lf 14698127515)) (node (lf 127007486173319) (lf 1008919578309034062) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911055) (lf 891820484734795844) (lf 16040911055) (lf 16040911055)) (node (lf 3473729) (lf 936839987864404006) (lf 3473729) (lf 3473729))) (node (node (lf 19596607492) (lf 900805697581842456) (lf 19596607492) (lf 19596607492)) (node (lf 12470404365078690807826) (lf 123152819290176) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880247) (lf 1044949475577888848) (lf 16577880247) (lf 16577880247)) (node (lf 3162467) (lf 9003056040948131495986) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1188963496839159814) (lf 89620399128600) (lf 8560181070686570725444) (lf 1188963496839159814)) (node (lf 93696104730989123407855638) (lf 1116978477548290076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 140752589668560) (lf 105015306240008) (lf 140752589668560) (lf 140752589668560)) (node (lf 1056879) (lf 101160975794184) (lf 1056879) (lf 1056879))) (node (node (lf 1253509) (lf 1008913531397734458) (lf 1253509) (lf 1253509)) (node (lf 139100905971869) (lf 14362001454) (lf 139100905971869) (lf 139100905971869)) (node (lf 13282196226605860044900) (lf 1004410480452206634) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375385) (lf 8707745985290935238668) (lf 3375385) (lf 3375385))) (node (node (lf 10805813389) (lf 138546786975760) (lf 10805813389) (lf 10805813389)) (node (lf 12175328513094792527882) (lf 13423263798) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986896947) (lf 122608700588100) (lf 7986896947) (lf 7986896947)) (node (lf 3162443) (lf 8560118005998136262698) (lf 3162443) (lf 3162443))) (node (node (lf 1400875) (lf 837768496938434584) (lf 1400875) (lf 1400875)) (node (lf 48934106587159) (lf 1117005970708299854) (lf 48934106587159) (lf 48934106587159)) (node (lf 70926621024313) (lf 1098993770618060882) (lf 70926621024313) (lf 70926621024313)) (node (lf 3309933) (lf 882806688208945208) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 9518817189505810874372) (lf 3375485) (lf 1098979471933505592) (lf 9518817189505810874372)) (node (lf 61026049810447) (lf 9150422813661565763608) (lf 61026049810447) (lf 61026049810447)) (node (lf 1549304248486510616) (lf 123159664394326) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8389615723) (lf 129757338239068) (lf 8389615723) (lf 8389615723))) (node (node (lf 15944059559941) (lf 1335342) (lf 1044943972181147718) (lf 15944059559941)) (node (lf 101717107974297) (lf 109961632284700) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990891) (lf 134153237331976) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 936857579513495560) (lf 1958111) (lf 1958111))) (node (node (lf 12282159239) (lf 15033720928) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 1135007173736103990) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 105015306551346) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 9003056020057410568204) (lf 3162411) (lf 3162411))) (node (node (lf 1269903) (lf 138546787123216) (lf 1269903) (lf 1269903)) (node (lf 114912858300559) (lf 123157785346106) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028083) (lf 1062958370959122502) (lf 139104933028083) (lf 139104933028083)) (node (lf 3293523) (lf 7231952437086679138354) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1089541) (lf 12080930832) (lf 891816086486958140) (lf 1089541)) (node (lf 133603213615283) (lf 117657945423896) (lf 133603213615283) (lf 133603213615283)) (node (lf 1126021967331803290) (lf 963883577471844430) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2072701) (lf 846753699786227720) (lf 2072701) (lf 2072701))) (node (node (lf 113259295359110) (lf 123157383241824) (lf 1044949469739319376) (lf 113259295359110)) (node (lf 67623924949035) (lf 10469900316) (lf 67623924949035) (lf 67623924949035)) (node (lf 827461) (lf 1044957718492545036) (lf 827461) (lf 827461)) (node (lf 17249018081) (lf 7231871351402665394188) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416458905) (lf 119857707090010) (lf 12416458905) (lf 12416458905)) (node (lf 12027736550504854511682) (lf 113263120908366) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441600868458) (lf 1044957721445335096) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3424567) (lf 846767995316830246) (lf 3424567) (lf 3424567))) (node (node (lf 4362346513) (lf 1008923970718318608) (lf 4362346513) (lf 4362346513)) (node (lf 1513271053890756686) (lf 15033172032) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023543) (lf 1062960575552520266) (lf 2023543) (lf 2023543)) (node (lf 3244381) (lf 9002920932959310135346) (lf 3244381) (lf 3244381)))) (node (node (node (lf 4765048839) (lf 878301993096364056) (lf 8560235109484052758588) (lf 4765048839)) (node (lf 16443187381) (lf 9150566928849641881624) (lf 16443187381) (lf 16443187381)) (node (lf 778319) (lf 9150593986731289870426) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 93464662720520) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1728659) (lf 1008906383028650038) (lf 9003074085033454960744) (lf 1728659)) (node (lf 1423172670715281436) (lf 1474606) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16577798375) (lf 122606687289382) (lf 16577798375) (lf 16577798375)) (node (lf 3293449) (lf 8707691942095406694412) (lf 3293449) (lf 3293449))) (node (node (lf 14698111115) (lf 927825091356721168) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 123157382824032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 70926084186217) (lf 1004413780731969604) (lf 70926084186217) (lf 70926084186217)) (node (lf 3178821) (lf 9002947947960004640806) (lf 3178821) (lf 3178821))) (node (node (lf 30239724199943) (lf 8043483061248158040088) (lf 30239724199943) (lf 30239724199943)) (node (lf 14698602707) (lf 138546787516480) (lf 14698602707) (lf 14698602707)) (node (lf 9150697582724241866934) (lf 1098992671106433104) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3309923) (lf 7453331383668640809016) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2885787659) (lf 98966986522652) (lf 909834882774548548) (lf 2885787659)) (node (lf 100617327796375) (lf 109963243651100) (lf 100617327796375) (lf 100617327796375)) (node (lf 843877) (lf 108864469516296) (lf 843877) (lf 843877)) (node (lf 974959) (lf 1098979471933243400) (lf 974959) (lf 974959))) (node (node (lf 1482909) (lf 1335360) (lf 1482909) (lf 1482909)) (node (lf 532543) (lf 16643981358) (lf 532543) (lf 532543)) (node (lf 1621361844068098148) (lf 1004418177033715754) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3473693) (lf 8707754992490189996044) (lf 3473693) (lf 3473693))) (node (node (lf 270363) (lf 13423247376) (lf 270363) (lf 270363)) (node (lf 120410416439435) (lf 123157516910646) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662547) (lf 1062957277017636932) (lf 16443662547) (lf 16443662547)) (node (lf 3293515) (lf 8560136020396645777450) (lf 3293515) (lf 3293515))) (node (node (lf 1342130966160039946) (lf 927840489486008344) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 103367511432038939215151174) (lf 1135024767264325718) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950812216) (lf 12818546776) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3457393) (lf 7674737348549831868472) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 9003074058645175894072) (lf 1335429)) (node (lf 1466419) (lf 927825091357048856) (lf 1466419) (lf 1466419)) (node (lf 67626206978131) (lf 123159932829786) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255332411) (lf 1062977068226936936) (lf 8255332411) (lf 8255332411))) (node (node (lf 1206980094170578948) (lf 100067638272054) (lf 1098989367538188362) (lf 1206980094170578948)) (node (lf 136901614297241) (lf 1008892084880932892) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990819) (lf 860288693293219852) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 114355115524104) (lf 8658067577) (lf 8658067577))) (node (node (lf 1253401) (lf 16912769148) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 963872586918969402) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 1098976173398417458) (lf 15906726059) (lf 15906726059)) (node (lf 3359023) (lf 7674647266661679644710) (lf 3359023) (lf 3359023))) (node (node (lf 1564823) (lf 13422690320) (lf 1564823) (lf 1564823)) (node (lf 113813078204559) (lf 9298086856935755857978) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664576181) (lf 1099000917913403462) (lf 139104664576181) (lf 139104664576181)) (node (lf 3473751) (lf 7231970451485188653106) (lf 3473751) (lf 3473751)))) (node (node (node (lf 106501) (lf 13423108112) (lf 7674755365147364638780) (lf 106501)) (node (lf 133602945163411) (lf 136349643374616) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718605853) (lf 981897975981359182) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019261) (lf 936825693675814920) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 44532435656717) (lf 13087703152) (lf 9003056057440805912656) (lf 44532435656717)) (node (lf 103916399648923) (lf 8043708243428550230044) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443613413) (lf 1098955282677751820) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 7231889365801174908940) (lf 3195139) (lf 3195139))) (node (node (lf 3959660571) (lf 1117015863829921888) (lf 3959660571) (lf 3959660571)) (node (lf 118211393167559) (lf 138551888347260) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980484325) (lf 882808887433527356) (lf 16980484325) (lf 16980484325)) (node (lf 3309881) (lf 9002857875967457067046) (lf 3309881) (lf 3309881))) (node (node (lf 15100813469) (lf 1117015860944044048) (lf 15100813469) (lf 15100813469)) (node (lf 14027440328) (lf 963883575726948416) (lf 14027440328) (lf 14027440328)) (node (lf 7986896983) (lf 1098989367538212938) (lf 7986896983) (lf 7986896983)) (node (lf 3318163) (lf 9002947954557074407474) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 109964250251288) (lf 1098981670956761148) (lf 13355901063)) (node (lf 31339772796967) (lf 9298167903037351002136) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 1135043453861691504) (lf 1827023) (lf 1827023)) (node (lf 139104664527037) (lf 936846584397053960) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1253523) (lf 1116999922186387510) (lf 1253523) (lf 1253523)) (node (lf 12685107381) (lf 102258876825646) (lf 12685107381) (lf 12685107381)) (node (lf 16040911015) (lf 1062954526560845862) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 7674692288364302270476) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569883) (lf 1116976278524854288) (lf 51131384569883) (lf 51131384569883)) (node (lf 128107132035269) (lf 9150422830154240180278) (lf 128107132035269) (lf 128107132035269)) (node (lf 13577312605488510992464) (lf 945863686705791044) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3293509) (lf 1062940778773053478) (lf 3293509) (lf 3293509))) (node (node (lf 15503646887) (lf 9297861658262689251352) (lf 15503646887) (lf 15503646887)) (node (lf 14698569875) (lf 14631370842) (lf 14698569875) (lf 14698569875)) (node (lf 66528440295513) (lf 115455096979538) (lf 66528440295513) (lf 66528440295513)) (node (lf 3228009) (lf 846777891189915704) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9597722763) (lf 89620667170844) (lf 936856480538820676) (lf 9597722763)) (node (lf 9076653869361651925158) (lf 1008905283047260188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942183) (lf 115455096930312) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 945859281344233480) (lf 2105595) (lf 2105595))) (node (node (lf 1677910035) (lf 123156241842240) (lf 1677910035) (lf 1677910035)) (node (lf 1564859) (lf 1117010363385823278) (lf 1564859) (lf 1564859)) (node (lf 136904835899593) (lf 122606955757610) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473695) (lf 936825694213242892) (lf 3473695) (lf 3473695))) (node (node (lf 221207) (lf 100059853537296) (lf 221207) (lf 221207)) (node (lf 981897982089117834) (lf 9150512902146787754038) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315731) (lf 1098986069003329604) (lf 16846315731) (lf 16846315731)) (node (lf 3490127) (lf 8560172049193664806954) (lf 3490127) (lf 3490127))) (node (node (lf 15771984011) (lf 98966247964696) (lf 15771984011) (lf 15771984011)) (node (lf 135804116164807) (lf 123158725001312) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 127550328922200) (lf 136905775554793) (lf 136905775554793)) (node (lf 3178869) (lf 909828285704781880) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 8560226100085774745656) (lf 155653)) (node (lf 1941675) (lf 100065759117336) (lf 1941675) (lf 1941675)) (node (lf 9076798001593970114710) (lf 117661569302606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 129757338239064) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13624270987) (lf 981891931620196380) (lf 1044942872669519940) (lf 13624270987)) (node (lf 35737953558553) (lf 100066027552796) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990885) (lf 6376095752) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 1098981670956531720) (lf 2056439) (lf 2056439))) (node (node (lf 3691175943) (lf 123158725681248) (lf 3691175943) (lf 3691175943)) (node (lf 96718788228421268288241696) (lf 837769598329110582) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 1098983323848310826) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 76971988680716) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614215221262) (lf 102258876825616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535523139655) (lf 12482773050) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867109) (lf 108858027212870) (lf 68727597867109) (lf 68727597867109)) (node (lf 3260753) (lf 93464663097386) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597575) (lf 3506559) (lf 882808887232200764) (lf 1597575)) (node (lf 1378164162030911539) (lf 1134990677303099416) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 104576584825608357357895706) (lf 136354475212896) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 1099005867393450088) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154255887) (lf 13423247523) (lf 945870277131780176) (lf 3154255887)) (node (lf 1531963) (lf 1008916278163537948) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 936853735249412108) (lf 7047258181) (lf 7047258181)) (node (lf 8658034785) (lf 115454895603720) (lf 8658034785) (lf 8658034785))) (node (node (lf 48932092846089) (lf 1008923975214694486) (lf 48932092846089) (lf 48932092846089)) (node (lf 1459221259480481796) (lf 1474624) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 936853738202202168) (lf 15772246187) (lf 15772246187)) (node (lf 3522863) (lf 7674674288259443916838) (lf 3522863) (lf 3522863))) (node (node (lf 2214830105) (lf 14630469648) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092566125265038) (lf 117661166649408) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641205941) (lf 111063492919370) (lf 136905641205941) (lf 136905641205941)) (node (lf 3277145) (lf 9002857882564526833714) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1613957) (lf 123158389325840) (lf 7748569363040101335100) (lf 1613957)) (node (lf 8929061901273685835922) (lf 927825093638864920) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492374438441861148) (lf 1117005965339525198) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366077) (lf 1062926485121237000) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422740499) (lf 107214598045750) (lf 129749620588632) (lf 3422740499)) (node (lf 9224227824150619963546) (lf 9298167905236374257692) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449944167) (lf 882810541465698342) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 801717705391882252) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 138551552344176) (lf 10537361555) (lf 10537361555)) (node (lf 127007083520135) (lf 1474672) (lf 127007083520135) (lf 127007083520135)) (node (lf 7584210991) (lf 1044957721713770556) (lf 7584210991) (lf 7584210991)) (node (lf 3375425) (lf 891803991590617126) (lf 3375425) (lf 3375425))) (node (node (lf 1466531) (lf 6715317487938654404632) (lf 1466531) (lf 1466531)) (node (lf 63228026216531) (lf 1008923970718318656) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130775) (lf 114362027835472) (lf 16712130775) (lf 16712130775)) (node (lf 3490145) (lf 1044932977064902706) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9739988966106397196292) (lf 963877532842246168) (lf 9003056046445689634876) (lf 9739988966106397196292)) (node (lf 30239992635415) (lf 10469359644) (lf 30239992635415) (lf 30239992635415)) (node (lf 106390194929471084095537184) (lf 105012755791880) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1139548161054703804) (lf 846777889042399240) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12147990681) (lf 963872585778118714) (lf 12147990681) (lf 12147990681)) (node (lf 139100906021021) (lf 1638446) (lf 139100906021021) (lf 139100906021021)) (node (lf 1908841) (lf 846770194809847850) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 7674728317161321299980) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280076) (lf 1116978477548142608) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663051) (lf 1008906378532094006) (lf 1663051) (lf 1663051)) (node (lf 8255348851) (lf 122608700555332) (lf 8255348851) (lf 8255348851)) (node (lf 3260743) (lf 6936804527508742930474) (lf 3260743) (lf 3260743))) (node (node (lf 15637880999) (lf 1116976278525034520) (lf 15637880999) (lf 15637880999)) (node (lf 16376283332) (lf 981897981886939214) (lf 16376283332) (lf 16376283332)) (node (lf 66528306077753) (lf 1044957723190165586) (lf 66528306077753) (lf 66528306077753)) (node (lf 3195245) (lf 7674728341350577111096) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 548871) (lf 3539321) (lf 101161244491832) (lf 548871)) (node (lf 129754989936780) (lf 837753097870065688) (lf 129754989936780) (lf 129754989936780)) (node (lf 66526963769369) (lf 136353267253326) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410180968632) (lf 127556167467100) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 7453250302387237781643) (lf 107212853608476) (lf 9003056050843736145988) (lf 7453250302387237781643)) (node (lf 1405189058262908952) (lf 8264979100320919928860) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1990887) (lf 127558314950664) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 1044942872669356040) (lf 2023663) (lf 2023663))) (node (node (lf 14429659287) (lf 138551888470140) (lf 14429659287) (lf 14429659287)) (node (lf 581699) (lf 1008906384169500726) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 882803389875388466) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 1044912086343974924) (lf 3162407) (lf 3162407))) (node (node (lf 1564833) (lf 117653516058640) (lf 1564833) (lf 1564833)) (node (lf 100949364644900102929432590) (lf 1116994970222854202) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1675405039932162148) (lf 1044943978019749958) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3195219) (lf 9003056036550084984874) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1335443) (lf 10939662403) (lf 7453376421863937851452) (lf 1335443)) (node (lf 100617462112403) (lf 1117002668952191000) (lf 100617462112403) (lf 100617462112403)) (node (lf 1126021967331868874) (lf 138555109113976) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846250171) (lf 747674506507681800) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301985295) (lf 117659825102934) (lf 1044949469739286608) (lf 5301985295)) (node (lf 67624059232299) (lf 117658213859356) (lf 67624059232299) (lf 67624059232299)) (node (lf 893029) (lf 76972190040076) (lf 893029) (lf 893029)) (node (lf 8657838145) (lf 1099005860212703240) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330573028832560988168) (lf 1117010368419266646) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1026930679425286276) (lf 136351522422848) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930661) (lf 122607895248952) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309875) (lf 7305757421183091310630) (lf 3309875) (lf 3309875))) (node (node (lf 2214797329) (lf 16912449552) (lf 2214797329) (lf 2214797329)) (node (lf 53331750412305) (lf 13825065024) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980549813) (lf 122609103241290) (lf 16980549813) (lf 16980549813)) (node (lf 3473755) (lf 9002893911361545863218) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2617319431) (lf 98966986489880) (lf 8707800054874742849596) (lf 2617319431)) (node (lf 134702859460787) (lf 963853890657894424) (lf 134702859460787) (lf 134702859460787)) (node (lf 794719) (lf 9298140915524447191126) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419772) (lf 828755793682972680) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237139) (lf 13087719478) (lf 1062977062656868444) (lf 1237139)) (node (lf 68723839311931) (lf 102266661453870) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986798631) (lf 936853736994242598) (lf 7986798631) (lf 7986798631)) (node (lf 3178761) (lf 7674674273965792755724) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 83567178874896) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489772093634) (lf 1008923976355545174) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131407344877774) (lf 1004411581708681284) (lf 131407344877774) (lf 131407344877774)) (node (lf 3506497) (lf 936839988132839462) (lf 3506497) (lf 3506497))) (node (node (lf 19596607492) (lf 85772107743256) (lf 19596607492) (lf 19596607492)) (node (lf 12470512451469747699730) (lf 1117015860944044096) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781975) (lf 1044957723055947856) (lf 16577781975) (lf 16577781975)) (node (lf 3195235) (lf 9003074055346641010738) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1188963496839159812) (lf 107212585173016) (lf 8707755023276515573828) (lf 1188963496839159812)) (node (lf 93696104730989123407757334) (lf 819754098697355292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709957996704) (lf 105015708942344) (lf 123709957996704) (lf 123709957996704)) (node (lf 1056863) (lf 101161244229640) (lf 1056863) (lf 1056863))) (node (node (lf 1482905) (lf 102265521045562) (lf 1482905) (lf 1482905)) (node (lf 16980091037) (lf 14630469678) (lf 16980091037) (lf 16980091037)) (node (lf 1621357445551800420) (lf 1004411579963850794) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424537) (lf 9002893890470824935436) (lf 3424537) (lf 3424537))) (node (node (lf 12684894365) (lf 100067638165520) (lf 12684894365) (lf 12684894365)) (node (lf 12175328519691862294538) (lf 109963377508406) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7718199347) (lf 1044942878508122180) (lf 7718199347) (lf 7718199347)) (node (lf 3195211) (lf 9002839863767970807850) (lf 3195211) (lf 3195211))) (node (node (lf 32438747488267) (lf 98966247571480) (lf 32438747488267) (lf 32438747488267)) (node (lf 65426915254343) (lf 981902379933450326) (lf 65426915254343) (lf 65426915254343)) (node (lf 66527500640313) (lf 1098993765584724050) (lf 66527500640313) (lf 66527500640313)) (node (lf 3342701) (lf 8560172056890246201400) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1062950674377703480) (lf 1106053)) (node (lf 11142328850567594852390) (lf 9297996766251510611992) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12691900407449987498008) (lf 14362214486) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8389615707) (lf 134153237332060) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887580933094851559428) (lf 1597486) (lf 1098987168514932806) (lf 9887580933094851559428)) (node (lf 136901614297269) (lf 10469507100) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925315) (lf 134148203995144) (lf 1925315) (lf 1925315)) (node (lf 1958079) (lf 111056849027080) (lf 1958079) (lf 1958079))) (node (node (lf 14429642887) (lf 1335408) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 102266661503034) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 122607492628530) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 9003074034455920082956) (lf 3244331) (lf 3244331))) (node (node (lf 1564827) (lf 1638416) (lf 1564827) (lf 1564827)) (node (lf 131405666967751) (lf 12483166266) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712114419) (lf 1062972120894373958) (lf 16712114419) (lf 16712114419)) (node (lf 3342675) (lf 7674674294856513683506) (lf 3342675) (lf 3342675)))) (node (node (node (lf 872488965) (lf 100066497314832) (lf 8560181066288524214332) (lf 872488965)) (node (lf 133602810945683) (lf 119856968712216) (lf 133602810945683) (lf 133602810945683)) (node (lf 9224371956382669815962) (lf 9150548944137946316878) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 882782497342062600) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9346855575561) (lf 123158390014048) (lf 1062963868517236816) (lf 9346855575561)) (node (lf 94905178124558541550665754) (lf 136349911810076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906709733) (lf 1062954524816015372) (lf 15906709733) (lf 15906709733)) (node (lf 141304157634784) (lf 7674593209172499939340) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 101165808427158) (lf 1135026965952036954) (lf 101165808427158) (lf 101165808427158)) (node (lf 12027664488512300269574) (lf 117661167419478) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441399517284) (lf 1098983324787834936) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178809) (lf 846767995585265702) (lf 3178809) (lf 3178809))) (node (node (lf 6509830161) (lf 117655261069328) (lf 6509830161) (lf 6509830161)) (node (lf 1513262256791076880) (lf 917568) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147507) (lf 1062960569982378058) (lf 8121147507) (lf 8121147507)) (node (lf 3277149) (lf 7748569357542543196210) (lf 3277149) (lf 3277149)))) (node (node (node (lf 11208351879) (lf 837759151089598488) (lf 103360267747388) (lf 11208351879)) (node (lf 16443220149) (lf 9298140881439586730008) (lf 16443220149) (lf 16443220149)) (node (lf 1843423) (lf 9298167939321234718810) (lf 1843423) (lf 1843423)) (node (lf 139105067245757) (lf 1062942977795899400) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12013756563) (lf 100066497790006) (lf 12013756563) (lf 12013756563)) (node (lf 1423205656265465914) (lf 117659824472110) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15638257863) (lf 105014501277734) (lf 15638257863) (lf 15638257863)) (node (lf 3326217) (lf 9002839847275296391180) (lf 3326217) (lf 3326217))) (node (node (lf 14698373275) (lf 963853888912556048) (lf 14698373275) (lf 14698373275)) (node (lf 114912455614661) (lf 1135030263480287328) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129722695761) (lf 936856480001851455) (lf 62129722695761) (lf 62129722695761)) (node (lf 3195205) (lf 91265639841830) (lf 3195205) (lf 3195205))) (node (node (lf 1324114368627269638) (lf 8264843990133075312664) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 16309215443) (lf 1135043453861691456) (lf 16309215443) (lf 16309215443)) (node (lf 2039929) (lf 1098992666073096272) (lf 2039929) (lf 2039929)) (node (lf 3342691) (lf 7674692312553558081592) (lf 3342691) (lf 3342691)))) (node (node (node (lf 5033271307) (lf 98966516031516) (lf 8560199085085080240196) (lf 5033271307)) (node (lf 135801968418983) (lf 12080873500) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 111063492804616) (lf 876645) (lf 876645)) (node (lf 974943) (lf 882808885621522440) (lf 974943) (lf 974943))) (node (node (lf 1482885) (lf 548928) (lf 1482885) (lf 1482885)) (node (lf 516155) (lf 16912449582) (lf 516155) (lf 516155)) (node (lf 136904835915977) (lf 93464394457130) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490077) (lf 9002902897670079692812) (lf 3490077) (lf 3490077))) (node (node (lf 270359) (lf 1474576) (lf 270359) (lf 270359)) (node (lf 129206509461643) (lf 136351656640566) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662515) (lf 1062957271447494724) (lf 16443662515) (lf 16443662515)) (node (lf 3342667) (lf 7453367404769078444074) (lf 3342667) (lf 3342667))) (node (node (lf 1342130966965346314) (lf 963869286505037848) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 103366625961301253300994070) (lf 1008926176720978010) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643491687329514818043960) (lf 6376095832) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (node (lf 3482023) (lf 891813887195267128) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 7305793462074738245692) (lf 1597573)) (node (lf 32439284424723) (lf 963853888912883736) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626206978123) (lf 14630649946) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 1062977062656868447) (lf 8255135803) (lf 8255135803))) (node (node (lf 1206980094371930116) (lf 102266662314042) (lf 8707908148962381332554) (lf 1206980094371930116)) (node (lf 12416622745) (lf 85769423683612) (lf 12416622745) (lf 12416622745)) (node (lf 8929278100447367282850) (lf 846753702135431180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067569) (lf 114355383959560) (lf 8658067569) (lf 8658067569))) (node (node (lf 31337759301641) (lf 963883580894396494) (lf 31337759301641) (lf 31337759301641)) (node (lf 178127595151426) (lf 1008908583192756282) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040943819) (lf 1098976173398679602) (lf 16040943819) (lf 16040943819)) (node (lf 3408175) (lf 8707664934791293583398) (lf 3408175) (lf 3408175))) (node (node (lf 1826967) (lf 136352864600080) (lf 1826967) (lf 1826967)) (node (lf 131405532717199) (lf 9298167921729048674362) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662517) (lf 1004417079669555274) (lf 16443662517) (lf 16443662517)) (node (lf 3490135) (lf 7305757427780161077298) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 1335312) (lf 909830484728037436) (lf 4630618117)) (node (lf 6863008549520194945170) (lf 138548666662936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725987057693) (lf 9150566958536455831630) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727731888189) (lf 945832893064773640) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 10035172900632860393480) (lf 138550546030716) (lf 9003074071839315427408) (lf 10035172900632860393480)) (node (lf 102816351084699) (lf 8043744272225569259548) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906676933) (lf 860285396503117862) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 765688908372852748) (lf 3219847) (lf 3219847))) (node (node (lf 6107144219) (lf 1117015865977405536) (lf 6107144219) (lf 6107144219)) (node (lf 127007486189767) (lf 13825900622) (lf 127007486189767) (lf 127007486189767)) (node (lf 138554371817700) (lf 936852082962071612) (lf 138554371817700) (lf 138554371817700)) (node (lf 3359035) (lf 7674728331454972461094) (lf 3359035) (lf 3359035))) (node (node (lf 15100813465) (lf 136347495825424) (lf 15100813465) (lf 15100813465)) (node (lf 15034097870) (lf 981897974504865856) (lf 15034097870) (lf 15034097870)) (node (lf 7986798647) (lf 1099000918181838922) (lf 7986798647) (lf 7986798647)) (node (lf 3375457) (lf 9002956961756329164850) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13356032135) (lf 10939990040) (lf 1044938474623041596) (lf 13356032135)) (node (lf 31339772796951) (lf 1116976278525575192) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843297) (lf 122608700391487) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975724) (lf 97862709297160) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12147990675) (lf 102265520652346) (lf 12147990675) (lf 12147990675)) (node (lf 103916399665309) (lf 109963645501486) (lf 103916399665309) (lf 103916399665309)) (node (lf 16577781959) (lf 1062972118746890278) (lf 16577781959) (lf 16577781959)) (node (lf 3260685) (lf 846753701665669132) (lf 3260685) (lf 3260685))) (node (node (lf 33537319477261) (lf 837755296490422288) (lf 33537319477261) (lf 33537319477261)) (node (lf 114362699792580) (lf 9297996782744185028662) (lf 114362699792580) (lf 114362699792580)) (node (lf 13577380161132323242064) (lf 945863680263340100) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3342661) (lf 1098969576328888358) (lf 3342661) (lf 3342661))) (node (node (lf 15503515783) (lf 98966247424024) (lf 15503515783) (lf 15503515783)) (node (lf 8929206034056095482002) (lf 15034024032) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440295481) (lf 122609640079442) (lf 66528440295481) (lf 66528440295481)) (node (lf 3260777) (lf 8560136028093227171896) (lf 3260777) (lf 3260777)))) (node (node (node (lf 10403029131) (lf 109964250284060) (lf 936856480807256132) (lf 10403029131)) (node (lf 9076653869361651925142) (lf 98966516400156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942187) (lf 12818513928) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 103359999082504) (lf 2105591) (lf 2105591))) (node (node (lf 1677910023) (lf 10939662400) (lf 1677910023) (lf 1677910023)) (node (lf 1564855) (lf 1117015860944044078) (lf 1564855) (lf 1564855)) (node (lf 16712016101) (lf 1044940128319766570) (lf 16712016101) (lf 16712016101)) (node (lf 3490079) (lf 936825694481678348) (lf 3490079) (lf 3490079))) (node (node (lf 221199) (lf 109963377033232) (lf 221199) (lf 221199)) (node (lf 1053955576127045770) (lf 1008906379606097974) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315699) (lf 1099000917779185732) (lf 16846315699) (lf 16846315699)) (node (lf 3539279) (lf 9002893906963499352106) (lf 3539279) (lf 3539279))) (node (node (lf 129205167022219) (lf 1116991673835913240) (lf 129205167022219) (lf 129205167022219)) (node (lf 1108007568553951430) (lf 1117015866312949856) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554745) (lf 127558314950744) (lf 136905775554745) (lf 136905775554745)) (node (lf 3277173) (lf 8707773031077955321912) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 8707800052675719594040) (lf 548869)) (node (lf 1548429) (lf 7600878297068635340824) (lf 1548429) (lf 1548429)) (node (lf 66526963769431) (lf 119860592590926) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315284664) (lf 134153237332056) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11476885643) (lf 1008895937198424092) (lf 1062957271447437380) (lf 11476885643)) (node (lf 66524816023607) (lf 9150404801462079504412) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876163) (lf 14966030344) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 891820483057057800) (lf 2056431) (lf 2056431))) (node (node (lf 10268893331) (lf 13423108208) (lf 10268893331) (lf 10268893331)) (node (lf 11806492703664705601568) (lf 100067638247478) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449976939) (lf 1099000916034355242) (lf 7449976939) (lf 7449976939)) (node (lf 3260709) (lf 1044912086343942156) (lf 3260709) (lf 3260709))) (node (node (lf 1319067) (lf 109963645501456) (lf 1319067) (lf 1319067)) (node (lf 61028197556295) (lf 927843783054721082) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681444) (lf 122608834773062) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3293521) (lf 1062942977796276266) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1204363) (lf 3539327) (lf 8560172059089269456956) (lf 1204363)) (node (lf 1378164161762451474) (lf 13423018008) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 138003407855819) (lf 138553498501216) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 1099008064269221996) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301739535) (lf 13423370420) (lf 8560235120479169036368) (lf 5301739535)) (node (lf 33539064487979) (lf 1117002669220626460) (lf 33539064487979) (lf 33539064487979)) (node (lf 860261) (lf 945832893937762316) (lf 860261) (lf 860261)) (node (lf 8658034753) (lf 129749620588552) (lf 8658034753) (lf 8658034753))) (node (node (lf 10330428900450345598984) (lf 1008923977362178134) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 15369576645) (lf 117659824472128) (lf 15369576645) (lf 15369576645)) (node (lf 9224444023324234301610) (lf 101160975851576) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 828753596807315494) (lf 3162419) (lf 3162419))) (node (node (lf 2214830097) (lf 15033171984) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092016033906830) (lf 123158724870208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114357) (lf 111057050468426) (lf 16712114357) (lf 16712114357)) (node (lf 3293529) (lf 7674728338052042227762) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1105927) (lf 10939662352) (lf 936852082492309564) (lf 1105927)) (node (lf 103916265447603) (lf 9150512885654113337368) (lf 103916265447603) (lf 103916265447603)) (node (lf 1567320846287716380) (lf 8265123247394833252438) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727329235005) (lf 1098955282677071880) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422773267) (lf 109963377926198) (lf 134148203970648) (lf 3422773267)) (node (lf 9224227823600260169882) (lf 1134992876326748188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986815079) (lf 882796792805621798) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 8560090967907697573900) (lf 3318163) (lf 3318163))) (node (node (lf 10537361547) (lf 702645106632753168) (lf 10537361547) (lf 10537361547)) (node (lf 127008023109831) (lf 16644472952) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 1098981670956818492) (lf 7449731119) (lf 7449731119)) (node (lf 3408193) (lf 9002902911963730853926) (lf 3408193) (lf 3408193))) (node (node (lf 2392068) (lf 6862891440528599253016) (lf 2392068) (lf 2392068)) (node (lf 50033618214931) (lf 117655261069376) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130743) (lf 114355585384528) (lf 16712130743) (lf 16712130743)) (node (lf 3514795) (lf 1098976173398655026) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188959098322862084) (lf 1008895936929988632) (lf 9003074060844199149628) (lf 1188959098322862084)) (node (lf 65424633258023) (lf 927827290380156956) (lf 65424633258023) (lf 65424633258023)) (node (lf 106390194929471084095471648) (lf 105014500835336) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1153060609204256956) (lf 882806686598234120) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1286297) (lf 981886984287633466) (lf 1286297) (lf 1286297)) (node (lf 12685058205) (lf 136352864600110) (lf 12685058205) (lf 12685058205)) (node (lf 66528037642343) (lf 882810541734133802) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490065) (lf 882782498684698636) (lf 3490065) (lf 3490065))) (node (node (lf 10537361549) (lf 376848) (lf 10537361549) (lf 10537361549)) (node (lf 12175328519692063694914) (lf 100063074844726) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852679251) (lf 107764958068804) (lf 7852679251) (lf 7852679251)) (node (lf 3293511) (lf 7231952432688632627242) (lf 3293511) (lf 3293511))) (node (node (lf 1908921) (lf 1134990677302951960) (lf 1908921) (lf 1908921)) (node (lf 1761367) (lf 1008919579651211342) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 1062964968028889170) (lf 66528305946681) (lf 66528305946681)) (node (lf 3244397) (lf 7748515317645549535288) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 1044936275599753272) (lf 155659)) (node (lf 25841409253391) (lf 900822190256504856) (lf 25841409253391) (lf 25841409253391)) (node (lf 1549304248956297302) (lf 138552290541646) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2056315) (lf 127550328922204) (lf 2056315) (lf 2056315))) (node (node (lf 1155085) (lf 1135014318951071772) (lf 9003074065242245660740) (lf 1155085)) (node (lf 1405189058732695576) (lf 837755300114546716) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1892547) (lf 129755190755336) (lf 1892547) (lf 1892547)) (node (lf 2023647) (lf 1062957271447273480) (lf 2023647) (lf 2023647))) (node (node (lf 12282159251) (lf 14362632278) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 100067638640694) (lf 614467) (lf 614467)) (node (lf 7449960491) (lf 1004410480989077554) (lf 7449960491) (lf 7449960491)) (node (lf 3211559) (lf 1098955282677727244) (lf 3211559) (lf 3211559))) (node (node (lf 1826977) (lf 123151745286160) (lf 1826977) (lf 1826977)) (node (lf 114912858300615) (lf 13423296570) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675407238955417700) (lf 1044943972181205062) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3227987) (lf 9003074050948594499626) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1597587) (lf 89620398407696) (lf 7674737350748855124028) (lf 1597587)) (node (lf 133602945179827) (lf 1135017067461705752) (lf 133602945179827) (lf 133602945179827)) (node (lf 999919527894007962) (lf 8043744299713359953998) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846119099) (lf 801717702841434120) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706443) (lf 117660831875158) (lf 1062963868517204048) (lf 13892706443)) (node (lf 67624059232283) (lf 119857237147676) (lf 67624059232283) (lf 67624059232283)) (node (lf 7852564549) (lf 122604942491660) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 1099008059235991560) (lf 17249050873) (lf 17249050873))) (node (node (lf 10330573028833030774792) (lf 1135024766928781398) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1630279) (lf 138550545711168) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 101161445851192) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326259) (lf 7453331373773036159014) (lf 3326259) (lf 3326259))) (node (node (lf 4362346521) (lf 963883575726948368) (lf 4362346521) (lf 4362346521)) (node (lf 62127843434513) (lf 14362001472) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443547829) (lf 1044946177043005514) (lf 16443547829) (lf 16443547829)) (node (lf 3490139) (lf 7674737345251296985138) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764803079) (lf 107214464548888) (lf 9002947960054632546364) (lf 4764803079)) (node (lf 16443154611) (lf 9298122867041077215256) (lf 16443154611) (lf 16443154611)) (node (lf 778331) (lf 1008923971792142422) (lf 778331) (lf 778331)) (node (lf 114852675792889672658288700) (lf 846770192460890120) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269907) (lf 927841589735833654) (lf 1099005860212703324) (lf 1269907)) (node (lf 68723570860061) (lf 12080119854) (lf 68723570860061) (lf 68723570860061)) (node (lf 6912794663) (lf 945860936248999974) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 828739303156154380) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 109961363521552) (lf 14698111123) (lf 14698111123)) (node (lf 8486430125394151096454) (lf 117659824685142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856946281) (lf 909834889686761540) (lf 62129856946281) (lf 62129856946281)) (node (lf 3522881) (lf 8560226090190170095654) (lf 3522881) (lf 3522881))) (node (node (lf 19596607492) (lf 7600761203478323494936) (lf 19596607492) (lf 19596607492)) (node (lf 12470512453668770955282) (lf 1135030259721961536) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781943) (lf 1062963874087403600) (lf 16577781943) (lf 16577781943)) (node (lf 3228003) (lf 7231970454783723536440) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1138699) (lf 1116982327987077144) (lf 9002902928456405270596) (lf 1138699)) (node (lf 101717107957911) (lf 837768497206870044) (lf 101717107957911) (lf 101717107957911)) (node (lf 140752589668512) (lf 107764957872136) (lf 140752589668512) (lf 140752589668512)) (node (lf 1007727) (lf 1044936275599491080) (lf 1007727) (lf 1007727))) (node (node (lf 12147990661) (lf 107214866874426) (lf 12147990661) (lf 12147990661)) (node (lf 1135011022429913244) (lf 15033172014) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1621361843598311524) (lf 1004413778987139114) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490073) (lf 7453376395475658784780) (lf 3490073) (lf 3490073))) (node (node (lf 12684861581) (lf 102266661453840) (lf 12684861581) (lf 12684861581)) (node (lf 99740291233317385788735498) (lf 1117002670965456950) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577896691) (lf 1044942872669577284) (lf 16577896691) (lf 16577896691)) (node (lf 3244363) (lf 7305757423382114566186) (lf 3244363) (lf 3244363))) (node (node (lf 58827831894059) (lf 109963243618328) (lf 58827831894059) (lf 58827831894059)) (node (lf 48934106488855) (lf 1008923977697722454) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950943320) (lf 1099000918718709842) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 3285391) (lf 8707746009480191049784) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1098979471933538360) (lf 1138821)) (node (lf 11142328850567594852366) (lf 109961363849240) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1794139) (lf 136353804124246) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 134148203995228) (lf 8389615675) (lf 8389615675))) (node (node (lf 1206973497100812292) (lf 123158389325870) (lf 936859779073704010) (lf 1206973497100812292)) (node (lf 12416639129) (lf 927827290380304412) (lf 12416639129) (lf 12416639129)) (node (lf 1925283) (lf 860278797688422412) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 1062960569982205960) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429905047) (lf 917571) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 109963646500922) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 1044957721042681906) (lf 16846266603) (lf 16846266603)) (node (lf 3309867) (lf 7231889380094826070054) (lf 3309867) (lf 3309867))) (node (node (lf 1826971) (lf 113263120072720) (lf 1826971) (lf 1826971)) (node (lf 114912858267791) (lf 136351925076026) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641320629) (lf 1098987173548294214) (lf 136905641320629) (lf 136905641320629)) (node (lf 3359063) (lf 828760193877082162) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73733) (lf 102265520603152) (lf 8707755018878469062716) (lf 73733)) (node (lf 102816619585683) (lf 123155503644696) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057755) (lf 9298122896727891165262) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084829) (lf 891789696731021320) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 18143082815497) (lf 12080930928) (lf 1098992666073071696) (lf 18143082815497)) (node (lf 94905178124558541550600218) (lf 138548935098396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443580645) (lf 1062926485121916940) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 747674510131773452) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 123156241973344) (lf 1269787) (lf 1269787)) (node (lf 12027736546106338197510) (lf 123158725558368) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639378441600868452) (lf 1099000916973879352) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3211577) (lf 8560136018197622521894) (lf 3211577) (lf 3211577))) (node (node (lf 6510092321) (lf 1117010363385823248) (lf 6510092321) (lf 6510092321)) (node (lf 123709085573321) (lf 16643981376) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147479) (lf 1062972121162809418) (lf 8121147479) (lf 8121147479)) (node (lf 3293533) (lf 936846584934170674) (lf 3293533) (lf 3293533)))) (node (node (node (lf 13355835527) (lf 89620398735384) (lf 1044938474623008828) (lf 13355835527)) (node (lf 1098981675520925874) (lf 1008889886931681304) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1827035) (lf 9298276025712291807322) (lf 1827035) (lf 1827035)) (node (lf 141304224719085) (lf 846774590507466760) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161436819) (lf 107214598438966) (lf 14161436819) (lf 14161436819)) (node (lf 1423205656064114716) (lf 123157382692910) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15638257831) (lf 122606687322150) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 7231970430594467725324) (lf 3178765) (lf 3178765))) (node (node (lf 8043618171440365453450) (lf 1008889885857349648) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128106595147973) (lf 837769590544482358) (lf 128106595147973) (lf 128106595147973)) (node (lf 111225898279995991999184976) (lf 936856481008582724) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3227973) (lf 1044926379995103270) (lf 3227973) (lf 3227973))) (node (node (lf 1324114369164140550) (lf 702645112269930520) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 14430134419) (lf 13826064462) (lf 14430134419) (lf 14430134419)) (node (lf 66528440393833) (lf 1099000918584492112) (lf 66528440393833) (lf 66528440393833)) (node (lf 3178857) (lf 7748479288848530505784) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2885902347) (lf 819744752848519196) (lf 9002920942854914785348) (lf 2885902347)) (node (lf 135801968418967) (lf 963869286773473308) (lf 135801968418967) (lf 135801968418967)) (node (lf 942181) (lf 114362027737096) (lf 942181) (lf 942181)) (node (lf 909407) (lf 891816085010481160) (lf 909407) (lf 909407))) (node (node (lf 810733705035399300) (lf 1597504) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 516151) (lf 1135020364117164078) (lf 516151) (lf 516151)) (node (lf 16712016103) (lf 105014769680426) (lf 16712016103) (lf 16712016103)) (node (lf 3522845) (lf 909804096448970764) (lf 3522845) (lf 3522845))) (node (node (lf 270351) (lf 117659824472080) (lf 270351) (lf 270351)) (node (lf 129207314768011) (lf 138550679928886) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577880275) (lf 1062972120760156228) (lf 16577880275) (lf 16577880275)) (node (lf 3359055) (lf 7674728333653995716650) (lf 3359055) (lf 3359055))) (node (node (lf 12550758539) (lf 981883685014552600) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215151126) (lf 1117012567778066522) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445145505848) (lf 14966030424) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3506545) (lf 8560181064089500958776) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 7674728343549600366652) (lf 1138823)) (node (lf 63225878470707) (lf 1008889885857677336) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398212635) (lf 136354072559706) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 1062977070374420584) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537246859) (lf 102266661527610) (lf 9003056054142271029322) (lf 10537246859)) (node (lf 16711622837) (lf 1116978477548437532) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 882810539720867852) (lf 1876069) (lf 1876069)) (node (lf 8658067553) (lf 1044949469739221000) (lf 8658067553) (lf 8658067553))) (node (node (lf 48929945346057) (lf 1008919577168183374) (lf 48929945346057) (lf 48929945346057)) (node (lf 178125514752004) (lf 102266661896250) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040943787) (lf 846777891391242296) (lf 16040943787) (lf 16040943787)) (node (lf 3440943) (lf 9002812839971183280166) (lf 3440943) (lf 3440943))) (node (node (lf 1564815) (lf 138551887888400) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125297862) (lf 1135009369001164858) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980582645) (lf 945866978798223434) (lf 16980582645) (lf 16980582645)) (node (lf 3178841) (lf 846774592386596914) (lf 3178841) (lf 3178841)))) (node (node (node (lf 565253) (lf 113260637044752) (lf 8560199080687033729084) (lf 565253)) (node (lf 8929061901273753084066) (lf 7896134288639582126104) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1567320846489067610) (lf 9298140911126400680014) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 70926889558109) (lf 76971719622664) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10035389081661512728588) (lf 138551552802940) (lf 115454895652946) (lf 10035389081661512728588)) (node (lf 7010609527555859234970) (lf 963856089681149980) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547845) (lf 860288695038050342) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 6936777489418304241676) (lf 3227907) (lf 3227907))) (node (node (lf 3959644179) (lf 1135030264486920288) (lf 3959644179) (lf 3959644179)) (node (lf 113812943986823) (lf 14362771542) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584211051) (lf 105015977639996) (lf 7584211051) (lf 7584211051)) (node (lf 3391803) (lf 8707745999584586399782) (lf 3391803) (lf 3391803))) (node (node (lf 123156108116120) (lf 1135043453861691408) (lf 123156108116120) (lf 123156108116120)) (node (lf 123159329751240) (lf 1117005965339246656) (lf 123159329751240) (lf 123159329751240)) (node (lf 7986667575) (lf 945870277333106768) (lf 7986667575) (lf 7986667575)) (node (lf 3408225) (lf 97862709608498) (lf 3408225) (lf 3408225)))) (node (node (node (lf 891803995751956615) (lf 10201096216) (lf 1062952873400959036) (lf 891803995751956615)) (node (lf 31339772698647) (lf 9298275989428408090648) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555800657) (lf 107764958093380) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445872513900345131196) (lf 1044932977064558600) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286291) (lf 109963646361658) (lf 1286291) (lf 1286291)) (node (lf 139100906021045) (lf 12482723886) (lf 139100906021045) (lf 139100906021045)) (node (lf 16577781927) (lf 1098983323579875366) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 8560136003903971360780) (lf 3293453) (lf 3293453))) (node (node (lf 51129505521677) (lf 85766202163216) (lf 51129505521677) (lf 51129505521677)) (node (lf 127556839325892) (lf 109963377115190) (lf 127556839325892) (lf 127556839325892)) (node (lf 13577380161132323209296) (lf 1004418178778546244) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3162439) (lf 9003074048749571244070) (lf 3162439) (lf 3162439))) (node (node (lf 1035927981061849222) (lf 10200924184) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728709) (lf 1638512) (lf 1728709) (lf 1728709)) (node (lf 70926621122665) (lf 115455097012306) (lf 70926621122665) (lf 70926621122665)) (node (lf 3309929) (lf 8707709980683172020280) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11476770955) (lf 10940022812) (lf 8560226106682844512324) (lf 11476770955)) (node (lf 9076653869361651826838) (lf 1135006072613863452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13060808272824844976194) (lf 6376062984) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105583) (lf 103360267517960) (lf 2105583) (lf 2105583))) (node (node (lf 3691192343) (lf 136350381572160) (lf 3691192343) (lf 3691192343)) (node (lf 70922862567481) (lf 1135030259721961518) (lf 70922862567481) (lf 70922862567481)) (node (lf 15638241481) (lf 1044957720505810986) (lf 15638241481) (lf 15638241481)) (node (lf 3522847) (lf 8560226075896518934540) (lf 3522847) (lf 3522847))) (node (node (lf 778267) (lf 12214255632) (lf 778267) (lf 778267)) (node (lf 1053962173196812426) (lf 9150593966940080570422) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16309182643) (lf 1004413780866187334) (lf 16309182643) (lf 16309182643)) (node (lf 3178833) (lf 8560199070791429079082) (lf 3178833) (lf 3178833))) (node (node (lf 1053944578863022218) (lf 1135006072345427992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 999917328870719638) (lf 1135030264822464608) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283625) (lf 129749620555839) (lf 141303956283625) (lf 141303956283625)) (node (lf 3309941) (lf 7748569360841078079544) (lf 3309941) (lf 3309941)))))))
set_option maxRecDepth 524288 in
private def p27802 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xffa21ac457086910c622b8430885f115c217443388ae10ca236c45508d911ae22a846aa37f0c548df51bb853646ea899c45922651b3e0e286cea2870bf48a151cd808643ea8e5c4b70b61472609587c10ddb202437651c7891a16c23cec7c70f391cce40487328fff1634192875b0ffd47160de8134a387054c89251c180ba0d7a8dfc05d09c20d4a8dec1c50c4a187c12251bb85fa171c085827c88cb11343568464a1b7054486d51b9821a46ba37bc7510ded46de31282c088d3113423451b585fa042c13c51b38f82201e4048806a36319f4342865ca35f11642e68341080546b61af8363071e0d4a8d5c3170a4a1272237c455037a1ac423742c385f60b0a8d4c1bd08dd1c66286807308fe07cc3ea84df8e861c6226dc4df09b61a5a8d3c62505852e5e5db8ab505962e5a8d2c4c9009e13bc034911d8fbe1b4e3dd86d28e37447438d51a3814a0862162c2fb0589468617d86250589467e0a48170a33b1294277441387d2104a596c07303e92c46205840917f90c8e252832293d327a45968b0705162c42596c28505122cb24f4c9fd13d20a1c4f6519b8d0a19ec3055199821a1002190c03d0641465e03c81f48e2712ac286830b00e600f4389475b8f761d6a8cac187032204d28c9c4bb0cb616c28c8c54505f2029410b518f889a1aa41d884668ccf027c333805500614636185832189560c828c5c4a9231300dc0e7518780e645ba8b6c4a922d94616256850d00e6459c0f99183a2261c028c0d1490d5e1a5a8bfc31508b611641a94727901e1c9a8bec4b1095a423a8bdc49d0b2614f28bcc0d707b909ae17b826aa2ef18343aa47d985e61f628bac039064108ee0188109047609f28b9c08106f526861d883ab134145c63a2916b903e1c6a378c8170de1456e354844d0a860e348acc55f223a1dda8a4c6210c3e12728a3c08106f945063118662a27f02041bf513d8c4e0f64218513b85da199248bc44d036e1f6423387e78e9a1f163e387c48fb306dc184479788aa11ba3afc04506591bae2cf86608d9f15fc06b82408d9711fc8b58534839b129c0e646c7899e014c19c46c183961af603386b98e06183640886ce8737127c1cd900f09723fa401f81cf0e121b1c3ad839b201e12e48a0439b9cd600dc1cd8ffb093e456425e901103961c1436087e7224e456425e9011228e44ec80946098c1a19f4304439ba27a121c241839b06160c347f48ff5097a40441be838f2002155448b439ba27a39ac24f848709060e6c7f484bd20220df40e587010d721d7c35e914920011af62aa849f0e061c1435e86c10fb21f9c27684790a610fd68a88704873744f4243848306fe451c89e8e6b227e1d4c35c875f06361394243848309020df48a4836307ca0f0c21483d317b20e6c023804f22b50e6e272831b1cd644fc3a986b90ebe45241b183830eaa1af4367910907360404034439b9cd6121c2408d291a5a34ac7fa83f506a20e6c3cb805b0d96068437581a3025601a289ece6b093e02047678035227a3fa418583231cd602047678035093e453289ece6b01023b3c01a808b1ed2451c809849f097a404428681cb0e0a1b043f3913ca2df00d405c8096a2b3451c27284c1093e12f47f4831d0eb61b1c384915903950c76185831ca2db191429a516b8fc6203c3e551698c86163a8b3c03b039d45962858530a2c70c943ad86c70e12458601f81ce864b0c2c192515f8a1a14c28aec6450a65456e1a88ff4a2b312f401f8fe8a2af0c848aac53522a71d5c8a8c8030fcd453e322858ea28f12fc7f4803f093e451c0e5514d8eb61b1c8a5c709039545261c1838f1fea13240278336a28f1c24363875b097e45067f4803f22811b0e36187fd0b1d1c4e0fa87130d7245163a98324a287174408b827ca2830c2c89fc49f06491dae3b5880f0ea544f629a913b8c86403289cc383077544de3b5880f0e0144d625881cea267174408b8400a26317ec2ff8696a25f010c196512d8dde1f1c40551258c4610c2238c45508e114de18b91248a6714dc23a8532a25744a409980f6a253435c0d0813101ed449e2858534a24b1494045837ca24718b4160511788f213b288ac0052241435e06780cd03411c36265911709de4454386466782ce05ac04f81a1019a435a332c6650cf6199a86bc1c1014600c40b3816b21ad43a60e2824f21d144862b482268747116c1d147678f761d9a88fc6790abe207488ec81f0fe1446e407876aa2331ae43af51178002132c0ea5115901e1f5a889c80f0e2544463218534a21f192429a476d8ec21db2886c10d03413dd6286850b1ee9442e39a828c8f231b0c3c84007800e0004884c4c9066d441e35e87d8a20b13bc23d8586a1f712e487d47618d7a1d82881c76f10061e3a387c70f10221ca2880c76b101e1f8a87fc69d0abd43f6408870ea1f70c4c1ad832c8ee71b1c3b950f9901e1c3287bc70d101e1cd2395c72b0e2b200c38a50f5899613ba879c7c30dcb1fd437250f18222045401841098226043c01841078212041c01850ef8c46052c21850ed814a0302183c2f3060d43ae12480d1048143a606885750481439e0c4819102e1439651d8c250812305a871c1b9021604d2870c18b032605c286fc1c1091a08e40ef50dd8bda049451d50db8d0619ec0fb82c4a1b32f741d88994a1af01640d0431f86160c7a86ac1b70609) (q (ReplayFast.packedGroup 6 0x26ec1d589b0a53b0adc94c8306a5370adc94cc73f0e8d49161729244a3d706dc8f55297875247fc94ac9ab184a0ec461452938376467a948c1b323221aac8b587450611491e3e89246a51f43cc05f528d81b603ac01846fb8df602fa945c3d30801455e22684090202455c2345289897616c2943c04d03ad4a16612843d15694a0e1c592818ef21f0a93fc2790b96090a93ec0d1047949ee08b8402a4f30434201527787a649d63428430a4e70c6418b842ea4e3008407b526f8df21df28ecd1d9018149b633d867f24d710cc934c1930745499e0c98432a4cb441c3e646fd871a0e2c26486fd06d9498e1e99132a4c304fc15a525f812e4976370875ca4b707d402686c50e2d49660dd846ca4af18b40fc82c4a4730bec91c52558dda1d2418443eb8e8604f430a818507d6108a929c3e30cc949260fb924882cb0c1c0b292518dea1d32927c0a7017d4936358846aa4970f8c8275219a4320c928ffc6b123fd492611b8030a44304ec9104145828a051c0185221859e488237dc6e50df5491e3f8855ca48b05248d0524383d60832920c67d0d0a198a91fc6e10fd948f60ff820ca477172434b52398c520b0c2bcc5790d2d48de2a38216a46b13bc3b9d1070e051bf63b986fca46700f404d52318c5a0b12917c701039d48b63588796a45702942a29104a4030b449005229814a02fa913c43d0d3e119a912c62524471ac4331521185a24842910c617056d443622c910c8ca30c1c32880e38ffa1d1a06cc0e301b200c290fc09b09de441c36c51e9836e47a28f0d1e10ab948761d4846aa437441c3f252058d56481290cc70b0eb9485e084827ea42b02b41c650eda1da02fa909c701039148460d4843d241f0ec48f4520d821609f28f3c54323cd482e02080a2a4130c1c8f680bea40f1514902d1f123c6157237bc6f71035480e085827ea4031a8418351ff837611c28fec14b086547ee2a1838aa3f313841a84425827a10ec30a8424a3ef12b48fad1d123e70fd429a466b82aa18bc219456186760e9434684028ab71584335855aa3e306a48f7c6ab060d47b6373874ca3d71ab418351e98d5a0c1c3f38466a3cf029c1c551e58fe6157a8f1c74f0ff147868ed8468a3bf1bbc3a651dd88ce476e3e287f6a3b31ddc37151d7818246b6876855ea3471e443ac517b833204d28bad18f22d343cc060515b820204aa8abc6c90f79451636286fca21306143ea5105817e1574876c6e90ff11ffe25787fea1ab0cec2014917814e0302413c0d70afe090a333c0410ccd2096257914490470c5c8d6423b85fa08ea410c4bb22f5207e1859156902f128c88246c1806e1b0240ac4a922d12046258914e901f12a4888480985e6245a401c3ab22b50c8e01c83228feb0be48d147c7861645d23ddc30d22111bae35786ea86130bcc184421785f2085a1b7c30f06dd1ebe0d990ec88cf11342334333861a0cca19cc30d067109b617b826c84330be410c436b861e0daa10ac2f904291d4617990d4860b0bcc182430385e60c0a180c2f306010f3618883cc866b0c3419a4337861a0cda1e4c31107910f4618883d087970c441e54425889e10921c5c45307151be63a886f88e9f1d443a747258ea21c92374c7510dd106163e381848deb1f1c37a477b8f8e1dea3a1c7c70f5d1b9e3e386e68ddf1f1c37740138e86004a385c7430e151b863a186e08dab1d0c36a472f8e861cba362c7bb0d891ede3dd87b68f4f1eec3d347878f761e1a36fc7bb0dbd1e4e3dd87928fe71fd43f947798fea1de2390c7f50e411e6640487988ffb205c40a47ab902e1eaa39fc8170e7d1f4640f87d08d93207c3644777903e1dda39ec81f0e791cc640f87308fdf1fbc3fe47b58fde1ed23d2c7ef0f491d063f787408e731fbc39c47b390061eca3c1c8030f051dbe401876e8db7200c36d47a190221e823c0c8110f011cde40887368f97203c3e546b7901e1ada3c5c80f0f1519e64118678903b209c33c47d5904a19e23e9c8210cf11f4640e867888ff1f4423f47cf8f9e11fa3e6c7cd08fd1f2e3e5847e8dff1f5423f46fd8fa611fa0c2c6fd03091bee37d81848df31bfc0c246c98df20612009c6c900251b1636280128d7f1afc00946bb8d76004a35bc6b70025475625481ce856b0bd415a42b785ea0ada211c44f08450fce22883f287ef11441fb43f988a20fe21c6c45307190da6187836886db0c3c1b64367861e0d9a1e7c311079d470e22b91c288cb06dc23251b785f646da892c457224946a622a91a8a33311648cc51ab838646aa8d3c2fb234d463e0da918ea3a71ab43ec51978a26465a8b9c31722e545e62bf9178a27f0c5c89f51d1895a459a8e7c1bb0f2d451e18b91468d8f0c34363475f86261d7a897c313225d44f622b913ca2470bec89143a788b60e9a196c313065910b622b842c87030c5c1c0437b862e0dea1bcc31706f143ae0e290ea8743116c1d0439f88b60e7a1d2c45b074909ee17e827a84ff0bf413f428185fa0a02163c2fb058d0b0617d82c0857f0bec15f41df8382077a11ec1c5047909060e2824087bb0c641ee4351862a0d42202c4590809100e22c840288031164200427985fa09e213ec2fd04f909160e28244847f071411f4243838a090a0ffc1c303fd0d4e18a8352869f0c541a7434d862a0d321bec31706f90dfe18b837e87fb11641fe43ff88b2) (ReplayFast.packedGroup 6 0x339c3dd8d4ea2ef00e4192917700cd0c8e88c8753064907960f28323246b129c2598d6ca427122c29e514da25a095a191cc6703ca0c8a896c2fb05fa37e606882449b670404953912d0255360e967871b0fe9352602780689a63124c2d84d0182364bca67cc03d064a497497d4c7385f60bf46bc92fd1a150c8e1918d6d191200fc63981ca99b301cc04b432386464b346374ccda20e13b2191cccd06464b346a44c738e121d6c3e343238992013c01b832303961c04384870322321b4c883833900d213bc2058d60864700dc186914d0645205638081cc8f770bec35cc525011607fa0f2c1e5064e319c66681e5093e12e425f84bd05fa12040ef82fb0906007c0ff84850042091463980470d7237e46c182fb03fe1eec6828d01006e336467c81cd25be20523ddc0371c0e13241868cd9039a1c0488c87cb0f76144c286838306fa36ca66cc5691a2531ce6498c8f18e632246348c6b0a1a0c3426485690f96484a636d26509dd1ae666686830d22180c0cd84030d0606345ec8be1080e48d20f2cd3118ce1ae46338d3119b2079463652f5a1f6304c9528a3298db0784644868305fa1a443058c6d0bda4c42698c1e318cd33660f28c7c998b144c1b541e598ce0794698875f06b64bd46fc86b90d060bf434883e31c0e180c6f983df094637642b38cd90d061a4430182fd1a523314988ca3b16e32dc45ba52f59a621d7c1ad86b90d06063434883e30c061e5c87d529f8c1a1c0c0e352358f2e2f72698cd310ebd43ee1f390e5080e102c51b4deb89160df25b8c28505122eda0f2cc67199a066c0c682fd0d22100c5d78b711bd6135c0f281df026a0054519832d050a140469490fb182d37ae3488c67199a066c20182fd16e22ebc35c8a331bd60a140f08d289bd7319c35c869118ce33340cd84031bd628cc87d8c17053e2cfa87dc69118ce33340cd84030d0606342068797182537ae34186910c16305c1f18cc49b1b0f3469ac7910ec9336e25392350399336615182511a7e00dc0e686c38c8e1b0a66ac0370399314e2048c528d731a44666868302360f8c1ef80ed0c06336435c8c8919b631f235cc04f19aa37e401b86b899ab00dc02780690c1a1c0c66a91351c41335602780690d9a44642648cd506720fa46f54cd98d061a443018cd91b0534c666681e306c1336e97a8c9299b3363497a8d968d73073435c80689377102c20689b2936f26dc4ad84091375335625185e32349253622980ad0309252e4a58287129933462588e20999f1b143844ccd85fa332e270805d03bd33166628ccb1c0e17946fc4ccb8bda179c7104cc59a5234c42f18d349983007c0ef4cbf8a3244fa633d2ed198a0f8c341818d18ce11c46668cd5197e066c3488cc10ebe03b41ef8cd1199e100422f8c13146e0fa42058ccb21ca0d5c3014cc1a5da33141f18c67199a1a2c34184b9097a336466d865d0aaa33046154cdf895a073c1fa91269983335465f86430c92330265ec075253e026a633d2ed198a319c66c8c9789720d6c3af4c67894e319c38387ef25da33141f18cdf19a232f49884c6798ce325c01d92ed198a011487d81cd19b1319e9768cc507c6337c65e91cd19b2129c66885e30b1a200438581cd006e319a991c01f01453306660825519bd49469288162a6430494034531f80ea4c76384931b8dbe026a98cc38f0a6d4c5e25392cca62b1324199531380ea026a988c5e30b194c3e377812aa61b4b840e453078e0e1fbc2c44cbd8ad24c1c65e530b85f60bf406bc0d70afe0912984c5190a794c1e17d82fd0ac6159c12280d7199d1b0e3618706a60b454429a5303a2a214ba90cc1c72432025a980c003000a07d4395822897a318cc29e4b6797a20a245b352ff8a8a0854392881ca5fb15d411f4b2185962c8297dc07301354be615392f78a1a2cb290cc6db0e0932fe65f81e719b2129c97b8cc5007e48640e64a6f94e229bc1668a7ea5ef3364341869107c6337c668860325eb178c5a352f38baa0a8a275c53108f213aa978c4c925df013c19c4cbfa5da33149778b47197e33442f383e319bd4bbe341869107c6181a976c4b325994bae01f831ea5d315b406583cca5cf27e44fb843713fd4b9634186910c154b8e34186910c0d4b862c692df8fde1c1a96ec09b0c664b6e0ac82eea5b315a42c652d7896215a496ac58d25a72004968c70b039d4b3e2a2855ca55f102c957520985ea185c3e84b1796460b3458b47318e621d125fdc6ab17d306cc904499b8e9e20724cbc99b132e2f9c1d78998932f0ec41d589969337266c5f483ad17f54b3601f91628af315f42bc52cb83160e8a941c1b5014e4a0c23452c9806e12c4963c069258b1ae40e752c3807201a48bb831ea58305543178430a57f1abc2cf8606a57b1acc30352bb8d66473a8f6d1ed06114ae609d92b78c2e0ad295ac2e323414ace34f843708cd4ac63598796a49f06d41d6924ea55f04042db83f68aaf155c3f98678845b0424018822d04f91bce3f986f2a0330a245f7c0ff0b7209b2588cb112032179c8694b118bc617b480d4a2b94562c445f752ad822e1012955c43713b528a69548bf1081a28a2954c407081228b2953c5b70be54a9620690e4a5470f4c1fe52a181fe04045b8529f88760db2622c2fb02920682621c149058926c64d88c59137a0eb462249b193620ec41d78c429363))) (q (q (ReplayFast.packedGroup 6 0x36dc7098e051bd235dc20c84a5007a304460d83250812101c3a98a35183e1e2c305829b26a243a468c47d982c2026a326c03b267106760ce92ed1ae1155e97d925d23190ee622b845b22e506761f1819c866f014c2678336833b067408d868108aa11643478dfd0c06274c9528c12833b0ee46d8819d0a16155c6b88e110c9a379420c8a4b0fb238942b383cf001e00141b6876b23191f663268de51c220ee46d884190aae35c40ce8a4b26a2345c12787d89497142c3c787910ede1d641b6800323191f662ab8d711c2219346f283b91b6210640ce84ab0a1600fc8c687530eae446c3c5915106da4d4403c8d1719fe15d406882430572443c6a2464d9c2206742ab8d7109560ee46d8850b07c2389432191550639155e1ef8de507c638940ce8529077236c43ec86890d02115434784571bfa180c708865d0832190c62b840718a906760ce864d19650c7e5a18a7508722d020cece1f149606741f08de4833b155c07383e31ae200f41dc8db11c221f640ce84590d1e116c20c80ed1bfa0fa46c891bf063e1d4c3c593511a2e43a42ba827f0536464c52781611a89292e7088e2514a2292c1f24a51877236c43ec83df1bca106434084550d1e115c6fe86031836115c2038c1e949f115422b8ac1080e2b0a525c3df1ae200f4257916287730ee46f289eb88b2115c22d837b06f2009c24983dc8773115c22d83b922e632ca1dcd38b1c3e149467f83b90dbe1c248e8452588ae116c1c0c08b0a4a0e021dcc03b2716387c3ec845508b633645258d71191a02e46e683b906aa27aa525c311064229263ae8a3f8e1647424fec5750485274e34084550d1e37f430190fa8c9b082c70f40e381c619322abce110aae274a4f5c9eb1b2127de22c845722f127ae1f48dfc8aaf155c708845508ae273451b84391469275e25692cc93a30a04151455785da155c344868113a219822abc5570d121a0412889cf8b5a19822abce110d121a043478457147e1814524866113d60bac4fb855714a610e44ec45579c2234cc3408a3f14921a2432e89eb0cc20bac4fb82df1c4a318c22b86a50bb228d4294844b08b610e44e789c70c3a155c4eb49f788aa28da4f9c27d04fe08bc0ed849c93d728fc34486811492198432e868f0c0a38946998e1118c611544fe85d913f21a94294844b08ae116c4fb89f30872270c17289eb13f618742abc5430756155a524ce1113a7115422b92e71c22115422b80f313a528fe708845508ae274451f85ad13a7274c5248a51087a2952524c4390876296a51fc0f313a338443ec845508ae27e44fb843713fe167c4fe84071bf91f6622a845908ae1f645248a4b1c2210e421b89d1149e28fc2d689f4947f1a2434084590cc20bac4fa49b588aa116c1de40ad815a48da3ecc7d9033a063c09a49b3835626be8ed8466931b1b6c36847d9947e11643ec8283178e116422b8c4908b630cc22a8c4f0d5a26d41d688090872039c55f47d98506116422d89b30d5226345dd81b70fb21d343a587c50fe626bc22b845b08b230bc34486810762463c959855b087230dc2948ab905da198a4c6c6a9050611642a183ab0abe1fe43a791d3131a2a649cb49b38506115422c845b18622f144d9939b8d56150c0d983af2733479418453978d520ec48c791dba3b6157a9cac0970d7f1b6c35f53938d560c0a54cc45908ae474c5e1843901ce2a6251fc45908aa292c22d8a3f050628744f08955149a1ab43ec8547075e47968f2874aa723038c327538fa58a01b29c6c7ef0fb92d362058b4ca2f30c648bc538b88ae116c9c4c51906f14e1e35891cea70b18bc0aa82c4a7070b441678a0c8ca31a8430a8650a3f301748fc52ab85be469a4e9c9d3255627524ddc29704fd26de4dd89b6a70312b40e5514b8dbe452a3c9c4d5069d1cb63c9872ca6ff34d41e4537d8bc6103a9bdc51906f94de6292837ea27344e41b5537780ea025a064c311019201c435b53758a164dce2aa8530a6e30ae4121536f8c8610fa1b5c07506d54db6264936b809e0cda1b5c50b06d54da62659286a6cf132427751838a1a072c8c18b2ca55b17449565365890612041c7834f003e0df29b1c03b006e38d29b0c1f702a20afa9afc0cb04524d4c0e753598e02444c3939358a6bb468c192535ba1fa1c0a9acc225044611f400781f4a6af12cc8b05355896215a40e7822726a71c9c3804165835205929a8c0cb0ada0f3a9a7c25b05194d360078228901b1d3c40647e98fde1fa22f9c6a70be620343a7830896bb1a9c1844a8185f60bf45ab8b5d05a22a025acca8516c20b2c5ac534b88f6089a9a4d15122d94d1e1ac8502a67f43e40ea4c7384364cfc25984b118e6093c6bc5345891a1214281534388a20f329a0c4b50a054cfe17d82fd21d244b493e856304964b3464f81c90e0e1fbc69c8d79041620446b9533d8bca163299dc019004e028a99cc75d0e16073299bc50d101d4cd603a841906d94cce264804f09da019c1d78336a6630724997c3f50a614cb63f0932b8e160722994c53125a34b443f653278aaa13b2980d16f017200240334cbda24e142c65e4cfd8bda13ba3ddc50d0a1633f43dd8dae99470a9c9804c9999321eec6515325899213b238bc7170dbe4bea964c1252591337e3248cde98cf0a9c67341e598ce078c0f252fd96be0a245d452f3892607fa932c07300ea) (ReplayFast.packedGroup 6 0x405a6f4c6350fa115962b287ca9bcb00dc66a804f0d79377608b827e9baf4cfc3804dcd806e00ec72242e585ca198a6e1d3030e0936f60c484029b6f062423847ab8f561d1a66cc03b229633620bac03b22960262097d13706d904b609781750259314662c8a5d081231426d9c24d26e136c641382808e631a9c0d787309b530f4c1f24da18b7203fc8844d9d8d4a06c420684688ecf1c443b386c69b37102c3634731a0321cc41824d95876e11c26c8d1c908d1186630c836c9b0f03441204751a1ae03da232c4650fce1d426c1c5e5219535fe0269176813b16e42fb4099813a000c04c4d7da36611a26bbc149058535c61538fc88ccf070433348258616209262ec03718b9359625693309abf15b49af4d59881636ca6a9c1b122ad08ee24c823a903f12ac40f4d4d89464cf26a2c0730fb1118e25484629a6f12849934d33875a4a0a68cc5451b05345e3559206991b13446464bf7836a2fda687c03d0649341e25591269a0712849ba494d85f2253267fc1b3245133ce0da920e98c7044c63149bb821626ea677c03f26c533b616792b899d706a49004ce38356489a190c30b06411d46356875099c3115c87744a5894a1f1a0f9c0730a1a07ca66ec4af0649335e2e8927a99a713442698696999312e48974cbd8b7209aa659c46725020e320a5c3d3029610c2646c515096a1272640c0570341318e0ec827e98bb4b140324c578af2090a432c1af0255218e43188650939251e0d481b3035e251a561c407158531563d9878e98a724ac204893a986f0b2c53d4c33859629da5fec54909392fde05283b1251e463a404c6ad10112fc605383af0a860e325f5c67f0d0e19725e3c6af0c052eee312822b05be0b0c0c88278969b169c3044b2d8356058a52cc287050a2962561c6a5254d2b063e4874f23a52afe1c28c0a954f116422b84391821296e22c8aac94ab26d46e14a4f87d24ba2525c5750b611a3e0008324883f1d9c38443898992132c52d84cb09921a3c27286810712180c52785e3083e292a1c4c3e3071211cc9664815806e20524fad0f90d991b5636a8768902b0134963464d8c9a2d344fc464d880e10344fa45df897a44ba231c6430b0d118601a91a487df159c2c6401380260674253803b08c2118c2ef83ef102a37a41ef864d1aed0fbe22c845b099613241f7481588ae116c253881514aa14141bc4a99804e03da52ac31122261f2c596856d0ace0a9468c8a511c55292602686c0902b00ec40a47558076129c3aa49d394920c922efc463136a0674286803b094e274c38487050eb6454419293730bbe35623aad2d126e5177e01d84a71b924b4499b83e31bad118e0098525033a00ec253845708b627ac1bd837919e6007c282848b062245fc67684c913a61c0438487cb0eb6159c1928d0707c633aa230d38b0025107606880f683ab132c02681d487df36548df8cdc878f11ec2c64387836e1ab418487e708c9057e55a84391849004e00983c7070e0fbc0af83df0d021a3c301841d083f115422c841f21ca309407384391569107e22b8c1e883b115c6ee8419183d057e1e38013070e0fbc1ef819d08b2115c20e841f0bc6177c6ee841908c2057c2318c110eaa11a2231c45708b6301c1c28d8708c62f6a3aac45702be0a0c3e087c90dda1d3c3aa915b14691d5622b815f0506039c5578161060a2ec20afc15f03622abc0738a3488c7115c1aa8c811b8602e44d2446188aa115c60d441f88aa115c7058def0832306c22c8457080e304220ec41d0bca178c696441d9c1617b469b43ef833a36f420e83ef0bc636a220ec6810d1e180a1f7cda907be36841f7841d08aa116422b8bf717fa2fc4954843901ce2a9a20ec45906aa35fc1f48c1687df36a422a8d9d08be30921f6d26f07150e2622c845b0996132466491bf1a990e1e1e3801314aa354c0ce8d7d1aca178c62e868f0d02180c22a84590896115c22d8755199246fc6a6835f17d62ff45fb8bf107120e1c2318461083e10741f783ed22111d566b28d7d0bc6128c26584ef0fba1fbc3aa83e494ab29540ce4a5b88b2116c66991bf1b0d293e22c845b19c246fc6cd47df81a2090a3aac45908ae034c1ee85630b190f1e009819d1b5a386403a84a31496293c1e38d6b064a1d548838df70bc646721e3c19d1c32128c340868f07be37843018df70bc6292c187845508b2115c22d8a5b07d2362c8df8cd7190e013427787d70fbe1adc36983c718a601a252dc459182d293e01a8c869497116422d84cb0992335c8df8d8a93a7129c8b344df88324d42009c19d07c60f844e98a4b00e6137c6fb8de11b5a35ac1888513094a00f419287530eba444c3c58a4f14a23454065856d079a004c3e583e9008e130c8bf8d8a89bf06741f183e113a6292c26f8a551aa5137e2898a551abe106499a87750ee2137c3c893511a1e293c5284a55894a00f4326c64d0649294e153919694a315d4068824f0485293e1528b2c94971a240cb8ceb19de33cc67d84a5007a106419287530eba1d543ab911b0f161b848839151266a4d4465e847919c6340c2ba80d1049e090c16291930baa46724e9c3e107c61a0422a84590d1e115c10289d3149635946af8d531ad610642858c1118364cd420484070ee228d460f87910c160a6c9a890e91a1d292e18583210c9a06724e9c19d0d02115422c868f08ae)) (q (ReplayFast.packedGroup 6 0x4d7a9fdc543075e15729fac1b327e9475e0d980a70d56150c1d791d68bef16dc20585f685370a6c90153f98b8a4fde19d90d503320e929fad1ed01810fe6080840b07f14fce19d8360a3bf477c9d553f189ea4fc29f6c6a927d94fc627d9148a7df1abc32e53ed836a0ec4234406d8516474a035c06d000201aa16ec2dd18854fae35983b708d54fa626e8696a7cf334c28153e583660c1a38dc5450aba1c6c10c53e3a3da02fa9f0c4d50a0546ce24891b2856b0ebc5fd426b8e921d14399873d056a09aa9efc59f0cc94f762d68664a7b7078414053d98b424a7617486648e7f167c5e3471d8d56151438e821702ee05f494e471d8e3a45ac39f8745056e05cc8f753d78ef61c8a667c1bd0d6611c25e0c04d199e071a4d9c6a913652e260c8819901192e1e25e853c952f2a5c5c382cf17812b1e1668ac6951b2a345c453c983ee4f22480c6a512012a1e3128a86a73b06b49ce43d58b920f52510c6a3144132f61448cbca1cb172487252158a8e4852462c629118917e62e485f89bbb17446ee43eb889e0faa1f6c45307d94bfe17c92fea5cf4b9c70853d5a7aa30a28a9d15306394f56611840d1471057e0af8c1e98a74f54629886ea7ab4f54433840b12494f56206840710c54f4e5da8b9505962aca914d2292265055e04382bd01aa055a9e8d2ed20454f3e19d8cd6a79b072496f8590a79706442184429811210a40ab53c982a24dc29e3c1a927754f161658b928ab315649d548ef943210245d7488d91de0b2c44653c3a3ba2f165e28bcca3bb1aa48ee855ca7774eec9d553c1845646da9dfc4d9072a15322acd1e30ab14ef68f793bba3c64e9a662c079198945168e1937a80a7014c8a253b9894e434a9dbc4a7095a12cc84553b58996336a3ffc0390ffd4ece2b4858ea763159c2c753af809a31724d7c6a9135d486601681c5236e055a5cecb9d17c1281e1438a0696b701cc90c49d593aa2d6a9d6c28b146d4b9e35491daa3cb1aac8f291f096c70a245b14a8785be0b124e2c9c5150d4ae60d7828b27552d6e97392b8938b0a2c4e24a59836e06bc4334a0994b22d6c1458a0891b706bc0d489ca90a7214c46d53ab8d560c225e2cbc50816287a9d4c40314512166143828b1409214e429828b10b14e9e355855ca3c31aa48f053a5836e1ab423487e723d515663558558a747168430253a18b42181a6cac6ab0ab22e868f191ee93e70a448ab89f2973b103451343f38b6e0fca5bfc31506260d7a562c31506260d724ead2e7035e06a44ea4a8d958a0b341688a8c958b2e741658ac48847185409e843b08452a1e543828513b12d6e52c8b7e9593284c1428b5a91b7236c4384a9195920b341688a9095932b241658ba098a306f46ca499392ba264a4c2c1910332023408346938d2a1a4c28f81ff18a2020c0d042b582f60ad24afc05303ad25764ae895f059e26129cfc1890f2d240635389009aef35dc5dc495d859a0b444ae539d835e06944af538fa00a178c804538ba0024dd685885e521594dce28a853ca6e30b6c1625363836e11a29afc53b093925c65a389710516252299fc287159549764b88b47050e25b231ac7d10c6a17ba6dec22b24ba0b0a4c1cdbd08e125ee1d88bb49297260c4a5828b051225ea4c1c99112b60a144c1514b8d1a452c5fe4afb88122bea57cc40d08162be24dbc11b136d4cf606983e4a673006c01480a2a66b0cfc02f5323802a4c8a40fc50d103d2f3e0c4827e938b272414389c4940328341438a0090a72164143885292031a6c5e748db92020a1446d5331858a090a993c2db04564d82952c59b045e095a942c1f701190c16355830498a3021c9524c4f8d4e0c125c4ca9b17120b3c5e74bcb88722ec2545c2cd15152e6e1658b9a97034a146164a89859a2a22526cc511702293452b4b81881a102c6274a4d880e293253eca7d1655288635286a71795282e505828714412d9e5c08b668d7b00dc35e81c6a6070f5c20052e7836e06ac0d889c8a58b318c116519d88a24672952c51f03fd2f4e66b8a28971712049524a9d8046007c00a81d90212017a515cbd3153a0b3c5c54a29945228aa11dcc63047519a688786689e8b132c7a252b9943e069454d52b3851627ba955cbb517660eac5d652a9896a1342952c4830a994a0e21d8c1a95b329841688ad894fb29f41658b1ea50301f403d81a0a4f7005400b80b2a4df08ac955925d832209f291bc31906260f92914c1170afe0a02913c0f90501483e09e8184a40f10dc5a05201831209f26bbc43b1761231616e82331aed216642c8289118947263bd874ca367008c1a743d587aa10028cec5b7241145fe14f85a7257945de02080f6a2c708ac16151578382071413d45f5a36617d2268c4d10a05455601b86bd19a9452e19d90e497fb152c5fe513784660b0a897c40107fa04541a7510f86320c541fe457f838a0c642bf849ca1f7140430550ef8092019a04ec287013919a687884028bf30f548cc45f58bf219a42fa50e587aa0ff2865c3d52265406605981a0a02f06ac4af46f78c2a04f432786f702c51afe35f809a9f93045c1404e2b8cfe1a343014e25830e10c25c0c28b050a2e02232c43d05a2119270fc191050132f607f8cbc8d77183435d43f98b6e0fe2708c6a908d1382e399826c9c0b132466d4dfd864e16bc2604df7806e4e3a6f7c6490c8a) (ReplayFast.packedGroup 6 0xd5c5e18c12989b0c4c228844d06c20cec19f833d124a2f440228c3508620dcc0a74c4b98220ecc3bf845308a21134618891f1242312c62683d3065231241a08bd1085931366258453089a248448f8451186230441d9877f07a60ca4624834306822f442188089029f053c0184c4b8766113422984511b5230c2624c3d321ca4a8c1ff86850b9a0644878849d06ee10d2608c44d17b92f0e1ff83fd03321a341d24abd8d6648723c1c451089e30421e8c18908d90ece2278451075234bc6ed83b3249a31321d9c3a91a5e11442278ddb17860ecc1e8867702f2312492c8abd05a21e0c3218d948f0711446ed844f07a234bc1d4846b0d66312c1d98df51c1e179c3c14ddb88a6376c1d48d2f24ce0cec934c44f180d499e229844f228e11c433e867f080606641d28c06a28f0624201867d08d5376e2278bda9a5f11342278c1a9a5b0e7c1d0868724cd30d6216842f0d0e49a25e8c6270c56127248ec3d318351e26258864727611e0e0f38d2e887f12bca1043998d1a0e6420243b589a6172424e43b387a20ed42aa845308a2113421f943918aa376c2f183b30f06103a21fc3b50aaa10fc1e885e3094650bc3d287dd09e510fe1e883b5087e0f7c6b1443f894634b21dac43f28560ed43c4479f816200c23c4c3130efe0f441d4940d0bc650bc3cf878b28220f7c6538bd1008a1d7c3c4943b186a0cfc19d833d123a1274313913d085a033c0448030986b30d48a3842d085e1a140c88400986b114c228844d186a30c465fc6b308d51e26229844f197e1e24235867f0d664b2c61e491d88a61144226891d124a4fac495540d87a231fc1ef8ddb282250343ca4bd1a2321e2c3d894111b011e8e3d88d47285d0ed621f942b0efe0f44229844d07520f7ca1c942728762f44a088c7b1bb602e4a1783b50f071e0c3d1543b8a2e146421654399bea377ca1794379bda50423d4c70b0f5150d628c849ca8670f4c603542b9c0632441e88451089a178c207940d0f5150a631186b10cc1350e01e87810ed60c921b7c03b226901e6229844f00f2144c1b7478988a6113c228844d188e0cec61c47879b3e0d9c3b894291bbd10461b3841126dd1e16a148df48eff1e1424f83d128661dfc3c38d430f114fe602180a29a871554a158cd50e0a1c0c8a8910709da11e4103852f1a851e2663f943307a2178c3c287870aaa12e4229845107522f7c60a8c0b185238ac9fc4787897a127c701942f0f521c2c8c48c908eff1e1c25e8cb7089e1144193877f0f1650446538bd907a62f6a3bfc55508a611343bf83b28f0f12f43c48453089a50d43848787076a02e46485435893e459a3c4c453089a15543c483b2a8671e1425e84b907a238747078c5507be378aa18c5e70af550be228844d26f91e1697683d11ad210fc6b7942f194212d46ba8453089a50c43c283b4a86302e4638542fa5da0f446b4843f1ade12d46ba8643093e080c674850d0a6a1fac3db936e887f4bb41e88d69089e1144226942b1aea358c2f1840f0f461ecc21f8647285b082469d542b88a611342aa83b30f0b1e14a14c7b526dd34b66968453089a15541d948258f624464412478188a6113c3c05421864a468ca084d2d9a5a0c72a08c567089e11441e44c55889e11442b3936f18aa0f229b7c44f089a4dba98ac567089e11448e887010f160f2270bd1190669382605c94109bdb1e2c3cf4d478f4a1d921b3c453089e142c1b347b188a6114498a478180ea0da2208d11b0f610f469768d7b0f0236ec1e8877f08a611341da8c95082238a405c820b197510469768d7b1c121e046dd8453089e142c1b387710f220f443d8879f008a114422683df0822385c6f6811b088210fc26f83cb02b2192468e80c31a8e092c07b43d188a6113c228911b0f160d9c1b4847d001e0f441ef8deca83f44649784781a83e38a49768d7b07520f7c3c092c12842155471184b9284f114c2278451089a306c6038c110ebe11b419d942583120ffaa10d2ed1af60f7c3c092c1089e30723c0d41f0f011e2651f87888f034bb46bd8e29008a1e0419684b91c4615545ef4781a5da35ec1ef8ded1c52113c22887810f1a0f242b194208f034bb46bd845308a211343b08781076615547118357192a3664a11c04f066950866f68e291c2e113c22883cb26a250840618d1d049609146a386652266192460c541f9c2e4bb46bd8313089e114425e851907be37b4a0f8cbb17a20f249a885631a3a071424e94252582508c0799420a84b113c228837918220d1c2e683fca847113c6f693511a3a11441e485630796030ca10824b048a351c899816115592f46227844d0f1e1ecc5e8843ea843113c22883cb07924d44061856304863472a0fd2ed1af6011425e83df0a32020465f80a319c214f2a0ed1190ea61f1aa0dc081014550660268068a82f444c03b81f5027e1ada032d3e5060e06bc03254158ada089aa09c5ed09e50db6285836ca82300d4033540f8ed250363858cd4a8171acc8d454098d52119a297c645095214ba9acc25b26b2071a9bcc08b26f14b2e965846ca80f06f423642eb85d61992a02c67f07494b562e684028af712c496a45778af615dc34b5403897a0cb2a00c1a5034e2542696c7830ead15be2b8856f0d2d34a66968d2903414ffe080828b0d5a06dc9fec3090e921bb443245c18b86170424e535f8a72)))) (q (q (q (ReplayFast.packedGroup 6 0x89c3ea80c50309004604a8d390402081c1048ce7193e35cc8e8870522a200446bc93371acd004604a8d3904aa004204ac01103ca0bec04a8ce70d7208141018d4f1ae6327c28584ad23a2499401d91f50e1218cc32286df1af2026c0ac82cf04a6093c54083b91a41025604a82a71a1631cc01d80110492034469087731ac1025600880c71a16092417e82fb018e342c06b8d5b062231cc01d926503ca317c1788d21038e1c04384870722261b7c3a081f103ea084410784790a22088c0e9826104be1b1406480c3048a15d46bc809502ba06143ea82ff0c820b5204ac2d7012a0b4c32081b32211088e639803b03ca071c38090f9250e31ba063c0c7038e00dc63740c783ca1c043938223018e3482111c25b26b2001411140c78e02089423a80c6844b1c9c889801103ea003c12984bf0451031e3808727222600440f2847908fa143c288850d045208940078103018e099c0f8820f04a635e46b9820b193e1c0c88387070e82004462f81e505f60bc40f3829d053e35b463784ed05520b4c16a8b8d141a05743208da085531aac3ea8185035e2052008c1e518be0bec17882fd13ee00445668b05162a227c12d826704ca074c69081e7246a31bc4b78b1f039200dc0d980a52756151494886ab0e021d343a281850fa21444a0b4065a2261c048e8401193ee019464f803b002101961018207136900464fb82fb00220a9c67386b9040a080c6a78d73193e142c25691d124ca47d438482cf2635004600882fd05e2079462f89f70552348469c8201040e08246738c9f1ae60acc93291d1230a1c0438482110da615ac13381d30d6e228c0f38d6d18de22e42a9899b00c915ae1038c9f24ca079417e889b178231ba008c2fd05e2079462f89f705523484008821d04422b2c2b58d390402081c1048ce7193e35cc0f784ad23a21c043e584cb03ce35b22b5c9f70196356c17e821d160e1a2c34182c9054e0b346738b13040a0f8432f42a984b6071c5658b070e0243e4393896d161e06cc05285450d5615ac113800b027e03140eb81850df213343a6881d05524f922b5c0a5036611ec30d856b03ae19e43e8881d00a21d1439086f927ca0aac10b49f785f60bf493e8d0a93d715ac88449b598ce34e2490c4ad265e47423f3c2cf17091f8626584ec8ee70bec17e823d049e44b46bc85632861149617d82fd049208f225fc5691af10ee612d8d0a871306bc0d98956864b143429a419d80e61ada009c389033a129c0098325136a37242aa820b1c250e269768d6b07720e246c543b988b2116c1ab83988713004c9768d6b077236b48e68dc908b62afc9768d6b002647346e483b91b5a0e1422a845b13423022192c38909da1f843858cd5190d004e6438caf00761dcc70c84b1097e004c6d681cb0e121d6c29283251ad5149601d81cb0e121b7c380852519f6115c22d837913d60dec28284831bc2005c8c38311065a37243e5835b0712067233ad25f0f8d004e3b98e19096232bc03a803b08aa116c0e592ed0e1235ac36f8013012e02e433a8dc88ee74bb41f18d6a8ceb0d6c1df467189624b4c9d844bf8ad2159c68a89f71bc1127e2b383ce880b12f498443db894e33543b9936687a3375c0e543b3a7da1f9c9d5439d8b46165424e439989aa0d32071c3d108a60e6422783a9073a2ef41d985830ce205e4336940724b211ac5208abb0d661ac461e8c3b01c630fa1e8c3a908a2114c1cc839d07a20f4c60243d188da061c218867b08d50e761cc845308a2113461883d107b60e741a18341089a114c48f892108a230c42278c3907a610140a780f516951016490891f0809109e1e993cb2515053e0a9814e880b2f4421843db88a611341cc8be7089a0e6422983d11242247c2288c31089e30e41ed832918910f6e1d4835c829718bc0a543d18766127c25f84bb07a235d4975875d0e1645846ba43d1876612fc25b849f07a215549668d6e87a30e64229844d18810e761cc8453089a2f9a1ccc39907a20ea43bf839d18210f46228844d18260e761cc86b108a20e741e88c15175e30641d985830ce205e433684510752501c92c8a33155a038e14582d107b6038c62743d1873a0e643598451182d0e761ce83d107310e761ce878287b70ecc2c1867502f219b42aa8426873b0e6422783a90efe2f6a1ccd21d1a5e34b41d4839907a630d21cccd2d243a0e640c9839d24ee0f6a1cccd2d243a0ea41cc8687080a0e921cccd2d243a11341d483d3086206441cc83a506762f72696d21d1895313625d853c989711342288c12924b2f4424e83710865206e0aa862f05851e7e40d874f060d112e2e290d4884f0c2440685f087b7067c0cc844b07521a5c1ed8405867630421edc405084e0e7a1ecc317097650d21d9c3a907b211ac1ed83d907660f461d4867d07a24a2a3bfc67f0cfa4fda1edc45308a230141ed83d907661dfc22883a9246e11ac236926d030e062c1b8913d074a243c24e833d17b10f6e1ec83a90cfe11aa1ecc3d907b60f921ecc3db18220ea41ae8319189630441d9877f08a211341d4833b067a24945e883d917fa12741b8926a87b7312c60883b30efe114422683a9062631343cf833b067e24941ed83d9065200c45fe8373015e0e8a3cfc31308a211341e9892507b60f641948bfd1a5a0e941b9879e989b114422683a9189630443bf83b3189a) (ReplayFast.packedGroup 6 0x3b401244df9162137c21e890c89bf160c18b831924e610b409b860f165a1bd440c864f117d125601280ed115d123e18c831301da0f9424c848711750ee607380248057150c451402590e20094493802b270e4aec639402b90e2009447b8495091e121c24c8863005e0c4c00e83170632220c1f28cab01ee24b42d6825304aa093c145892f05a23f3c7e98f911fb6137c7eb40259a1e32ac012840b123100960178025005600741dc4d0f9a26343c9c38c729a274aec07988b490e30c4c18c83e51a26102443885a7109d344e18c831307ca12642438495091e218c206892d0b4e22ba687c869081624f2438c407081221c20b2c2d102c9342e1d383bc8e5715b4395490d96fe243267dc41307d2032c2b68c5f9bda0f32590c6ab0abd2b1635688f6928749449f243eb85e60fac3a68cea927306a409e816292171854350864e8af700ec2bd4909a53233b2482c1970d2d137e01f84b326ba137a46bc5c704f51ca612d82d50e5243f44af472b81960a9c114872b232d1dae3b5836a919b052415f48c998be2c8245dc46f281616c2453c2d111ed225601b8891895a4ca204ed2ed01392186115827b04f21a14430485b83be07a204ec313112a02744488fe905220a7c14e88c9121623dc42d80ff0d4e225e0d793fc912323dc14183131d160c54834804f013a00dc35e81c71212224438486d31a920a1414588c912160f6c2e39085097e078c482827b049e4af244ac09d114d223625587c690db1abc9d0409d91ee0c54189835f013a22344368283238a042c28088cd050e2462446c31506260d7c280802f004a00ac00e886d07720a2c48c486d862a0c4c1af81e7108b4bb47f4409d91ee0c54189835f158a211449c84e507521ab49b187c10f92201c3a791eb23a60a0c28081e31286027403688d710da22ec8da90e304562232422c8450d5623da422c31506260d7c56284e5112a211467d83a911ee140449e88970a8a157c3fc874f27560a2c43480ed116933ee0d988f6912b2b141d486a9112a4d8c47b48958d522b1418a831306be13941d487c30fe6157c2a2889492bf133c4af4cf78d0a197a673c0a519bf06d405f4cd9811e02fa49ac1b5251e119a447c1b507624772442c885126a223a657c3ab23b92dfe2808b7e98e712642438313063231cc1f24935926a24fa655c02f0626007418c83e50b4e03da64fc13d0c9524d621c89349263150c8f048eb926223ac16786f6910b221421d843d1261221644484371109321e2e2910e98fb08ac12b4c7381e616c2637c3150632319e08683fe98c3167c91b4c458372311262fc2d114dd2c865908a6e989f2cdc20689ee989316943044c41871e4dea5cfc1512509145628a85170d2d2b1e1a085d124512a3e357860a945728ac5638a8f05a22e7a563c2cb158d120e2418d30987f020c0428526987b17149814c3b8d1a19fc3054bbd815e2ef261ccd83219130d60b791769863454c2994c17862a0d04865849c98232ecc2038bae8ae715cc1ec4be7854e4d340fa4bbd86ea0e8a522c3ad14892e2e41391429697043458fc5c508012c160d5843908cd2b362e88fc88e2f1c5c97b4acb899633f255fc1251a912aee026932095034dfc9784a5d89c207848a181de948302141c9837a8dab1b546a4434fa6ca0e3c1968015002e37ac1a7457b8ace15ea1c5c0a703520bcc22993ab27361d34907838a93ef06f4085829702690a6e2e3829a87171d2c3f9874d0ef61b9c35581b327f6150c05384a1071602fc28580910a6a44041b649b5859647c2361c285277500363618d3f13ee003401d8a4119ee01cc98e89b523a23802520c6c3040234fa4dac6c3136900363618d3f001a0824700400d8d8634fc00689f7840e32aa006c4ad001a0bec3618d3f02b20bbc4fb863323e927de17d850d0a1633dc35c8da48d874bb400883e325da00444fb8e07148237ca006c00d1a264c2c6ec8df30d8634fc1278e0714831e242588a0da6562002361c00d0496344a006c00d006e31f2006cdf3031a003469f8a0d19ee0a9c0f2819b033e06549ac8d2904a6381c2b4913509621b0a506ca0d0076080c6554a0d85f61ae46d28205141a38023ecc0750fb128360068d3f19be37ca4fbc3df1bb100361048e01040233dc1038cab23a21c048898c6103ca0bc4039918525ee084400649eb896a14f24dac2091a7d019603292f892df116491d496d8af2091245cc4850a79228e1d793bc913f2d9c52e489b8966343a325c2f701fe1be22c2c5850a5a192a430c19105850596350813d0876059215ac0a705691dce05391d917e11bfe16591f102764a6a320c629226d15ae10581708a231684304450f8b8e182a25fc5450d524fb41d891da88eb23dc47980308773218442e8030870b2d1c14589f0825b04b40d7925485ab032ca0a42a981964d4ca0a4225894e0722111cb8b26e507ce78885e51e2907c628c837e82bb13dc27e849c818f1a1416140c5a062411c1c2903c812b125c244853c80a3122c2418502801b00ec0e387090dbe1c0488981f305620acc107800d04ce099404d850d095a00ec0e3870522a21c2436f91f7012e069c8af81850d3a1f52006c50d095a00ec0e387090dbe026c8fa803b038e1c0488981f3041e1434256870522a21c9c87c870b19b2457c0d3869d012a075c006805113d61bfa04ac47b099a)) (q (ReplayFast.packedGroup 6 0x5ce0b9817f11f6221c4498843126e46448b889b482ff05cc44981c302fe20e443d88fd014a069c354919107621c8c8b586e70fe202fc4a292ce82ff224c0e181b702fe20c444580a50a8a46441d8872322d61b9c3f880bf128a4e9a0bfc893059604ec8f5874522d61cf415b866f042e05f6052883c82e707140e18077236e224c43c88e911ba06ac41b80a511da15148c883b10e4622743e286e723d6463c0b080be826f16b412b4077923605cc4798077036606bc417829d106501de0e281c300ee183c30b82c111c101de47986a102e60a0c18481e700ee0a5c14e82a1113205f409b883282fb224c2a288b6826f22dc3a286a111260be444e80e30fa22fd42dc85bf114224aa03bc8f30d4205cc14183090e8a079c4498077026e05fc0be85451126029414183090e9a0be444e826d01c60ebc14c818510a2231c46780f90202112c468417d82fa2352136c893014a1d143a682f9038a070444e80e3075e0ec43e881850b6603e414088d9118e233c46985b7178223420bfc893038a070442388350a8a2b3456088bb108220dc8ce8848826f23cc350817305060c2403b87490e9a079c449813702f620bc07f894d107e20cc14f8849114620ec205840d10822f04421417b86121d1444982f9028622740718bf50fa1050e44980a506121d3417c886b01fe06144a6844d08a2248c49b89291782241a09bc89305f219dc2a2884710d6029407f818480ef1d2439988f302e60a0c44981c5038605ec09b82bf00ee19cc2a288ed105a0b3409f814302fa2354136821116fe393a0bec291116d01de0e281c3026e0afc0bf817d0e8a45ac47986a102e6079c44982f90432085c3e884cd00ee20a42df85b7117a23041588e57250e4d6c45648c1918222ec47848bd859a23ac14888c0915b00dc0e348298e8a45ac0be8893042e07140e18137057e21044728929115a227203bc74522d605f4449821700ee08640e281c3026e0afc45e8829106e0b3409f82b116fe395a45ec1c503822b343a2916b02fa224c10c82f90d4205fc3e884cd038604dc15f88a111aa23b42dc8267059a395c7d088b5806e336a450c74522d605f44498217038a070c09b82bf113a0ebc1d888a1115a237c5e088e2915b0b341588e571f4202e42aa8ebf04163e8a450c1c503822b340e18137057e240c48f88e911a60cec16682b10b723e7472b83db1f4122763a587f30e9a1b9c44981c3274e251467f4173927e228445a8173127e224c0e281c103861a844758833115a22dc0d993e508a215143a6874522d622f409b8c73057e09ec497889c917b224c41980a505f207140e08c61127a061245ac93f117905ce49f88bd038a24fc0e08acd17fe31bc45a81730d4223ac183874518e745ac0e281c3026e0afc44982f91066226445b889d2322151430b82b10fa21fd41308f9098df07140e088bd11d634246618d1f04b6226245ac93f117a2ffc0e281c1159a24fc47588b5035233ac3a6874522d6318644982f9038a20cc44c88b7014a15140c2821904ca097c7c848b5927e2ffc47586a1038a070456688931066226445b887327ca151445a874517ea482444e4bff927e22825fac74522d61d3417c80a503661fd4134c269030921be142828710dd2f1e9768fce927f03cc49f4bc1876e4fca5bfc037178123ae47588b505a221ca45dc1c5038222ea596c0e31a79296652c88fb0362215a562c56d1946357a560c1c50382070c16082bf0d0a387a552c52904192516294808f041924fe2448497038614f499c820c927b03e413c429589360714244849703821244566893105260a546294931838a0704566849b0912125c24891b511ae314a157c2af0fa124be2d99208925b1aa42a191ad249d0bae2d682ea9163070445849278566099413391089233029c9fa490d836e32ba47bc1b3275523ae45088bd059a2272015c1b3005522fe16693e491770a6446b48b5838a070c17088cc91630a8428081e8915f12b419248a7881a228e07f86ed0255222600e859f0d0a4fc45e348858a86213a441c081241521f65ff8aa508762fd2438c4cb094e13ba434c5c309c50c0e35093910605219610082c680a7133c0294863859e2cba429c1ab0352069c4c7484f8d564e62425c1af23be219240cc1b5076248aa189c6ad06251efe2af81d109ca07a226fc54509bd1cde35793a28de31cdc38146bb8d0e198234fc5011699184e35990fa89bf074410c44998b8e09fa24ac6130c221f32247c20318850ee6342866086331aec0344317835e4eaa18ac28723a50c4e5609362813b06c46c8402f875624c2012c1b522d1007604e802f0626007418a831706320094956910f07fe321c637867d0d0a06243cb842d07ca0ee407b85ad04a622144298487a5da3faa1dcc0f3004a321c5a383b9004a31bc206884e87730c5418c802507fe0624887867d0f2e0c4c1f283b9127e16b445a43b986320c4c0128c6f062a0ffc0c4910f0cfa1e5c4348c87127a0f9495690e90b060c5c342842d0322126424386330d3631cc44285b1111209540d282c311d5009601280ed0772009424788b4877312540128407077203b45a343b98772137c5bf887c89bf137c4538c611219137e26f831906260f942c1869f087204f459686f10f7e31844a2918f10951a7e21c81ab0d3e1bda26fd237158a20642cf84de9033) (ReplayFast.packedGroup 6 0x75c12c84ef1a0201a2279c10101fe13ca317c05b190105560aa862f05b6458a036c7c90e9e01b242ac0b10061214617493dc909b0ec40da91748b930ff466b85c9048121262588a0d1a99211e14882970ea1210e3cb818925151d9e06080bf009e00d403a8069131a026a279c76712bd13c6279847309e1136626c93e8803b00749af415d803a05721cec01d0739210600e8924907f00745e843b5803a0ed20a7c01d029d051600e81448b8300742e0483b803a485a41cc01d130920de00e89f2906b00749244833803a452a418c01d153920be00e92c4905b00745fe4829803a3232116c01d0459036600e80d8904300749464667803a199a40cc01d2301201600e88208f8300748a44109803a0422083c01d020d127600e90f080630074018449b803a127224bc64d168d124632185328913126c24484970922314a398c567266e1fa423146f785c203da365c19512091ade0d983088d5b1a8445f466f8a8a2c8230ec05d14b916f6311865c876706dc1d94173893605ca292c6ad26c50e260db8388889702049fc42df85be4f021a7c54917790c561aa834e8603034429242b781c6355a159c0e318f10abe0718dc6852b038c688426d81c633c2135c0e31ba109760718dbe8477038c6ea421385ee36820bfc43b0ded05f601d8b5a82e7172c11d414381624cd209bc2850e6101de41e88f3122a06cc09b814300ee224c2a291ef113a0ea41d891ff122504de09b8143270e01da09bc8f3026e224c4598833116e06dc1d881730a8a22749d58283126222641428315109a2d1c45888a482f71aa440c4173836a224c2a280a503860ec49f691e10f8614a43728cd9041904de0a18077270e05fc44981c1026e15140b98a59042605f40bd92971092097449d417b842605cc0a18077270e07140e191b704da21bc9d587490e6605ec13588a7105d05ee0bd889284db05cc0a18077270e07140e191b7112609b4474884310ce234c145829505224a441538f9684db07140e0826b105e20d42068acd27fe2102135c8930a8a07041d8825d913a474c10fc28303d105f6109817314b207140e18077236e23ec46e883910ae23fc15b83b103de05f4461421380ee07142d0829f04ad07be2068d9d0512228c3e0417d91f60ec444980a5089a151417c81c503822b3414a88bb11f24fb447f8d530b6e0abc3de417b91d2210c4339291054e32f209bc14300ee4e1c47e893700ee071409b817310d606dc14191d30e920a7c1488941114e23520b9c0e50287050c0b9817f10e505ce0a1883102f601dc0b988931116151443d81b3089647ba0bdc14310e607140e18077236e050c43c883110f6222c0be88770d56224c2a281b3038207a4141829d25220ab4155817a8287050c41e417f83ce05fa0a1c89311e607bc0d380a500ee05cc0e281c3236e0be40e08143159a087c10988ed125204ec228825d0d921d14135425d838a07045668929020211bc4354213838a224c0d380a500ee070c8db82f90a8a1aac8f78745042645ac8c887f504da1b2409d825d11cd09b64498545038a0704566825905f203e413c82810b661f4413681c50566079c7d08e5726d24d6c66a426d838a070c03b91b711ca0404337421f838a07040a18acd05fa224c47981ef034e029403b81730d6211540e191b705f2008c0148417089e04f490c821f0a8a1aac8f7874d0e8a061407c82810b661f4430e88e50202215446f81bd18a2406210fc893014a07140e0821f04d74f9418086a70506235c4a0421f838a07045668929089e224c17c874d030a03e40808279052e21aa0a1c89311e607bc0d380a502e607140e18077236e0be40e0826d0286113c09e85bd11da23544a0861d0d4e0a1c2dc93e50e9a09ac0c280ff04ca087a2dec1a70b7919be23788548b7b224c2a291ef00ee112e358921d1139050e13688f303de05cc0a1891103de224c2a2807702e6097612e85290895050e0d380770d6207140e191b711da23544a0893302761a9c14385b90c464f9433087490b06201c2f884e50f2e06f40a1444ba40a0ea4926426d84da14a444988f303de01dc0b986b1122a151490e920484db01dc332859f00ed097635891408427224c2a280e3113907be0f782cb11e505f603b81c5052204da0b9c8f302e607140e18077236e21fc16588e082e705f4465817303df07140e18077236e23820b9c913089611340b9889305f207140e0826d1e320ac40f78545042623f48f5874d030a03fc12e821f9e4222dc14e886a83df23cc0e281c104da3c6410e821f02e60acc44981ed03de244c22682f90d5a47ac3378745014a02ac3e885bd0d6e3ce425680770c6620ac36546b78382082c758803b10564e52337d1eb22e20862136c173112607b40f789130896083c33788f304da47ac3a681c51126074c225844d05f2061407f810304be3e44402820b1d7e079c01d8fa11cae3354380882b0d6d20160e28fa3095a070c106808f0d5a395c62e889507622fa2337c893041e084422682f905620adc493444b836e06ac43d42b78d5a1aa447e417d922605f4136c1c5038601dc8db88e1027621fa0bec26d02fa224a136c26d0a5223cc43f8893122a345c1d8883c84db22ec22681c503822b3403b889305f24904332828104f626ec2c180f9050629643648745100a47ac47c8ac311fd05fe03b81c5026d))) (q (q (ReplayFast.packedGroup 6 0x1a1c33140ef81ba03bc0184aa9a5da39d243ecdc3039d136e0f284da886f21f421b8aa908722fe20a7c14f085d246e0ca891a96eb06440468108921f0b140a6890f058118c60a981510c612dc617e81090062068406a828096df053c47e429384560a4a5b4c43917b92d9e1b08bd29583044456049f38b9a27ca5b2c59f27dd2d7e1268a4a96b712cc6bf4b51809e0134796438796860e1c5924053861a014a59acb4713e210345a14b2197ba2f8c550843d15fb2f748f48ba2958b20f44ed4ac380be051242cc859145a280c1438a1690b34bf4142828b16dd0fe650c8bb707f22eba2e7d3110b9e216450c45cf8b9e2dc2560c3d707fd278e4f18af915f9195625b865511b90b1e1638629138d2abe346867f0c0d2a9e314862d02b92a8e0708030953b18a41634a5d8d0a2972544c251054529e62e0860294bb149c2e54119803e046252dcb8b2265296678385e51e1529560098350941b172c34b42938526483223ac6cf08e9282e28b8629093525be4b785cd0935255e4ab8bd493e70d042714137935625444c5813712fd26165b289851799273e5af8ba917de285a4e3c62d093526de5888c3891f33b3c2f18ed08b9f23e41448b608b97173c2e5849a917726dc45d498d907e053c21945218a421a5a08cc027023126161448a1e92db25b44c290650bce415a4c2c5e50bda416a302c5c10c0925b67f08fdd0bc63f624adc4e30f8125564aa86850e6d0c3e186830f2059255e5b48289144915e60e881e50af209d428a849a92ab1684357865e929b1a1433d8604928b08c4018494189963cb249fc6570add24f60688030927727f411f810f124524de3e0865c83fb08dc0fe803092670a1c5a34931989e2d1a497c08d006124ae41f842c92534c740e3489f96ce282c44f4925977e0a145bd4923893209fc2698502923f192432390bc92371a2c21946dd8e821b72248c3f50921245624e83fe92271e9420749118b8a44ba460c8c1168d057e1ce815e825f142c09742bb85760af4106490f8af20902215c42b0d95241e32485328f9f428c7db8f81208e1cac84b466b907e10ca24fc8270cd645e223fc4a90a160c3c20c85670f9e11fc3b78791093d241634b865d05f60bba21bc43d086e2a8a481c15111ff053401848fd81120dfa47dd14708d923e6142828b16e923ce17e810b034101b60368d9c876b0ed433448f1871e46fa02ac05900aa0682476c3ab12ad19d601c867491d7128c87a48e98e4e1cd2473c087034120be148882e86fb0df41bd8521086123960d081450ea118be25681c88027004c31748478026211a26cc01309b11d4600987508a2b004c28a48e380263112470c01312d9237e0098c5691bb004c9f348d980264a022bbc0130aed15be009856e91af004c6694579802615e246ac0132471136e00984da8ccf004c333481980262062469c01322612346009912a919f004c89448cb8026435a34bc0130d2d068600981a082bf1704303401382be004a463c5751b650f161e285bb07ed230e2068bc891832cdc2038b34917f1c0c8839324917b00dca0c48bb92ae2554203895a9167005493844138d02351c20948b1a2f20f922e4c24b0b9122960e881e8843b087421e843714f1227639382d49133096c16a489389aa0d4a435c3e90d0234d4974486590ca0bba375c2a715891a26253804d10ad1a061f486c68ceb02e433a449f86da003c24f458f89624eca22dc0370ce111660e487070e0a1fbc8a884578b1e11f48b64455804e0f720cbc86b1551063e0f1827e82bf2274452818f08b21a2437580e7031e22ec22a84571126101c0af418f88ae22ec0c7845b113229520c7c8a50d1222743408663031e065c2b544598d12115422c88b2914b22c4452489d917a22c444e48bd91620bb445248bb88aa2d0c458c8bb05d20b9c45848bb917603cc45848bb8d121a044e748b797962a521c2c385164922ce37592f4813b040404e48b188aa115c456c8a9184e306c21d8ab09153229c55b8437155d229e21c843d1841229622a8457114309a45a4489d88aa115c18f489987562acc21c8c1c88b7115422b845b180e302421c8aaa91272a9c52d488b8b3e46c243fc2fb08aa1ac431284d890d72a24549483da706271c16689c8905716942cb849a8dff15a425486450a1a163c3fd91130e4e2f9a2edc0af016220822e4c0d1186911d62e4811107fd09a69038b42843b29ec21d8b508037006c03b88a905d2246a00dc01b107907b638581c680471d2c3f9869d0a8a0ec490892cf0bb6157a00dc893014a01dc16481c5005a008c01481c1003622a4415891505ce0b6c2a2869d10fe11d447081a723e2185c09d86ff03da1d343a2874f0dce45ac39e87f519da09a422880e3121e1ebc5bf8acd043a232a134c61711260be40e281c12412061443582691039221e36b92fa90af335401b87010e12215c38143038c2a10ec181487b876e493243cc6a90abd21de052884c90e71acc1d1886f831611c2435c5b3244e232a3f5c1b5014a1aa422685450efa1ddc39286e90fe2464410c80c1017e4b3c2af804d006a143425085350fc61fac88990f90da61b7c97b936900d24bec09d864a90cf0f4c1ff45db8a5a15140da80a50d52113417c874d0e8a1f14373916b27da119c06080bf2322086431c803500e6132c3e885db243d215e87c86d3220e) (ReplayFast.packedGroup 6 0xf748d792d5068e0eea6bec1e70412081412491b701e603b41d4852905060f041de835f0676275497a93d1107f2d4c189883e97ff2ffc4134b53976a2b846808bb295af0c4c5a98d7d15ad29f653e8bcd062636921dcc67d077137665d18bdf17ba0ecc4ca4dd7928e4eea6ead1452711374626d801c961333bc96b497395a22ce44b98b09164527be59c89ef166f25cc1d88b369b4b36948f04dc983ce0d8a6e3d2ed1dad2dbe6ca92ed16dd1276046849c9b874c1c0e74dbf8bc64ed26d9c3bd125f0cfc1cb838f125d0c2e185831120f10f4626583d0961306cc6be49ef93de2b4459c8b230d862c226d6c0770a761f04330457d8afa310a639cb29161a2b5c4fc86c316a5256e03b853b12b527ce29d807718e6198433e867f0b0227cc00e4da982120a024adc6610d0e256a6d2c545159d368625984b1094e42326cad2ed203d3646976902a98e71a1c6394d8b8d4634626c1c2c1057e19ec0c3879697233a9472e8e7f1ca61cac74a49b997222eaa4aec95d137135fe976902492df19f44b74b1d963a2ca26bec545277535e61b18d7906bd25be342868d12dd35e619e83bc9ae7467c3ef4d6da5da3eb226cc5990ca6136400e4b6f9eee3e9c838872b20f12cee97d809b00ea3dc247ec5fd0a41146628c88fc872714641c98b6e96432cec590429384560a4c34282c0907f2ecc9e28ab083fb18b40fe4435907e10d26b5c5e70bda3c4a5cec50d0a163dc2352cb4716520a1c58645ef8d4a35f435285ee91ab23545628b9c8cbf1f0432f4d6796d62e8c1438be0820f041c02f4d618b96480a473c08311cd00469768010973b23545ce43f58a660fd43174b5781a2237a561c28916ad0d460b890e1158502c61d18c5901620d424a0c4c91281357e6f7901b0c8e40525bac19901ea2dd26adc50d11212a7e59192b3168d2a0e4ce828b129d27164e28a8313920a2454f4d5783322dd2042c0850341354e18988b69a9f2ecc9d68c249a9b2d1c594828b13f1351e06f8167002600c2378c6f107c934fe5db8bb3081a28624a2d3c9128a0b02118d3c9058208c416280310322064c02f4d3da67645da69cc5990b52126a698c0a1013e20ea605c95d13592e660fc9370944b28940514ac583f2126a333cdf904ad037606e8666944b02040fd8526892312b424881ca8ceb12ac33a4a15951a20f42068a90907b20f45628a2505962852548ca9117311bc61e983fb18150a3e14786f1039d34b651c8951075e28c2694c4d5074d34860c6819b0269347e0c5917a9a2b0d0c02f4d1381d620e22a6c69711ae1532688c55509e1343e2e5827e973b48c424d4913973a2f72291c5cb04f5147e28f852311a516463ac85e31225162e2c884770b152a8e07a8aa291f323e476a4d09a37e0d7a680c54523c1328e73686431ce13166416839e890b2384122848526e52d569d583091442316258ecb1d059a2d525cccca3171a0b3c5ea4b3b97c62e8c1688aa0956f2e645dc82cb156d2c5e58b8b3a99e32e545da82cd18552e4e5d98b93059a309a676c98b075e2eb266cc51513d5334e01d93b499872fac4ad438791420e1a65ecbaf1432102c5db4caf8962434a19bd119066d2e6e6068c05081628c255cca9715222e6c562840b15712e6e1688b9a94cf15142a18a6699572c9453a82d116912dee29c8b7a870f27c459f8b4308120e1a16acf9b05aa4082651ca91153d283632b8653141932366268c878d6a145250eca1d080e288a522c8ed07622912640c6910d06180a52ec68d14b931e624091c698e727cc3e048058ca6136c402450f8d66143a637c979129210244bb4c1596a627ec2048b4e8a4314542904c0b8a3a0de24d4cb3706262c8a4d3ca39182a102c61445218b3e313228ec51d0a410eb61d689a693434bb479e4959890631321d6c9a113520eb4605495385162d1a2acc5450ab123b64ac88ed12a51a4e1d0839f031606643494c6192a228e41d88a3698bb2d144ba83b11685315e240921298a71abc3024c518d5e1982506c2fd14191b1e9768fed0bc63fc220fc41f0d8d2dee29d8b7a857b0af4611d2f30489269e4d38c09075e308a627c6850cf6180a622d37910361ae25c1c2d117052dee3578b7a987b4bb483d4c39905a0e92232cab3176a308c2328c2a986f19f48e74bd1985a2edc1688ab493472acc61582d1176922e624988b8925b25444d5840b134507f611582c08387070c0fe409d881202721d5c3ab12591b0e0d786c28fd70ec43f54557807a155a314c62917a130861d791e68223044461e4c11803600c226dc1d109b5250e0d3894287d710ec1f5438b875e0e2a361c5450d8524362a1890c958f2b1c66b45858d46161241ac1c5106908b68ab822c95bf2bd453282cf15bd2ffe9c2917897fb30445db4a7b96aa2ca41688a7a8e5b4d4439682d497f32ee421e8a9497eb09f48ab810897df2e0c1678baa95b72b6c57182cf14c52fa69768fe49077455c41d4bd3a17e430c863856710912826585893316492616504898496df2dbc0d04bd184660b025e6cb29186e2c725e5c231057d2c5682b8e7d1bca40c2431c86316292f26976907c97172e2c73f4bc1893a10025c8c2cb17212efe0d88a18977b2e1454a82cf177129ce5398b2305a22cea5c5d05d07b640ca4b7c96f0d2d2dfe2e0873e96f7170453c86530d2d0226044837a8cc7)) (q (ReplayFast.packedGroup 6 0x22a42a28978908f011400d828301da092407980e1224623445e683ad108e28545f98b812091211e85590471aa62e4a413cbf3168d09c617e82710a29054e00d80d3097a14e40f381530d5e29e20a9c82718ba054a1c9c97b131509be5938ad5169e2c6c68b8a7682a7209c10486bb0772079c0f08633040a034c02283df04de046c099813101ce036c8cc81530726211c9c2831f216e3d348598e9d09462052423cb4716ee2d0c2038b1a87271aec1dc801b077a0d54468814312b61a0c1c94153803600344f983bd02a62342137c0d3097a0f7c02288270412079c0f085390c66082c29482a305fa2b1c423841d04de438497a804500360a0c4f983bd028623940d18a7d95ae2d4a4f9d0b11d36116c851482784120ee40f3801b01a6209c1d483ad06c20cf425e83df14f9209e14e82090d76079c0f082050036034c25e852905060f7c12480f3236e209c4f989d506aa4bd441fc83f208d2dde73c904f16ee3cc2646c9d5149a27842a28dd72785321e5a18407167d2cde59b8b3898670edc4394bf3a08e412c2f1904e959b2b341e04befa16e178c8594bcd815e20b41d14b71925a269c65e802b173505469189123030e064c0a8827100be2dc25e4d0db00612e7e1fe83ff0cfa36da5c1cc870a792c6e58d8c33164d2dfe1aa8cd691a3006c1aa88d107792dde258881496132edc614802b18192b361aa8d0a908f0bf41dc801b05022c240c8818903322b340b8884696131aec413c3b909c6209a57dcb47167e102c4f84af98bc623aa57bc0af07492ba605783bc93a327445e84add968e25d45698b2513e22d142f181ad0ab12b3600d8d3d013e278a55cc569152f4c1c0e449799bae2f1226cc65709b125de5428a95139a2acc3618a6492930f9499e83dc813b25e44a4809d12ed257641e8a2b15222ae420583af12b929f6124882693cb20c45b849e382d6351a4f0c9e314fa27844f24a7d93c62be457d4a73a1c2439c02f46938d721a4a537cc3d142a3652533c6530cae2372083c107006107be0d881ee94af2d0c5a28d0115a5290e351855c93c3101c20689e090af2cf45a2897500562c92300c60106c516262f1858886270c4c42b4a0d968a25d459283b3168526ee04f80a1006103760e881e501b906ae5e6831314fa06ac53849b9a3f223f68998cca90af27b404e8b26904f00743e08580828b0cfc0a2439786c60e5c1af4317862e0d8a3ffc4a710ad1a5e2ed833f071e2e7c4104521904e10a652883e4862f1a5c1af40d383ce034c18b925906c61484214819714e6081410482491b05065e0cb89b913762e0a18bc52101a610a418b86b325761ffc2d388fd13df0bec43147ff81a60c5c29084290412081414f86b30c06171c7158c4f19024aec4878862862f14840698429040a082429487ff01e60c5a4e8c9a30d4627444f784530a86375c2ae8ae1152a262c50c8bb116c21fe405281a7193d27be5d682d1155527465dc8af5147a1b0c5bb49bb854a0b3c0cb431787520a0c07682491b062a44515883d0d460c5c2ae854512e60edc0cb8ae9059e2b724b9c5430a8a2a5c53382d115ed0c5e3fb87f90ef61d3c18b897317de065a4b9c3b706be2a5c4c9832f17e11ffe21488b90a42034c104820b03c232ac8e781bb01ce439c6b9867d13a117f61f48bf28a43079c06989730d661ffc2fe80110a4125ce0f3842911721ffc12992888fff082410586cf03c24bb48118cef25da3cac6df902a8d9f4bb48134601876e3422069c0d303ce18041b1852905420a7c14c89ee8c030ea4069829f0a520a0c4b9801101a61b3c30088fc8d9f079c1af80d305320a7c2148209040a082c62786cf11720ef419f807721d6051416088628d9f17546c886cf24fa2aa43ff85691f424c5c7cd47ff8ffe2c247cd492f9ee6393c1ed8f6e9237412c73c83db205d1b3e62783e50d9e0b02431c8c910c629ba0a2c0f101be051449748ed9a8a41f246fc75b1135034e069828311da039c46f48ed8852034c3118b2091a302bc1d348cf886e35fa42ac8ed14860ebc52b44658a8a1f52069c0d31b9110ae323867081a70ef421481e70412081410580d2872b27545a98465072a0c4c2a28aee872b27545a98dd708c9054e0a1839281a722e462b86b5075201dc1af8397071e0cfc19d81530522174c06980111919034e19d839507ca034c1ee842b01ea24ba0a9c07705064a241f280d307ba246c42a92f501ce04cc41080eb02a6233a42acb4306262c92057c0af10a91a5e28a93bf0d2d10a60f3820900ee14e429d8b7f141a493446884290a5216b4141862312e510a6506924d11a210a414e828311bf244c6ec48d183ce28341b14623a1b22f7a214ca0d1b92079c0f0820907721aec1f280d3085219846d6895b0d161894311861f11be0f7456683470546265c073831f179110a61418a0d1b9237641f282090d760ee40f08077040a14a434189bb05461b3c8db8429132e25ca214c0eb01ce034c2ed88d108520e8a4ddc9bb1225283629c853b041201dc6be85ad0b32195c0f38d7908de0a8c17e8a0d09b220b41af83ba9af334e46bc83c09afb08246be8da508de1ac491683e507720a8c33081890c4a07846d84da583ce35f41d4828307820ef41af833b168e2c945a18b3f080e0c4a35dc67f0d7535f61048d7d0d6248b41f286611b5a062407086230c3e) (ReplayFast.packedGroup 6 0x17b420380db01d609dc137c4ff03c609ba13bcc5d07f642ec5bf8b3e84df37746b0923104dd08c697a88448287017c066852918ba09c4294805f019a2d0c62e8b47040a044400d8d1f232a050c15f82770356101c137823110c60c5c27f896c835706ac7ec431790c64dcc9848fd5159a2f1a13bc05f141108c68dc85f90039050e6c3927d234222e202fc0cd0222095c06885290036017c62b88b9229a08140a184bd008a10141ef853d26e62e0c076851711a227545e683ad046208ac89992f5107e0d4c8234231848a174c9e48945068624520a1c0cd00be082c10281110462095c11580ed01ea22e48a686b518ae006c18b8ddd03d213fc66c930904ee0f948bc898d02860ef41d68a6e862f03d445c80d10036078c8e0827507f62a8c28a8631062d0fee00d835f1b660d8a118c0cd00be1ad410281111172453462b825701a2006c122938501ea0f948bc857918ae07a427f8cd914160fec118457983c647040ef405f819a044412b80d10036017c02283df01da082c2bc86bb077218cc29491bd0cc21a642e7860103d20744665836107fa0ea42e88ecf2026172c805460180360d6c1ab83fd15ee0eb497a90008ba327845268d191175172e01d867080bf0334088801b00be15e695288270039017e066811101ea081429d853904ae034400d91bd07ca035c2bf91a1128a06440c9834503ba017a28dc10b090b172c41b4353921e2a42111c27b04f2063e33e939e81c30d7c1b183b706a5033602988cb1152063c06682230a52121433e80e108da0d8c0c48045083a09f2242c52908d603861d483b7195625b407042239166014c62b885a819b232c0c78053115222e429489eb0a2e146c24281e3044619f413f827b0322033499842239bba11ac1ad8222890b014c45c85291b0e27a46c188631fb22b747f04223876e0e146558b711089063e02988cb115214a400d825704461a6433e818f03d2081410581d1090a08ac631857908da0d8c0c3818b080a0234551457987520edc2bc8a9101c32c24070457992da302c515883d12e6346452187f90e9e4ae456d448580a6232c45488b90a52006c3338ccb21b64e141b0835f03e20ea41db8847090a173c5b88fd8890b173c4e8418f844619f402988a91172315c00d84ff13d64c2428d848518c6063c1ad846d1546061c0c5820b0119063e63182570af211b40c4818e8af313fc00d835919ae03d41f2898d22f1121633d801b0cce48c40c3846d03c60d6407a82308867078c6ee422380a6095c06888a91172453462b801b0f2e11ac0c3818b076e10cc0f482050416088c07a84850af209d44178327011a0d7c3788600890b199c0ef9231170e4702219c8b918ae006c27f89eb19b220a41ad930911aa145c21984850ba222c2487c83d05162ef2465c9f7037a22a445c80531a3e34848ca88cb01da09048d4867b0586218c09a801b168e25b427f89eb2612146c1058d12915322a4029825701a214ec29c86b1245a19840c48685106e46f2454c46f00a61ac4294922d249a19840c4818d07521a14343862516ae215e13e8270904f13e40ed81e887bb2b3c14589dc872b2cac14589fa85034a0c61340538222014c06984bd0ebe4aec08880530036034c0dd82090416011407980e721c205c492c91cf054607840a383550cfa2792138c9f116162c9456986c3168905469ed82a280a7034c25e80530ebd03864b289bd12d2345c4c8405380a60a5c0704053840a03841ca81111172014c104852921d6360ca038863076e215a070c39501a612f429e9373080a014c0888205041214a40a886b3186609c40704151840a014c151820b0036034c1ca8405041204440f083291aae0544235867d083a0a020a8c01b080a0ca46ab84bd0a7a14a41aa83b702a20386431885680a70a7402983a901a60e540888205041212f429e80e12462061c23640e1853e0a441ca81e700a60ea41b080d3080a044410282090416006c141884701c104ae61583af181d038625e88b90a7a145c62b937307521014294846b08da1a640d18187031610cc1d18353008e008412283dd01c234b40958749060e04b66768bb482571bb49508b7102550386515883d12ba04b441383af01c104b64c986bd0259014e14e805302220e54069801b04160814202884786520f7c423867d17822e24200484788d61e5c1aa942480a70a4414f80528f9f35dc54a40e1981e2aac21d8c0680a7034c1ef84bd072a14f4a1d80e104920ca445c840502220814104820b003614a414181e703c2014c4238bcd0f9d211e1db87cf93a22dc2029c4bd0a7a50ec28284050a521f3c1aa83b712ee27447cf8e7d20a23b7482d8f3320ae2c548188569019600dc251809100a50e5608886b10412034c330924d0d0a0d6c1aa81e112b50e1e85890472156191c4f94153897a1d7a088c0d3097a1d7c06984bd02a614f428b820902220e54423840504160a0c1ef80e721ce47f458f83868223034c0a98395108e0ca425e853d07be50ec14182a101ee04441c34847853e0e52413cf0501722e421cac15303ce22e406984bd0a7a4dcc35a8405040a082414183df2876211c138839501ce0a8c8998386872b12f429e83df28764dcc202852918ba0e5441342718a2e0bec8918271121d209e4318826872b011400d83bd06aa2b3446885db15820e546468a4d13c2))))) (q (q (q (ReplayFast.packedGroup 6 0x6e61768077037213e405d856b21ce490410685ad0a024e1c0f381e304fe039c69c80f113d207ec2c983e3046115ae0f3856a8beb367420685f48ad70bb405d924103c634c40738077037214049c383e3108616b44f4856a871302fc66f83889087027c050859387c22f022b5d2f510850d461c98bb28373167c25b850309aa135c269805101760bb49c381b921ce16b407383e3275201dc0f38d0f13d2210a0dcd3870c460f0466484b70a06135c26981e71a62039c42c8be881770bb403b853b0a7206e432b865301760d449a092a911ba134c365818d0ad50d462c9815c837303c40dc82ed0a7609c627b888a837303cc10582ed01760cb4069934109aa135c9c386230a7214ec294807721ce343c1a881b904e1260e33e8cf68be31a9c2f8487d895a21f2172c62505c925ee41882a292f300ec98f916692ef12c46e1496984a60a8a4b2d2fb247e0c924aec2fd19020a8a4adc93113511dfe4ad877e8be706bc20585b7051617ca437c5c70c251dfe1db833b0efe21bc1d2495b876e0cec33f868d13051e4e1ac87928a9b14742a649598a1a07d2484c90919d525165d0866e927b19bc8f191ea92770e240db8bbe926712c454b49298e0e1fbc2c692d90ace3ed2421d01113ae3fa2331c28516150e7e33f866283330f4c42187970d0a3892042c39f074a06640424927806e4b1a492cbdf132a0ebc5eb48cb91963d14849490f868e100a3f4c6430b161fa489340ada42a4f5c056490182de34f20d8c1b113f206bc59448ff808a0cb225ec4bd06c21d7a196c4b90659238e2a293bc91ab2fbc85548d1897a034a0d8c1b1036e27b2465c4c9099e3d5a464c65d2362330a45dc4cb03ad22c60fd820c9153133c23f48a7896645f2451c1c100ba00c2445c0770f82314242dc933161d215e57e8aa116d22f6a423c88b0e7d20fe4568dc48b13128c2c4483d9f0a41547df90c5217e1bae28686ea906f073c9c08cae8ff3153c6f4438987121fe40d6898e904f2904044910c9043321c5a347f987122efc50f46ff8dfe409a3a8c0f324151bfe8468fa91ef61bfc84546f1804e0f5c5e0447599ae11d222ac45506fd0cfe0b480f680430054010833e8d8f251c4e446b5858e0bba34fca0714351a5e36a936c8cab082405d44db89b6077a31ac8ad1a8102f60d991ed017918c615f936111fd15e62f1828089eb050c5a3415f8b82182c27a815e8ab310141ff40bb817608de06983e300a502ee05d82370d3e0f8c02f4237803608dc02f89590a7234e430084f903d108de05d83e30c5907f611b8bc8828b078c1b140bb8c6a18c42d68635028a18c4105852901da07f427280f30af2173c5e38487019a268c0b08977152a29944b080bb0ab115e610584bb2612078c102801b16ea093c13c41fd8c6218d40a2820503f90d4e265828083fb03b46268c570a5207a41b181d10af20ea40fe80f306a62f1c5488cf11816362c56f435386a61b3c55490dd27a118d60a286310036256429c86350c9b13e469c46358c6205144ac801b0c0207a2140c4a7265a13ba0a2c6310b4e140461d81e906be332c287836325ca006c5bd8631041608141de814523761a5c528414586c60ef425d9309189a0e5c1b1835f00360f840a2943b037e1d440198cab1afe0a046e38b3b0dc21b7c3ae870925d60734813463180be18b628086088c03166432986571ba111a6234892488b3191422c4281914e0a0215ec087057917e63168b988ba7071449e45d185ea249a2e5c69b0c6915f62ba893a85130a24451457b90b2273a29ec6590ca91166254845887d706a41f54521850626da1d0c53f0a821f2a11acc59074208d4057451589f2126a24ec359080511a61458b62867f0cfc57b44058322066424e43fb807624a21eec017153107c607880df0061068e0688d870afa08f2066d2ed1d95021628c808503e102763ef8d870216238a02fc09d01e6017a04ec05300be039c02f809d019a068c13bc3a924b1068e2948270819b09dc45c80cd0fbe082c02f809d21ce30dc13e40cd8416017c949809d968e0e1413b88b900be14a400d8c5d120203343ef809d228609c204ec64d013a29f41c481b5165103361058205168e315c29488cd0292033425e84b502e2068c3638a7c862f4bb47f8431387ba2d1a162cb49164a0b3458c427780a609dc02f83a923fe317213bc05f270e017c073805f168e2884162820b0a5201141ef83b921c2439c200849704ee27a41898c7284ef125c006801b04fe318c0e888e5034609da162c05f01ce0814105805f248a14a41dc90e70a42215a13bca0d168e28846a68971072a09dc68c806d159d09de4fd8d0113b909be85b8efd0af642920d5c359074d050e9c5938f0bce17b485d4111836a405a066c8b90d6a4dcc46a87de80bf033402f85290222275462e8b3514ad04460a180cd0222209c102852900be006c5a18c5d168e465413b826f073606ac50582c484df465462e801b080e09bc36383df22662cfa13bc143019a044410582050a52017c00d8b4318ba2d1c13b831709fe12f429d896d26ea0d7c431869707790c5e0858111026a068c5108c5d0a52006c102820b04ee11a43e187f3232a347c18b81e926ea07641de80db01d620841fd808d07be0dcc18f8bd2862f081429484e503c6156c6b08b2b0a7248c446493a484ef465462e801b0bce) (q (ReplayFast.packedGroup 6 0x2ed434e8bb8908719ec4324337806e072c5248701075e0cda420d13d108120fe2aa84a723a224843818479199904be03a91d1025e142c4bc843b23ed207e565911d157518d62f681252349180e0278037124e072c36083db083606b438086a31ab2507a2f5c125124d172651f87748b0f17ac882458181721b02268c4d11a52140a089c11304f112269c68586886f1a0c0c68470847b00440c686830b9211c421b8489047a2014345819507be1604218868b0d2a067c341844b074619541d6865d107d1726244823d0d2a067c341818d0f2e16044418acc8b030bf407980e7054510de341818d0f2e177c244823d100a00340cd868b0d2a1a0c0ca869107be100432e843114520a7407389ef120a10dc6a04489847a2014341869103ce180a11ec80525c607940e881e90972066c0c68135239a1a0c238800d100a1a2c34a819f032a1a441ef8401086228a424484f906ae0e948b9823d0b02207c24d423d900a1a2c17d868305fa034411e85c901e6198450a8634903f1a2c34a820b126120161f180108f771eec70d47159abe3f847ed86431fbd186e23d847719f9088630d822124c11bde0ed8d60867f12ec53342bf8292068c15f40cf819e0cfa302cfd52096179482745c181a2092c37b927c8a730f8c12b451b849609ea118c539100a1c5455b823110860b2c2d6851a8a73207c421451b8a360b2438a8665156d146e32a8b8e846325844218715156e0b2411893dc84e31aac17982870b72266c47b4231952a4f4c1188b9711162ac44468271075206cc4218715156e0b2403b85290a7614e49dd828705162d6428d89cc8463210c38a8ab7059201dc118853b0a7208dc2e0886c8463181438a8ab71086168416482308c0b1c5455b8843059201dc9ec86af0b4214ec29c82370c0909c638a8ab7152a4f4c164884304e2222c9268ab084e3168414f88bd0b420a7c03b853b0a7209c462948bd84622552446c54315561c5455b887b1541222e5cb888b139a03b4421488b851610341d9896090872c9453a82cb1631207e38a8ab705924f72402c65517451f9e0ae894c8ed7023c92147158e2a2a2c54a471585a21f9a36dc75f07c919a64b783fc8aaf12b440a45339aae297413f44478c3a47e21fbc4b123110bae265868885830b0478f82eb1f760fdc7e58e63009a111c76480b922a9111e1758fbb07ee3f2c1608f1f0996398c1058cd51f9a1c0c8838d3687ef111c1fb8fb0892f02e45ad444785823c7c731804d006e4bb47d68fc3088e019c36691190d020f7c7de44479cc60bac7dd80b91d923f1c01b820b1f9a12b4101820703963d8c7d287050a1a192498243f79ada12e41ab875e87034a7c45e42eb85d61c243ad838125d63eb21c0c3f71f620c547d982eb0e020e0476482031ec60d5488d83bb070633121fbc2eb0e0244641fb43818702398a1fbc2c11e3e0f7c7e186811f790e0668d8d1d05d61c0488d844707023f3489c8fb3062a3ec41fb8c971f950e0617587010702398c1028f632236082c764844707760e0c24b8fb1062a33147d9449785820cdc78f44479a3a346c1aa835b1f623f2c1fbc3f708350e061c0820b1d910e067d682eb11be1c22175c2eb1d9200ec0e342eb844a3f2c8e693571f590b06731838103c63f2c68e8d1b05820fdc7d881e10c3a47e47cc865505d63f321fbccd50e02446401b84a7061a13240278de507b60fc49b692f1016e02d435185430b6e102c08080c90fee1f549fd85090f9618448fb40c98f3a061406483f6858307841c081e31f963b241058fcd0aaa3eec1018f630a1a081c66a8701223200dc68e8d1b1f32095c1608fb1061a013c6f283f126da505c0d680a7023a1bea160c2c103c618748fc91bf076e3f0c30484968703078c7e581e11f32398c66a8703220e0e0220dc4a7117e33521f8c4a7009e249a160c11b03c63f2c0e081e11f32398c01b8cd50e121b4c6a48fb100ba332c30e91f9241a19543428fcd05d63b2410382031f4a095c4c182c110c6027c06c42eb8c3a46fc1c183f101720bac7dd43f183c63f2c66a87090da63f0c092806a8703078c7e584a728263f0a192c6df22dd0bae8fc88f106aa3ecc7d6876b111902ee03987150db6454497b809b059e0c92018c4a109da486c8af400f900a12640d881b9017618cc0ac80311a5640446938fe9201e12ac3348ecf007a18047fd900d07c2338480583210aae0bac3a9875d0eb21d5c7b490010f161b843da91510702026c04c8447089214d4299838f001e4fb420d86a908fa14fc7fa87bd079a0fc43e84669837212640188fe90362404431982031ed200fc40f42eb8956155461840319116210c04f80a105d606c41768077248219a45e083d700620d0c598488b83620bb4920888a9263080c293488b81764e1c54792f4908720140d880bb05da4e1c92090e7151e0f842c94805836244ea300c0751a0e48fc919449985d606c417686650b3e0e121cac5c71a62439c24c42eb85d606c61768077017614ec29c81b901a607a440281d1270e195431185290c02210c34c80f3168e06c44988a7d12e20c4c68c839490870bb405d81b901a6081492281e91b5a12340ed866716612016357880518a506e60dc865f8caa054a2c9c40125e915ae101924483730f8c89d40bb85da02ec0dc8664846301dc35784f709fa197a0d5c1ab0745) (ReplayFast.packedGroup 6 0x103ca1b8d808f4f114422687910f4a504420785e31bc517266c28dfb0b9231fa3abc23b0952114c22887a706b21d5c6388d4b009e0cd43b4870b22cd1d5e3d38359047600f48c687590f6a236401e918d0eae45443a991190476114c228833306ce11e44078c848f4f08ec22984510f4e35bc01e8785231a363c3a98757223245441998479101e383a3d3c82518e208ec66a8451089a1c243d3937d1ac523761aa83591add20963c2823b007a229446e88251b25237601e918d0ea61d6488c87b50f6223669b78d8891af0d9c64848d388a6113c228943318091e1611d803d114a0d6466e87850eb238743da936f1c1d1e1611d803d114a33742c887590f0a380a468c36718f522fe19a804f191522f667480791aa11646228844d0b223372452c655041608ec0a988a525da35a2452c209040a22f445f8161114922fe9768d3a917b22f469d8c9d19ca12bc67c48bd889e113432384430f721c2c1b79357194122969768ca0847708ec9768d7a8477229411d81531c51229611d86551c511726a0787b0847708ec4eb8d7a86cf114c22894228477325401b84ad0b9232ec917823b239a388c229911922364db46cc831506ce36ea2e4cc9508a611442e48d99009e474470b87008b9308ec22983151b7617241b5488d8efe2e8a2bec57d0fe91cde8318d711f1516862d083b90e6d20de321858e904f4bb4733481991ee47245f8481183664f8a402c15d23351ffe25691f3039507360e68836867f258455583af15650036006833e8fb700344734669801a19a22a6c00d0a991eee006882689bb003426e44d9801a136228fc00d0a3d1476006851c8a7b003429e469f801a295234ac00d127d015600680548d2300344724013801a004a345c00d11c11a0e00688dc8c0f003446c4577801a15da2b7c00d0add16ae006910c8b4b003446b459b801a20622cbc00d11a5068600681a08b27195410644ed87624e921e8c4a707a111960d381a91315116e2cd85ab093510de3318b2486032fe45d942fd86be0f7c1fe419d833a221a17dc33711290bc60028810847b4bc46a4840b26cd084603b85c710c231f46de81db0b4a165c4e3420f808a10720f2ca6d160e0b44589419f85f211920c6c9f512bd00c6321858a801b063444688050019004601b93b4801b067c0068c9305f600c471380110a1a142c68286b91b7100460c68e2119aa1c0c88381e509960bec69b823d1972083c6dc80110d723412107c0e51c2900460f282fd031a388401b804d07a208441078dd319aa1c0487c9369223200441788db9062a365c18683f11bca4db4a0b80ff035a0fb2006c2fd033e06340068c89006e00c470d87bb03961c148a882fd031a444470640318062500c008400d85fa08f40068c6500760c0463591350e0e1fbc45292d8801b0794265800d0bc622d217ec18d094e33420cfc045002106360f3818c8337190c22d418d8022066c341818d0d220f8c1ef800d1a42181c3cb8592832b11a434f8a46806308f432a8195033e32940f28cb5006232c426584a10aaa34dc3ed91511a06457c64c4031833e00c40f2800d03ce326c0928556833f00c40f2804d006a19540cf81e705fa02e4033860d0e0610dc8e88e1a886f0794026915485fb00c40ca819f03ce07940268dcb0996334c3ff800d0bc6094c6e9419f8062065432a81e5009a0bf40088695033e22341ab83a5001a0eb46e78d25095a17aa018c19518ee00440f282fb086e0d5c64484cb0caa323c250855509da00c43ed8c6922a21ae46818c74886f067c34a8195074a0eb417ec437032b004445e868b032a0d6c17e801107c6320245ec01106b62232345c65500220bec34a819f0d06063411e820d0d721e5c566419580220d6c17d811b047a19540ca820d0d7222f4345419580220f8c0ca48bd83ca129c40a8c6518ea323c0728c828d17386c6588e0d01ca36ba0cac65500223484180829d06b61a2c0ca88bf117a219245fc68b0d061972363d401273a1b1a45ec0e712b922962f1800c85fb0bf4544488d914a0792445c5e70b1521fe259803f13a520466c692ee88eb11d45ff47e988e222b2378c64318551b7636e8edc8dd712a43f446dd9e16191478446cb83522d7222bc6450952115a314d0350bc640e22e8c569229d173632381611a8a1b7416b45a3a2261c9c2b48be68afb382c38f42198a8a086225ac4b50ebd14ee3f788108a3312b4375424d849a27f2097c25903bd0396256812e807300e455d401980321bc204ec0e501390af635885bc836f1734487414d829a2f2a06ac0d5057904460db811085630ac42e840b1905a02c228ad1d316a913fe25b857c846b071411a44dd8082278a16fc4b1157109066d6866482f70bdc34d85b90cf1034e27f8514810b437c24d81db0481007632a8b31041614ec3af80f317462f7c4ca86ab05d214a4042801d27ca1d2c3f98ae5259e02e4554401d95ca081406982e900ee14ec2948aa1046205843148a87270a0b7c00e81930a321374416817a89bb2dac5d18bdf07762f5c4928be9121a1b0c6b38bdd199e289a0bdc3a3074e21fc1e0408597462f7c4ca81b30d560ba403b853b0a5200441028ae502f648ac5ee83a9124a1ac49c38dc7046218943148a87270a007441681870d96137404240d381a623443af44fb8b4613ec304486d90da1aac3508c2a90db))) (q (q (ReplayFast.packedGroup 6 0x97600992fe849b004c37d423b80261f4a0c2c0130309089e00986c883db004c37c4183802619e20bcc013103904ce00987d481b3004c3e840c38ba62fd203dc09f09b901e625b856f093500f626a89110731004e9768079002600f428b83d318e21dd401b81ec807b01e40b5920a80274bb406180790266006c01e807b02ce004c06c407ba5da04cc03c920b007b01e401e807b010201f42d583e1085e1e0a099c0790266027c03c807f010200f41f083dd07c6093c12a8d5d1aa233a4686872b1a7504ce01e813307c600f41f081791aba093c1298d0d1a46030c03c8041019615b411d87950e5e089c12d933b1146331a0bccd3d00f104ce061807902de01dc26e40c38186111401e40e3896e13549a340c38186038c09984af22321d4c15e8c7b094a378a099c517007a030c0bc4095812a196c0c180771051025604a8c570265060e00686530b2d04ce41484b7268204cc24d40e3857a038c061824c81c7139428b80c3007a038c0bcc3e11ab9038e0bc80c30956038c18e87532232234421f83b711a505e628b82b7056612aca0e836681c701e404780e30cee05e40c1866d17be2654876855e849b01e41058de68187030c3c68761049a00f41f185908187093411d803d07c60adc68690e901862942126c453089e114412e83cb07920014126425d88a611443c687910ec21d64199833508e61a3a126c00b08ee0c8c19a407984ba01e4126803d08a211341f0842d085e1a140c8928b18250976227844d183601e603c844f04ba0edc5ed845103322f6212ec45308a209740cc8c0484bb114c934424d80f200f4227844d07c2093412e826b071e0ff41ff8685032210c460d426b80f200f41f0824d04ba114c2268c0884bb114c227818f071e301c0ccc1990cfa0e42126c07908a611446258c05076e2f62061c03d08a6113c228844d07c24b048998c47185e0edc5f6407980f200f42278451089a09b413582af165a09541f0825d25d61d4c3c583c907964d442b180c3052a464c874824d197e44cc9608c46855f0abc03c8411089e11340b0834c84db01e41578411007a0c843ac87b507b22cb413683e104b909b603c841106421d4c3c5803d089e11441e5935101860a5412688c7054a1c4c136434d869a11021c8c67b084d01e601e8443082201e401e839107c610546ba8d6908a6474407287091aa21edc1c783d91a7609545994415807600f425d839107c635a420a8d51071e4c248d984d8882b1e043ba86e10fb250b203cc03d08220e441f188dd1ac631c420a8079007a0f8c6388cd511b901e601e83e30e02446c03c8d51263233a403988dd18e2129c38486df22261c1401a85731aea14344ac87ff01764bec152863325b634ea2b9c38f007a12ec620930927120f848e14415807a114422682531a4617b40928cd50f5210521c8c03d072211161f18d4a872300f41c8844387c60ada1ecc44f089a05843248444872300f428b8443096e16443b4870b23a235d42e48d512612194c32d865700ee16942b983d91baa0e4434a459186ce31c2221c517088616446ba44438a2e35bc3d887650f6a17242218d508b931d8c3b78078888700f425d844f089a4c24319865b1ad234ec0b084428b2335bc3d887690e1612848b3407988a601e41b58ce9040a35d228bc3e3007912be3d883671915104601e92ed07c6328215ec3e1007908ee2b680cb268504ce28b8596807b00f44528133196e08ec2e48ca718aa32b2099c2bd095e4734452823b0eae1dc42088e1d282216443ca4131814604c40998606882312bc15e91cd0eae1dc411d8567089e11442088785150236123c2c3c30f4d104625782bd114a08ec18a94110f1a1e84a178da71bea104470147718476159c4528c8b18fe32442f194110f161fec2318c848eaf12bc3ab911907be0af425791cd114a08ec2288c7b1bce378c9788d81062a1e1a3abc4af057a473438085c918f633546f145c987be12be976803d194208ec4528d751ad210446a88643089e1134257844302b2220a257c23b114a35d425787b90b231c2c8c544afa5da31c21e9c08100fe22f215ec23b114a09ac15782bd056e4dbc1a6c7b50eb24baa15ec2af114a09ac11d83df18aa097201ec03d0476229413584af055d00f615e823b069a00f425489d2857b0af41ef8590857b0f4c1a6823b057a367ca08878f0f664dbc6d542bd8b22114422683150eae0af460983ff07fa064493a44d78972135c28142bd862a0af4951867d03310af645282bd069a08ec2288c190c8617223abc783062a063c69745c9a62a377a0c7c3ff031e0ff22c8c34d047635a4257d36f147e1ee21e9c23b069a114c1b587710f6a4dbc1e98d68887f113c228844d123a304a1e9c45306d61dc43da936f0f2250441ef8dde869b229470188a5192222941a68d7507a6364c11d845308a2113402783350eca1e9420785e3192e38721e9c8a5069a35d418a8db500ea22941a68d750476114c22783690ee21e44a0883df1bcd0d362e488a5047612bc01e8e030b22350c70e8db50f46364c1a6843f1bcd0d36229844f09aa0e3c1a683d317c9172645285c90eae35d401e87851b261e8e452823b19ba1d4c88c88d68eaf229411d835506b6364c70e87a31c05172611d875706aa0d6c2e483df0f4f114c22887a70eca209445f8d8e904b114422685e30f62) (ReplayFast.packedGroup 6 0xdc01d8e411b9a2d942aa86f082a732fc1db8cef07be054c22286b32576313c18e8797030e10c401b803b081e3902222c033065a33ba220c863119d10fe71585490a960e72200c1b3080110be2ca882d0b2d106e51480b4880b4bb474744018d421e7c48543f1a68a472a1ebc8fb01010e6e5e1883307ae2bda1bcc18b28090dce39390f904b6448400588ba861b17b47024303824a179c12d828d0e6a1cec39386d3222a2aea126c7070e061fbc883881709e213bc31f863704990bee25885e725c20fda126c4c5098e0aca0d2ca4f23464baa064c11110a62a6a05ace6b019202d480781a5199221120d2c845034a404406482031ed2143405a900f095a0d6c1ab81e320023fd417d8f26834b082c064c0c90caa032405a900f1d9e078c79381a52002125c25a8fe8834b3b3c01a80b5201e032464b8fe926ae1c2436f82091fb208147b48ecf1a8a4032064cecf016a403c8088845192e0c9480040b59a4e0694808830306e60de42a9854f108a0d547fa824d1d9e00d4264804f061a128466a8de507b60fc438080b5016e446497885b7020203244058133254e14242b2424d86060dcc42283551fea013c18681a507524044693808f04063da401b8cd51bca0fc42868701035a4464a0b936d25e2029c080824c86f321141b9830306aa106c7fa4373834a4044800855519aa1c0c8838d3708f22252181c39b0ebe21120d2c65f108905fe2568fee82e3291442a416d9142400a0b4c92d15f6269c65e939b15460dcc5cd4147839e4bb43808f93113a3f9a07cc16902da0682044d2b107c244cc3cb867d233225a43bf837b028e44cc3cb86990cfa466420085cf01f2160c0cc80890d8e0a4c181843f034a2ec40bf8bb8811310bc2208089028e44cc3cb867d233210042e78191003603cc0788379080a08040b8437992022f1a044c14708da10bc220837b03321dfc3dd808906f2290424181a1022e095412985cf178d110e50c8a3912a20ad45184341a6c208c20a3c14707c244ca0a3c42f00360d0c1a08443028e07c2221c2c901be26ec0b843418592006c217834106860dec32a83e121d21e5c33e867b0cfe10040c882c310c616bc2ce80f51546126c51288b0834b06946158c0f071626b2220c35508d910be1f0818e8607286451e830314690dee1bd922d031246bc00d924d0d6219542d68937236212746fe437ba45a06248d7801b08de4e1c0cc877f0caa0f74459837b085e16a41f08d390f821004911868d0402149a217d22d031246bc00d924d0d621dfc32a893723620c9c20187930981069614586cb0e9a1bd4168842f05a20a2c365874b0fe61d343bd86e70d4e06940cc83e7183a2f6c3bf8c070a8611041d493bb0abe269427382b5122e30845f8809125de1db41b6444183322f6c3bf8c07183a0a2c365874d0ef626945f8832f11f510fe0ac8bb7185a2f44675874d0dea307c217c43b127110b635785bc884f1a9c3508c5a882f13945a28b25128a2b4a20acc2b0762309a207cbdb154210ec5f14391882e44fa1b3c24b1b0d08d662f840e818b0e441b3405f81da017a051d0c5218e12a441e4081934e2e6c1d7892c80bf081c00d8cc9239a140402f80a30ea203cc1ef808100fe01f40f380c5033608c481d904f209a41247ea85e70dd50316320923101a5028e1038cc90a02017c11a8357008647341d68d2d249a496447d844b0146079c0f1846d08d6062433e90db04fe08c420a8fd9018a11a220ac5cf125a1c540954235840e12e48e68cc906ae079c0218257046a02043a84411a09a101e321904887d743e4393934b250d025604a859911710f6632487fe87a7006c240848b0ded0f262fd851d00f10c9605c84ad22ce1b04384800906490e46500828b15850d9e5648b8c869b42d432290b6867f06c4920411383b2044a149ca9505260d344e6429387221a9c149833f155a102c080889685272a541c8828705162a144e68a7505260d9c558429392c20cfc5568391080e2acc27693ed059208c43de829322d607ac8c88a64867f2a841c88961067e2ac454a834d139a0a2c20683b315650cfe54a834d128e0e4435389cd05160c243a587f30e9a1dec4b0877f1556029c1f3888115660cfc1e4854327f647ec9cd8bf11022142c27384e9065e4bc403a8cd70ec61d84542876f0f9a186413843cb954e466a1e4c96115661aac555833f12310e4655a8391053e29d21c8cab5154214045a68a7486cf0a1c4fb8a84869b03b453a434b87be319a1a2c32f06c10cd697393a517690c8e1f285771291066e85790ab1d36428c0cd90b08643102c5ec431d87c61972172cba317c626545ec8aa117b62f5c05383ea826301040988d3c8553190c324902a83fb06f447941c5855218ba0e1c2e314a1027617685a90b3e15d419190e1049e43a4528809d07c20f8c6709133001e03c492282e503fa007c870809d073e49049c38159038a18cc0f081e7038607e424d837f068a0d2c190831c83fb07140fe41c3838a25ec27181c309350cce87993ec864715ac528432181ce28a20d8c0e703610c761d683bd215e3bec84b860120f5067e5e28a1d0812230a009c013033d05ee009817a84e3004c13840c98026032215ec0130ff10ac600982b0856f004c88442b38026491a157c0130b950a56009911e84db004c32542138026084a135c0132411)) (q (ReplayFast.packedGroup 6 0xf8c413417f896605fa216c2e3244910ae27e8c48822b045421184190ca110a650b8909141d103e25c835727c1014e207859f00a6167c00d842505da3142212c6210c3e1f9a207c59f22750fce1d7891687d7465434f40958caa02521e9c6d50d010e9612d83eb22150e8e2ee84c719b50df61d886ab014a103c0e1430fa2d61dac10b405581ce015211cc5430d5234ca0ffc493047207fa15fc94b113e0ebc0ca42a38c4e18ac402426b8276185c15b423f895a4ee2116c667047d01e603b867d09a601e41dc41fda5be47420d1c1e7086505ae13587f082cf465468f81fc822b33ac3d5842482271fd492d8216818f151439087f323220da49d340a385b608ac99381130082240c063822c80f7078404f816f00ee13740b5809f00f60ea40b7807702ce039c04782830546175414c829f077a0f0432a85010746037c21f81f1074a21a408a835f07c60f7c193820310820afc0d1830f1142028a187c8a118de30545c58b1d10122fdc56742a382d6027c03d816f00ee039c02080f301be07c41518ae9106105ae04f816f00ee05ac073804125761e5c33e867b0406310c18780f3054636a426e847508510c3e0798041013e05bc03b816b0f2e19f403d83d307760d541f1867b0406310c9c3820b03ce4aec0b380e705060a8c1ef8da906fa1f7c2b183f3058a10ac2538941061e18a42f186031d090c3e187892f18da144c286904088573cdc81a906520c640fc82988a920b910462f1893287e7232c1628e7d20ae1a2479943d3a576027c0b7807701ce010407980df09ba07c415180af10610e960b7807700822ba21d1c33f0e7d01ee03d81e701e649640b7807701ce0a0c1d18299013e13741b0895a8747039c07982a30baa01ec0f3816f00ee027c26e83611236080c10582bf27be2c5a1b8c411209d01ee0b781e700ee0dc403d836086e349643114363806e10aa19ec3bd279e0f0216ed27f24050af692e86a5063a0f342a2939684e32c4429080b4843f14f41f841c38762339a08ac1151a2906c62cf842c813b070c5af402d8362027200cc02d0031070614b83d2810b070404241698c1213d20afc5530579053603b86308127024c103820b20c5024e76f82091e21008651c8021146e114c0498a19147a0a4c9088950812703cc4f8402188a628f402a8293143233ac3a387fd0e9a1dec37382d1280225440a6802114721a7442f815f146234b422185430056245c5f891e5012614b46a484c9234a18342f284950c9d057e02a829308a628f450c82d112a205340108283144e21741db815f0a0218b43098c3b0a1e160c2e18873017a100441583711469057e513877f1466114c51e805505262864675874522d62544010828314721a7451d83850b9e16dc4ef85450fea09ac0e88a1105b621820a6c15f029a25420afc453147a01541498a1919d61d1421d8a35033228cc0108a390d3a28ec1c285cf0b6e0554508826b0a8a277a0a6c453147a01541498a27143233ac3a6877b087628d401082831472217435984fb27d64ac40af8a31030e122c61083650cd500860a68a2727d600820a6c453147a01541498a1919d61d343bd82d1004225442ea8a390d3a28c46968443123200ac9cd8bf1012614b48d24021947601541498a2708a628f442e821f143233ac3a4874d0f321d0c0a68a310efe28cc235846d0cf619fc0c3818b00420e8c1d28365065e0cf42128a35086221041e1832707e605a4272836282d3114c51e8a1919d61d343a18365084a28d442e8168829b0e0c50c8453147a28e442f89511a5a053210fc0550526289c2298a3d1472217c1d483b712a228c450c814d814e150c34e82f319d624649cd93c710221d343a284e909ce14ac049877b071a3524366860d0f9612542da80d880ab28644a8805513e102861db925880ab28e44ef854505e606ec5138453147a1a7442e82e700aa284430b82cd0d5a1c743a281eb01b2164c2d9808f0142027c4178443140a1dfc22f405585ce277c51c885d029223142fc80d3029a164c0f581f701de4a4402a821e829b21740a485f9118a034c1738a3913be151410182dd029a233430789bb0456015450281e904e20a7c51d445f8b7e28ca229c9f1003b0ba400e93dc88a306c4332432186422f821c9cc61252a0a2c1c98d4e889f3fdc2f18ff8889b0f8c31688ff07c61822222c4b1095a42f2213c0a5097e4fb427284270f7910de05281b30d564f944a2874509ca109e8b584df03d1103e2a286e30dce45ac3fb87bf04310f3e595895313f50f3642d8b2a86d307ac552431d959e4cfc5a34307860e47bc213423584da1f220a9c50106c502f621b89f0807f2cdc5918b39128a2b4201ec03f00763b92019c29f1699001e1ab803c800b33bc1f1803b000a00dc7234005806e0e0c01981530076390c0028e3f063a38f405e8e37000e34d411a40bd87060e3c05e431d87be33ba11ac56707d20f320a9cc9719dd02f67238e391c8238f42b382348067054c67783df063a00dc01d8e3f1c7a38ec720845f006602f211ac005000610641e7910306d100ce019832c817b00ec01b8e470ace12c471f80050baa18247218283046a0f9c1f48e3723f238b4438870d0fba1fbc4cc8ba70b12029435080bc863b33bc1ef80050baa00dc01d8e471c7e38f471d8e410ace117c11a83e91c6e0d5c6278e430caa) (ReplayFast.packedGroup 6 0x12dc2c184e5081603d402b8ba481eb11dc1e68673109e2db204eca17145a280c46d83cc80f3069425b8051004e01dc006801f01c628a402bc3e10cd1009e0d281e3001a079c02b8ddd004e173c05a402783ce06940f180571bba009c006858309ca24ec2e780791a7e30941e68b7280f300340d2802727aa079c006801f09ca069401381e300ae37742e782c90752160c0108d3f0bea24f45794067928a278202bc057004e0b2400f83a9034a00342c184e525ea24ec6a78335274a19cc2f78bb680af009c164801f0752069400681e709ca02d40cf8a4d27261d2c3f9866f13c1009e0d284b7013a007c07181e3001a079c272825507c2088c0c789e9016a11d40d2821e803f025402b81a503c600340f3924d004e007c24c83e3070a173c1c98bbb04aa08c46ca401f834a014402b924d0036007c00681e7096e02d41f1835d25ea03d41a183ad1fca401c0f8920b10fe3b32013c057249a006c0f38027016a0694006864d1225009e02b8095003612dc0d281e3001a079c013839f00f20e142e7926f14a2148a013c4b7034a078c00681e7013a14f427c802680af006c02b405b830a1c8c10c405780ae019c0d284b703c600340f3825500f9015e0d28057096e016c0338255013a16c410082ef07aa064454e405b83ce10cc05a8067034a003410383e317d2033405c892c80af019c0d2805705ce0fc202bc3e300360d74033801f00ae03e402d81f080af015c0f840f589aa0cec281407f81e60fc203eca4b0906117a033c3e300fa06940f384b700ce496424b846d08d6061c33d82c30579019e006806680fb01f40d2800d03ce4bd405a8393187901f60d28077003e12dc03e848b09aa31e407a83b480fb069400681e7096e1394281835d0676068c19783ad032a2fa2013c52308b627a200fc01f00fa009a014c48b00520ddc4954067834a079c0f181ab0b9d009e0d2802707e200a425b81e300a2019c00681e710b2093c2914027804e00a425b81a5268a078c0288067001a079c2d6807f0d061894121845e80ff003403385ad034a14f425b81e300a200a40f389e90a46436c27f407d87c60d72033c3e1003e019c5cf81e7001a02d40d283e306ba0c840104067803e079c1f1835d0c462fa200fc1a5001a079c25b84d50a06007c19d8067016a4bd426a8029096e007c1a7849b001a009c00b92590b3a03da033c1a5096e135400f800d03ce00a41a781e3093615d429182a2803f069426a801f1126068c0f18095096e103c197800d03ce160c2728195016a10cc5f48067136205c4955893b081a145423b874d0b721dec5be8b7917e22602033cbe900de43a403e8cef019a02e404b86d90c1a019c0268f230cea3ca203ec029004e005c03f807d24b20b1c07b8255057b08c45e34195832a0afc4a5889f0a86029c5f888030eee26143f8855f0d3211aa151c59d13d106ae235846d0cfa2f3a0d2c5a70a022cc2058c0a50d6e20441878744801b06ac25b81e3001a0a6c87485fb01ce02c410183e30036079c8ca84f7058e069415e85970b360a8c1f08b4b040e0fac0de85a7088106960d282bd8d0e003425b81ab0162078c14d90e90036080c10382bd085e0e0215ec687003612dc667842f07c217ec2ff83e30a9a265c5b741a5801a0f8425b81ab0162078c27b8095053643a40f391950036039c10182c71a3e17ec2ff83e302360f242cd83a7040e0e046678997032e069415e8f308703502c1df400d835612dc0f180e70162080c00d81e700a2140c9a2849d001a14f46b084d309aa347c874927908de0f841c083bf110613421c0c01b1872265c23985ad118102c625b83810356135428185fb0bfe006c1ce859507c246a428e8b4b078202c41cc4381892a06ac1f181e30702268424981ab0949124e0f3919501ce06ac00d81e3093a0e0414d84b50b2e12cca038492892b06ac0f381d1092a465407384af093a0a6c25984b58d0e43a400d84b509ee0254106851f073912d612a88648967079c24e84f70bfe347c00d83c9074e0eea257c1ab092a129623783c0892b06ac0e883810036079c25b919501ce501c24a80511ac243a41f0849d0a7a469c892823110ad127607683f0892b079c2fd81ab280e0e0495f80e71641124e27b84b70f822c821c0c3a9280e188a0d5c3e303550c7601b8380857b0af473b8e570e5239ea15ecb510aae4b0c81441ab803612dc18e84f90f82079c68f81e3012a124c15e80e7248211bc2cc8d39073e480c87491a70356149c441820c835746ac0d583ad04620ef46ca449383ce465215ec1e7232a079c28084b7013a078c8da831d0cb246a412a84e509260af4243449384aa039c18e83e1224a19648d4831e879b16e423b431d8a02039c00d81e7096e13e48ca8497063a095410086b4863b079c25b8501092e4654073849501da16c489e88ad0a0212dc07381e7232a125c24a81e301da124c2d8913d07c246d4a0387cf07520d640d283cd24ba10dc18e4497849e292a24ac501092a078c04a811b1cfe3cd42ab905e892b079c8ca80e7096e03b4249c5b110c615c416141a5816a3f5c7c88fcf034a3f4223bc5f1101a2d7223ac92d134e32f49cd83b7173511ce7db8f81214642bc28c904688d3002404b42cf859e0b2c4ab445f8a4627a2221c5430885114e053854322b247ea221c6a30abd10fe64b88268867)))) (q (q (q (ReplayFast.packedGroup 6 0x3d3200fc3e3000a007c104803f04a2092c01490bd20120b0412d83df038a42a2014c2510496129c03385670ad200a2033c143261900fe00f803f0bc6082400883df040e38ec74c8ea123a2159c38387ef08c63a72003c567000d00fe00f83e3000a019c0a1803e80cf0bac751403f87c6007c1038cd31e0500a61ef8fb4803f0f8c00290bb0962007c11b9005028605a41258fb925b2096c3fd88010e4e1c2c88a9134803f001485c83e3217608041038f831dfe47443829151266e42ca000c00300020f8c85840018006000400f83df046e00148568f4b1f6e42bc25184cb21460c442b490ab0c8611fc2c78671212e1fec01d878b0f963bec9a885050721007e12883df046e001402280d1215a3d2c85190af0946132c00f80f7186a42ac0ac8efb0c8611fc01d909712ca3e0415c86b8803f128c08d88151d35001e0fe84628003160c00180050002092c0b44001840e000c0028007000200ec7668eb51d863bfc12d91150e1e22ea003cfb70962073c3808005215a3d2c1b980b4800b007c12882550496017c0028f4b016a3a6c8588fb7006e096c9aa80cb07be428a002c029007e103c2ea83df000e00142588929039d00fe01f8e691c96396c7498e3b04b600ec4af935b226900fe01f80370962073c38486d300ce3c9455f8f4280cf12c40e787070e721fbc38486d300ce049455f934f1f5d019e25892d91f2900fe2f38f251cd23fcc01b913509621c0440a91191b3500a68048ea31ea60b0401b825b005217542079091031a2afa014c125013e0e9200fc04502da0f7c087801f03ce0f8c68f801b01b6011408383df01ce019ca03811b097213940918d610536070408580290a060b7415c865505c600fc45680cf018a159c85b4123803e079c1f1804507be039c033811b06ce158c0678e691d46392c74c8e930bce104a067c12302e2033c17d9090819f033c17d8f5282e30bec85441239e4a3ffc7f980cf87d2133c17883d280cf501c08d91b5019e05b403381231ea63c6c7a18f490bce33ea091c1231d3242a41818fb4824705c42f3812308263eba0b8c2c110d642420b6c3570659048e12d85e7113223a414640cf9e9602d485190ab1f6e096c3968b0d087229b2033cf25016a3ffc7ca886b1fe5007e0f38123040e007a01fce691d423a8c74e8e991ca2179c398401f808a0f7c27282c90412080400d80cf1276007c280893b007d007e00f84b909ca103c03381a307fa24542ac866913d246c41bb816c80cf2934033819e819f033c0d5846b24b249342e0884282470f7c087c01f0412066a06bc50d0b45027e06583df215101e60ff8ac50485000e0018f770406080403c90710d720a9404f8ee5021e035c80f410f807a42040018f7704063b948e887070e82080416b901e813f000c7bb8201007a027c8404079807a42040018f7704063b94072907c807b000c1028f768007000c840803d0412407a01ec003210200f41058ee4807b00f4841836f0e121b7c01d88ec807b01e4772800d20fe089401e87090dbe23b206bc16120f901e6001820b2101000e2868079021e407c06b9083001a41fc1128701222607d400183d920f9035e28684ad0246444c0fa800301ae073a091c7010c5d043e03c84ad040e3b9401e918281af4d24382409fa03e192483e407982fe420c03c8fe502e20a9428684ad1aaa034404f927d01ae0914125830b0ac6407c15686450c5e24cc380870522a2048c297409f82e203440878ee5008205fc84180791fca0a940ca87df0ac605cc04f841d02160b7442481e320fd0656841862f0e0e1fbc125901f0c8a3f94841888b20f506462f3818f824a0a3203cc171021e3b9415280d1049201e414b927c82ff05c41528a5082e3043c7728fa7054e081c80f41238742048a087c2a5021e420c8e887090e0a1b7c8a8817104aa01cc01d92dd115d05c60478368824717642f085e50529043e01d84ad039e1c148a8933720f903e6235837908d903d6235846d0cfa4802071c24b041d03168608c972149027625383c7116901f6076816880f301ec8bb40579cf23a8c22c8ea0804f29c44e1828514d900360f381a503c6009c6ee800d25da173c01383e7003e015c1ad8655034a038c0f181e7086605fc7918fe3006e107c0e7402780ae007c013800d034a139401092f508ea0edc0928b9b197a24b48eb89a6804f007c02b835b0caa009c03c8e7d20b2408c25587c70eba1c2c317407983ce02d402b8655004e003400f81a5075201e403e92250b5a12644ea84e5079e35349738545062501f601380570caa01e492081e7016a06940f1800d00fa27a413d827f021e27f203ec5ad00f3079c05a801f004e01dc00683a9096e06940f1858309ca01f424b8079013a09ec11185b301e62a444ea85ef1519027625b81e7001a06940f18027016a01e403b807d018a0b3c07989c480f302d403b807d10c2173a02bc1e700ae02d40d2800d00f216b454f407983ce015c05a81a5096e01440138077001a078c24b852310b1015e0d2800d00ae216403c81a5096e140c26981e303ce027203fc429145d015e03c807f034a12dc28184d303c6079c02b809d84f6248c0c4922d092d01fe0d2938700fd015e0f3800d003e10cc0d283a90b06139404e812300ae30045d4884f0a8a2b9a02bc1e7003e10cc09181a501c6014401380770752) (ReplayFast.packedGroup 6 0x8dc24340c987620ccc66f403190a6044401880c8837b082412b820e82e34bb47f64135837a05c409a420f8caa2cc2065c20f07c900961d8802527d900f632a80cb0782197c976803c847f23e46b58a5882af06fc0ab81a0844700340f4416d8c8217e40b6421f85f202940f6421188de0082018c1b312c5006e00d803080f3006c03c41ff80361092083c01b020d028e00d80a283fb006c1e541f180362322077c01b01dd034e00d80d28397006c29941c5803619a20e0c01b126d06a600d81f0834f006c29141a5803612120a7c01b029d02be00d80ae8347006c551419f803635820cdc01b0869065600d866a831b006c34841858036176a0bfc01b111105de00d8c1682bb006c0ae417380360e720b8c01b1071042600d810882db006c24d4163a5a222ba099c1a9060d01f617a807c80630cec1cd4007826639d40b980311c6639fc0b18075026639d41f18e7d1d0a178c1ef80071cf504ce018816300ea04cc384875b113638ca018ce7d02c601d40b68e850bc600c473281e106a639220b6c16d07c639d20b6c20b13ae3a0a0b1c16325da325c73a41639552197c741816d02c6079c732416d82e2080c03a8e79155205b47194171955205c40b9c65f1d0505c61f18075094e393c2868e790aaa14c43f291071d0a34442f18e7c82db20fc32f803b011e3a0c05c816c813b178c04e416d8266455438480090dbe025a0b4c037017211a42c04029863600a2099c4a719aa459c71940319cfa01d498b8e75041604cc74187070fde00c20b1ce7d1cfe0f8c1ef8e851cf6179c3218567126500c61f18e7f1d0a179c01841438bda4d9a099c62f038e3a0c01d820b1c65036e0d680db01ce285a098c1310caa08dc29485451a321c6c4c4894f02ee238c36193bb12fa2a0c1088511130e0b344cf41318caa08dc355869d0d462eac2d08ba88247128401a881e80ff01fc4e5410f8aaa13aa07ec0fd22d9042e12c8cca80eb042c047807482173b7c0858fdd046e418c97690271d0212b401b807b07c604c48328249039e3e84383905d0fde20da085c10f00eb042c03a410f84160a0c740803720c612b40e587070fde41744eb902707c641944b680308217197c36740759dbe418c8e887010e0a44648a8810f075201d40918f7302160c5429b8e81206a0e0c1f1936b20ca11e4407905c82474744382915110fe409c1f19065266e4172087d04b1dbe418c1928e80821721fc8134075a3a21c148a887090dbe1c0488d84ad007640fc07280750a164ddc989836b22ca14d41b681a7027a150c0b186f321fd016602c837081fb4cac3f64029805200fa033d1d500ce1c1c23e853a81f74bb477283e31e0600a4772801f0caa3c0425481c90e0e1fbc9d883df1df1031e04780c681c702940bc82b70e4a097c3fa40db834e06cc54940cfa6ae071c112803b1dd1032e32a8622818b18748df40b18542113204fc4b1047d021607d80fd0d8901f609d818480ef16e409940678c8a21f202bcc630109014654f841a807f195473c803700ae00fc825904d19aa1c0c883805100ce336c1f1860480cf39e401b847b09ce25dc92540579cf200fc825803700ae336c1f18bf280af132c0f08f3080a3128488b887c807f00fc0f38fd4807f39e41ab902f009e411c00692c9209d00a600f80010006195401483e300b2101c8274029a09a0f8c02c401f8002000c00f83e3007e00a402890491db6190c2ef904c80a3016432385df1df900a601f801f00fa0f8c04780290c8e42ac80183df0bce09ba014c3e3005100fe00f83e3209e197c02c401f808a500c03e83e3003e00a61ef8028803f0f8c332807d003e050c04f401f87c600fc85e90b700fa402400f8f5321621994751812500a227fc22283f5275e039ca038a7b14fe2cbc56c816106f901461f1805f01da03cc781816113b500fe1f1805107be00fa028c3e30cca01f403b80b100ce12e41ef80570baa179c20780511ffe3fcc33485fc80af0f8c02b858b10021c2c1fb406787c6019a058c07d07c613942f1809f8c12300a03ec01f07c608dc1ef807d03ce016404f8f531e963d3c7a485670b1220043858cd51c95027e1f18237003e0f7c03e805907c6079c00f83df00fa08dc1418387088a199404f804d006e462438387030fde441c062801107a21f844cf86a30a8a02c45d540c5a17642cc3c490a6813f3a8c74f8e990ace104203ec237209e41347989049208a12a4321856703ce413c5f9904b091223aa033d0bb08b242e202cc91f0699007e0f0801e807f42c485590a306c63a6a014ce791faa411c82790450ace0bea00fc3e30052007c5a380f309ae0f7c4dc891b097a19945e840298baa00a2000c00103c20016000800303c600146e090ad1d3600fc29490ab094e0f8c8588143049a0fda01fc003000200141f183df033500a626b8142803f0f8c0f18608800b078400f83df07c6001430485011371001600f83df11fa007c00292f508d611b492c867d0312038c13e8cca803f00141ef83e303c618241b0801f08d611b492c88fb01f2493433d818708620b9200fc36116ce28a41fe83ff0cfa1a1402c84da800b0f8c0f1807c8003000c00083e3003e3d4c00280290c123d3c2f18f25168e092c78d8569000a21247a74029800a007c7a783e31ea6178c11b8f5107be3d242b382071d6a474438387ef08c6)) (q (ReplayFast.packedGroup 6 0x641c781c1011a30441958417098104de0f081370282100c1a48a5b03bd05068fc813f874e0f741bf4137890206dc27086db08aa0e9a096c6b10cba187c33282c9253a16f4237924d270e18cc1dd837b02fe252464b8355064e07c40e081d103c2076c4f480b5052601540108137173604b44d3413996ba4eac61440e3807a214202dc545014a0be402d80e2825b4a841c5412b84321fd487741298c92191c757411f8516008208bc247093d044e0fe93c8818f031c67f40638942018c4b241098516102c080884a801f05440074105806a18d2081c10904f103c65158a8d0762302a060c36b20e902c61af8bde806300c4073893a811303e41eb4073a5da399c039865f1ce101ce9768e6707c602d40398e6f095a14a47398ca30bc64f32039c073087e39a2039c089040201ca044c0891c62081c0394089a5da399c32f8e711c9a143404482451ce6328c8fb4089a5da399c32f8e711c9a14343aa8e6e80e739b49768e670cbe39c40038649075211341f18e730cca26b4378824302561554737840f01f101a61b58e8880ab2e8c034808510f601a40429387052601cc5db80550f361fcc3bc86e5176a1a8c232863313162eb409680a718424fec05f850b23ed01560398bb7176a1a8c02a8baf01120404205811b00d202149c3829308ca16dc47a898b07f24abc1e180b1224a2ec409e83c5174621ec5d6812d0caa029c2a18331018203c41f68421056d03c66f884191b4503062a180a70d460d949bc917308a60fb467a84e905f237fc38c8ca8816301a40428187245902260348211010b021414980f3164902165d18bb5164a19545dc8073176e01540768021197a02145708055175e0404232869b0b6e262c17c80a50a8a09ac5c282db01120adc11d813d05122ec40aa8b60811318ec31c9054810b01545d78021020201cc65e8465176e1a6c2db898b1bfe2b84052854504d62e1416d9059010a18f486240858a8a262c0528055175e00840808cbd08ca2edc34d85b700260adc06c817905661e74377815b10261c941fc81290b0a0cdc10c4073974614040198b2480e313dc2e1860a80ab2e8c02a806922660f0c66b832f0efe2eb40388293131606641bd8bb11772108c3d6877917e22ed2038c05500d2335c92c91cf0cfe19ec07381bb022e2e8c32a808916fe0d0c1ac80f301e206a40c68c3f098205da02ac06911ea262c5b08ae1014a02140ac80e7270e01545dc81ad01fe2e8c3bf8bad025a21b42a38103176e173c2dc857d03a606640588bb10dc6185405f80c1042601c401a80730d7d040e03492bb010b2ed40348085111a04b2042c08500d20dec5d14085852602142e2806922fe2c92042c069176e044c5b085b910da2ee4570854505ee01a430a817b02f21b9408180851745040e4c580a705ee23d4232813d07e602fc0f6826d006a02440828102822706645d840b180d206645d88bb516c20bdc95d9387176e2ee443685b90c2a03645d18543010b1dfc5d64073827e05045c2814b176101a65708351176a262c5d981b511ea0be405280690042009404286e900e6030408f81ec810b2ecc0348021131623d45da8351004a2e8c47781390efa0212039cbb300d200844c588f5176a0d440128ba311de34fc2e28545014a1aa40da87250dd246443fa8389018201cc02680350a021cfc5dc80b10f7a1fc467192cf0e2e04fc35f40b1976601a4010898b11ea2ed41a88025174623bc09c8777010b2fc45d6833b044100962a280a505f206d470880251a0212fc06487bd0f920184031916b23221fd42868073010a505c0588886810b09b41139369010a1c42058c0a5022501a65d98351030a046c5da8545131602945d986a906a206d447a819d01620ef41e080e702a6119c49a939700d2223a0cec13906a22ed44c58bb3036a21dc3b98bad01620f040738153976600f418088b703622ff4086c10d0676219a09cc32f027206740a983bd016106760738139865e2ed42a2898b014a0be45d98351036a23d40108139044238440128d0101921ef4030806322d646443fa8717033a13cc09f822684432ecc69f88ef0b8a2e8c28082fc82730084197898b014a2ecc5da86a906a206d447a81391a7e23bc2e28cd725462d845d88b05027a08d209cc545014a0be40da8e11004a340406487bd00c602448b591910fea14342798227022704ec09c811282a70e0c4c580a517662ed408d8153004a12fc06480350d2d054e05883c102360d445da8bb3007a262c0a985d50442098418042218a8a0294354884d126a4e5c12d888e82a7046c149898b014a0be45d98bb50d520d440da88f517fa043419e886716c22ec445b8b05027a213449a87bd044e00d402780910207040c18c40b1976a2b841a88bb3131606140a98ba3175a02c45fe80e705260884197834b06b908862a280a50d5206d45f88cb3087a1faa0c2cbb515c215144c580a5023606d447a8e11004a340425f80c900d31ef4250916b0e7a46443fa84cb009a1434039803500d20c6436686d122261f2c05d822112b1054e5d180b117fa04340c28560816302c40a9426182fe2d9212fc2e1103507fe0ff859f046e19920ffc59f0d5e07fc330425b894211820b6c2db02d9093614c886e81470a4405140db8366036a122c1e70865090e20a89ac80ef0bdc03b405b85f20984131805a8223) (ReplayFast.packedGroup 6 0x1b44e0802f81da003a014caf12422015200dc00f01da12e447f850103c600a4103820103ce0d5c1ad801b001d008e51189d914be2424509401b8caa0c6c00080230b9e02d4044804525ea006c1d6402384960c6c00080450046072c08181a70cfa0dd423583ac805323fc28081e711fe19541ab835b0972139402d800d03c613e41068027008a034402b81930316347c04180af0166011c017816d184600c46ee883b0052001c33e86bd017211c497a8edc8063009c06880450caa308c35c8195107601e433e898308e200c407987e9145603c45468973135d015e25c88ff06ae016c0f184f90caa08340f3800d004e017c045835b03f6034c2bf80870336015c0fb819f01da49f202bc1fb038a07dc013800f045e0464349802701e6055c02b82310051017e0688045020e304441880d5184605b4017405b801e003402f405791f6501c0d58081057e02d200bc01725da0aa200bcd7f0c8a4bb48444015841a005400b807903bd014e1f18026809f180c976906e806b4edc0b892ed0c063f8a017ca73116500b62af855b0a7e03f2015d037205a3b640729032804f095c00740259de63734702402384a2146a009c07b02de095a007cb25004a2d1435589750046004c598800f003223dc9f28953050a09340f240258e9a008c0128b470e961fcc3bd8975168a023408d80131662009c59e8bf108860cbc272810906be2cfc1948ac101ed009e0078b31004a008c08d8b45004e254c5a38749100e1d1410786ab011a0bcc1db877f167e2bec2f985b70bee057c8574025801e00645a48b45011a008c08d8b31001e4fac0128b3c8047008c5a380212816003a011c023168a009c04686a700262cc41798975001e006459f8cab05261dfc0cc91f1167a2d043a285430c2a10ec20091e50bae0362013c00f00322d22011c00f00322d2401080130526003c5988b45011a16dc35382f312ea0b44675874d0e8a1d2c455877b0fe6501c1db8b3d014e150c01582b508860364296852b0122184430a86fc80272cc400780a1001e00645a48b3d00462d1c350801302b225d40d982f3014e2d14046802b056a4f943a687450e961b9c3bd87f307e647ec5f88443006a013c3b3931309921b5c88c83390b6e057c2f940258baa2cc40078025050621bc05e40138592003c00c8013058900964ba88f7273622ac01280208027003c0dd91cf0cf6004a012c0a70a861aac0d982f30e9a1d143a586e70ef61fcc1f9838d27f60184264852d0a5631b427786110fae036488c85bb0671008e95d800e8027123c8cf400f92ea2d140468b43164a008c0178b4700da004c007808f004a039c4ee400f85da1144016833f01ce439c0074013805e2d1c0138b45011a2c945a1806d00260c7c56980250526008459e8b3102c213b40868820804b1aa42a280a50386204406486e70bda1fdc43c4013804a2c945a2808d1686202467981b500262982012c02f168e008c3198b25168a02345a1802515a500be0118b25168a2d0c01e81ff00a6018a013cb3107060ef40118633164a2d0c0da8b45011a016c0ac81b900a6000c5a38057004e08e4300802e80b7008c5928b45168600f402d81ff00c706c4164831f19e5016e5a2808d0a86008c3198b25168606d45a380570a4a0ecc97387bd0f861f243e2828709ce45ac3f9874f15a60a4c4da80aa80af2d0c5a2808d164a2d1c1c183bd014e06d402b888510060a1c1978b0b19ae208202bc4e50bda0d1440c4027814e1aa440880c90bda0eaa012c1b50d52463c5fb810119e620243de87c30f8a016c165828722d61fcc0554023964a2d0c5a2802324222d22011c02301ce0092011cb2516862d143548a6114fe008c65593e4804b00945698b45164a23dc3a587f30e9a1b9c0468b430d524a4401181c30f5e4b3c337806313fd00965a18b4500ae298453f89c3004e0094092840910ee29dc931821c80af037c164805681bf2c945a181b5168a023427691ef0e9a1b9c56980230f5e04944ff405795a62d0c0da8b45011a004c1628283164a052492b8b4900420e143318b3104d213ec2e3839504be037c02b4025968a02345a18875004a298202dc5450f7a1f0c3e4916b0dca1fcc3a787f50f5e19bc2ae81230611004ea0487bd22d61f143e4854523ba26bc3548bf710ee46443fa80350e2e0aac156821f0026016c08e85dd051a43dc9b440ab8d5215143378d0109d2177400985090a6a1f8c88990f9015607d400480a911760862055c217042a02ac0eb410189ce15044d940cba5da421a046c97518ba2c9455e83af07522cc459e877f011a501c57d408d96622af45a38019169209dc1498cab075e2cf43bf8b3f19d61d24403874d0e8616dc3a2820f03660bcc046811520b22d0410382ef1e124b0405c83df080902362aa8551055d006623780190b5a167c1c2808d06f621ec00c859f0b5a160c23793870c660a4c02a8021167e17cc0808c2913560e2c606408d803216b459840198032083c92680190d620ba432a83bb0cbe50a412083b90d761e5c1918189121d0066358865d0c3e188400c815d108d0066358879703160624926812d076e197430f86210cca4a742168beb236216f42379387040e080409b80191292325c09f838f03d2054408b80ca80331ac43cb818b0312061c926846f270e1b1c33282c923620ea420183470692))) (q (q (ReplayFast.packedGroup 6 0x94c789401fa19e039484f4011803e003c66a8703220e1c2436f803700a2078411b801500620ea4129803f009a01640088f5b1e3a3d7c2b486470821004666a8703220e1c1c3a087090f6e1c0487c84a7002a2be49b481d500221f8418e82c121a2099c2f481ef0d8615142ae8161089205ac1694059a18a35143ec8f87188a4262026cf3920ce2be482c4031801e335438191070e121b7c36984a7006e08dc129803f006205a47a88dbf217900c685780311eb100fe7848f1515f23ae2018c04d1c11007e007825319aa1c0c883870522a21c243698701223643e488c84a7006e01440f082370506199400f83a9006200fc05d8059047a017c03090951eba0c540ea909b00c702b41b54061a2da178c23c828080bf00dc66a870122321c0c88387090da6129c11e87050176454438387410fde43e448381610c9205d416c91f717c64a4423e835503aa16247a3405999aa1c148a8870121f2129c01b8283002a01648638f551f7e45b4033864505be01349b485070a12154c360826500ee249c05b930e80b3335401b87070e821c2436f823702c2192404d82d723ee01bc1528505247900fe2538037007e08f402f831500b203948308dbf1e69017e81c8dbf1e5901668218dbf1e5d00fe332803720aa416c7998055266e124432181d5252226b2018c66519aa1c0c883870522a21c1c3f787090da61c0488c84a7006e00c401f823d00be192402c87ff062a11f42c48ef480bf3c3c6df8eb680b319248938be306aa3bba01fccd50e06441c018870522a21c0425380151e163b1436e912701ae3bdc6228ebc80633ac476e8af91dc1007e0288237001e094c66a87070e8200dc00d831b00be20fc02c801f23ee00fc23c850519b623540b0803105ae01bc152923c80bf33543819107008e03ea028c251001d011e2aa8d3708f23592022c355088d00ae8cb909c802b00540074023814a02a404b40158492005432f8015003607a41258023049e00ac022820301ba112c00d81e9016a01cc01b81c70e02444c02f82a527f24c8c03781df0986011c7b585791ed9011e4ac91971ff9011600a801b03d200ac12780d10046092c10680d500a208340fb80470e2a068c0ee816d064e2f8a015c0150036093c022802303d2092c11581d904ea09cc061802b0406037402fc01b013e01cc01b82310e2a3f7c0b18f648057083401580628047017c01180ed0b9d008e00a801b0496017c127809f03921c1c3f7804503d2086c11581d904ea09cc06180610032059c01580dd07be08c4003896d0046049482d83ef20a100ae00c801b03d2083435c81fb0fb606940dd83df064e26e40cb800700ea25b41ed802a80c3011400d81e903b2030c03680dd00c2181a036c045003607a40ec80c3041a018e3ed80f300c303b40df405f802a006c5a640518cce308c2468cc080731514095403397be267421b8ba8802b003c124800f01e6003c076801521d201840198051041600e2028c03300a20054874806100c608cc036820500bd01b61528cef0b2608346b3831725da03345e38f670b9a0442031d0e900c208b49a286550073173c01c405f83f2034c6b38039914e072438291510e0e1fbc9768fef1f9e115c7f84033802a43a40688aaf00721acc019868a80730054874805103c60074031803902261d4201cc03d114e072438387ef0e121b4c03081ff0baa08b402f8563000e2f1c2c68f3b205600e482d4063802a43a401e88a703921c1c3f7805109ee01840ff842b0baa007410680d502da08b402f85630b1a3642028c1e9002a43a46d081c90e121b4c66581d1003a18241af80b11ace151403980b5006e04ac38f916b0e661d14028811b1bee352447b844f175101466b386c7275615ea00ac00f002a018410d800d18fa018c00c816700a219540cb800727a201e403f4063801a00f463e80518462014202fc063142a14040cb4051914e0724383873904b2001c9768bc727a206448154015802a093c0f481d903b601441f0913301c22cc2028c24f14a20184028919500be080c9c292b5115a32ac6bf405f849e083c030820d01d6017a028c24f041e294413980d100c206fc8bb841d05760f840d09257226649ec0b9839700a100560f481db01a20184036816700e2083c8bb841d09820052038c25900c231f41188071000e4f4403cc125178d01b6036800f023609640308c7d046201c66d081c90e0e1ce44b6828d178d01b601e84c103d2076c068806100da45dc00a841c80db06fc01e84c103d209cc0ec8061034a068c30388b080c728ac605842715190186125800e80bf294441a90e880b7007c07c89248053015401489ab18522f4421b40578782188c00f403187f603ea017d0870bda422a014c11f00a9007602a801d005e008200ec01d0052006457a40298062003c00e80e300510076018801d15de2bc4355896700ae016c168843b027a250a02bc05700b7003c079829280af2bb40cc8ceb0e921bb40d7805705162bac205915a80af00c4579402980522bfa00ec01d005100c60188ae480670a7c3598071085605b40c392b080631404019800e805300c40148b02808f006401e9252803b0074007403180522b8c0188b01076201b401789e68063003c014896b08ba038a014c96715e62bc40148633010900a61d8802900da0082014c0e7005229ac5318a690762) (ReplayFast.packedGroup 6 0x441c38486df0da61c0488c92ed0025006601e80192612004410281e903a200f40078209003e04c400e401f81d204d2009c03726023ba477184a72665002e0008011002a06f2000c011002a0004009800d0015004e000801f002600dc00881e9276e073c38387390042017427092ed01963fbc0178125025e0a32010c0370002007c9db81cf0e06441c38486d30e024464047801300224bb47f7908b20da4ccc6f293251a924db470281210a86029c2c3401f87c6005e00880150017081c0134009801e005410385388003000400481e3001a004c00a8011006e229c0e787070e724bb47f78fab1e7e421c015908e8013004c01b8011002a4edc0e792ed01961c0438487031fde3eac775908b024a17ac2f687270da61b7c883816900d600240058049009613c466d828f0c3602dc04d822900fa13143fb93a680030f8c01080130022006c1388015004e00dc0f481c70e0e1ce438486df0da60c6c00b83551996000412c93011e12063c7694017803a003c00a8011004e0ba4164801b0c12004c138803703d2071c38486df0da6074400f8023260230a438d869d002d008600a8011004e0b2400d8609002609c401b81e9038e1c2436f86d3003a111c00f93010065007e00980150022009c16480931da607cc0124013803e004c0108011002a009c11181e3001e4bb40088015004e088c06e8041006e4e043808727040600b41af91c1199605341f0825904620b52016c01d05f200449768015004e088c0e8803727021c243698bdf088e151401c8721005a00fc7f6402d97be4bb4020803727021c0c88387090da61c0488c84ad0022506c7ba87ff005a00c4324803b090d00b6811823d2039008600f8013002a0044013800d003a08340f5822303a200dc9c08703220e1c148a8870122361c9c25692ed004205141af91c107520cbc270861d199602b441183e104b2015416a814705fe00c401680c11dd100b62568037074609748b2941320e5008600f8013002a0044013800d25da007417c822303a2160c01b93810e06441c38486d30e0244642568bdf088e151401c80350e461c843738021005a00c401d803fa10a2afc835403b8aa60e8c0c140318a1218ec3ff402d80ea4f44082901c804300dc7718ee92666379405280db017d004e103800f05d20b6c17382550592080400e801f00224bb40108325005a07440f18012805b00dc9c087070e7200440f4803b09ca00c2010d2ed006e4e0438191070e0a454438387390e121b4c2568011019a00b47738eed1d764b240f18d6b024a356c0248021021e01ac5fd828e807700547be8f171ef23d840158f66806300dc9c087090dbe008c17c870522a21c0487c9113095a4bdc97d915f02c605f430b813b0a8a43fc34e80b70fe20a548b5873d04324adc15884cd250d00b600a8eed1d663b2c7608ee70057179c092934e80431c1c39c87090da63b44783823f157e0494778810b0519007e008801500a6004400d81e9003a074400782c904aa0b9c16d82e9002718240094017802226fc21b8bd4802700dc9c0870522a21c2436984ad00aa0a4c099874522d61cf401c915f07ea48845ca4011a5da003c11b801100263a3c0f08f3f03ce422c01b93b7039e1c0c8838253211e2be48434013a5da0044009800f04a2001c12984591d21004e97681e7006e007c0078253002a004c44182510022080c7ba80170ffd007e0f0800f00aa0a0c00f83a9053a008414f81af02721d2c3f98251002200dc9c08703220e1c148a88701223643e412984ad005600c4846915d0d5600b2018c3a9095a0054018845905823bb4027806526323df2018c4ad002a00c41608f411dda180c83b806500c60752018c64522da11f4285841120e500ae03a8f2b27a22be46c8401f83ce003c1298015003e0044001803727021c0c8838251046e080c02386fe803f079c0088003006e4e0438191070e121b7c256804702d23ba2008c00f002a0144008801f04a6004c00380150061007e00a800f00a2004400d8237006e007c03a82530406004c04f81cd08961c04382911322a200ec7c58737005500ee00a803b1f8a433c06b8f888077192445791271efd007e00f800f19aa1c0c88387070fde1c04889801100a2078411b801504a6080c009804d089600ec04e82c11f1e294c850403b9f823e1c5299098803f007c007801104a60054009805100630d049fc401f80a200440078253002a004c2258203173a0a743638cd50e06441c01b8043011e0a0c02388910ffe0154991829307be0c140a781650e9a1d2c4d2801d0dce031a008c0510036003c11b80150022001c00f8e5f1d5612b431787070fde094c2e88eac803f08dc0288011001e005411287090e0e1b7c3a0801f1b9a39147308253000e3a9c0b087d902523a5c16b82a5054e1ae472a401f80a2004400782250e0a4544148829d053e0a0c0188253000e00fc01d801f0aa6015401081af02721d243768127030203fc9fa897e807f00ec2aa801e8063004400a8e2f001e089438387ef1c8220dc1298e46803f019c4838ea8802301440f0800f046e00dc00881c70e121b7c00f801b1e2201d486687d9213a058404c809b017201bc85c8315052629cc077401f801e006c008805100ea00dc0e387070fde00c4256870522a2005405d825308ae3e34622801e806300547868ec7106e)) (q (ReplayFast.packedGroup 3 0x3a4474585e725ad000e0018655002207a400a84470015000e00881e9000200540058005019e1c04384911b0eb6000c0628383071e4bac74780691c69000e00280cf0e121d6c00092eb1d1e38d40018e8c800b00440f4800f07c60054013800b0636138402e800103be011400280f50c1201cc07683928017002c67780cf0e121d6c9758011000201cc7458e87061a3a32005c01107c61824007800b0752005401382e705d20074008800100e6003c076802880170c6c1b0805b00ad000e41f80028003004400a8001001602540de400b8002082c00881e90002005432a84470002002c25d83e30162006401b81c70e06) (ReplayFast.packedGroup 2 0x41058002800300440048223000a138402e80030002003c10381df000e028c06e8230800b002400680050022000403993b703924bb43818e8d1d163a1c88381428013005c001400580220024001c003003633bc008800100e6005400692ed1cb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27802 : (runProg 6 (evenMask 217) (s27802,get4 s27802 0) p27802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6329 := (m.poolC false [20, 43] [30] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h38 h68 h74 h82 h84 h86 h88 h102 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s27802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3849,(R Z7668 u108 108),(R u1 Z3 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4979,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2238 u108 108),(R (R Z5786 u36 36) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3110,(R Z6682 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4155 u38 38) u102 102),Z7752,(R u65 Z227 65)⟩,⟨Z1393,Z5115,Z1393,Z1393⟩,⟨(R u113 Z2525 113),(R (R Z6012 u68 68) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),(R Z6836 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4548 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1627 u24 24),(R (R Z5507 u87 87) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u84 Z2693 84),Z6342,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3488,Z7020,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z735 15),(R Z4834 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1923,(R Z5650 u120 120),Z1923,Z1923⟩,⟨Z2961,Z6579,Z2961,Z2961⟩,⟨Z3690,(R Z7469 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,Z7691,(R u65 Z25 65)⟩,⟨Z1254,(R (R Z5009 u96 96) u120 120),Z1254,Z1254⟩,⟨Z2312,(R (R Z5810 u38 38) u102 102),Z2312,Z2312⟩,⟨(R u127 Z3152 127),Z6706,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4378 u26 26) u96 96),Z7817,(R u86 Z290 86)⟩,⟨(R u84 Z1440 84),(R (R (R Z5148 u36 36) u38 38) u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2542 49),Z6063,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3268 63),(R Z6867 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z582,Z4636,Z582,Z582⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5531 u26 26),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),Z6454,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,Z7332,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4868 u38 38) u72 72) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2025,Z5707,Z2025,Z2025⟩,⟨Z3004,Z6608,Z3004,Z3004⟩,⟨Z3726,Z7585,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4026 u72 72),Z7710,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1285,Z5031,Z1285,Z1285⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5832 u120 120),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3190,(R (R Z6727 u68 68) u110 110),Z3190,Z3190⟩⟩,⟨⟨(R Z378 u24 24),Z4422,(R Z7837 u110 110),(R Z378 u24 24)⟩,⟨Z1495,Z5183,Z1495,Z1495⟩,⟨(R Z2593 u82 82),Z6250,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3322,Z6961,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z631 15),(R Z4722 u120 120),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1799,(R (R (R Z5554 u26 26) u38 38) u102 102),Z1799,Z1799⟩,⟨(R u63 Z2811 63),(R Z6518 u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3602,Z7361,Z3602,Z3602⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4906 u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z5731 u96 96),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3045 127),(R Z6633 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3760,(R Z7625 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4088 u38 38) u102 102),(R Z7729 u110 110),Z146⟩,⟨Z1350,(R (R Z5088 u26 26) u87 87),Z1350,Z1350⟩,⟨Z2466,(R Z5935 u108 108),Z2466,Z2466⟩,⟨(R Z3226 u110 110),(R Z6816 u68 68),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R (R Z4478 u38 38) u102 102),(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨(R u86 Z1534 86),(R (R (R (R Z5455 u38 38) u87 87) u96 96) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2636 113),Z6292,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3380,Z6991,Z3380,Z3380⟩⟩,⟨⟨Z691,(R (R (R Z4759 u38 38) u72 72) u102 102),Z691,Z691⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R (R Z5599 u38 38) u96 96) u102 102),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2885 u24 24),(R Z6550 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3644,Z7413,Z3644,Z3644⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z4960 u87 87),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u106 (R u74 Z2172 74) 106),(R (R (R Z5759 u36 36) u38 38) u102 102),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨Z3084,(R Z6660 u110 110),Z3084,Z3084⟩,⟨Z3800,Z7642,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3861,Z7672,(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4987,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2249,(R (R Z5792 u38 38) u102 102),Z2249,Z2249⟩,⟨(R Z3121 u108 108),(R Z6687 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z238 65),Z4176,(R Z7765 u110 110),(R u65 Z238 65)⟩,⟨Z1404,(R Z5128 u36 36),Z1404,Z1404⟩,⟨(R u113 Z2529 113),(R Z6018 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3255 127),(R Z6840 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4580 u36 36) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1631 u24 24),(R (R Z5511 u26 26) u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2705 49),Z6407,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3495,(R Z7029 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4849 u36 36) u72 72) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1990,(R Z5659 u96 96),Z1990,Z1990⟩,⟨(R Z2987 u26 26),(R Z6587 u110 110),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3696,(R Z7483 u110 110),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3895 u72 72),Z7695,(R u65 Z29 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z5015 u36 36),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2339,(R (R (R Z5814 u38 38) u102 102) u120 120),Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z6711,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4386 u26 26) u38 38) u102 102),Z7822,(R u15 Z314 15)⟩,⟨Z1454,(R Z5156 u36 36),Z1454,Z1454⟩,⟨(R u49 Z2546 49),(R Z6081 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),(R (R Z6880 u68 68) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z587 u10 10),(R Z4682 u120 120),(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u106 Z1753 106),(R (R Z5538 u26 26) u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2753,(R Z6474 u108 108),Z2753,Z2753⟩,⟨Z3555,Z7341,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R (R Z4873 u38 38) u72 72) u102 102) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2030,(R (R Z5715 u36 36) u96 96),Z2030,Z2030⟩,⟨(R u106 Z3008 106),(R Z6612 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3732,Z7594,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4042 u72 72),(R Z7714 u110 110),(R u1 Z89 1)⟩,⟨(R u74 Z1317 74),Z5042,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5854 u120 120),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3197,(R Z6768 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z424 1),(R Z4432 u36 36),(R Z7846 u108 108),(R u1 Z424 1)⟩,⟨Z1500,Z5192,Z1500,Z1500⟩,⟨(R u49 Z2597 49),Z6256,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,Z6970,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4737 u26 26) u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1809,(R (R (R Z5558 u26 26) u38 38) u102 102),Z1809,Z1809⟩,⟨(R u127 Z2846 127),Z6534,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3616,Z7377,Z3616,Z3616⟩⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R Z4910 u96 96),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R Z2104 u42 42),(R Z5741 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3056 127),(R Z6640 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3764,Z7630,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4108,(R Z7736 u108 108),(R (R Z165 u20 20) u36 36)⟩,⟨Z1361,(R (R Z5099 u87 87) u120 120),Z1361,Z1361⟩,⟨Z2479,(R Z5970 u68 68),Z2479,Z2479⟩,⟨(R u63 Z3233 63),(R Z6822 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u74 Z499 74),Z4498,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u86 Z1544 86),(R (R Z5472 u36 36) u87 87),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2658,Z6311,Z2658,Z2658⟩,⟨Z3399,Z6998,Z3399,Z3399⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4811 u72 72) u87 87),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1893 u38 38),(R Z5607 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6555 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3651,(R Z7429 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z4966 u26 26),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2191,(R (R Z5765 u36 36) u120 120),Z2191,Z2191⟩,⟨Z3088,Z6668,Z3088,Z3088⟩,⟨Z3814,(R Z7647 u108 108),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R Z7680 u108 108),(R u1 Z16 1)⟩,⟨Z1142,(R (R Z4993 u38 38) u102 102),Z1142,Z1142⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5802 u38 38) u102 102),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3125 63),(R Z6692 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z249,(R (R Z4332 u36 36) u87 87),Z7781,Z249⟩,⟨(R u84 Z1422 84),Z5136,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2533 113),(R Z6023 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3259 127),(R Z6847 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4602 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5519 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2718 49),Z6423,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3505,Z7034,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4857 u72 72) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2006,(R Z5671 u36 36),Z2006,Z2006⟩,⟨(R (R Z2991 u26 26) u42 42),Z6592,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3703,Z7567,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3978 u72 72),(R Z7700 u108 108),(R u65 Z34 65)⟩,⟨Z1267,(R (R Z5021 u38 38) u102 102),Z1267,Z1267⟩,⟨(R Z2344 u110 110),Z5824,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3175,(R Z6719 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z344 79),(R Z4404 u26 26),(R Z7826 u108 108),(R u79 Z344 79)⟩,⟨Z1464,(R (R Z5161 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6090,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3293 127),Z6921,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u74 Z594 74),Z4696,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1782,(R (R (R (R Z5542 u26 26) u36 36) u38 38) u102 102),Z1782,Z1782⟩,⟨(R (R Z2776 u22 22) u38 38),Z6482,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3572,Z7346,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z765 15),(R Z4881 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2050,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2050,Z2050⟩,⟨Z3013,Z6620,Z3013,Z3013⟩,⟨Z3742,Z7604,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4070,(R Z7718 u108 108),(R u1 Z102 1)⟩,⟨(R u74 Z1326 74),Z5047,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5860 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3201,(R Z6786 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4446,(R Z7851 u110 110),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1516,(R (R (R Z5421 u26 26) u36 36) u87 87),Z1516,Z1516⟩,⟨(R u113 Z2621 113),(R Z6274 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3353,Z6979,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4742 u38 38) u72 72) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1815,(R Z5577 u26 26),Z1815,Z1815⟩,⟨Z2862,Z6539,Z2862,Z2862⟩,⟨Z3620,Z7381,Z3620,Z3620⟩⟩,⟨⟨Z917,Z4915,Z917,Z917⟩,⟨Z2109,(R (R Z5750 u96 96) u120 120),Z2109,Z2109⟩,⟨(R u127 Z3063 127),Z6647,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3771,Z7634,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4116,Z7741,(R u1 Z199 1)⟩,⟨Z1371,(R (R Z5104 u26 26) u96 96),Z1371,Z1371⟩,⟨(R Z2505 u108 108),(R Z5991 u68 68),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3239 63),(R Z6827 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4506,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1553,(R (R (R (R Z5478 u38 38) u87 87) u102 102) u120 120),Z1553,Z1553⟩,⟨(R (R Z2672 u20 20) u36 36),Z6323,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3452,Z7006,Z3452,Z3452⟩⟩,⟨⟨(R Z721 u110 110),(R (R (R Z4815 u26 26) u72 72) u96 96),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1911,(R (R Z5619 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u113 Z2943 113),Z6560,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3666,Z7436,Z3666,Z3666⟩⟩,⟨⟨(R (R Z1044 u17 17) u22 22),(R (R (R Z4970 u26 26) u38 38) u102 102),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2203,(R Z5777 u36 36),Z2203,Z2203⟩,⟨Z3093,(R (R Z6673 u108 108) u110 110),Z3093,Z3093⟩,⟨Z3826,Z7651,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,Z7685,(R u65 Z21 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5003 u38 38) u96 96) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2300,(R (R Z5806 u38 38) u102 102),Z2300,Z2300⟩,⟨(R u63 Z3136 63),(R Z6700 u110 110),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4370 u26 26),(R Z7810 u108 108),(R (R Z271 u22 22) u38 38)⟩,⟨(R u84 Z1429 84),(R Z5142 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2537 113),Z6042,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,(R Z6863 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z562,(R (R Z4616 u38 38) u102 102),Z562,Z562⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5523 u26 26) u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),Z6444,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3525,Z7321,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4864 u36 36) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2015,(R (R Z5679 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u106 Z2997 106),Z6599,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3719,Z7577,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4006 u72 72) u96 96),Z7704,(R u1 Z39 1)⟩,⟨Z1274,(R (R (R Z5026 u38 38) u102 102) u120 120),Z1274,Z1274⟩,⟨Z2352,Z5828,Z2352,Z2352⟩,⟨Z3185,(R Z6723 u68 68),Z3185,Z3185⟩⟩,⟨⟨Z366,(R (R Z4411 u26 26) u120 120),Z7830,Z366⟩,⟨Z1478,Z5166,Z1478,Z1478⟩,⟨(R u113 Z2570 113),Z6098,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3318,Z6930,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z619 15),(R Z4712 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1789 u36 36),(R (R (R Z5548 u26 26) u36 36) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2788 86),Z6494,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3585,Z7351,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z785 79),(R Z4893 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2078 u72 72) u102 102),(R (R (R Z5724 u38 38) u96 96) u102 102),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u63 Z3025 63),Z6626,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3749,Z7615,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4080 u96 96),(R Z7725 u108 108),(R u65 Z128 65)⟩,⟨Z1341,Z5052,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5869 u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3216,(R Z6808 u68 68),Z3216,Z3216⟩⟩,⟨⟨(R u74 Z486 74),Z4462,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5430 u26 26) u87 87),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2632 113),Z6282,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3373,Z6983,Z3373,Z3373⟩⟩,⟨⟨Z671,(R (R Z4748 u72 72) u120 120),Z671,Z671⟩,⟨Z1850,(R (R Z5589 u38 38) u102 102),Z1850,Z1850⟩,⟨(R Z2881 u24 24),Z6544,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3637,(R Z7390 u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u84 Z951 84),Z4919,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u106 Z2115 106),(R (R (R Z5755 u36 36) u38 38) u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3075,(R Z6654 u108 108),Z3075,Z3075⟩,⟨Z3794,(R Z7638 u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4142,Z7748,(R u1 Z213 1)⟩,⟨Z1388,(R Z5110 u26 26),Z1388,Z1388⟩,⟨(R u49 Z2514 49),(R Z6003 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),(R Z6832 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z512,(R Z4530 u96 96),Z512,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5495 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2683 84),(R Z6334 u110 110),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3460,Z7016,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4822 u26 26) u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1918 u102 102),Z5628,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2953 113),Z6566,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3684,(R Z7448 u108 108),Z3684,Z3684⟩⟩,⟨⟨(R u86 Z1058 86),(R Z4975 u26 26),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2214,(R Z5782 u36 36),Z2214,Z2214⟩,⟨Z3097,(R Z6678 u108 108),Z3097,Z3097⟩,⟨Z3832,Z7659,Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R Z7669 u110 110),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4981 u36 36),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2240 u108 108),(R Z5788 u36 36),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3118 u108 108),(R Z6683 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z4168,Z7753,(R u65 Z232 65)⟩,⟨Z1394,(R Z5116 u96 96),Z1394,Z1394⟩,⟨(R u113 Z2526 113),(R (R Z6014 u68 68) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),(R Z6837 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4574 u36 36),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1628 u24 24),(R Z5508 u87 87),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2694 u120 120),Z6344,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3489,Z7021,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z739 15),(R Z4836 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1977,(R (R Z5653 u36 36) u96 96),Z1977,Z1977⟩,⟨Z2965,(R Z6582 u108 108),Z2965,Z2965⟩,⟨Z3691,Z7471,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,(R Z7692 u108 108),(R u65 Z26 65)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z5010 u96 96),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2318,(R (R (R Z5811 u38 38) u102 102) u120 120),Z2318,Z2318⟩,⟨(R u127 Z3153 127),Z6707,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4379 u26 26) u96 96),(R Z7818 u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1443 u96 96),(R Z5152 u36 36),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2543 49),Z6070,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),(R Z6868 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z583,(R Z4638 u120 120),Z583,Z583⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5532 u26 26) u36 36) u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2744 113),Z6455,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,Z7333,Z3542,Z3542⟩⟩,⟨⟨Z758,(R (R (R Z4870 u38 38) u72 72) u102 102),Z758,Z758⟩,⟨Z2027,(R (R (R (R Z5708 u36 36) u38 38) u96 96) u102 102),Z2027,Z2027⟩,⟨(R u106 Z3005 106),(R Z6609 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3727,Z7586,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4034 u72 72),Z7711,(R u65 Z68 65)⟩,⟨Z1286,Z5032,Z1286,Z1286⟩,⟨(R Z2371 u42 42),Z5833,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3194,(R Z6728 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z406,(R Z4426 u96 96),(R (R Z7843 u108 108) u110 110),Z406⟩,⟨Z1496,Z5185,Z1496,Z1496⟩,⟨Z2594,Z6251,Z2594,Z2594⟩,⟨Z3324,Z6964,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z632 15),(R Z4724 u120 120),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1800,(R (R (R Z5555 u26 26) u38 38) u102 102),Z1800,Z1800⟩,⟨(R u63 Z2814 63),(R Z6519 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3613,Z7363,Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4907 u26 26),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2083,(R Z5738 u96 96),Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z6636 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3761,(R Z7626 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z152,Z4098,Z7730,Z152⟩,⟨Z1351,(R (R Z5091 u87 87) u96 96),Z1351,Z1351⟩,⟨Z2467,Z5942,Z2467,Z2467⟩,⟨(R Z3227 u110 110),(R Z6817 u68 68),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u74 Z496 74),Z4482,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u86 Z1535 86),(R (R Z5463 u87 87) u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2645,Z6300,Z2645,Z2645⟩,⟨Z3392,Z6992,Z3392,Z3392⟩⟩,⟨⟨(R Z694 u10 10),(R Z4764 u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5600 u96 96),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2912,(R Z6551 u108 108),Z2912,Z2912⟩,⟨Z3645,Z7422,Z3645,Z3645⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z4962 u87 87),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R (R (R Z5760 u36 36) u38 38) u102 102),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3085,Z6663,Z3085,Z3085⟩,⟨Z3810,Z7643,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R Z7673 u108 108),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4988 u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2252,(R (R (R Z5793 u38 38) u102 102) u120 120),Z2252,Z2252⟩,⟨(R Z3122 u108 108),(R Z6688 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4178 u120 120),Z7766,(R u65 Z239 65)⟩,⟨Z1413,(R (R Z5129 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u113 Z2530 113),(R Z6019 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3256 127),(R (R Z6843 u68 68) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4584 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5512 u26 26) u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),Z6410,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,(R Z7030 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z4850 u38 38) u72 72) u96 96) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2001,(R (R Z5660 u96 96) u120 120),Z2001,Z2001⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6588 u110 110),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3697,Z7486,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3939 u38 38) u102 102),Z7696,(R u65 Z30 65)⟩,⟨Z1262,(R Z5017 u36 36),Z1262,Z1262⟩,⟨Z2340,(R (R (R Z5815 u38 38) u102 102) u120 120),Z2340,Z2340⟩,⟨(R u127 Z3164 127),Z6712,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4387 u26 26) u38 38) u102 102),(R (R Z7823 u108 108) u110 110),(R u15 Z317 15)⟩,⟨Z1455,(R (R Z5157 u38 38) u102 102),Z1455,Z1455⟩,⟨(R u49 Z2547 49),(R Z6082 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3273 63),(R Z6881 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z588 u10 10),Z4686,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u106 Z1758 106),(R (R (R Z5539 u26 26) u96 96) u120 120),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2755,(R Z6475 u108 108),Z2755,Z2755⟩,⟨Z3557,Z7343,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4874 u38 38) u72 72) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2038,(R (R Z5716 u36 36) u96 96),Z2038,Z2038⟩,⟨Z3009,(R Z6615 u110 110),Z3009,Z3009⟩,⟨Z3735,Z7595,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4048 u72 72),Z7715,(R u1 Z90 1)⟩,⟨(R u74 Z1320 74),Z5043,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2401,Z5855,Z2401,Z2401⟩,⟨Z3198,(R Z6772 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4434 u38 38) u102 102),(R Z7848 u108 108),(R u1 Z426 1)⟩,⟨Z1503,(R (R Z5418 u26 26) u87 87),Z1503,Z1503⟩,⟨(R u49 Z2598 49),Z6258,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3341,Z6972,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z648 79),(R Z4738 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1810,(R Z5562 u26 26),Z1810,Z1810⟩,⟨(R u127 Z2849 127),Z6535,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3617,(R Z7378 u108 108),Z3617,Z3617⟩⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z4911 u36 36),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R Z2105 u42 42),(R (R Z5747 u96 96) u120 120),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3057 127),Z6642,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3765,Z7631,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4110 u120 120),Z7738,(R (R Z166 u20 20) u36 36)⟩,⟨Z1364,(R Z5100 u87 87),Z1364,Z1364⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5978 u68 68),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨(R u63 Z3234 63),(R (R Z6824 u68 68) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4500,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨Z1545,(R (R (R Z5475 u38 38) u87 87) u102 102),Z1545,Z1545⟩,⟨(R Z2669 u20 20),Z6312,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3432,Z6999,Z3432,Z3432⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4812 u72 72) u87 87),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R Z1894 u38 38),(R (R (R Z5608 u36 36) u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2927 49),(R Z6556 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3661,Z7431,Z3661,Z3661⟩⟩,⟨⟨Z1023,(R Z4967 u26 26),Z1023,Z1023⟩,⟨Z2193,(R Z5766 u36 36),Z2193,Z2193⟩,⟨Z3089,Z6670,Z3089,Z3089⟩,⟨Z3816,(R Z7648 u110 110),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3873,(R Z7681 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨Z1145,Z5000,Z1145,Z1145⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z5803 u38 38) u102 102),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3126 63),(R Z6696 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z258,(R (R (R Z4334 u38 38) u87 87) u102 102),(R Z7788 u108 108),Z258⟩,⟨Z1423,(R (R Z5138 u36 36) u96 96),Z1423,Z1423⟩,⟨(R u113 Z2534 113),(R Z6026 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),(R Z6849 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4606 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5520 u26 26),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6430 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,Z7035,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4858 u72 72) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2007,(R (R Z5676 u38 38) u102 102),Z2007,Z2007⟩,⟨Z2992,Z6595,Z2992,Z2992⟩,⟨Z3704,Z7568,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3994 u26 26) u72 72),(R Z7701 u110 110),Z35⟩,⟨Z1268,(R (R Z5023 u38 38) u102 102),Z1268,Z1268⟩,⟨(R Z2345 u110 110),(R Z5825 u120 120),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3177,(R Z6720 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4406 u26 26),(R Z7827 u110 110),(R (R Z349 u72 72) u87 87)⟩,⟨Z1465,(R (R (R Z5162 u38 38) u102 102) u120 120),Z1465,Z1465⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6092,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3296 127),Z6922,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4698 u120 120),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1786 u36 36),(R (R Z5543 u26 26) u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6484,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3575,(R Z7348 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z766 15),(R Z4890 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5721 u38 38) u96 96) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3018,Z6622,Z3018,Z3018⟩,⟨Z3745,Z7611,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4072,Z7720,(R u1 Z104 1)⟩,⟨(R u74 Z1330 74),Z5049,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5864,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3208,(R (R Z6789 u68 68) u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4454,Z7852,(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R (R Z5422 u26 26) u38 38) u87 87) u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2622 113),(R Z6276 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3357,Z6980,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z659 79),(R Z4743 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,(R (R Z5581 u26 26) u120 120),Z1817,Z1817⟩,⟨Z2870,Z6540,Z2870,Z2870⟩,⟨Z3632,Z7382,Z3632,Z3632⟩⟩,⟨⟨Z934,Z4916,Z934,Z934⟩,⟨(R u106 Z2110 106),(R (R Z5751 u96 96) u120 120),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3068,Z6650,Z3068,Z3068⟩,⟨Z3773,Z7635,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4134 u26 26),(R Z7743 u108 108),(R u1 Z200 1)⟩,⟨Z1381,(R (R Z5105 u26 26) u36 36),Z1381,Z1381⟩,⟨(R u49 Z2509 49),(R Z5994 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),(R Z6828 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5479 u38 38) u87 87) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6328,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3455,Z7007,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4816 u26 26) u36 36) u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1912,(R (R Z5621 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u113 Z2946 113),Z6562,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3668,Z7441,Z3668,Z3668⟩⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R Z4971 u26 26),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2210,(R Z5778 u36 36),Z2210,Z2210⟩,⟨Z3094,(R (R Z6674 u108 108) u110 110),Z3094,Z3094⟩,⟨Z3829,Z7653,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,Z7687,(R u65 Z22 65)⟩,⟨Z1235,(R Z5004 u96 96),Z1235,Z1235⟩,⟨Z2301,(R (R Z5807 u38 38) u102 102),Z2301,Z2301⟩,⟨(R u63 Z3137 63),Z6702,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4371 u26 26),(R Z7814 u110 110),(R (R Z272 u22 22) u38 38)⟩,⟨Z1430,(R Z5144 u96 96),Z1430,Z1430⟩,⟨(R u113 Z2538 113),Z6054,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),(R (R Z6864 u68 68) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z565,(R (R Z4618 u38 38) u102 102),Z565,Z565⟩,⟨Z1712,(R Z5526 u26 26),Z1712,Z1712⟩,⟨(R u113 Z2733 113),Z6445,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3536,Z7325,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4865 u36 36) u72 72) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2016,Z5686,Z2016,Z2016⟩,⟨Z2998,Z6600,Z2998,Z2998⟩,⟨Z3721,Z7578,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4010 u36 36) u72 72),Z7705,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1277,(R (R Z5027 u38 38) u102 102),Z1277,Z1277⟩,⟨Z2358,(R Z5829 u120 120),Z2358,Z2358⟩,⟨Z3186,(R Z6724 u68 68),Z3186,Z3186⟩⟩,⟨⟨Z368,(R (R Z4412 u26 26) u120 120),Z7831,Z368⟩,⟨Z1479,Z5167,Z1479,Z1479⟩,⟨(R u113 Z2572 113),Z6099,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3319,Z6936,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z621 15),Z4714,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1796,(R (R Z5550 u26 26) u36 36),Z1796,Z1796⟩,⟨(R u86 Z2797 86),Z6495,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3586,Z7352,Z3586,Z3586⟩⟩,⟨⟨(R u79 Z788 79),(R Z4899 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R Z5726 u96 96),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3030 63),Z6627,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3756,Z7617,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4084 u36 36),(R Z7726 u108 108),(R u65 Z129 65)⟩,⟨Z1343,Z5053,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5872 u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3221,(R Z6811 u68 68),Z3221,Z3221⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z4464,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨(R u86 Z1531 86),(R (R Z5443 u87 87) u96 96),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2633 113),Z6286,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3375,Z6985,Z3375,Z3375⟩⟩,⟨⟨Z681,(R Z4749 u72 72),Z681,Z681⟩,⟨Z1856,Z5596,Z1856,Z1856⟩,⟨(R Z2882 u24 24),Z6546,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3639,(R Z7393 u110 110),Z3639,Z3639⟩⟩,⟨⟨(R u84 Z952 84),Z4920,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z2116 106),(R (R (R Z5756 u36 36) u38 38) u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3079,(R Z6655 u108 108),Z3079,Z3079⟩,⟨Z3795,(R Z7639 u110 110),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4146 u96 96),(R Z7749 u108 108),(R u65 Z221 65)⟩,⟨Z1389,(R Z5111 u26 26),Z1389,Z1389⟩,⟨(R u49 Z2515 49),(R Z6007 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),(R Z6833 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4538 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5497 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2687,(R Z6336 u110 110),Z2687,Z2687⟩,⟨Z3464,(R Z7017 u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4827 u72 72) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1919 u102 102),Z5630,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2955 113),Z6567,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3686,Z7450,Z3686,Z3686⟩⟩,⟨⟨(R u86 Z1059 86),(R (R Z4976 u26 26) u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2229,(R (R Z5783 u36 36) u120 120),Z2229,Z2229⟩,⟨Z3099,(R Z6679 u108 108),Z3099,Z3099⟩,⟨Z3842,(R Z7662 u108 108),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,Z7670,(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4982 u38 38) u102 102),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2241,(R (R Z5790 u38 38) u102 102),Z2241,Z2241⟩,⟨Z3119,(R Z6684 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z233 65),Z4172,(R Z7760 u108 108),(R u65 Z233 65)⟩,⟨Z1400,(R (R Z5118 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u113 Z2527 113),(R (R Z6015 u68 68) u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),(R Z6838 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4576 u36 36),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1629,(R Z5509 u26 26),Z1629,Z1629⟩,⟨Z2700,Z6346,Z2700,Z2700⟩,⟨Z3491,(R (R Z7027 u108 108) u110 110),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4838 u72 72) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1978,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1978,Z1978⟩,⟨Z2976,(R Z6583 u108 108),Z2976,Z2976⟩,⟨Z3692,(R (R Z7479 u108 108) u110 110),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,(R Z7693 u110 110),(R u65 Z27 65)⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z5011 u96 96),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2319,(R (R Z5812 u38 38) u102 102),Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z6708,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4382 u26 26) u36 36),(R Z7819 u110 110),(R u15 Z308 15)⟩,⟨Z1447,(R Z5153 u36 36),Z1447,Z1447⟩,⟨(R u49 Z2544 49),Z6074,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3270 63),(R (R Z6870 u68 68) u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z585,Z4678,Z585,Z585⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R (R Z5533 u26 26) u38 38) u96 96) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2745 113),Z6466,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3543,Z7336,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4871 u38 38) u72 72) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2028,(R (R Z5711 u36 36) u96 96),Z2028,Z2028⟩,⟨Z3006,(R Z6610 u108 108),Z3006,Z3006⟩,⟨Z3729,Z7587,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4036 u72 72),Z7712,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1287,(R Z5033 u120 120),Z1287,Z1287⟩,⟨(R Z2372 u38 38),(R Z5835 u120 120),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3195,(R Z6729 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z420 1),(R Z4428 u96 96),(R (R Z7844 u108 108) u110 110),(R u1 Z420 1)⟩,⟨Z1497,Z5189,Z1497,Z1497⟩,⟨(R u49 Z2595 49),Z6254,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3325,(R Z6966 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),(R Z4728 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1801,(R (R (R (R Z5556 u26 26) u38 38) u102 102) u120 120),Z1801,Z1801⟩,⟨(R u63 Z2815 63),Z6524,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3614,(R Z7365 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4908,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2095,(R Z5739 u96 96),Z2095,Z2095⟩,⟨(R u127 Z3050 127),(R Z6638 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3762,(R Z7627 u110 110),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4100,Z7731,(R Z162 u20 20)⟩,⟨Z1355,(R (R (R Z5093 u38 38) u87 87) u102 102),Z1355,Z1355⟩,⟨Z2477,(R Z5954 u68 68),Z2477,Z2477⟩,⟨(R Z3228 u110 110),(R Z6818 u68 68),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u74 Z497 74),Z4490,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1536,(R (R (R (R Z5464 u36 36) u38 38) u87 87) u102 102),Z1536,Z1536⟩,⟨Z2647,Z6307,Z2647,Z2647⟩,⟨Z3395,Z6994,Z3395,Z3395⟩⟩,⟨⟨Z695,(R Z4766 u72 72),Z695,Z695⟩,⟨Z1871,(R Z5604 u96 96),Z1871,Z1871⟩,⟨(R u49 Z2917 49),(R Z6552 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3647,Z7423,Z3647,Z3647⟩⟩,⟨⟨(R u84 Z1005 84),(R Z4964 u87 87),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z5763 u36 36),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3086,Z6664,Z3086,Z3086⟩,⟨Z3811,Z7645,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R (R Z7678 u108 108) u110 110),(R u1 Z11 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4991 u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2261,(R (R Z5794 u38 38) u102 102),Z2261,Z2261⟩,⟨(R Z3123 u108 108),(R Z6690 u110 110),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z244,(R Z4180 u120 120),Z7767,Z244⟩,⟨(R (R Z1418 u20 20) u26 26),Z5134,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2531 113),(R Z6020 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),(R Z6845 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4588 u36 36),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5517 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),Z6411,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R Z7031 u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4853 u72 72) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2002,(R Z5661 u96 96),Z2002,Z2002⟩,⟨(R (R Z2989 u26 26) u42 42),Z6590,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3699,Z7487,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3963 u120 120),Z7697,(R u65 Z31 65)⟩,⟨Z1264,(R Z5019 u36 36),Z1264,Z1264⟩,⟨(R Z2342 u110 110),(R (R Z5816 u38 38) u102 102),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3165 127),(R Z6715 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4398 u26 26),(R Z7824 u108 108),(R u15 Z320 15)⟩,⟨Z1456,(R (R Z5159 u38 38) u102 102),Z1456,Z1456⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6087 u110 110),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3274 63),(R Z6882 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z589 u10 10),Z4688,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R Z1761 u102 102),(R (R Z5540 u26 26) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2764,(R Z6476 u108 108),Z2764,Z2764⟩,⟨Z3560,Z7344,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4875 u38 38) u72 72) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2039,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2039,Z2039⟩,⟨(R u106 Z3010 106),(R Z6616 u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z3738,Z7596,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4066 u26 26),Z7716,(R u1 Z91 1)⟩,⟨Z1321,(R Z5044 u120 120),Z1321,Z1321⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5856,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3199,(R Z6781 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4436 u38 38) u102 102),(R Z7849 u110 110),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1504,(R (R Z5419 u26 26) u87 87),Z1504,Z1504⟩,⟨(R u49 Z2609 49),Z6266,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3351,Z6975,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4740 u72 72) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1812,(R Z5573 u26 26),Z1812,Z1812⟩,⟨(R (R Z2855 u87 87) u120 120),Z6536,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3618,(R Z7379 u110 110),Z3618,Z3618⟩⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R Z4912 u38 38) u102 102),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨(R Z2107 u42 42),(R Z5748 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3061 127),Z6644,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3767,Z7632,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4112 u120 120),Z7739,(R (R Z167 u20 20) u36 36)⟩,⟨Z1366,(R Z5102 u26 26),Z1366,Z1366⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5982 u68 68),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨(R u63 Z3235 63),(R (R Z6825 u68 68) u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),(R Z4502 u120 120),(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨(R u86 Z1546 86),(R (R (R Z5476 u38 38) u87 87) u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6316,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3434,Z7000,Z3434,Z3434⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4813 u26 26) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R Z1896 u38 38),(R (R Z5614 u36 36) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2932 49),Z6558,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3663,Z7433,Z3663,Z3663⟩⟩,⟨⟨Z1037,(R (R Z4968 u26 26) u96 96),Z1037,Z1037⟩,⟨Z2197,(R Z5774 u36 36),Z2197,Z2197⟩,⟨Z3091,Z6671,Z3091,Z3091⟩,⟨Z3817,Z7649,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R Z7683 u110 110),(R u65 Z19 65)⟩,⟨(R Z1151 u24 24),Z5001,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2267 u36 36),(R (R (R Z5804 u38 38) u102 102) u120 120),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u63 Z3127 63),(R Z6698 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4336 u38 38) u87 87) u102 102),(R Z7793 u110 110),(R Z268 u22 22)⟩,⟨Z1424,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1424,Z1424⟩,⟨(R u113 Z2535 113),(R Z6027 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3261 127),(R (R Z6859 u68 68) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4610 u38 38) u102 102) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5521 u26 26) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6436 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3521,Z7036,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z4859 u36 36) u38 38) u72 72) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2009,(R (R (R Z5677 u38 38) u102 102) u120 120),Z2009,Z2009⟩,⟨(R u106 Z2994 106),Z6596,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3706,Z7571,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3998 u72 72),Z7702,(R u1 Z36 1)⟩,⟨Z1271,(R (R Z5024 u38 38) u102 102),Z1271,Z1271⟩,⟨Z2347,Z5826,Z2347,Z2347⟩,⟨Z3182,(R Z6721 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z354,(R Z4408 u26 26),(R Z7828 u110 110),Z354⟩,⟨Z1470,(R (R Z5163 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u113 Z2568 113),Z6094,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6925,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4708,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R Z1787 u36 36),(R (R Z5545 u26 26) u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6490,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3581,(R Z7349 u110 110),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4891 u72 72) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R (R Z5722 u38 38) u96 96) u102 102) u120 120),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3019 63),Z6623,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3746,Z7612,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4074,(R (R Z7723 u108 108) u110 110),(R u65 Z126 65)⟩,⟨(R u74 Z1333 74),Z5050,(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5865,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3210,(R Z6791 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z449 65),(R Z4458 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5425 u26 26) u87 87),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2623 113),(R Z6278 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3359,Z6981,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z660 79),(R Z4745 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1845,(R Z5583 u26 26),Z1845,Z1845⟩,⟨Z2871,Z6541,Z2871,Z2871⟩,⟨Z3633,(R (R Z7388 u108 108) u110 110),Z3633,Z3633⟩⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z4917,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u106 Z2112 106),(R Z5752 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3071,Z6651,Z3071,Z3071⟩,⟨Z3774,Z7636,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4135 u26 26),Z7745,(R u1 Z201 1)⟩,⟨Z1382,(R (R (R Z5106 u26 26) u38 38) u102 102),Z1382,Z1382⟩,⟨(R u49 Z2510 49),(R Z5998 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3242 63),(R Z6829 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5480 u38 38) u87 87) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2681,(R Z6329 u108 108),Z2681,Z2681⟩,⟨Z3456,Z7008,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R (R Z4817 u26 26) u38 38) u72 72) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1913,(R (R Z5623 u38 38) u102 102),Z1913,Z1913⟩,⟨(R u113 Z2947 113),Z6563,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3670,Z7445,Z3670,Z3670⟩⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z4973 u26 26),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2211,(R Z5779 u36 36),Z2211,Z2211⟩,⟨Z3095,(R (R Z6675 u108 108) u110 110),Z3095,Z3095⟩,⟨Z3830,(R Z7655 u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,Z7688,(R u65 Z23 65)⟩,⟨Z1247,(R Z5006 u96 96),Z1247,Z1247⟩,⟨Z2303,(R (R (R Z5808 u38 38) u102 102) u120 120),Z2303,Z2303⟩,⟨(R u63 Z3140 63),Z6703,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4374 u26 26),Z7815,(R (R Z273 u22 22) u38 38)⟩,⟨(R u84 Z1434 84),(R (R Z5145 u96 96) u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2540 113),Z6059,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3266 63),(R (R Z6865 u68 68) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z573,Z4626,Z573,Z573⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5528 u26 26),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2738 113),Z6447,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3538,Z7330,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4866 u36 36) u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2019,Z5704,Z2019,Z2019⟩,⟨(R u106 Z3001 106),Z6604,(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z3722,Z7579,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4014 u38 38) u72 72) u102 102),(R Z7707 u108 108),(R u1 Z42 1)⟩,⟨Z1282,(R (R Z5028 u38 38) u102 102),Z1282,Z1282⟩,⟨Z2364,Z5830,Z2364,Z2364⟩,⟨Z3187,(R Z6725 u68 68),Z3187,Z3187⟩⟩,⟨⟨(R Z374 u24 24),(R Z4418 u26 26),Z7832,(R Z374 u24 24)⟩,⟨Z1490,Z5178,Z1490,Z1490⟩,⟨(R u113 Z2573 113),Z6242,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,(R Z6941 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z622 15),Z4716,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1797,(R (R (R Z5551 u26 26) u38 38) u102 102),Z1797,Z1797⟩,⟨(R (R Z2800 u102 102) u120 120),Z6507,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3589,Z7355,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4901 u72 72) u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R Z5727 u96 96),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3036 63),Z6628,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3758,Z7622,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4086 u38 38) u102 102),(R Z7727 u110 110),(R u65 Z130 65)⟩,⟨Z1344,(R Z5054 u120 120),Z1344,Z1344⟩,⟨Z2454,Z5914,Z2454,Z2454⟩,⟨(R Z3224 u110 110),(R (R Z6814 u68 68) u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4470 u96 96),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1532,(R (R Z5444 u36 36) u87 87),Z1532,Z1532⟩,⟨(R u113 Z2634 113),Z6288,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3376,(R Z6987 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z685,(R Z4756 u72 72),Z685,Z685⟩,⟨(R (R Z1866 u68 68) u108 108),Z5597,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2883 u24 24),Z6547,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3641,(R Z7394 u110 110),Z3641,Z3641⟩⟩,⟨⟨(R u84 Z953 84),(R (R Z4952 u26 26) u87 87),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2135,(R (R (R Z5757 u36 36) u38 38) u102 102),Z2135,Z2135⟩,⟨Z3080,(R Z6656 u108 108),Z3080,Z3080⟩,⟨Z3797,Z7640,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4152 u36 36),(R Z7750 u110 110),(R u65 Z225 65)⟩,⟨Z1390,(R (R Z5112 u26 26) u120 120),Z1390,Z1390⟩,⟨(R u49 Z2518 49),(R (R Z6010 u68 68) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),(R (R Z6834 u68 68) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4542 u96 96) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5504 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2688 84),Z6338,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3465,(R Z7018 u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4828 u36 36) u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1920 u102 102),(R Z5647 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2956 113),Z6568,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3688,Z7452,Z3688,Z3688⟩⟩,⟨⟨Z1069,(R Z4977 u26 26),Z1069,Z1069⟩,⟨(R Z2236 u108 108),(R Z5784 u36 36),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3101,(R Z6680 u108 108),Z3101,Z3101⟩,⟨Z3847,Z7665,Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,Z7671,(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4983,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2248,(R (R Z5791 u38 38) u102 102),Z2248,Z2248⟩,⟨(R Z3120 u108 108),(R Z6686 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z237 65),Z4174,(R Z7761 u108 108),(R u65 Z237 65)⟩,⟨Z1401,Z5125,Z1401,Z1401⟩,⟨(R u113 Z2528 113),(R (R Z6016 u68 68) u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),(R Z6839 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4578 u36 36) u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1630 u24 24),(R (R Z5510 u26 26) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2701 49),Z6348,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3493,(R Z7028 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4839 u36 36) u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1989,(R Z5655 u96 96),Z1989,Z1989⟩,⟨(R Z2986 u42 42),(R Z6584 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3694,(R Z7481 u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,Z7694,(R u65 Z28 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R (R Z5012 u36 36) u38 38) u102 102),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2338,(R (R Z5813 u38 38) u102 102),Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z6710,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4384 u26 26) u36 36),Z7820,(R u15 Z309 15)⟩,⟨Z1452,(R Z5155 u36 36),Z1452,Z1452⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6079,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3271 63),(R (R Z6879 u68 68) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z586 u10 10),Z4680,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u106 Z1752 106),(R (R Z5536 u26 26) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2750,(R Z6473 u108 108),Z2750,Z2750⟩,⟨Z3553,(R Z7338 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4872 u38 38) u72 72) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2029,(R (R Z5713 u36 36) u96 96),Z2029,Z2029⟩,⟨(R u106 Z3007 106),(R Z6611 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3730,Z7590,Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4038 u72 72) u120 120),(R Z7713 u108 108),Z88⟩,⟨Z1315,Z5034,Z1315,Z1315⟩,⟨(R (R Z2373 u38 38) u42 42),Z5853,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3196,(R Z6730 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z423 1),(R Z4430 u36 36),(R (R Z7845 u108 108) u110 110),(R u1 Z423 1)⟩,⟨Z1499,(R Z5191 u120 120),Z1499,Z1499⟩,⟨(R u49 Z2596 49),Z6255,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3326,Z6968,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z646 79),(R Z4733 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1808,(R (R (R Z5557 u26 26) u38 38) u102 102),Z1808,Z1808⟩,⟨(R u63 Z2826 63),Z6531,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3615,Z7369,Z3615,Z3615⟩⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),Z4909,(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2096,(R (R Z5740 u96 96) u120 120),Z2096,Z2096⟩,⟨(R u127 Z3051 127),(R Z6639 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3763,(R Z7629 u110 110),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4106,Z7732,(R (R Z164 u20 20) u36 36)⟩,⟨Z1356,(R Z5094 u87 87),Z1356,Z1356⟩,⟨Z2478,(R Z5966 u68 68),Z2478,Z2478⟩,⟨(R Z3229 u110 110),(R Z6819 u68 68),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4494,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨(R u86 Z1543 86),(R (R Z5471 u36 36) u87 87),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2652,Z6310,Z2652,Z2652⟩,⟨Z3397,(R Z6996 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u74 Z702 74),(R (R (R (R Z4804 u38 38) u72 72) u87 87) u102 102),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1892 u38 38),(R (R Z5605 u96 96) u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6554 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3649,Z7424,Z3649,Z3649⟩⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z4965 u87 87),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2189,(R Z5764 u36 36),Z2189,Z2189⟩,⟨Z3087,Z6667,Z3087,Z3087⟩,⟨Z3813,Z7646,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R Z7679 u108 108),(R u1 Z12 1)⟩,⟨Z1141,(R Z4992 u36 36),Z1141,Z1141⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z5795 u38 38) u102 102),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3124,(R Z6691 u110 110),Z3124,Z3124⟩⟩,⟨⟨Z247,Z4188,Z7768,Z247⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5135 u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2532 113),(R Z6022 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3258 127),(R Z6846 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4598 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5518 u26 26) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2713 49),Z6412,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3500,(R Z7033 u110 110),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4855 u72 72) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2004,(R (R (R Z5663 u36 36) u38 38) u102 102),Z2004,Z2004⟩,⟨(R (R Z2990 u26 26) u42 42),Z6591,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3701,Z7488,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3974 u72 72),Z7698,(R u65 Z32 65)⟩,⟨Z1265,(R Z5020 u36 36),Z1265,Z1265⟩,⟨(R Z2343 u110 110),Z5823,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3166 127),(R Z6718 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4400 u26 26),(R Z7825 u108 108),(R u79 Z341 79)⟩,⟨Z1457,(R (R Z5160 u38 38) u102 102),Z1457,Z1457⟩,⟨(R u49 Z2549 49),(R Z6088 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),(R Z6883 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z591 u10 10),Z4692,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1765,(R (R Z5541 u26 26) u96 96),Z1765,Z1765⟩,⟨(R Z2775 u22 22),(R Z6479 u110 110),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3561,Z7345,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z764 15),(R Z4877 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2040,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2040,Z2040⟩,⟨(R u106 Z3011 106),Z6618,(R u106 Z3011 106),(R u106 Z3011 106)⟩,⟨Z3739,Z7598,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4068 u26 26),Z7717,(R u1 Z92 1)⟩,⟨(R u74 Z1324 74),Z5046,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5857 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3200,(R Z6782 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4438,(R Z7850 u110 110),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1510,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1510,Z1510⟩,⟨(R u49 Z2610 49),Z6270,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,(R Z6977 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4741 u36 36) u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1814,(R (R Z5574 u26 26) u120 120),Z1814,Z1814⟩,⟨Z2860,Z6538,Z2860,Z2860⟩,⟨Z3619,Z7380,Z3619,Z3619⟩⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z4913,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R Z2108 u42 42),(R Z5749 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3062 127),Z6646,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3769,Z7633,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z194,Z4114,Z7740,Z194⟩,⟨Z1370,(R Z5103 u26 26),Z1370,Z1370⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z5990 u68 68),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 Z3238 63),(R Z6826 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u74 Z502 74),(R Z4504 u120 120),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R Z1549 u96 96),(R (R (R Z5477 u38 38) u87 87) u102 102),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6320,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3437,Z7001,Z3437,Z3437⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4814 u26 26) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1897,(R Z5615 u36 36),Z1897,Z1897⟩,⟨(R u113 Z2940 113),Z6559,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3665,Z7435,Z3665,Z3665⟩⟩,⟨⟨Z1038,(R (R Z4969 u26 26) u36 36),Z1038,Z1038⟩,⟨Z2198,(R Z5775 u36 36),Z2198,Z2198⟩,⟨Z3092,Z6672,Z3092,Z3092⟩,⟨Z3823,Z7650,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R Z7684 u110 110),(R u65 Z20 65)⟩,⟨(R Z1153 u24 24),(R (R Z5002 u36 36) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2295,(R (R Z5805 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R Z6699 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4356 u87 87),(R Z7798 u108 108),(R (R Z270 u22 22) u38 38)⟩,⟨(R u84 Z1428 84),(R Z5140 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2536 113),Z6038,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),(R Z6861 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4611 u38 38) u102 102) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5522 u26 26) u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),Z6440,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3524,Z7297,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4860 u36 36) u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2010,(R (R Z5678 u38 38) u102 102),Z2010,Z2010⟩,⟨Z2995,Z6598,Z2995,Z2995⟩,⟨Z3716,(R Z7573 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4002 u72 72),Z7703,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1273,(R (R Z5025 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2351,Z5827,Z2351,Z2351⟩,⟨Z3183,(R Z6722 u68 68),Z3183,Z3183⟩⟩,⟨⟨Z364,(R (R Z4410 u26 26) u120 120),(R Z7829 u110 110),Z364⟩,⟨Z1471,(R (R Z5164 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u113 Z2569 113),Z6095,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,(R Z6928 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z618,(R Z4710 u120 120),Z618,Z618⟩,⟨(R Z1788 u36 36),(R (R Z5547 u26 26) u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6492,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3582,Z7350,Z3582,Z3582⟩⟩,⟨⟨(R u15 Z768 15),(R Z4892 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2061,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2061,Z2061⟩,⟨(R u63 Z3024 63),Z6624,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3747,(R Z7613 u108 108),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4078 u96 96),(R Z7724 u108 108),(R u65 Z127 65)⟩,⟨(R Z1336 u82 82),(R Z5051 u120 120),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5868,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3214,(R Z6807 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z452 65),(R Z4460 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5427 u26 26) u87 87),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2624 113),(R Z6280 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3372,Z6982,Z3372,Z3372⟩⟩,⟨⟨Z669,(R Z4747 u72 72),Z669,Z669⟩,⟨Z1847,(R Z5587 u96 96),Z1847,Z1847⟩,⟨Z2880,Z6543,Z2880,Z2880⟩,⟨Z3635,(R Z7389 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z4918 u120 120),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u106 Z2113 106),(R (R (R Z5753 u36 36) u38 38) u102 102),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3073,Z6652,Z3073,Z3073⟩,⟨Z3793,Z7637,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4138,Z7747,(R u1 Z211 1)⟩,⟨Z1383,(R Z5109 u26 26),Z1383,Z1383⟩,⟨(R u49 Z2511 49),(R Z6002 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3244 63),(R Z6830 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u74 Z506 74),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5487 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2682 84),(R Z6330 u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3458,(R Z7011 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4820 u26 26) u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1917,(R (R Z5624 u38 38) u102 102),Z1917,Z1917⟩,⟨(R u113 Z2952 113),Z6564,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3680,Z7446,Z3680,Z3680⟩⟩,⟨⟨(R u86 Z1057 86),(R Z4974 u26 26),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2212,(R Z5781 u36 36),Z2212,Z2212⟩,⟨Z3096,(R (R Z6676 u108 108) u110 110),Z3096,Z3096⟩,⟨Z3831,Z7657,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,Z7690,(R u65 Z24 65)⟩,⟨Z1248,(R Z5008 u96 96),Z1248,Z1248⟩,⟨Z2304,(R (R Z5809 u38 38) u102 102),Z2304,Z2304⟩,⟨(R u127 Z3151 127),Z6704,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4375 u26 26),Z7816,(R u86 Z281 86)⟩,⟨(R u84 Z1435 84),(R Z5146 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2541,Z6062,Z2541,Z2541⟩,⟨(R u63 Z3267 63),(R Z6866 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z574,Z4634,Z574,Z574⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5529 u26 26) u120 120),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2739 113),Z6451,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3539,Z7331,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4867 u36 36) u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2024,(R Z5706 u120 120),Z2024,Z2024⟩,⟨(R u106 Z3003 106),Z6607,(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3725,(R Z7583 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4018 u72 72),Z7709,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1283,Z5030,Z1283,Z1283⟩,⟨(R (R Z2369 u38 38) u42 42),Z5831,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3189,(R (R Z6726 u68 68) u108 108),Z3189,Z3189⟩⟩,⟨⟨(R Z377 u24 24),(R Z4420 u26 26),(R (R Z7833 u108 108) u110 110),(R Z377 u24 24)⟩,⟨Z1494,(R Z5180 u120 120),Z1494,Z1494⟩,⟨(R u113 Z2575 113),Z6246,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3321,Z6960,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z630 15),Z4720,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1798,(R (R (R Z5553 u26 26) u38 38) u102 102),Z1798,Z1798⟩,⟨(R u63 Z2808 63),(R Z6514 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3591,Z7360,Z3591,Z3591⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z4903 u72 72),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z5730 u96 96),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u63 Z3037 63),Z6631,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3759,(R (R Z7623 u108 108) u110 110),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4087 u38 38) u102 102),(R Z7728 u110 110),(R Z139 u68 68)⟩,⟨Z1349,Z5056,Z1349,Z1349⟩,⟨Z2465,Z5915,Z2465,Z2465⟩,⟨Z3225,(R Z6815 u68 68),Z3225,Z3225⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R Z4474 u36 36),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1533,(R (R (R Z5445 u38 38) u87 87) u102 102),Z1533,Z1533⟩,⟨(R u113 Z2635 113),Z6290,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3378,Z6989,Z3378,Z3378⟩⟩,⟨⟨Z686,(R (R Z4757 u72 72) u96 96),Z686,Z686⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5598 u36 36) u96 96),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2884 u24 24),Z6548,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3642,Z7397,Z3642,Z3642⟩⟩,⟨⟨(R Z969 u87 87),(R (R (R Z4957 u38 38) u87 87) u102 102),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R (R (R (R Z5758 u36 36) u38 38) u102 102) u120 120),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3082,(R Z6659 u110 110),Z3082,Z3082⟩,⟨Z3799,Z7641,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4154 u38 38) u102 102),Z7751,(R u65 Z226 65)⟩,⟨Z1392,(R Z5114 u26 26),Z1392,Z1392⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z6011 u68 68) u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3250 127),(R (R Z6835 u68 68) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4546 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1619,(R Z5505 u87 87),Z1619,Z1619⟩,⟨(R u84 Z2689 84),Z6340,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3467,Z7019,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4829 u38 38) u72 72) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1922 u102 102),Z5648,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2958 113),Z6572,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3689,Z7465,Z3689,Z3689⟩⟩,⟨⟨(R Z1075 u87 87),(R Z4978 u26 26),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2237 u108 108),(R Z5785 u36 36),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3108,(R Z6681 u108 108),Z3108,Z3108⟩,⟨Z3848,Z7667,Z3848,Z3848⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27802 ok27802)
