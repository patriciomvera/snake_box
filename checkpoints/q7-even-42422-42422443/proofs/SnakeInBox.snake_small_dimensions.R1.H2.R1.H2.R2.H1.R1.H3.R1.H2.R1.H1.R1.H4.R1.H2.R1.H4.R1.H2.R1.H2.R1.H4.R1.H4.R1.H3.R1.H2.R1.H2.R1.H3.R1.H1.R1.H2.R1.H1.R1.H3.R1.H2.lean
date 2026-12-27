import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s29680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 8707746001783609655338) (lf 57349)) (node (lf 100617059377319) (lf 102264782405656) (lf 100617059377319) (lf 100617059377319)) (node (lf 1810635) (lf 119860592590926) (lf 1810635) (lf 1810635)) (node (lf 17181843692) (lf 1062957271447494724) (lf 17181843692) (lf 17181843692))) (node (node (lf 11476787339) (lf 79169333854224) (lf 1099008059235991632) (lf 11476787339)) (node (lf 131403384971407) (lf 119857237147676) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134423) (lf 9150548944137946316878) (lf 14430134423) (lf 14430134423)) (node (lf 8389615707) (lf 134153237332072) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 981890282822516800) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 9150404808059149271080) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843297) (lf 129749620613128) (lf 1843297) (lf 1843297)) (node (lf 9445859000902036996286) (lf 9002758786880050085908) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 119856431841296) (lf 221207) (lf 221207)) (node (lf 1581247) (lf 123151745450028) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044900) (lf 105014501179430) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 7231970443788607258660) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3473761) (lf 7748515317645549535288) (lf 1335435)) (node (lf 57727112241189) (lf 8855301930079440338968) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998051014) (lf 131956428636256) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056519836713138) (lf 1062958370959122502) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301723143) (lf 1080953531236483100) (lf 5301723143) (lf 5301723143)) (node (lf 4362444841) (lf 8043708243428550230044) (lf 4362444841) (lf 4362444841)) (node (lf 51133398278171) (lf 1135030259721961556) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329366109) (lf 1062939679260966920) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759285257) (lf 83572547584016) (lf 31337759285257) (lf 31337759285257)) (node (lf 136902151184553) (lf 9150666016837537234984) (lf 136902151184553) (lf 136902151184553)) (node (lf 106994141370981130044981282) (lf 122605479264276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 8707691946493453205524) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564823) (lf 963849490866536464) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 100067235512366) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 122606955855914) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 909817290051633188) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3195245) (lf 8707746011679214305340) (lf 13221666949)) (node (lf 57728185999369) (lf 8855446045267516456984) (lf 57728185999369) (lf 57728185999369)) (node (lf 63228026200147) (lf 9150666024534118629430) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147447) (lf 1098989367538212938) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 105564055535660) (lf 5435957257) (lf 5435957257)) (node (lf 11289920815357025861650) (lf 864783491727196200) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555817045) (lf 9298276037806919712880) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224653501) (lf 103359462211592) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6107144219) (lf 8043537100045640073232) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 15033172012) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047258181) (lf 846766894127480868) (lf 7047258181) (lf 7047258181)) (node (lf 3260681) (lf 990873288056635412) (lf 3260681) (lf 3260681))) (node (node (lf 10805813393) (lf 6420169582758764707864) (lf 10805813393) (lf 10805813393)) (node (lf 47834057990151) (lf 9150449847353957941294) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980484325) (lf 1004413779926663224) (lf 16980484325) (lf 16980484325)) (node (lf 3195205) (lf 6936804525309719674918) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541666230281) (lf 3539321) (lf 990899676335702084) (lf 22541666230281)) (node (lf 3020251173) (lf 1080949679992438812) (lf 3020251173) (lf 3020251173)) (node (lf 64327135158341) (lf 8855401031261475225664) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515496) (lf 134155384815696) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7748434236364146507923) (lf 13825761358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 9297942731852075089960) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 108864469516296) (lf 14832853149) (lf 14832853149)) (node (lf 974943) (lf 129749620686856) (lf 974943) (lf 974943))) (node (node (lf 10478164982626875818004) (lf 1116971880478507024) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 35738221912093) (lf 1080966172666970156) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449944167) (lf 1004423674189283364) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 6789167521225479897124) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 819738698689380376) (lf 1466531) (lf 1466531)) (node (lf 58829979607051) (lf 136351656640566) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040714415) (lf 891820484734795844) (lf 16040714415) (lf 16040714415)) (node (lf 3359055) (lf 1098969576328790054) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 548869) (lf 3359067) (lf 1062942977796407338) (lf 548869)) (node (lf 127005875314855) (lf 117657945423896) (lf 127005875314855) (lf 127005875314855)) (node (lf 1941701) (lf 14362001492) (lf 1941701) (lf 1941701)) (node (lf 7852679219) (lf 909835989198389318) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187979) (lf 9664225296) (lf 1098993765584797778) (lf 1187979)) (node (lf 1071961176664260750) (lf 138548935098396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 9298140911126400680014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255266875) (lf 1099008066416705644) (lf 8255266875) (lf 8255266875))) (node (node (lf 10268893331) (lf 1135012670153392192) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023593) (lf 8043645199630836695080) (lf 66524816023593) (lf 66524816023593)) (node (lf 12987084341976450695200) (lf 134155384815624) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 765693307493105684) (lf 8658067553) (lf 8658067553))) (node (node (lf 778263) (lf 138548129792016) (lf 778263) (lf 778263)) (node (lf 1581121) (lf 1008923970718318636) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860028456) (lf 105014501376038) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3506479) (lf 7748479277853414228004) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 1062950674377605176) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 7896134288639582126104) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092016033906830) (lf 138554572243056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 111063492853834) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745239183) (lf 107213658357800) (lf 11745239183) (lf 11745239183)) (node (lf 7583834157) (lf 8043744272225569259548) (lf 7583834157) (lf 7583834157)) (node (lf 50033349713947) (lf 8855419057754612645974) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658419804) (lf 91266444738568) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428900450345598984) (lf 6198808649475800924176) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1116998273120780456) (lf 95663149137964) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1876163) (lf 81370840555540) (lf 1876163) (lf 1876163)) (node (lf 17248821441) (lf 7453331363877431509012) (lf 17248821441) (lf 17248821441))) (node (node (lf 8191210140627507527822) (lf 1134986279256752144) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 119858445107246) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 1004411580500721714) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 90166933454884) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543577607) (lf 3457393) (lf 8117459208518689669180) (lf 1543577607)) (node (lf 101166412513444) (lf 6420223628153316507676) (lf 101166412513444) (lf 101166412513444)) (node (lf 102158438002440724053245970) (lf 9150449853951027707962) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 122609640030288) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 117660831105068) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 981877083783659560) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398294557) (lf 105013292728328) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 945863679390810120) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361547) (lf 9297915697060171284496) (lf 10537361547) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 864791188308672556) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693605) (lf 1004410480049553444) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 8117513229723985657876) (lf 3277077) (lf 3277077))) (node (node (lf 12953329817) (lf 8855139800492854706200) (lf 12953329817) (lf 12953329817)) (node (lf 12027736546106338197510) (lf 1080959575597416494) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211047) (lf 1004423675531460664) (lf 7584211047) (lf 7584211047)) (node (lf 3342661) (lf 7305757421183091310630) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740061028098951421958) (lf 3416479) (lf 8117513256112264724548) (lf 9740061028098951421958)) (node (lf 59926403964965) (lf 6715398554930970476572) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995510293) (lf 9298167925027583557696) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710125199416) (lf 122609640210514) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 46731190542357) (lf 14630469667) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 113260972589096) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218653) (lf 111057050353672) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105583) (lf 6936714443421567451156) (lf 2105583) (lf 2105583))) (node (node (lf 10478164998020239958036) (lf 7084333429808762830864) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 106115557187741) (lf 963875879145439276) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449927751) (lf 1062972118612672548) (lf 7449927751) (lf 7449927751)) (node (lf 3522847) (lf 765702101975515172) (lf 3522847) (lf 3522847))) (node (node (lf 10773348921001831055364) (lf 83568521216024) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175328519691862294538) (lf 117660227125306) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722695761) (lf 1004413780731969604) (lf 62129722695761) (lf 62129722695761)) (node (lf 3211601) (lf 6936804527508742930474) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 1062947375842721842) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 136349643374616) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535523139655) (lf 16643981396) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 108858027147334) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286289) (lf 1080943082922598416) (lf 1286289) (lf 1286289)) (node (lf 3154485265) (lf 9150422815860589019164) (lf 3154485265) (lf 3154485265)) (node (lf 1761433) (lf 9298239990318203011150) (lf 1761433) (lf 1761433)) (node (lf 16980599003) (lf 846758097832804360) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 123156241842260) (lf 14429642899) (lf 14429642899)) (node (lf 11511308765289750265880) (lf 9298023796645367906344) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 843877) (lf 1004396185324437524) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 6936804515414115024916) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 8043645186436697161744) (lf 1319055) (lf 1319055)) (node (lf 141300197728441) (lf 1117012562409111596) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315742763) (lf 1099000915765919782) (lf 7315742763) (lf 7315742763)) (node (lf 3309873) (lf 9002857874867945439268) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 1098979471933636664) (lf 4630585349)) (node (lf 2751766537) (lf 1080947480969510936) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192721) (lf 864791189650931766) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028069) (lf 990902975072010314) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892968591) (lf 95668450738220) (lf 13892968591) (lf 13892968591)) (node (lf 7583637521) (lf 9298140883638609985564) (lf 7583637521) (lf 7583637521)) (node (lf 104576584825608357357895706) (lf 9150593984532266614870) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 1062942977795899400) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10805780629) (lf 7084252365015470014480) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 1135002771930857516) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 1098959680724000788) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 846758100785922068) (lf 3195139) (lf 3195139))) (node (node (lf 4362346525) (lf 8855419019271705673744) (lf 4362346525) (lf 4362346525)) (node (lf 1459212463387459588) (lf 138550143057966) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13429734148749317144620) (lf 122607492530226) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3350935) (lf 8707809048879858073636) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3309941) (lf 8707773033276978577468) (lf 4764852231)) (node (lf 90068884532266470469812234) (lf 9297915703657241051164) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089990970954113218) (lf 9150512907644345892928) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781943) (lf 12818645072) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 138549404860460) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376418857106) (lf 1134999473395957800) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057693) (lf 122606686879752) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 1098986069003108360) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111123) (lf 837748699420786704) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 981884780365135916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 909832139095752740) (lf 16443613413) (lf 16443613413)) (node (lf 3408153) (lf 1098959680724336660) (lf 3408153) (lf 3408153))) (node (node (lf 15101075617) (lf 92369177608216) (lf 15101075617) (lf 15101075617)) (node (lf 14430036103) (lf 8855446057362144362542) (lf 14430036103) (lf 14430036103)) (node (lf 16175194347) (lf 891816085010505788) (lf 16175194347) (lf 16175194347)) (node (lf 3260743) (lf 8117414160427787976742) (lf 3260743) (lf 3260743)))) (node (node (node (lf 5033287691) (lf 3359103) (lf 9003002007648207601732) (lf 5033287691)) (node (lf 7315365933) (lf 8264925057125391384604) (lf 7315365933) (lf 7315365933)) (node (lf 1761367) (lf 963883575726997582) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 120953259155548) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182981046450943836164) (lf 16107724912) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 123156577386536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 14965932040) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 8117306064141126238228) (lf 2056431) (lf 2056431))) (node (node (lf 12684894365) (lf 9150368766067990708240) (lf 12684894365) (lf 12684894365)) (node (lf 105565801365660) (lf 1116998268757737516) (lf 105565801365660) (lf 105565801365660)) (node (lf 16577781959) (lf 860288695038050342) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 8707628904894762926116) (lf 3260709) (lf 3260709))) (node (node (lf 1026913085091496068) (lf 1080947480969183256) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772377291) (lf 117660629778496) (lf 15772377291) (lf 15772377291)) (node (lf 7584194641) (lf 945863680263340100) (lf 7584194641) (lf 7584194641)) (node (lf 3342673) (lf 7231970447087142141994) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8117414170323392626744) (lf 1335429)) (node (lf 1384489) (lf 9150404799263056248856) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 136353804124246) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 1004423676470984774) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 783715955829489692) (lf 3154255887) (lf 3154255887)) (node (lf 7583686697) (lf 8265006121918684200988) (lf 7583686697) (lf 7583686697)) (node (lf 2039961) (lf 1008926169741606996) (lf 2039961) (lf 2039961)) (node (lf 16846250203) (lf 828752495148040200) (lf 16846250203) (lf 16846250203))) (node (node (lf 7896026202252887867526) (lf 1117015863829921888) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107875993) (lf 8265105207707556298792) (lf 101717107875993) (lf 101717107875993)) (node (lf 843843) (lf 1004411578487455764) (lf 843843) (lf 843843)) (node (lf 17249050873) (lf 828743700665794580) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 9298023783451228373008) (lf 1269903) (lf 1269903)) (node (lf 1153027620231151776) (lf 1135030259721961516) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040960235) (lf 1004410480452206634) (lf 16040960235) (lf 16040960235)) (node (lf 3227955) (lf 882795693897973796) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1220741) (lf 3228009) (lf 882808886426894396) (lf 1220741)) (node (lf 57727112224777) (lf 8855401009271242670104) (lf 57727112224777) (lf 57727112224777)) (node (lf 1513271053890756624) (lf 927841584434233398) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 136355885498596) (lf 122609103339594) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 44531361898505) (lf 548908) (lf 44531361898505) (lf 44531361898505)) (node (lf 11216124835161132302352) (lf 9298239962830412316700) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 9224371956933029675162) (lf 9298167939321234718810) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 101162049536008) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269787) (lf 6420223621556246741008) (lf 1269787) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 13825065004) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8929278100447367282850) (lf 1004393987374891044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 8117450179329202356244) (lf 3326211) (lf 3326211))) (node (node (lf 6509830169) (lf 9298167898639304491024) (lf 6509830169) (lf 6509830169)) (node (lf 1876165) (lf 864786791604420654) (lf 1876165) (lf 1876165)) (node (lf 16980484331) (lf 1062972119552196658) (lf 16980484331) (lf 16980484331)) (node (lf 3506497) (lf 1062939679261524004) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 1098981670956695612) (lf 11208417415)) (node (lf 1053944579064422562) (lf 927827290380140572) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206034056095482002) (lf 1116998268757901376) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393833) (lf 129749620613200) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013723795) (lf 12215148598) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 783718699776720936) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305051) (lf 122607894986760) (lf 15101305051) (lf 15101305051)) (node (lf 1056891) (lf 134148203872264) (lf 1056891) (lf 1056891))) (node (node (lf 1286173) (lf 963849490866208784) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 1135007169977434156) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547813) (lf 90166329475108) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 747687703466000420) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 8855193843688383250456) (lf 417827) (lf 417827)) (node (lf 1622212) (lf 105565330604086) (lf 1622212) (lf 1622212)) (node (lf 16040943823) (lf 122608163815484) (lf 16040943823) (lf 16040943823)) (node (lf 3195211) (lf 8707745999584586399782) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1171595) (lf 3506559) (lf 990907372917112912) (lf 1171595)) (node (lf 61026049810471) (lf 102265050841116) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 1135020364117213262) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315284664) (lf 1099000919389798492) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85772108734610) (lf 16913031292) (lf 85772108734610) (lf 85772108734610)) (node (lf 1515577) (lf 7084369471799921393704) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 12818645000) (lf 1843423) (lf 1843423)) (node (lf 2023647) (lf 6936723450620822208532) (lf 2023647) (lf 2023647))) (node (node (lf 14832607389) (lf 105562780467216) (lf 14832607389) (lf 14832607389)) (node (lf 532543) (lf 981897974504865836) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 1004410480183771174) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211559) (lf 7231952429390097743908) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 7084333434206809341976) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832722117) (lf 136352327729216) (lf 14832722117) (lf 14832722117)) (node (lf 140753663541484) (lf 107764958167108) (lf 140753663541484) (lf 140753663541484)) (node (lf 3293523) (lf 8117414162626811232298) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 90117) (lf 3408215) (lf 9002893906963499352106) (lf 90117)) (node (lf 96218610196615) (lf 105563317338136) (lf 96218610196615) (lf 96218610196615)) (node (lf 1941707) (lf 123159127523406) (lf 1941707) (lf 1941707)) (node (lf 1990771) (lf 1062972120760156228) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 107212047745040) (lf 990907373722501202) (lf 11476885643)) (node (lf 131403384938639) (lf 123155772080156) (lf 131403384938639) (lf 131403384938639)) (node (lf 16577650887) (lf 9298122896727891165262) (lf 16577650887) (lf 16577650887)) (node (lf 8389615675) (lf 134148204068959) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 1008911880586788928) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136297) (lf 7600923341861002149928) (lf 66524279136297) (lf 66524279136297)) (node (lf 70925010313297) (lf 129757338238984) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105473) (lf 6567806583544469602324) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 123154966773776) (lf 221199) (lf 221199)) (node (lf 1564859) (lf 131948912214060) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040680) (lf 122606687223846) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244331) (lf 7305757420083579682852) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3490145) (lf 8707746009480191049784) (lf 1597579)) (node (lf 3825541159) (lf 9150449835259330035736) (lf 3825541159) (lf 3825541159)) (node (lf 999912930287337614) (lf 136354475212896) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 1062972120894373958) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 92361929850915) (lf 5301985295) (lf 5301985295)) (node (lf 3020234769) (lf 8265069172313467502620) (lf 3020234769) (lf 3020234769)) (node (lf 67626206978123) (lf 1117024657037197396) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366077) (lf 1098968476816801800) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84626873552489231146975240) (lf 7084234350616960499728) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136902151184537) (lf 9298239969427482083368) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892581) (lf 1004418175557320724) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 9002839851673342902292) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826967) (lf 981863889644453904) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 105564793733166) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 1062954526829281322) (lf 16846250187) (lf 16846250187)) (node (lf 3506487) (lf 8707773020082839044132) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221798021) (lf 3244397) (lf 9002893916859104002108) (lf 13221798021)) (node (lf 101716168335525) (lf 9298167903037351002136) (lf 101716168335525) (lf 101716168335525)) (node (lf 63228026216531) (lf 9298239977124063477814) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 1099000918181838922) (lf 7986667575) (lf 7986667575))) (node (node (lf 10738606222) (lf 107215269134380) (lf 10738606222) (lf 10738606222)) (node (lf 102816619585683) (lf 927833887449907240) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057755) (lf 122606687084582) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224522429) (lf 103361072824328) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107127819) (lf 8264898028930557345808) (lf 6107127819) (lf 6107127819)) (node (lf 138001394393259) (lf 16107044908) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258149) (lf 1004406082002976804) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 81370840432660) (lf 3293449) (lf 3293449))) (node (node (lf 12953329821) (lf 7084252369413516525592) (lf 12953329821) (lf 12953329821)) (node (lf 56630687883271) (lf 9298023799943902789678) (lf 56630687883271) (lf 56630687883271)) (node (lf 1135039063399416036) (lf 101161445752888) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227973) (lf 828753597881057318) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 107759119499332) (lf 9739988966106397196292)) (node (lf 4094009387) (lf 1116978477548273692) (lf 4094009387) (lf 4094009387)) (node (lf 46734814781461) (lf 8855419045659984740416) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515448) (lf 990907373118521426) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1220629) (lf 13826023502) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 100066832859176) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 108858027065352) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 1099008059235991560) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 1134986279256424464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311917) (lf 1116994970222805036) (lf 68723839311917) (lf 68723839311917)) (node (lf 7986815079) (lf 105014367158308) (lf 7986815079) (lf 7986815079)) (node (lf 3408159) (lf 6936741473815424745508) (lf 3408159) (lf 3408159))) (node (node (lf 1351717) (lf 837753097467297816) (lf 1351717) (lf 1351717)) (node (lf 12175328519692063694914) (lf 138550679928886) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8855513644349823500462) (lf 1004411581708681284) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3457359) (lf 9002956955159259398182) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 90119) (lf 3391835) (lf 9003074050948594499626) (lf 90119)) (node (lf 100617059360903) (lf 119856968712216) (lf 100617059360903) (lf 100617059360903)) (node (lf 1941725) (lf 14630469716) (lf 1941725) (lf 1941725)) (node (lf 8255332435) (lf 909835982755938374) (lf 8255332435) (lf 8255332435))) (node (node (lf 1286283) (lf 13087408144) (lf 1098999263142936668) (lf 1286283)) (node (lf 1071961176664227982) (lf 7084369465202851627036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843415) (lf 9150593980134220103758) (lf 1843415) (lf 1843415)) (node (lf 8255135803) (lf 738671705165299720) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893319) (lf 113255335444515) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023577) (lf 8265006128515753967656) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095471648) (lf 1004392886789505044) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067521) (lf 8707628896098669903892) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 8855256889685120040976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4362575929) (lf 1117010363385823276) (lf 4362575929) (lf 4362575929)) (node (lf 1925227) (lf 122606687420454) (lf 1925227) (lf 1925227)) (node (lf 3178801) (lf 8117414159328276348964) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3195235) (lf 8707809059874974351416) (lf 1089541)) (node (lf 57728185999399) (lf 8043708241229526974488) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192783) (lf 138555109113976) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724918087124272316500) (lf 111057050402890) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892722831) (lf 11275624488) (lf 13892722831) (lf 13892722831)) (node (lf 7583670289) (lf 8265105201110486532124) (lf 7583670289) (lf 7583670289)) (node (lf 67626072629275) (lf 9150566962934502342742) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658288700) (lf 1062940778772611080) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330428900450345582600) (lf 702640709660016656) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1116998273120780440) (lf 981880382318559276) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1876131) (lf 122605479460884) (lf 1876131) (lf 1876131)) (node (lf 9482761497348356702400) (lf 846758099175309332) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1318945) (lf 8265105194513416765456) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 123156980039726) (lf 1728707) (lf 1728707)) (node (lf 62129722662957) (lf 909832140035276850) (lf 62129722662957) (lf 62129722662957)) (node (lf 3391803) (lf 1062939679261327396) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 891816087292264508) (lf 2617319431)) (node (lf 12349415590) (lf 92369446043676) (lf 12349415590) (lf 12349415590)) (node (lf 102158438020455122562727954) (lf 927847081992372288) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 120959097602128) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 123156241842220) (lf 5570207763) (lf 5570207763)) (node (lf 837769598262853778) (lf 1008898681950535720) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718605853) (lf 105014366601224) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104127525053) (lf 990899676335603720) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550643867) (lf 783705503087034384) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 927841584031383596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 891817740586237988) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 9002956945263654748180) (lf 3293461) (lf 3293461))) (node (node (lf 15100813465) (lf 9297861658262689251352) (lf 15100813465) (lf 15100813465)) (node (lf 12027736550504384708614) (lf 1135002771931168814) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211023) (lf 105015709335608) (lf 7584211023) (lf 7584211023)) (node (lf 3162439) (lf 7453331373773036159014) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061028098951421956) (lf 3441021) (lf 945863680867319876) (lf 9740061028098951421956)) (node (lf 59927477723179) (lf 7084333436405832597532) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045589) (lf 9150666030031676768320) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130805) (lf 1062964968028889170) (lf 16712130805) (lf 16712130805))) (node (node (lf 10182728842672787832836) (lf 16107044899) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 11274977320) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353181) (lf 122609103093768) (lf 16980353181) (lf 16980353181)) (node (lf 2105567) (lf 7231862348601457147924) (lf 2105567) (lf 2105567))) (node (node (lf 10537361557) (lf 783705505637187600) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472891) (lf 981890277923356716) (lf 139101174472891) (lf 139101174472891)) (node (lf 6912794663) (lf 1099000915631702052) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 7748398213060121411620) (lf 3178789) (lf 3178789))) (node (node (lf 10773348923200854310916) (lf 963853888912719896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 131953878499386) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194665) (lf 107764957970500) (lf 7584194665) (lf 7584194665)) (node (lf 3244369) (lf 828755795293700138) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 1062947375842918450) (lf 1106053)) (node (lf 8486285992611741450374) (lf 138548666662936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 61028331806791) (lf 16912449620) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846332147) (lf 122608834707526) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286277) (lf 1080943082922860560) (lf 1286277) (lf 1286277)) (node (lf 7583686701) (lf 9297996768450533867548) (lf 7583686701) (lf 7583686701)) (node (lf 16711868569) (lf 981902372551442516) (lf 16711868569) (lf 16711868569)) (node (lf 16980598971) (lf 1098959680723648520) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 123158389325908) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719529) (lf 8855364989270316662824) (lf 106115288719529) (lf 106115288719529)) (node (lf 876645) (lf 1004400583371014164) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 7231952420594004721684) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 8265006115321614434320) (lf 1564833) (lf 1564833)) (node (lf 869299194305118368) (lf 1135026961187029036) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449960491) (lf 860285396771553322) (lf 7449960491) (lf 7449960491)) (node (lf 3326257) (lf 882795692287361060) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 9003074058645175894072) (lf 2483200005)) (node (lf 7046766629) (lf 1134990677303263256) (lf 7046766629) (lf 7046766629)) (node (lf 1513271053890756686) (lf 8265006136212335362102) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1135043461982863588) (lf 1004423676739420234) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7600842263877932630150) (lf 107214061027372) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583834129) (lf 8855446047466539712540) (lf 7583834129) (lf 7583834129)) (node (lf 121510733439179) (lf 9298167937122211463254) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245805) (lf 1098971775351734280) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12416393365) (lf 702640712344371216) (lf 12416393365) (lf 12416393365)) (node (lf 33539064487979) (lf 12214255660) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 1098959680724262932) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 8707709960891962720276) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 9298140877041540218896) (lf 6509830173) (lf 6509830173)) (node (lf 1459221259480481796) (lf 7084369475098456277038) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788191944845590572) (lf 1004423675128807474) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375425) (lf 9002956954059747770404) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 990895278289190972) (lf 4765048839)) (node (lf 102816082649227) (lf 783712100156801052) (lf 102816082649227) (lf 102816082649227)) (node (lf 981902380672499858) (lf 981890277923520576) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 6980100176) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 138551552344108) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 95668786282536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718556701) (lf 122606955347976) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513899808129212) (lf 120952453726216) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550627467) (lf 864770297587662864) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 1008906378532012076) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 909817291058266148) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 9003074038853966594068) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 6715371531134182948888) (lf 303139) (lf 303139)) (node (lf 127008023109831) (lf 9298167915131978907694) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194343) (lf 1004411581171810364) (lf 16175194343) (lf 16175194343)) (node (lf 3293511) (lf 846767996390572070) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2885902347) (lf 3383707) (lf 1062957271447568452) (lf 2885902347)) (node (lf 59927477723173) (lf 8855220867485170778140) (lf 59927477723173) (lf 59927477723173)) (node (lf 65426781003847) (lf 981897974504915022) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283577) (lf 122610311299164) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 86321931657363) (lf 16644333688) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 131952670539816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 122609640030216) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 738671709728833556) (lf 2056415) (lf 2056415))) (node (node (lf 12684861589) (lf 9297942718657935556624) (lf 12684861589) (lf 12684861589)) (node (lf 138551351550138) (lf 1135012667535654956) (lf 138551351550138) (lf 138551351550138)) (node (lf 16577781927) (lf 1004403883113906214) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 9002776810074652622884) (lf 3309861) (lf 3309861))) (node (node (lf 1026913085091496068) (lf 1116976278525018136) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698504331) (lf 119859653066816) (lf 14698504331) (lf 14698504331)) (node (lf 7584161873) (lf 1004418178778546244) (lf 7584161873) (lf 7584161873)) (node (lf 3162451) (lf 7305757423382114566186) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 846777891995222072) (lf 1138823)) (node (lf 2751782949) (lf 7600923333064909127704) (lf 2751782949) (lf 2751782949)) (node (lf 131405532717255) (lf 123159932829786) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 108864469794886) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 878297595318222876) (lf 5301739535) (lf 5301739535)) (node (lf 4362461201) (lf 8855301932278463594524) (lf 4362461201) (lf 4362461201)) (node (lf 136354475983000) (lf 1080983764853276756) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846119099) (lf 846766893925957640) (lf 16846119099) (lf 16846119099))) (node (node (lf 1253401) (lf 1135030262339436640) (lf 1253401) (lf 1253401)) (node (lf 136901614297257) (lf 8855401018067335692328) (lf 136901614297257) (lf 136901614297257)) (node (lf 843811) (lf 909808494965243924) (lf 843811) (lf 843811)) (node (lf 17249050865) (lf 7748461254658811691028) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 927820693713305616) (lf 1564827) (lf 1564827)) (node (lf 1153027620231119008) (lf 1117024657037197356) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846266603) (lf 1004411579963850794) (lf 16846266603) (lf 16846266603)) (node (lf 3277107) (lf 8707745998485074772004) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1351813) (lf 3309929) (lf 7748515319844572790844) (lf 1351813)) (node (lf 3825541129) (lf 8265123213309972791320) (lf 3825541129) (lf 3825541129)) (node (lf 1728595) (lf 8855401025763917086774) (lf 1728595) (lf 1728595)) (node (lf 138554908754148) (lf 1062960575552520266) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5435957263) (lf 1597484) (lf 5435957263) (lf 5435957263)) (node (lf 11216124835160998084624) (lf 783718697226567720) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 9224371956933029609626) (lf 9298239996915272777818) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719085) (lf 1062950674377408520) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946378259) (lf 92368640737296) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 688172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 860280998322323492) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 9002893894868871446548) (lf 3350935) (lf 3350935))) (node (node (lf 6509830161) (lf 9150666003643397701648) (lf 6509830161) (lf 6509830161)) (node (lf 1613957) (lf 8043645202929371578414) (lf 1613957) (lf 1613957)) (node (lf 139104396091621) (lf 882810542673657912) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522881) (lf 1098968476817358884) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 8707854098070271393852) (lf 13355901063)) (node (lf 1053937981793255562) (lf 85767544471580) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995625029) (lf 1135012667535818816) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926621122665) (lf 129757338239056) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258023) (lf 8264925063722461151272) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218715) (lf 107764957872136) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056887) (lf 990907372917112840) (lf 1056887) (lf 1056887))) (node (node (lf 33537051025429) (lf 981863889644126224) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064438813) (lf 864793387331960876) (lf 33539064438813) (lf 33539064438813)) (node (lf 15369543845) (lf 122606553006116) (lf 15369543845) (lf 15369543845)) (node (lf 3440925) (lf 747687705076613156) (lf 3440925) (lf 3440925))) (node (node (lf 1351843) (lf 9150341748868272947224) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 12214501430) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 1062972120223285308) (lf 16040943791) (lf 16040943791)) (node (lf 3244363) (lf 9002893904764476096550) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1269899) (lf 3539327) (lf 1098999263142838352) (lf 1269899)) (node (lf 91277957943849737030778894) (lf 105563585773596) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104422856248573974) (lf 8043744299713359953998) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 129755190755432) (lf 2056315) (lf 2056315))) (node (node (lf 83572884127876) (lf 864791194952532022) (lf 83572884127876) (lf 83572884127876)) (node (lf 35737953558569) (lf 7896026211044618059816) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 6980100104) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 7231871355800711905300) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615939732) (lf 113259361976336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516155) (lf 1008919572671741996) (lf 516155) (lf 516155)) (node (lf 66527500754985) (lf 891817740720455718) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227943) (lf 828752496758816804) (lf 3227943) (lf 3227943))) (node (node (lf 56628540203047) (lf 8043564126041450856472) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906463941) (lf 138551351017536) (lf 15906463941) (lf 15906463941)) (node (lf 16175186156) (lf 107759119622212) (lf 16175186156) (lf 16175186156)) (node (lf 3391829) (lf 846770195413827626) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 990885382684540970) (lf 155653)) (node (lf 127005338443943) (lf 113259898847256) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611397) (lf 131955220676686) (lf 15906611397) (lf 15906611397)) (node (lf 8255348851) (lf 1098986069003329604) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624500363) (lf 9663963152) (lf 9003002015344788996178) (lf 13624500363)) (node (lf 855780147877691534) (lf 131951865233436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430036119) (lf 8265123242996786741326) (lf 14430036119) (lf 14430036119)) (node (lf 8255332411) (lf 134155384815720) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838675991) (lf 1008913531800387648) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136281) (lf 864783493069537320) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695248) (lf 134153237331976) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067577) (lf 6936741465019331723284) (lf 8658067577) (lf 8658067577))) (node (node (lf 516123) (lf 131951059927056) (lf 516123) (lf 516123)) (node (lf 1564855) (lf 136347495596076) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004648) (lf 1004418176765280294) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359023) (lf 7453331372673524531236) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3514795) (lf 9002893914660080746552) (lf 1335443)) (node (lf 2751782921) (lf 9298023787849274884120) (lf 2751782921) (lf 2751782921)) (node (lf 1071978770998050958) (lf 138553498501216) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867109) (lf 1098987168514957382) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956875) (lf 92369915838504) (lf 9731956875) (lf 9731956875)) (node (lf 7583670313) (lf 963856087936303132) (lf 7583670313) (lf 7583670313)) (node (lf 51133398212635) (lf 1135039055815114836) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329235005) (lf 828753594659684360) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330320810210796666888) (lf 684626313834856464) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136901614182553) (lf 11677319212) (lf 136901614182553) (lf 136901614182553)) (node (lf 1925349) (lf 990873288258060308) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 7231970434992514236436) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564815) (lf 1008885487811330064) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 113261375242286) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 1004410480989077554) (lf 16846250155) (lf 16846250155)) (node (lf 3522871) (lf 945846087204864036) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3342701) (lf 7453376421863937851452) (lf 1105927)) (node (lf 101166412513444) (lf 9150666008041444212760) (lf 101166412513444) (lf 101166412513444)) (node (lf 50033618214931) (lf 8265006138411358617658) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 115461539381328) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 10939433004) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 92364614238248) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555816989) (lf 122608834625599) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527069) (lf 1062952873400696840) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107389979) (lf 8855193839290336739344) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109995) (lf 16643981356) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 882810541331480612) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 1062930883168305172) (lf 3326217) (lf 3326217))) (node (node (lf 15100813469) (lf 8043483061248158040088) (lf 15100813469) (lf 15100813469)) (node (lf 12027736550504854511682) (lf 981880382318870574) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 122607895183416) (lf 1957999) (lf 1957999)) (node (lf 3260741) (lf 8707691956389057855526) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 1062957271447371844) (lf 9740061023700435124228)) (node (lf 7315234859) (lf 1134992876326191132) (lf 7315234859) (lf 7315234859)) (node (lf 64327135158293) (lf 8855446067257749012544) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872496543863466164280) (lf 1004423677276291154) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15944596496403) (lf 688163) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107859607) (lf 102265856147496) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980386013) (lf 122608834625544) (lf 16980386013) (lf 16980386013)) (node (lf 2105595) (lf 6272631656766815633428) (lf 2105595) (lf 2105595))) (node (node (lf 10478164998020239958042) (lf 95667175669776) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723839311901) (lf 927847081589604396) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274567) (lf 122606553202724) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 7231889378995314442276) (lf 3440927) (lf 3440927))) (node (node (lf 10773348923201055662114) (lf 864774695634173976) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12175256455500754599946) (lf 105565599039546) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 909834889686761540) (lf 1974385) (lf 1974385)) (node (lf 3490127) (lf 1062940778773151782) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155655) (lf 3440987) (lf 8117414167024857743410) (lf 155655)) (node (lf 127005875364007) (lf 123155503644696) (lf 127005875364007) (lf 127005875364007)) (node (lf 129757137682628) (lf 15033172052) (lf 129757137682628) (lf 129757137682628)) (node (lf 8255332403) (lf 1004413780866187334) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537279621) (lf 837759150552727568) (lf 9003074078436385194076) (lf 10537279621)) (node (lf 3154485289) (lf 8855256896282189807644) (lf 3154485289) (lf 3154485289)) (node (lf 15101255833) (lf 9298167932724164952142) (lf 15101255833) (lf 15101255833)) (node (lf 16980599027) (lf 765693303332175880) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282175639) (lf 1080977167783411747) (lf 12282175639) (lf 12282175639)) (node (lf 66524279021593) (lf 8855301938875533361192) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450596896) (lf 860278798225293332) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658034801) (lf 9002776801278559600660) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 7084387473004291375120) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 1008926169741606956) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255283307) (lf 1062954526560845862) (lf 8255283307) (lf 8255283307)) (node (lf 3211569) (lf 846766896878944292) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 9002956965054864048184) (lf 1409359877)) (node (lf 57727112241161) (lf 8855364980474223640600) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412305) (lf 7084387493895012302902) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936101522781798484) (lf 945866978798223434) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745222795) (lf 864783498371137576) (lf 11745222795) (lf 11745222795)) (node (lf 4362412049) (lf 8265123215508996046876) (lf 4362412049) (lf 4362412049)) (node (lf 104576584825608357357961290) (lf 9298140915524447191126) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672121417788) (lf 846770192460890120) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268893333) (lf 6420169578360718196752) (lf 10268893333) (lf 10268893333)) (node (lf 1116994424628641944) (lf 1008901980485435436) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1925351) (lf 1062930883168428052) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 7748479269057321205780) (lf 3162371) (lf 3162371))) (node (node (lf 2214830105) (lf 8855401004873196158992) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 131953073193006) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 1004413779524010034) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506491) (lf 1098968476817162276) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 8707755018878469062716) (lf 4764803079)) (node (lf 12349415588) (lf 7084306414808068325404) (lf 12349415588) (lf 12349415588)) (node (lf 133605361377491) (lf 7896134310629814681664) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 120952655151184) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422773267) (lf 123158389325868) (lf 3422773267) (lf 3422773267)) (node (lf 1089973376620322978) (lf 1080956277062205480) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057749) (lf 122606552645640) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 107759119400968) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698127515) (lf 9664036880) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 100061195714604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564517) (lf 891802892548751396) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 9003001981259928535060) (lf 3326229) (lf 3326229))) (node (node (lf 12953329809) (lf 756688303235072024) (lf 12953329809) (lf 12953329809)) (node (lf 14430101703) (lf 8855419035764380090414) (lf 14430101703) (lf 14430101703)) (node (lf 7584210991) (lf 122607895380024) (lf 7584210991) (lf 7584210991)) (node (lf 3211591) (lf 846767994779959334) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138699) (lf 3506557) (lf 9002956971651933814852) (lf 1138699)) (node (lf 4094009381) (lf 783712102706954268) (lf 4094009381) (lf 4094009381)) (node (lf 64327135043605) (lf 9298239982621621616704) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554745) (lf 1062972121699680338) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980732527781374738436) (lf 16107462768) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 117659019165736) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266232520860) (lf 12818448392) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105535) (lf 738671708118220820) (lf 2105535) (lf 2105535))) (node (node (lf 12684861595) (lf 8264925050528321617936) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021021) (lf 1008911876090232876) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 1004396186532397094) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 8117333094534983532580) (lf 3195173) (lf 3195173))) (node (node (lf 125905424130181) (lf 981868287690637336) (lf 125905424130181) (lf 125905424130181)) (node (lf 14698537163) (lf 138550948364346) (lf 14698537163) (lf 14698537163)) (node (lf 70926084186193) (lf 107758515519556) (lf 70926084186193) (lf 70926084186193)) (node (lf 3260753) (lf 8707691958588081111082) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3244381) (lf 7231970454783723536440) (lf 1138821)) (node (lf 8486322021408760414342) (lf 7084369463003828371480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465414) (lf 119861129461846) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662547) (lf 1004418178912763974) (lf 16443662547) (lf 16443662547))) (node (node (lf 85771571773572) (lf 89620398571544) (lf 85771571773572) (lf 85771571773572)) (node (lf 4362461225) (lf 7600923335263932383260) (lf 4362461225) (lf 4362461225)) (node (lf 2040033) (lf 1008923970718318676) (lf 2040033) (lf 2040033)) (node (lf 16846315739) (lf 747687700647411720) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 1080987066810892384) (lf 14429642887) (lf 14429642887)) (node (lf 106115288719513) (lf 1080956277062533160) (lf 106115288719513) (lf 106115288719513)) (node (lf 876647) (lf 882786897200971796) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 7305739396888977145876) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 8855301925681393827856) (lf 1826977) (lf 1826977)) (node (lf 1153027620231151800) (lf 1080987063388209196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8255266891) (lf 882810541734133802) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 7748515306650433257508) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 7305793462074738245692) (lf 4630683653)) (node (lf 31338833158153) (lf 8043744270026546003992) (lf 31338833158153) (lf 31338833158153)) (node (lf 1513262256791076880) (lf 8855301946572114755638) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1135043461982863588) (lf 111063493050442) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187857) (lf 360483) (lf 1187857) (lf 1187857)) (node (lf 11215908652483279650832) (lf 9298167905236374257692) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 9224371956933029675210) (lf 8855446081551400173658) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245757) (lf 97861903990792) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12416458905) (lf 8855139796094808195088) (lf 12416458905) (lf 12416458905)) (node (lf 67623924949035) (lf 12482723884) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 1099000914557960212) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 9002857866071852417044) (lf 3285391) (lf 3285391))) (node (node (lf 2214797329) (lf 8855446040869469945872) (lf 2214797329) (lf 2214797329)) (node (lf 11953940565910645915652) (lf 8264961095818015064110) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091627) (lf 105015306682418) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408193) (lf 8707854084876131860516) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 103361072988220) (lf 11208351879)) (node (lf 129205167055019) (lf 10469343260) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089988771729391762) (lf 1008911876090396736) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9150697582724241866934) (lf 14966128720) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 11678277678) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 7084333443002902364200) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861204) (lf 122607492284424) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9335178535360133824700) (lf 6979977224) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698111115) (lf 927820693310373904) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026797) (lf 1080963973643681836) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676901) (lf 1004413778584485924) (lf 15906676901) (lf 15906676901)) (node (lf 3490073) (lf 6789149506826970382372) (lf 3490073) (lf 3490073))) (node (node (lf 319523) (lf 7084306412609045069848) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 9150666020136072118318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 1004423675799896124) (lf 16175194319) (lf 16175194319)) (node (lf 3342663) (lf 8707709970787567370278) (lf 3342663) (lf 3342663)))) (node (node (node (lf 5033385995) (lf 3408255) (lf 1098986069003403332) (lf 5033385995)) (node (lf 1433647) (lf 9297942725255005323292) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 1008919572671791182) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114361) (lf 1062970465587028060) (lf 16712114361) (lf 16712114361))) (node (node (lf 86321931657349) (lf 16644595832) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 136350717116456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 120952655151112) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 8707601874500905631764) (lf 2056383) (lf 2056383))) (node (node (lf 14832345237) (lf 100065222246416) (lf 14832345237) (lf 14832345237)) (node (lf 138551150198940) (lf 113255335444524) (lf 138551150198940) (lf 138551150198940)) (node (lf 15503777959) (lf 860290894061338662) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 6936777502612443775012) (lf 3326245) (lf 3326245))) (node (node (lf 125355399856260) (lf 1134990677302935576) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314800843) (lf 123158187999296) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991999184976) (lf 990899676537126980) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3227987) (lf 7453331375972059414570) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 8707709980683172020280) (lf 1204359)) (node (lf 31338833174565) (lf 864774696976515096) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813078204559) (lf 136354072559706) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 122608834904134) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239499) (lf 837759151358033948) (lf 3154239499) (lf 3154239499)) (node (lf 7583834159) (lf 9150449837458353291292) (lf 7583834159) (lf 7583834159)) (node (lf 51133398278219) (lf 1135026961187029076) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 90165322481672) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759301653) (lf 684626311150501904) (lf 31337759301653) (lf 31337759301653)) (node (lf 136901614297241) (lf 8855419032465845207080) (lf 136901614297241) (lf 136901614297241)) (node (lf 942187) (lf 1004413777510744084) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 8117396136133673811988) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826971) (lf 8855364976076177129488) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 1135039055815114796) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 93464864358442) (lf 15906726091) (lf 15906726091)) (node (lf 3326259) (lf 9002893903664964468772) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1613957) (lf 3342697) (lf 8117450201319434911804) (lf 1613957)) (node (lf 7046897705) (lf 8855419023669752184856) (lf 7046897705) (lf 7046897705)) (node (lf 50033618231379) (lf 8855419040162426601526) (lf 50033618231379) (lf 50033618231379)) (node (lf 138555110105316) (lf 1062960569982378058) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 2214731785) (lf 100066497314860) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 11274649640) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 9150666047623862812768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 882808885621522440) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946378251) (lf 6862945479326081286160) (lf 1946378251) (lf 1946378251)) (node (lf 103916399648939) (lf 14362001452) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315726437) (lf 1004400584444756004) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 9002902902068126203924) (lf 3178761) (lf 3178761))) (node (node (lf 6510092321) (lf 9298239956233342550032) (lf 6510092321) (lf 6510092321)) (node (lf 1630279) (lf 8265006131814288850990) (lf 1630279) (lf 1630279)) (node (lf 16175177957) (lf 1004410481391730744) (lf 16175177957) (lf 16175177957)) (node (lf 3547567) (lf 6936741474914936373286) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3473785) (lf 1062952873401057340) (lf 13356032135)) (node (lf 1053944578863022218) (lf 981870486713892892) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672045651) (lf 8043744292016778559552) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077753) (lf 134153237332048) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 12483584058) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 8855220874082240544808) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709890977949) (lf 107758515421192) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056863) (lf 1098993765584617480) (lf 1056863) (lf 1056863))) (node (node (lf 51129237069845) (lf 1008885487811002384) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860077) (lf 102260219002924) (lf 68723570860077) (lf 68723570860077)) (node (lf 1099008066820014244) (lf 1004418176631062564) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490077) (lf 8707610890496253411364) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 783709901133545496) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 123157516910646) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 1099000917242314812) (lf 16040911055) (lf 16040911055)) (node (lf 3260747) (lf 990883183661285414) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1400971) (lf 878294295977984016) (lf 129749620686928) (lf 1400971)) (node (lf 96218744414351) (lf 10469670940) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134471) (lf 8265105228598277226574) (lf 14430134471) (lf 14430134471)) (node (lf 8389615731) (lf 129749620686943) (lf 8389615731) (lf 8389615731))) (node (node (lf 85771907383428) (lf 864793393975787578) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558553) (lf 8043600163634562908200) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 14966128648) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 7748380189865518874644) (lf 1958111) (lf 1958111))) (node (node (lf 270363) (lf 9664364560) (lf 270363) (lf 270363)) (node (lf 516151) (lf 1117005965339246636) (lf 516151) (lf 516151)) (node (lf 66528037642341) (lf 1004411579695415334) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309863) (lf 828752498369429540) (lf 3309863) (lf 3309863))) (node (node (lf 88859811084653856798556166) (lf 8264925054926368129048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663173) (lf 13825114190) (lf 1663173) (lf 1663173)) (node (lf 140753663541484) (lf 122608700686404) (lf 140753663541484) (lf 140753663541484)) (node (lf 3424597) (lf 8707709972986590625834) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 1062942977796210730) (lf 286725)) (node (lf 100616656707719) (lf 10201235480) (lf 100616656707719) (lf 100616656707719)) (node (lf 1810629) (lf 138552290541646) (lf 1810629) (lf 1810629)) (node (lf 7852679251) (lf 1099000917779185732) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537279627) (lf 10939924496) (lf 1062964968028962898) (lf 10537279627)) (node (lf 1071961176664260774) (lf 136349911810076) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16577650839) (lf 8855419053356566134862) (lf 16577650839) (lf 16577650839)) (node (lf 8255266907) (lf 1099008059235991647) (lf 8255266907) (lf 8255266907))) (node (node (lf 5838921751) (lf 1080969474624847936) (lf 5838921751) (lf 5838921751)) (node (lf 35737953443865) (lf 7896071247040891846696) (lf 35737953443865) (lf 35737953443865)) (node (lf 12986944728738600452128) (lf 134148203995144) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067569) (lf 7748398204264028389396) (lf 8658067569) (lf 8658067569))) (node (node (lf 188431) (lf 136349106503696) (lf 188431) (lf 188431)) (node (lf 1564847) (lf 138546787287084) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044840) (lf 1004423674323501094) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3408175) (lf 846766895268331556) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3539297) (lf 101162049732664) (lf 1597587)) (node (lf 7046766631) (lf 927825091759816728) (lf 7046766631) (lf 7046766631)) (node (lf 1071978770998018190) (lf 136355548954736) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867093) (lf 1099000917913403462) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956871) (lf 92363473387560) (lf 9731956871) (lf 9731956871)) (node (lf 4362444817) (lf 1134992876326518812) (lf 4362444817) (lf 4362444817)) (node (lf 67626072694859) (lf 8265123247394833252438) (lf 67626072694859) (lf 67626072694859)) (node (lf 68726792364093) (lf 846767993437601800) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10330428900450345598996) (lf 8855121781696298680336) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 864792845495894168) (lf 864786790262095916) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990885) (lf 1004423673115541524) (lf 1990885) (lf 1990885)) (node (lf 17248952513) (lf 7305757411287486660628) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826959) (lf 1080943082922999824) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 11677630510) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 891817741525762098) (lf 15772246187) (lf 15772246187)) (node (lf 3277113) (lf 990882084149657636) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 891816085681651772) (lf 1006706695)) (node (lf 11342758052) (lf 756690502258327580) (lf 11342758052) (lf 11342758052)) (node (lf 102158438020456222141603906) (lf 8855301948771138011194) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 115455096930384) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 13086916652) (lf 1812111379) (lf 1812111379)) (node (lf 133602945163411) (lf 963862685005742120) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718605909) (lf 14966128703) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527037) (lf 1098981670956531720) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537361555) (lf 9150341744470226436112) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 16912449580) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 882795693293994020) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 1098959680724140052) (lf 3178773) (lf 3178773))) (node (node (lf 10805780625) (lf 8264843990133075312664) (lf 10805780625) (lf 10805780625)) (node (lf 12027664488512300269574) (lf 1008901980485746734) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211051) (lf 1004418177973239864) (lf 7584211051) (lf 7584211051)) (node (lf 3293509) (lf 7231970444888118886438) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740061028098481635332) (lf 3391869) (lf 1098986069003206724) (lf 9740061028098481635332)) (node (lf 33538124898341) (lf 95667980976156) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045637) (lf 9150593972437638709312) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259417144) (lf 115455701016658) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 15944596496389) (lf 688195) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802102669479) (lf 105564391079976) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 111063492804616) (lf 15101304989) (lf 15101304989)) (node (lf 2105591) (lf 6789140490831622602772) (lf 2105591) (lf 2105591))) (node (node (lf 10478164998020038606868) (lf 6715398548333900709904) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 68723570745373) (lf 105558753935404) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274535) (lf 1062954526426628132) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 7453250307880231714852) (lf 3490079) (lf 3490079))) (node (node (lf 88255274378863047984037892) (lf 927825091356885016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328513094792527882) (lf 12482936890) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856946281) (lf 909834883244310596) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178833) (lf 6936777505910978658346) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286727) (lf 3490139) (lf 8707746006181656166450) (lf 286727)) (node (lf 6715398561535624495238) (lf 131951596797976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1695823) (lf 16107044948) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 108864469598278) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187973) (lf 864780748316999696) (lf 1099008059235991656) (lf 1187973)) (node (lf 4362461229) (lf 8264979100320919928860) (lf 4362461229) (lf 4362461229)) (node (lf 2040023) (lf 9150666037728258162766) (lf 2040023) (lf 2040023)) (node (lf 16980599019) (lf 828743699054886920) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 119852807913507) (lf 12282159251) (lf 12282159251)) (node (lf 11511056563710617518104) (lf 9150449844055423057960) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1153045214564941984) (lf 1004393986301149204) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034785) (lf 6936777493816350752788) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 864770298930003984) (lf 1319063) (lf 1319063)) (node (lf 106115557171361) (lf 1080983764853276716) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315742795) (lf 1062972118746890278) (lf 7315742795) (lf 7315742795)) (node (lf 3244337) (lf 8707709969688055742500) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 1062950674377801784) (lf 2483101701)) (node (lf 3825541157) (lf 1008889885857841176) (lf 3825541157) (lf 3825541157)) (node (lf 62127843434513) (lf 7600923349557583544374) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028083) (lf 1004418179181199434) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222791) (lf 878307491728326696) (lf 11745222791) (lf 11745222791)) (node (lf 7583834153) (lf 8855419025868775440412) (lf 7583834153) (lf 7583834153)) (node (lf 104576584825608357357961242) (lf 8855446079352376918102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852565098911132447113276) (lf 93463857414152) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12416393367) (lf 85771570872336) (lf 12416393367) (lf 12416393367)) (node (lf 1116998273120665752) (lf 1080959575597105196) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1990887) (lf 1062972117538930708) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 8117414150532183326740) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 8265123208911926280208) (lf 2214830097) (lf 2214830097)) (node (lf 1459221260487139394) (lf 136351119769646) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13429788193594314408036) (lf 105015306485810) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522875) (lf 8117513238520078680100) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617368583) (lf 3277173) (lf 909830485801779260) (lf 2617368583)) (node (lf 32438747504683) (lf 8855193845887406506012) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953375891) (lf 8855365002464456196160) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 122610311200848) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 131952334995500) (lf 5570453523) (lf 5570453523)) (node (lf 1089971177395601554) (lf 1116985074618040360) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555767837) (lf 105014500835336) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131196) (lf 1062957271447273480) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627475) (lf 819734300642869264) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 963870381587218476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6778560549) (lf 1004411579561197604) (lf 6778560549) (lf 6778560549)) (node (lf 3375385) (lf 1062930883168501780) (lf 3375385) (lf 3375385))) (node (node (lf 15100813457) (lf 6420223625954293252120) (lf 15100813457) (lf 15100813457)) (node (lf 15503909063) (lf 9298140893534214635566) (lf 15503909063) (lf 15503909063)) (node (lf 7449731119) (lf 1062972119954849848) (lf 7449731119) (lf 7449731119)) (node (lf 3227975) (lf 7748479278952925855782) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2885804043) (lf 3539325) (lf 990899677141106756) (lf 2885804043)) (node (lf 7315234853) (lf 8043564128240474112028) (lf 7315234853) (lf 7315234853)) (node (lf 12544308438262509879316) (lf 9298276011418640646208) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130745) (lf 1099000918718709842) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182981044251920580612) (lf 16107044931) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7010591510958326464662) (lf 119858042454056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 6375997448) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 7748371182666264117268) (lf 2056439) (lf 2056439))) (node (node (lf 10805813397) (lf 8855220860888101011472) (lf 10805813397) (lf 10805813397)) (node (lf 139101174472861) (lf 1080969471201902636) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911015) (lf 1004400584578973734) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 765702103586127908) (lf 3227941) (lf 3227941))) (node (node (lf 92370051022980) (lf 1008889885857513496) (lf 92370051022980) (lf 92370051022980)) (node (lf 13893197963) (lf 12885590080) (lf 13893197963) (lf 13893197963)) (node (lf 8657969261) (lf 122608700489796) (lf 8657969261) (lf 8657969261)) (node (lf 3293521) (lf 9002839863767970807850) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 846777890384609336) (lf 1204357)) (node (lf 8486322024707295297670) (lf 8855256894083166552088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 123159664394326) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 990900776048754758) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 107212584615960) (lf 1171471) (lf 1171471)) (node (lf 3154452497) (lf 864776895999770652) (lf 3154452497) (lf 3154452497)) (node (lf 1843353) (lf 1080981565829988436) (lf 1843353) (lf 1843353)) (node (lf 16846315707) (lf 765702099425329160) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 1080987068958376032) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184567) (lf 1116985074618368040) (lf 136902151184567) (lf 136902151184567)) (node (lf 942183) (lf 1004410478975811604) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 7453313349478921994260) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 9150449830861283524624) (lf 1269911) (lf 1269911)) (node (lf 9445602264933595545760) (lf 1117015860944044076) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181262891) (lf 882798991828877354) (lf 7181262891) (lf 7181262891)) (node (lf 3195187) (lf 8117450188125295378468) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 7453367414664683094076) (lf 4630814725)) (node (lf 57728185999397) (lf 8265105198911463276568) (lf 57728185999397) (lf 57728185999397)) (node (lf 1513271052884099088) (lf 9150449851752004452406) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 138555110105330) (lf 111057654505546) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1140973577) (lf 1335340) (lf 1140973577) (lf 1140973577)) (node (lf 11216124835161132335144) (lf 9150666010240467468316) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 8191345281055680184474) (lf 9150593986731289870426) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180221) (lf 846777889042399240) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 828750302635278484) (lf 756683905188560912) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 67623924949019) (lf 12885426220) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990851) (lf 860278799299035172) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 7748515297854340235284) (lf 3293443) (lf 3293443))) (node (node (lf 4362346521) (lf 9150593946049359642640) (lf 4362346521) (lf 4362346521)) (node (lf 11953940565910645915652) (lf 7600923345159537033262) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177963) (lf 122607492726834) (lf 16175177963) (lf 16175177963)) (node (lf 3440961) (lf 9003001990056021557284) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 1062952873400860732) (lf 13355835527)) (node (lf 837765199679471754) (lf 819740897712635932) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1089990970752647314) (lf 1080969471202066496) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2039929) (lf 129755190755408) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 13087653934) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 7600842277067709333544) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839366271999406669852) (lf 105015708942344) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872510601273245884) (lf 129749620490248) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14698373275) (lf 79170474704912) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 1116992771199516716) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547845) (lf 105014366961700) (lf 16443547845) (lf 16443547845)) (node (lf 3522841) (lf 6936723459416915230756) (lf 3522841) (lf 3522841))) (node (node (lf 352291) (lf 756688305919426584) (lf 352291) (lf 352291)) (node (lf 1630405) (lf 9298239972726016966702) (lf 1630405) (lf 1630405)) (node (lf 16175194287) (lf 105015977771068) (lf 16175194287) (lf 16175194287)) (node (lf 3162443) (lf 7748515307749944885286) (lf 3162443) (lf 3162443)))) (node (node (node (lf 5033517067) (lf 3441023) (lf 9003074065242245660740) (lf 5033517067)) (node (lf 3154468903) (lf 100066027552796) (lf 3154468903) (lf 3154468903)) (node (lf 12617996332616565440534) (lf 1080977167783460942) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249018041) (lf 1062972122370768988) (lf 17249018041) (lf 17249018041))) (node (node (lf 702645114753925252) (lf 16912769148) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 138549740404776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 122610311200776) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 9002749779680795328532) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730837) (lf 102264245534736) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551351550108) (lf 963883575726948396) (lf 138551351550108) (lf 138551351550108)) (node (lf 1108016365720617126) (lf 882810541465698342) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162407) (lf 6936804524210208047140) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 95667712540696) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 131954281152576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541484) (lf 1004423676336767044) (lf 140753663541484) (lf 140753663541484)) (node (lf 3277139) (lf 846770193803214890) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 882806687403638840) (lf 1204363)) (node (lf 22542605918217) (lf 8265006119719660945432) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532684431) (lf 138553095848026) (lf 131405532684431) (lf 131405532684431)) (node (lf 16309182643) (lf 1062958376529264710) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723147) (lf 864780749122306076) (lf 5301723147) (lf 5301723147)) (node (lf 7583686673) (lf 7896134290838605381660) (lf 7583686673) (lf 7583686673)) (node (lf 67626206978131) (lf 1080987063388209236) (lf 67626206978131) (lf 67626206978131)) (node (lf 2072701) (lf 90166933094408) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 6420151563962208682000) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288604825) (lf 8855446054063609479208) (lf 106115288604825) (lf 106115288604825)) (node (lf 876579) (lf 81370236452884) (lf 876579) (lf 876579)) (node (lf 17249050817) (lf 828743702276407316) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237135) (lf 9150512881256066826256) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 1135043453861691436) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 105014769811498) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 8707755005684329529380) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3178861) (lf 882808888037507132) (lf 11074183301)) (node (lf 7046766601) (lf 9298140881439586730008) (lf 7046766601) (lf 7046766601)) (node (lf 63227757764691) (lf 8855446061760190873654) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147479) (lf 1062972121162809418) (lf 8121147479) (lf 8121147479))) (node (node (lf 44532435656713) (lf 107214597963820) (lf 44532435656713) (lf 44532435656713)) (node (lf 11289920813158002606098) (lf 837761893560320040) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1810525) (lf 9298240000213807661152) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 891816085010481160) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3959660571) (lf 7084306408210998558736) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 14630469676) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852597349) (lf 1004403882979688484) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 9002920916466635718676) (lf 3211529) (lf 3211529))) (node (node (lf 10805813401) (lf 702645107706527768) (lf 10805813401) (lf 10805813401)) (node (lf 56630687948871) (lf 8855301942174068244526) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980517101) (lf 1004411580903374904) (lf 16980517101) (lf 16980517101)) (node (lf 3178821) (lf 8707628905994274553894) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13745036271621) (lf 3506553) (lf 9003074060844199149628) (lf 13745036271621)) (node (lf 8633913991695749628042) (lf 1008892084880769052) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995624981) (lf 8265105220901695832128) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926621024313) (lf 134148203995216) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14161436819) (lf 12886237248) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 9150368779262130241576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 122608700391432) (lf 16980353243) (lf 16980353243)) (node (lf 1007735) (lf 1098999263142838280) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569877) (lf 1080943082922672144) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 1008908577555300396) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 990882084351082532) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 6567806592340562624548) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 10200907800) (lf 1400995) (lf 1400995)) (node (lf 50033081278475) (lf 131953610063926) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911023) (lf 891820491177246788) (lf 16040911023) (lf 16040911023)) (node (lf 3342667) (lf 1062940778772955174) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1663115) (lf 89619861700624) (lf 134148204068944) (lf 1663115)) (node (lf 131403384971431) (lf 117658213859356) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650899) (lf 8855401038958056620110) (lf 16577650899) (lf 16577650899)) (node (lf 8389615723) (lf 129757338239080) (lf 8389615723) (lf 8389615723))) (node (node (lf 85772108734596) (lf 102265520816186) (lf 85772108734596) (lf 85772108734596)) (node (lf 66524816023607) (lf 8855256902879259574312) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 129755190755336) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 8707610881700160389140) (lf 1958079) (lf 1958079))) (node (node (lf 778273) (lf 117657408552976) (lf 778273) (lf 778273)) (node (lf 516143) (lf 119852807913516) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 1004413778718703654) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326247) (lf 8707691955289546227748) (lf 3326247) (lf 3326247))) (node (node (lf 88859811120682653817520134) (lf 100065759117336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611403) (lf 117661569302606) (lf 15906611403) (lf 15906611403)) (node (lf 17181843694) (lf 1062957277017636932) (lf 17181843694) (lf 17181843694)) (node (lf 3539285) (lf 9002857878166480322602) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p29680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe5a1c9c381072512f627d84bc897313ec25c44b789f612da25dc4fb0975143e27c850ea3170e9c8c551af8aaa44528b8c3ab22e1457e0ef915ea24715648915135838644d287bc1e121ed43161c290c4a35b2ebc8d5c5d70bfd46a606180550425469e09391a5903e1d4e42d87528513083c10a856f0511468e8738bae8ec71d8c0c551a1806a0ed28cfc52f0c6946763d18807904a201a3d0c85b0f41466e02a81a8a33302a48cbc1c7018507ce10782110026148c0f948518c560ed43e388509fb703245804efb9df63f6a8cac1c30731464e5fc8363168946463a58850a31f16d42dd8538a31b1c0414181a8a31701742ba83d4a31302bc0568028876b0e741da4fd789e21c5c2844efd85460a944ca44558756115277dcefb1dfa11b47eb4efb88ca118477d5187870e02a485a51858a4607c28c1c1b106ae04fc0b1506988ca41a28c0c70f099e43ec0d9917f904e058c3afc7bd0ebd1a2e345893705522512345c2a705662b320a2c1450d1610f4257517d838e04da8bdc69306953bc67788f951dd6117c7cb450d89e214328bcc5d30ba214e2177c385021a0bba89ec81f10b3216c42c50fb89e206cc267850893a743ec89e89d505fe274a89ec30b060a2be287dc30d06060c2450a5085960a2c1c21e8b089db7156c76d4fe39e9a41c4231908496c71b9c37786cc96030e7401a80ef227a0ed222ac61f08a9276e58089da95232d8c54e8a9106aa298a7edcf011fc6118c7ed445581be115265bc4c9099e32da624c71b21f645bc29c4b6398922dc41ab8b62869b0e0c1a64b01a2f20c1c17e8b00a2f32c3c1808c36943306540d1813693b728644ed82fb144545de8b681bf032e05ea8bac0d708ad45ce27e84f9093545c627d84fd08a145be2b9856f0e010afe0ec82bea2db06fc09b4c4986b60d84624516b8756035c22a51698d260d32778d1691dde116c778516988d2118c7d750fb8e3643ea8b3c3ab08a945962b2804d0b0a019c8b1c83b0e8720643a1434f87060d3a8b0c3830d260d3a8afc5a7010a0972145c387051545761c081c3072507d60ed855903e9456e2a08584a2b324e449f829d1289455e14391558bbe176c29c43b1873a0ec21cdc7290735454e2a083b4a2a3076c12182f3042d2f868a8915317b20c2c5f0515385fa0c145fc5151942227fc17f8a02a29f00fc07b514d8e0e1aaa8a5c3830c26185c1a851498706184c30b834aa28f075c03b8250a287076c8a147c790321f1a3a5c8190e95451601d81eea28700ec0fa51418aa21b1c31a513f8d9218da89ec7c90e9b1ec43a64edb808607c2765cedb1dbe1184765469d8a4a149c34e50a38aea428a89dc3810e5207441cb51398e52143a89bc72903a20e6289ac36f22671c7c1cc51318e160e32897c4f10e2610c4285512d839a0e62895c39d0a8e0eca894c68d0e321c02893c3a709fe13f41ea5125839e442a3cac8630f29448e0ed803f03e5448606f845885bf0df416f511f80620ecc031911d8e7e1f0288dc031076544661d3805701620f52881c3a709fe440c6c1511785c6428a88ac03b03e1444e27e810f0052051c0d4478590e61e12888c4f10a160584887c81d0eb321a43ac468d8d1e1a3429c510d839a442e05480c283e3076c0f8421383ba084a851c1dd214544261c08723062e0e6a883c381073544161d381cd0186015c05583d4884b13fc0588424a20701741ea51018f72208e4128822a1ff073406150fd8072034c01450fb8ba21c0287cc1d1073543de30f80df059d43d630885390c8e18e2879c46d019203c2878c54303d143be2b58053079543b60f390eb80ca43a63b6873f90ca1cfa873c5d70bf9439608d8066a1c71c6c36650e190861dba86fc1d3047207a286ec12721b72004439874ea1b308e40f350d7846609840f350d58bd2163c2d850d383a6099c0f550d1812a05ac0b781a8a19f0d040d450cd876616cc865c7c31087214c42150c982da06a2863c5eb0b054316329811705e5430e2f585b08faf1f5c431876a876f152c01a846d076d430630e869b05a142fe23280cb01e142f60d9818b0a121d84439881aa1771dc43a4c8470e9142e63aa882510bd42de0c8818f05161bdc17a50b58bae0a2a859c37d0206190417086670f3e21cc42a40ff8d2212e207cc0ff002e03e2300c07d012917ee2fd86e90c0142c62c785b2a15f40741218fd4a15b14e42f186130e01034e06980d10351429e0ed824303dd1dde8568776884b178421246d7870e0a2236ac6d50dca1b5a84ec1e1213900260048003214d1dfe27f84248e771cec3bf47d390321f4a3e5c8630fad1cbe39787ca800f001c000856703f942b64318834a15710247d5478190c61e023fbc7cd0fb11cd639a87f6a153002400088378aca0f22399c733106d1e6e39a879a8f9b1ccc3e650a78b1e0f9a41fc7d710c620fa3bcc8650ef142962ad855520e50a161c382848f33218c3bb47838f32214c3c1411583b607d2088c7090e2616ba087c111022a00a2085c113021e00a2084c10b021200a21ccc3810731428e02e8214a1430da40e183988c7b035416746378c7a149c31b509f8be617c4817509d81aa185c16745378296052429b509b85c60caa0f3c1d303cd426637686e502960d3229bc0d5005214dc16850978be217cc82e509580aa01640d45093807203f2848c1bd0719) (ReplayFast.packedGroup 6 0x414c2688c23226e47045fc87250552309a879ca8711e62d141b3840b21e6415a91ec555022948ee402881ea42b16fc90a523990162072256c43d095948de4c3920d130e48dc8d6d1ad184d48de8fb8986a46b06441cc52339002206c286523184160b0c014512d8e4e44b2917c147029200a28d2c14f035144ce0e6913282574694095522d8aae18e2915c71d0d261b4a914c64b0e01173e2e784168c3318643805227838648963938398a44700fc0fa5221807e045290fc585243b1ccc3b6521b8f72208c2865219827e0d5c0b2521789a21c24285521591e612fc26286d30d22307219dc13f0d060cea909c7250a1d481e2cf825891e723cc0489206a4231c9c2ff520f8e4a45423dac84f0f69481e4c39207241b2fe41538b44a41703d40798028a40f481c8d6c727235a2d12904c831100a11ea274c71d09d1481e47992070122261a903d1f7184d481627381c510e5480e5fc82a91689480628691a5025147ee3998840a34707dc12348f391e647ec5a282a917f2479c8d151ffa2162eba8fec2850516176c12e51fb984e47e62df85faa39f139438e91cea347261c47991f7184e1c6c5a285bf0522468a8fbc2ab168947d62a791f3806e47c61d791ef83d247a63ba87c8a3af067c09b48f58e3a475a479c37706ea2d148f48c270e4e46b44c38727039a23d447985fb0bfe030c88685bd0b6e174c05280a7011e14e412d82c9005147b634d84bca35b0a448d651eb83920c7c88351e98556261c8f3c293221a2eba8f2c643020e11ea8f1c10d05e50b2634b814f05920d423adc75b23c31d4c09351df82ae12ea3b1c7590ec521be3af886ea3bb02ac06151db821a0bd28ecc25b06a1455e8ab850aa3af073c8df44e9838a13a428751d5829a12ea8e9c681096147461f684baa39f074428751cd87da10928e5c1570d3612ea8e4c0a90dad471e8878164a38b02a48db51c3827e05928e0c1cf0a1d46fe272850ea37b1d543dc51bb82821a048dcc43d095d46de2eb86d6a36b178436b51b38e6a1f128d8c681095d21c64278870a31b45ec8abc6ad22a7213c40e50f38b5a43ca1cdc381073545460e284e70a1d44e63e38766a2631ce440d47378e6e1d9a88fc1c9220d446e0c58832a223152c4284521908e1482881c5d50bfd43e63008095015a0a12879c5fb184d43c62eb8286a1af037c30f82d0a1a7007407e4c4983ba3122868c3872319433601c90d0a17b454410950b789e242f2859c39d21990a260ee8288a1230e1c8ab4efd836644424edc39d223d1426387850890f70c14859453783c214da43cc2a11df90516279814490ef00c48a9487593a6276a439c4f9227121a61bc913090cf13f48814865873a446a431c7270bf9216e0c990b690a71c9487c4837873e20da425c54d21a520960e990f0903300d4879480f8a86435a128c1d704a10fae1d083ea8a1713c428543c5873e0f121e5c39f07950b861be82e083ff07540ff41fd83aa07f21f3c3a107cd0b761be82dc84f70dfc13d41e983a607a20f2c1d303c907ae0e981ea8583076416047bd86f242421c6c37907190ece1ce83b2875f0e741d74449874611221e3c39f078d0f261cf83c8888f0e8c22344b189e612c220bc4f7082d12b627984ac8ecb1ef43b247bb8f7a1eea3d7c7bd0f5d1e963de87a48eaf1ef43ab418b904a062a3aec8250eb91f9641287e48f6320944074755904a1d52008c7b100211e4e3d887928eeb1ec43ba47458f621d123cec7b10f391cde40c87368fdf20643f747f990321fe2424c84b10911f8e42587e28ffb216c3fe480590b62012427c86910cd202e434880a8ff721a43fd47ab90d21eaa417c873105d1ce64398738901321cc404480190e620023f0c8730fc11ea643987a88f3f21cc3cf4847908e213a40bc847102d1e9e42387a6902b214c40a47eb90a61faa3edc8530fb51e3e429878e8fd321943f4478d90ca1e32414c86310511cb6431872c8fe7218c3f946e390f61b8a438c8750dc520ce43c86e2906321dc371482f90e21b8a290c82f0a4120b64168520905720ac2904829905214823b4c8330a411d9e418852083171d9c0c547658ed2062a3b0c76503151ce63b0818a80231ce400847378e6e0042398c73100211cb6396801086730dec19c433b86f60cea257c4f3095d11e627a847888ef13d423b447b89ea11ea20ac4f70829106627b841887cb0e841f243e987420fa21f1c3a107c5112e1d1844aa2f713c4284450589e21412283c4f10a0d3f5e0de8fd6a2eb0e0c8bd40ff89f603fa1cdc1d1073545a61c19168a28f0eac8ba51178aea445a8a2c1db228944be0dd912ea243165c8a350ef8c3e44821dbc39d076d43060f090c0a16b0e7c87750a7870e42d225ac03f214d0a1e1c3828683df076c0f7442989fe10a212bc1df04ad096e0ef825a84b3077c12c43f789f612d21d4c3a907ed18f60f0863c884713fc211442189fe1082213c4ff084d0bc61c282f085eb0e1417a42f7870a0bda228c3ab08a10d461c1835086970e0c1a5434987060d2210ac1dd042908460ee8210842f077410b425d83be0972165c1e105950b3e0f082ce88b30eac22c44538756114a107c1dd041d122627e848885e70e1417950a187064282169c1e105a50b360f082cc85a30784168425f83be097a1eac3a707a9115e1d58456872b0e041ca43978702)) (q (ReplayFast.packedGroup 6 0xc141858b488f070e1c1c082a705221e0c5e04d77870a0e1c10780131aed335e66b8dd78ab2450a6e5c94d1b6b2c9414d8b3699af1bb437d867919ae23ca6bbc385070e4614108430187060e141c38259252e095a0f9d2c71bf2151c73d81f3060235d46cf41f383ba0e141c3824303e50c069638df90a8e39ec2a58e8107060e046e592ad1b6a35dc1808dd6a58f14f42a092c59b0237fa961d2c30a8615046a252c39bf2153c6b152c195760a6c56052bf820a495c95ed0b9024d3f6e2368fdaa56300dc95881e8a57701340334cd79a0a197466b52b98cba23ca6bbc38307020ccc6bb52b78a6218d295ac013003a03ea959c6c70c754ac63b687331a194abe026812100cd4ab61c18385070e4aae16682cb0a5e007410b52a9a53a159467052a78ee61f1c43252a587060e1c2d3808504bd1fe63fc8448a54700bc41252a18b2e0f9a90fc543243e209294fc4f70146062a3fcc7f90ee54a761c28387253715d402e8216a53300cc09090baa52f14b400d8216a52b05cc36843c58aca0f12949c0770b2e0fa2946c603089507ae6bd81ea8f070e141c3838117660c144fc40058006001412887830581481e6358305186946761c18387251936361c283811b132dc417e8b569aeb0e0c1c3920683431bfc376919d1b1a06846ba82711b1217e469bc5eb168506868ce81a11a6e4a4c37a83830dda0e048a183710ab205e4366529387060e041b950c38a7a430a948c617059946760d08d371b0315548a14bed86ae2fb26bbc38b17c90ca66bd81e88343068410c8d890a860ca46bb8037104a35ee3b987c70765333e8ce927a8653333c2048d8d1b12150c19481a104320e141c0802f104a1dcc3b687430e66360432b832b0236019c02683d71af536062c485e91b014a3e53d8a7906b22a22946c07d04ad42ee07790bb10494a2e2b2804d0795459607790bb03d134362b2915a95db11f48b5449381ae03ea194c1e3048a06860d08385070e0e045ec8ae3052a2e82180c6c706e506861c2838106020c9c08d82f9034234dc19486570266124c6868d89199e00cc2a1823922ca2bb46b8c643020e49ec8ce847a85f72bac17d8bee860335c41c0830109320ca2180d28b05f60c04501528b93a20bf457341a1865206840c98381251a448c6868ccf0cea4a2c6b8528d86520e141c0928d09320c9a946c3290dda1bec33c528b826e04844e882fb14050ca61c2838111e60ca46b882ff06062b9a1bdc37b0d0620ba3d9c79f0f654a2639391eaa50f1c842fc46198c3a1862942c72523814a0e89e86688b9f028c2e752038376026c901850ca50307241c950e9a1d207a225cc1570d3612e28f0c70923c149fe05280a70051072e0e591bf8e3a46fa93ec1d110e549ee321810705c149e60e69269864249a293bc28b23fa1ba4850527586ce093c19d527386ce0d7c5b0527189a20592937c1050c7e11e2936cf8f04623b12935c54f076949a63919106a4cf08f41178fb8a4cb499411f82311ef9499675c82331d311e9628692610f4a209a87ec07d03be43f2931c1b3028213148e3d1c722f549561829254a4c30c14081864105c1297626184d114b914ce8af81df097a020c0a8825d0a6600a292fc5ad0d61497608b8488a4b7130c4e551578d02455a92cc1b90251495e31f8662969f040c0828b4ea4ab040c929c70f240306e4900514d8d02131c8a64853870a0c4c4294c8f8706052c0d44c8b82960d3a1f8c14d07e212ea4dbc6e50bfd267e4cf8cbd137610b4647499f933e10c42178c8a933f26dc215899ea4a317840588426a327041c8c9524f80fa49362cf825aa49701f412d52498c2e18e2923c0af04160a2a898c4f1020a44c42865215a42a05441655245809607fa8d6c5e12359485687b92150599490e2d2825c8d5b1a0435652378eaa1e8a3adc75b02d1485630e84b8a4270a14129810aa41b0b0c8c45203882e1f8e3f18820a3ff13340dc91e0a3ef0354165512f899a1a0c8a69153225d479e15882ab159d47868bd91530d55455e3849156a3a30a2c101820b065946d68c4828aa35b02c414551938c860b7a80cc42522be2a1a1f9c3f302aa12ea615c3ed0dca1ba425d81990efd309e18991070dce1ba457a47ab90de05923c3c7ab0f0d1d8e3b18162984704cc07c4bf9807202525d7c19909752d16399882a95eb0804145819f05e92a1e05891b494231ccc3e0498783ee092a479c8f3184628444c381cf23a123ce54391ad184e2bd4508898711e646b4613912d23252bd68fc8c2a950f28444c38af524862a1a57acb4518562bd48d68c270e3648525a2c4d115eb47445088987038e064447991ad184e44b45fc8b45051e0a845d78af5214e08041959018a3a328448ff8986a0332f842fd840b203146b69018a1123ce261a508ca1123ee309c479922724192846543920d235a0acc5088bf8a27707149095053879a108260ed15322f530660cc80c298231a448e8412b836603a409590fa942306bc82988f30862308c0e8913b0e52143c27284d905f2125c24584bf185630746088a11183203a48dd810523c22032829d23720a6490e0e091ffa4862fe45a2828f23fd490e91b88f3225a309c8f3d1e71689414e91b88f320a644cc5fc8b45051e0aa45d78c272483175c91fc71b0bfd43ce29285310c71414e6158a87246e23cc8798b4506ce) (ReplayFast.packedGroup 6 0x2e22552c4f909fa13fc5148a37085628e24d0cc971ce613f427d8c9309f232542628aa51caa02444d04c9789fa13e464a84ff18e244fc64b842b1ca944fe37e86eb18bf102c2fb4b198266282469549aba18e26aa4d0c4fd09fe31c421689a095571bf437585f8941311b42318e8513b7394473449ab941213e427e90e1171232bc15282a916320c7c62f45ab9caa32a427c84fd09fe438463e8caf085e26ac0488cfd192a2aac2648e730816101c73f8dfd07b216ac4ed50e19caa13f427f90e11ce6102c20384011cfe37f471c854722b210c489f83d893b7462c4ed515989fa13fc63f842d0822387489fd18b19fa276e6c5804b13b5438665484fd0982325c27e84ff085631c2654c4f909fa13ec27f8ca7195210ac63d50c78dfa1bac2ff4a0989fa2822858c7b50d5542a606b84589cf717942e14e5d8cae126a725c4fd09f6392a72bc0d5229d394630a91709c97035c2294e45875643ba71dc17709d92f9e2c18be700c938d62aa92209c531c243584e1f8c1a1a0c1604e1b83920c8c8834e0f89e213343138509227a198a4e2c9c524b6271a704c31905e937e650885829bd708fc8634de580a607f26efc25b0a5a084a6ddc53d1a9648740f34daf8236126a6d5c135025e06a23fcc2390c0e033c3fc92a29b4f159402683c89b470b8c10a4d9f8ace49126c9c2e3059d1e3e329925c8ef71e3c3bd4d67806e49aa67fcd9504ee066a67cc675227d3386067860f08952f9e14f81fc908b153c01b83b28fef2f9c5f78355167509ce13981ea8f3b0d6459b46f58cea18e2214c2c10f3a1da2027c1d500de013c008425f8f2a0afa0f9c121160107960628b0083431974315419b9ace0684180819b19f2079413081f283cb066c0d0825f03e610a42a1884503ca00bc0f3876b0ee61db439787430e6620da0f2c6f503e610a42a18ce119fe1fdc3ea877503c93386214884503e6150c0f3876d0e6633b241bc565009a160c032842f07911bd60cd81f30342359c41b92a504de1bd4670859119f13386214819b03424a746bb8ce099f34ab46c948378336068494e883719c34ab46d34cc9a1c216c241bc19b0852068437a88371aee163c9568daa906f09bc0f946f58342066c12fd2ad1b5d066e0f984290a86074c37a819b106e097c66483fd080e12ec422839f0aca359c0f3876b0ede1db4421873319c2352c7148e4b0b1e42c4414869f0d42180c3078e5d1c8a155c228848f0c65338666481f3106e10a42a18d6703ce1db4399884504be102467c484584be0ff42048cc9106e07cc214854303424a7470f8e0f1c1217a42c785b1108a1dd40f3823919c1359e214823303e5358e39990c69a97159469dc5e90b0533e672b8ced8aca336a664ccc904bd339e03291630b0533261d68cc903e5336e2f9858299af08e44124cc984de4b1a41bc1f3005e00dc41b840919b51fde0d0842903e600bc954803700024a742048ddf080637943fb8dea906f07cc01780370852068494e8cdb19c233fc1fe8ced0012339a3fbc411079110a60d0929d085239ec37dc40907b110a60f981a1085209a441b442999f233242148df90fee1f243ba81f3005e1bea214c4291992068494e8e1b19f201340f9802f07fa394471a841123f6367c03b826907ce07cc0d08385070e1f7c3ec87750f9a079c1e482190abe0842664c1f303c64b0c2a484091cf520de1808d9e8fef07cc01783b28df708c40f344298b22163c6cf92a51c6907ce0f98837085200c401a8cf91992068425a8cd688531bec0d0929d08521fdc665c3fd07b110a60d28193018610a23fbc8370df616a40d0929d0dfe069437681931a76332c3fb8ce09a7716a437f81a50dda064c67387f78bee1fdc06192c522b1332e37d883703e600243fbc1a5032637ac2ad80c3258a4452004c41100121fdc854483783e600040d0929d1ac6352c6658d45106e34ea37dc1f30006068494e825f07fa102472b8e3b1cf6387c20890a90f9e1f6c1f385970602368a12fd2cd034107ce0d0929d259e097c10c92d31ace090c01d92d919b6377c6fc81f31b7620ec3a186faa5b31bfc0d286ed032610242fb8e57018639ec67f85f325af03044c24d679a8a10246b352d384be4b3c0d2819301864b1637f86ed0b5217e421485eb25a626142c8858f258a0ff471480c119cd10a66fc842907fa38d2969c1a10dfe1bb42d485f904324a7429e85eb130a4b5c2d888410e664b4c70780c119c14b5e1c3838125ab0a441538bbe88531bfc0d0929d034a0f6c21486ed0b5217e470d8cf91ca217c420880c113394b4e2b2853d218d4b462b28582a3f70c040d04d778a7a15942f48d578b0647ec2d84d3b860234ea6a8c4111339097e96781a1253a0e0c1c28387041e0844022801b0a5a097c6bb8d631a9634ec6a2883787fa10246ab8d511ace163c2088077106e1fdc1f35159818245626bbcd77034145661c38381047e4562967c1a1075a4b3694e83d8a58f06841808261258e10246d152cb8c2a459a859c6a121654b261c58b36999700dc0188ccaa58f09841808d94a58b36549528de4a52f00c41da911d00c935ee6bd81e6a30b046c5804d8d8fa61d9a3c1c24100621f243e087450e66019c182915a83e74a746ef8565043207cc2c185eb25891bee37686fb009a4aec032878303ea19e23c1c11b070a0e043c18d8d1d03))) (q (q (ReplayFast.packedGroup 6 0x1bac0ca84ef1ce601bc3b288271fae441c629406f80ea0f9a028c3b50f7e18ec3b08e1d00a2289c0278e511cd238e48708da103ae16cc1d184430cc901461da87bf0c761d8470e80630372013c27e87c310861f2c39787c91ca239a41d18cc70dfa1bac27784fb09fe31c4485810508e63954028872d079201b40a185150ad201c471c90e1075236842ce806f1cfe17dc0c58c77080217b4739849f106501c60a180630372013c7288e690746331c27784a7093a01c4739876508161b8c0888e7e80a3013c7288e6909fe13f463884730886018c082890b03720e8c66384ef00a20f0c41484a10eca062c4138811095212742c78e7322f639fc38486c518f112a63438cc709de38e425890e10a0636842c98832894312842548e7286770cec71c47af80a615ac1e44761809e13e427e80630236126c33a8dcd03461be427f918b1b160bd467e8e550452048402592971a5610b484e925b1871199627d84ff07820efc396882900da0f7c2c583a91c7118ee27c8c0c8b6713f4604451f8c0e282c85f41e589f613fc644849d07fa38e2027c04f1bfa101c73981e51d0a1bf437986eb09f213fc72a84091cfe1b342fb86a1194231e42158ca488eb13f427d845322e20074297912683cb3a140f28d2b08d64a920f2ce851c9639a422e92a4809f3a1423a804f006233f2027ce850a960ed43e28847009e181c0f2862a895312a41f3c4011c710cee8708da083cb018c0ecc11b0b5505de89e866680e301c402883e70a3e00420aec17701f1013e0ae8e850a960ed43e288470f7e1e543e48063198e13f427784fb1cd20eac8778db70c7618243a6854b073a2064064862d0c5606b40a08e1f05820afc26584af06be040c40688110f421ebc3b29261009e0cea0aece850a960ed43e288470f921d343df8795073a018c66384fd09f6079473483ab21de36dc0ec86090b6639cc7258d2b1032032431581ad02ba0afc33284d10c59199627c84fd09de13ec27f8ca7190a041c9378a3f0c5320143b045b39d0a1f1442387c90e9a152c2d9869f09fa13ec1d590ef1b6e13e472584ed1a56056440c45b39d0a13f427d83ab21de36dc3048063023613e472e86288b57195c8b943f9820a06e438491a722f50796742854b076a1efc3f986070896032c69580c500c6046c05cc0f9012603ea031c9a100c637f42a385a90dfa1bac27e84fb1caa17dc1fc80b90cca16ac7348e4b08a6079469545ab8b56111467e89a100c637f42a385b31c72163c1d084fd09fe00c443287bf0f960f9c2088e1d2316362c0ea804b0e5919961fc89a10b6638e427f83df0be231da1fcc9a100c637f42a385b31c72163c1fc85ab1632282423a8dcd1a563a147258e69087a33f4018886522461efc3e487cb0e8a0fa4005806688eb11b42308a331a55018e2038062817313fc27d8c7309f2326437e86eb1caa17dc9354063817239a40318e85134216a42d98e390de61bac27d8e730d9a117405fc49d0d42327205cce4b1a5616cc71c84fd09f6114c8b8801d0a5e449c70e8a2700c63a144d085a90de61bac27f84071ce61b3423586a118f1018e4ed8623134216a42d98e3907420fe42d58cc70dfa1bac27c84ef09fe33f48748d2b1432032c01682f90cea0f5c72a85f71c3a11d42398411009a4aa43ef87d90e8a1f3403183c9016a02fc05c851b133e0044332807510b21d82954ce550b6638e41eb8e1d082226842c783e3093a4a962038e72a1d333f44d083f9026637341eb8e1d224649742a4802f21d24aea891c219046a448a92ed2231ac9448e8918d64934339fc27e84fb24ba39a472584531ca234ac0628e85081639cc2358409134237f2935c42b1935497673f840b1ce639fc2d98e39093a497422d84091bf949760d384f9032a13ec27f8c9918e6395421680c31345496e16b8db6a2b3010c08a463b9c9634aa2d9c4fd09f616cc73484ff0c760ea400f84528c7716cc734853122e116ce2018e7f08020ff47398dfd0a8e116c2d98d2b01962c022d9c4ff09f60ff403f83a9080239cc6fe845b080639fc2a385310a4a43846d0859119fa00c489587c3108618ec34f85b304d2450c6b2463b9cfe45648fd86a10c763a128fdc4f909f62a9c64e84c51941456673f81730c7637641359158a323488c36651599bb239fc37986eb1d0a1b3c89fc6a3168d438627d84ff192f02142d383a898bf035430b82d094771d243e283b09457006c04a4a05940a28ea513c4111ca926ae27d84ff145610f451343f9992e39a427c84fb13560fe434f84ed080e05d462f8dfd08c634aa64bc9ab1c9634ac2038c5f141237f262fc9ab0dfa1bac2058e550bee28ba519ce4b1cd128162158a3c87f3317c4d586fd0dd613fc5198d2b1caa17dc5178a091bfa0fe471c8a0508220f5c70e4a2f89f213fc5178a27085628c251fc09f01421cb2519c5ab09f6392c7348c97147e10f45194c97935613ac07c4c5f881626aa5c4c4fd09f63912521c2f7065528de06a80fa9417464431649c5938a282c51d84d1147d282e26284cb148526ae73984f909f6283450584c1140d26862a58b008b5726ac37e86eb09f213f427d89a1171239cc51b8c5f194e28647258e69093a116c71c8dfd07f617dc2d54c5f89fa39cc26084fb182928de27c84fd09f628d42608a3697131bf43758c5f0b5713e427e90e10b56) (ReplayFast.packedGroup 6 0x159c2b284b10676100c24f80051afa35bc893804500362044668802f25461dac3b9874300ca02d41288d6d00ee1cb40678e4b1b09094601c86f3033a167c12e860102e60d32002c039009e1bcc0d384fd032a067427f918b000a167c03e825d069a05cc0618600800b15946d48403093e145c28a86f3033a0d446cd8077105a374c199826704a200143c0876b109520b627c84fb02e60dd436581e504c22cfc5a084c514a91e6e0fa81330f3520663cc873c9023088411c8cd08f3707d406a80b8896313f427f84b080e707d4038804f1c9616446ae84030812102c6aa8d491ac2150422d83af0f7e1fcc0398d3d18be185c84e879b10221bcc0ca819d249e0d3c3638173228244241bb4811a13a0b8c37e81a705151e6e0fa909d0c2e317c0f080710072013c37e86f303461bac0ca819d0df234fc17a879b1a860e5c1a7859f00fa096c9188af5047a0e2c457479b8aa24aca250c675094116460fa804f0b22206432b8e4b080610242058de91be637dc24e879b080637a4209854309fa13fc6f784111bc6462c6bc82210b0a20f43ba81e9005e337a3cdc4fb09fe30023cbcc73099a32223bcc2331021164640c882d0b2207d402786fb07ae150c72581a30df2104c6f98d7909420bd46de909d1b4a183c06782d7057e1e5c3cd87790ee207fc00081e8905b13fc27e918b0df520662c8804f1023150c3b3c03706511646119804e83eb01c402784a71a16150c0fa8d2f0812345c01b83b30f821ccc69082738a8608cc66d41f5809e01c4685854304e607d469a85911a3a43841fe8d110802345c1348d27006e42ca2c8c0711a16074c0fa804f0a86348413984a71a6a20641d0882d108620ac39985e90b0216bc3b386a11a2e101c69344a589f613fc50442738b1e164468e90e11a2107d640885a900e2342c02786fd0dd613ec27f81f51a2e101c69383fd1a3a12742fb8d210bd2321c20883d71a3107d62a1803707661f243ba823304de079a038c03b03ea1bd469a86f51032013c29f84a704e61bf43758401080e102c68e8d171a5e17dc69083a10b1e17a4252882b0ece01c2252c4fd09fe07544868d0f082212923b3c82d0ece210c3e385af0c4e0eba40cc4fd09f6181c3048d231c8a344a37ac273080e05d401d86f50a46450a37ac3d921a6449a25ac24110ca284469d42738de61bac6c08819232220646c08273121e12d401f86eb032a07d44ed83990de912d637e86f3034e1bac0ce81732286451425a828b06ee0dd4292852723d60c4c8a7863d003e47624edce891cf21a9c6ee490fa446243c37581951d1239e43538ddd02e6441c1bb490f8dd6065488386f5921e1a8435286f51bb5243e73b86a31baa1bd60b9837684e720646c082728c17049c8de838c84e71bf437585f9007e013c37c81f504e619e40ca86eb220e182c2f58e891b9e19745cf82a918dd182e30584f909f632ec65f84c11949182e73b8e791b9217ac32e8cc084e700fc0fa86fd034e12d491081ef051614ec29285270ab60864139860b1cee39e46c38df719ee39942f5804b08c22e745eb8291252d182e0d386fd051613e427d89db121e1bd42f5860a8deb1bd455c49db834e1bf414584fb09fe243c4ed8a0980fe0ea24edc6eb032a26840b980910bd60e645ce89bd054e31b24d0ce3f093a39b2487cb9319760a4c5e748199a4e36046978dd71a6a1a8437986eb0d9a206448784c513420244697804f0dfa069c37581950bf217ac5ce89bd054e0a441518c6d17ae2c8c883824305152686697804f0dfa1bac2fc85eb1571243e697804f0dfa1bac27d85f90bd632ea40ccd2f009e1bf437584f90bf217ac65f48119ca2348a371c75f0dc51f7e508915a8f5f086476d476589fa13fc2b385650ad11d8621e8c748deb131465f46878b7e0dda2d9c4fd09f616ca332c4110f5d182e2f98e5a8bdb159c025822d03f916ce4d389b1087a26b22c9c54321b115a6711918b1b1d140e2cf825c8963159c2b284a99a72462c6a744a789fa13fc2b385651a1e12968c58d188947104463944a1826645ca24fc4fd09fe159c2b28d7f23163832239c4111ab5104e27e84ff0ace15941f3cd792316378a1e1c4a50946446a19dc4fd09fe36448c58e2684e713f427d90a883cb13f427f85670aca050e6c3918b1c3104462cf85c280eb133460f4073893a3382038c7330b01018e06a82d080a32164418404f80a237f495280511bfa013c1eb8e1d1caa018c6ec8e511cd21bcc37584bf08120ff473f86d31c721a9c20881e480c7018c08d80711a5605cc07c4071809e018c08d84f909fa126c67e867502423732028c04f1ca239a427c84fb00a2282422d8d2b1ce601c46ec86c91c7501c60388d650a9e00dc03982731cfd01ce0278e511cd2014422d840b1ce501c602780511412488c6954051809e01c40288035006e497469540718a8e153c73f8d811ac901be30b86f480a3013c7288e6900c6046c27c84fd076a1f243ba849b0cea373402880c5019634ac07d803f19fa359489181e880a30ed43df863b0ec2387402784f909fa018c08d849b0cea1fcc7288e69074613ec27f805118e6243c649844b147e0f04305872d00de01c40398075067501c60278e511cd213ec27e8c9308e6018c08284ff18e606e466384ef0eca395420985030dc501be03184fb09fa324c08281b9198e)) (q (ReplayFast.packedGroup 6 0x79428d8a1883cb384c51781210a36099a0d7c3e7073a164443b87c10e66047c27c84fd035e126c32b823f22b506be00282c100e207948c240ed800a0b04038859108ea127c1d180ed067615640d784590026010c89383e70a5e21dc3e08733082618e222cc005058201c4076833b0ab206bc23a849f0746164401683d707ce21dc3e487c10e8a1ccc2099173023607c431c82190a5e1e6a209c591023e195c33a915b0482099a0d7c475093e118c22c40ed88ea127c00282c100e2119423a849f0b2208fc1d38413000a0b0403881e50b2200b448684ef074612a432b865922e6046c1eb83e710ee1efc3e487f30e9a1d14224844b01da05040d744a98b22047c2c2883b0f8e21dc22cc3d707cd0b0627e84ff095100162c8811f0dd61be40f1854304720b0424f8459067618a42b4865b096a00141338679049a197458b465b8c0e00bc0f2846503d245943b8811b108e16ac3154629805e150c6f5826f107a1dd42c9456989fa13fc2b4445988b2164411c81f5096a078c250824d15d51166160849f0c52118c22f83e707ae1162314c5910472079494c82670962164411c81e5005e42ea160c4fd09f61644017811f08a645c400e852f224e0b022bdc58b0b1e12946bf43e789fa13fc1f344b583ea150c2c8811f09fa13fc725849f0af6462c314865b1bc601cc71184a104ce12d4709465b83ea392c24f84ff09fa150c2bd918b0746164411c81d3023e0eb420483fd08b2388c7068aab093a384c2c78ca91a7610fc5a246298676117423084588af707d4725849f1afa18a419d84610af518a60fa8591023e18a46bc80731b1e128413384b51b0518a61eb8d7c88b3378c2038e1883cb032c0648459093e187c0f2457b87ae35e2258c11b0341116627e84fb018a032c22c849e882713f427d86070c12127c87781e48583384c0f9c543046609cc90e81e883cb13f427f81f2835f01ac03381af0092011c314847a834313e427e86750935047e2b2856709f213f40d0811f082616440f2807103ea12c40998409047200bc24d87650cae1da20f2c5650ace079419d855f023e104c1eb8d7d074a068448685630ac2144428b86fd034e13f427784fb005a15ec25890df0ed61dcc3b887950fe61d2c42388670cb6127c877845322e236a4062801f003a14c416082170662097436b465b8196119422480ef089618ac31681050cb61a04904482d82be1a9428f457b823e104c2b2856703420f5c28dc5191af9079608f84130aca159c0d085110cea39448b9849f0b22046c1eb80cb005a35f40f280ef0e921dc486f84b10a33090c76d41e5823e0794209411f8aca159c457811f094f11b423184a70675047e45780350aca159c0d0890d0ac6144428b85190a36157c27e84ef09fe212c19d8675076a1efc3e487f30e9a15ec8c59127008a16444878d6f1712127c065844b08922c04078872d0282041423d811f105a027c314457b915e00d428881a10aca159c425833b0cea0ed43e487750f7e1e5428b855f1afa219c4878da90c2e0b3c479801d0af608540f482430961243e27c84fd019236bc580486785aa0b8c6d480c9057d212e4578035109612c42b285670342158c2b085110a2e157c428865b0af6243c6be912710ce01142c889db81824a5a487c035076a1f14423862d10a20be448684fd09de13fc8c58243121e20c43d089db1b520b741718ae293b700d41da87bf0f2a032415f92611601243e12184fb0d022bba486c4fd09fe33148c58cc29097144428b884a915f15942b381a10a22145c03881f50962392c2508037093e0cec230884b90a20ed42bd91ee894f394424f4311908616ba0f9cda9231635ba0d0c5670aca099c28884a7171216440d0831101c6048450c849f03e6104c50381e587ae07920f9c0cb08c607ca24fc4fd09fe36148c58e14862306842b3856504ce164412084a70a221bcc375807103ea12c424f80d5213a00e4017811b05aa03f40f4817302ea1dc43d383110cae18dc03986d28343159c2b282670b2209042538b890a22157c19d865d109601c40fa84b1093e00bc08d81e90ed21dcc3b887650e86211c204879b0342104c2308e1490971bac37c867909f213f40718a19093520b627f8bfc8343144428b81a0894f159c2b28267105a129c2c881211432212c37586f922e619e450381e58aca394470a846308be104c20381e49097159c288855f09fa13ec27f918b224e35bc66883d7003a032409084131602118c2298d84905b068c37c82f30ace159413385110abe038c37a84b1046e127c08d8591005e07a43b987430f3635f403380451023093410a479ba24e0114033459189fa13fc672918b19a1127e2b3856504ce038c37a84b1046e127c8b986570b221d943b48037005e104c1eb8ce48ed3159428881e90ee61db43e387330b1217a43b4841307ae384a3b4c5110765127e37584f909fa1be41d0c6790935099e27e84ff1b7e462c6b94005880600143cd807300e2013c37e81a709fa13fc19d853f04ce167c03e825b08120e848c5828a8743353c7098de3006e0ecc508827284cf013c19d853f00e213f427f82672316353c7068da91b36074c1d086090b2e20ac39982731c25099e0278071067614fc69c8d7f1ade35b40e983a10c12165c3b4877519a2094611c92a2800b1e6c03981f500e2013c2af851b0a32) (ReplayFast.packedGroup 6 0x48cc93740ef8fbe0ed2007c00f034207947018073001e03bc0d08d490066047c0f98dee83cb003c0d08def001e03bc0d08d4903ca001413380091bd243842528d990b1609a46bb426784de36ea0d0c0ef03ca001437e86eb09f213fc133804d05f6068401683cb0b5214f42fb83a11a9617a441d8c77193e1d0c21680648743047c1d043cb85f639441e584091cb50f2e0d0800509f613fc20383fd081239dc71f89a109450bee0028267009a03bc0f28e5109f213ec27f807315560bec6b48e5b005e101c1fe8e771c7e26842088da7190a321c3ea84310e8a019217dc26701de079408f82fb074318a46ad42fb8a7a00146a588350e5e369c208811f07fa18a46aa42679ca2001427d84ff19e6102420383fd1556340c67b8ceb19e217a4208849d190d03be0f28e51017e069c27c819509fe01c407181a101de146450c90c722e6099c17d8cf319e2030c2f985b318ee10b464f42fb80e204846e38dc5034e065406185f3018216ca133c1a7032a275c518926901862874159892481df01c40d081e5001e394405f80051be6032c66f802d04ce36f409092af0e821d2407741e5801e07943d7823f19bd079600781e5046635220f2c2fb03ca0684728800507fa10241f3853d046635746aa8d5b199a032c004841283cb07d425081e485f708dc1208ccc8583200442a400f800a003c1608035034239446798541076a1f0439987c90e8a1efc397823f106e3922160c54100e207d472584a11aba371c01b823703d24a9c679400f800a003c17d82c103ea01cc2508d691b9e08dc1d042c185f6003c16083cb07cf08cc6b443cb806a00142a081a1076a1efc3f987cb01960bec1e583e7081635821f3c4031aaa1274225851d08e60f8a1e5c00f05f608cc160c0350a8206841da87c10e661f243ba874d0f7e1fcc08f85850cae0b042a0803503420ed43e4877503d235a2160c403019603c40f48d5508163584160849d251a45021d0c54109f213f40398d69006e07a495887730cae1d0c24d811b2576340a17dc00f000a150405f8071034200d41da87c90e8a00ec17d855903e2360410c8d03255e373a17dc559048607c2007c00f094207d406582fa86771c3c93142fb894207d401a854103420ed43e4874d0cea13e427e8daf01dd0b066b0815f1a85003e007823d03cb08fc66c41d398ee327c21689a6801f150408f800f00e2068401a83b51ac61f02007c005001e15048f98541075e1f043998d4b1ab5003e002800f006200dc666400f8a820e7c08f84fb03a6079439782c11052003c1e5843d11d10b0627e84fb087e110460a41e58f7e0eca0e9c5410b16163c2528d5503d24a9c67540bf800a0e7c08f81a30df2079403881f51a72392c0e985431b0a02fc16084a11ae60bd411b909d1ade183c17d8d79067601cc0f48d8f0ed615ec41442fb83ca01c469c81f51c96361405f82c1094235cc11b86fd0dd613ec1fe8407081235fc6c185f71b0e363c124849d0bd22c72160cd9108c211741608d78817f07940fa80711a72392c6c285430742364417d8607023602fc6bc833b0b56214205fcd911c96361437986eb09f60ff420384091afe361c6c786cd017d0e860f281f500e234e42a184a11ae608dc1d08d79067647c21d0c1e500e234e40fa84a11ae608dc37e86eb0812360c2fb8d8f049217a458a42fb83ca07d40388d390dd61be46c882fb0cf235cc11b865d04922c5a17dc133140d07961f38d910342001422c8d79067615041da87c10e661f243a683a103461bac27c81950df213ec58080f1023605640f291731b0e195c33a84ed0d9234346b982f5072e086417d8bda83cb0f9c0f28d9087cf068422c8d79067615041da87c5108e0f9c6c283a10c0e2c040ec862a83cb068400284591af20cec2a083b50f7e1fcc3e583e71b0a0e8424f8d7f093a112c28e81e507c5127e0d084591af20cec2a083b50f86210c3e08733023e100c2528d831b1e162c29285310bd216bc2c0869f0cae18d222cc3e71b0a0e840d0800509f613fc6688d83005a0ff46bf8411082631cc29e849d1b1e10146c34413809a0e7c08f84fd09f613fc208890b18e231cc6d384430faa1f3400883e110550f9e0d080e3000a068c27e86f909f613fc1d5843b21de0bdc6c18e5122e2114c0d78531003e0be41d48d7f082231c461c8643020e333c23c43a189fa13ec06580c91b0a39146b7433b806a00dc0388d388583101c6c341e58822360a0d0c1a103ca0012133c559048644520f2c3bd07b106860d0852722e2155c20382c0834300148ac840704ce0b040f2845f1aba33cc7248543047200bc026833b00ce046c09081a11b8d0cee39e87450e5e20f46d38d4b082239b41fd8e2e83cb0b046b08cf71c9e150c11c802f03ca1d1441e8d4b01d9079667b804d03ca12c403342c1858239e42328e64858311ac22f8e6e84cf13f427d84ff1ca2114c8b8801f0a620ea4160846b1ad6342472182671cc10b066b08cf71c9e38cc133c23908224a8c6d387d30ee507966e48cf7005a4aba0d7c6eb09f213f437c8a19074103b62048e76800b00142a083e70a7a10242b44005800a0b0403880ed035e079425383e683cb01c46be80e30b221bac27c84fd0df213ec70990c70a32099c50c812109362a9433c8e51093e10f450289aa835f03b400282c100e2164407181af218e)))) (q (q (q (ReplayFast.packedGroup 6 0x3f0264ec6f70dd219e413282710bd60e5464e823d161a2c8417f830b0cba2bfc4ec8fff021a289c17a4c9d84ca09c42f585250a7640547f4807d144e096c7e08275044e001a648c29b165d321e3748837072a14946548c870ab23e3c7bf8263047a0e2c7b8807d04b609fc1228cbb1619321e65488370dee1ba433c86f10d9e0e5464e8263190e31bc1548293192233165d1827f049532467f692b92015321e64e82630de21ba43678395198a321c11e8c91144e3fb2662c6e9072a330e15482a515cd327637b86e90cf23272660cb2105522c3a654c6e9106e0e546548f8f1efe0e2c5b78cbb8be63eaa654c6f70dd2156433c8395193a2d0c2f992c92051327682f92b920393246113823d1f8931ce0548c5f8382030a50cc5270a4a148c3788a1905c60b3c00e814f042e09fc1a74c3981b20b3a1accb47166a0d641af8b37232a2952502c0311033012c2f6881900c926ae0829200906f149c292853b0de21ba44d585f3140a086462f8837193a09c41328f6300fa096c13a85e104fe3d5c0038f810aae101c1fe86cf1f223e2c7c286a1194a3244235845d08223ba47c48aed1f0520de10c85250ab6090c0f68c9d04e2099441b856718723af47f888af00fa20d4639825a987317cc292853b1872001c7568275249520de2f985290a4a14ec29186f71f8e3a9c7de80c10c5600c403e84130f7e1f243e0825b0e5e1d143c9873304ea178441b806500d60ae42c48fc9008a046c1c4865707aa00a4195848505860bda62fc2190be6149429d8c5f1f1e32741318f7100fa096c13a827f1eba001c1dc8f9a800f159c0034c5f85f214ec37886e90ab615643678c5f18de2d0a502c9ab140a45145a28271193b17cc5a14b458be6149429d8c9d04ca3d8c513807d1eae096c2b3822704ea2d147c080078b0620d441d87990f8e001c1d94b45880e0ff45a24c9d8be62b3411f8e9a940b17cc5028f8f193a098c7b88a271eba089c5794c9d959a08fc7504a2f8c621b3a502c5f30de21ba42ac86cf145e31bc5024c89990e0a8463683671535321e59183631619281637886e90ab21b3c5668a05044e08fc7558c778a4e14943788a2714320d3c17180db059d28be51885590ab617cc820905f1e6611b45178b1498e709d43cc85ec98df30a41b18367150a46545fb4c5f843241048578c391d89314e6fc83b29873159c55f4a278a4a148c5134c2b86ce293a608c2a905562c641cc81cd17cf25241b38928968b1bc437486d31f163e3c2f582651ec601f4209825b04fe3d5c113868b1646293c26591df16392c665888367149928c601f81ee945f08fc76249d7855a2dba4d5c525135628bc4eb8271136e2bbc508c27f2495275e51782190a76275c5188aef0bd62e7435186a714223d647d3856708023e842c78d56962f21543314a118ab615648338fe11db218ac2b38a10940b2e745b08a0506b246545b74aef843214ec7ef8fab0ace156c8328ed7157f00c4552c62b1467012c3df87c90f821e643a2873317cd28c61218fab1d3a17ac5ce86a30d4e3eb47d3855708023e4c7d0862b0b1e1f0c42190c2945f14ec7c390570ab6090c81c8fcd1d82159c4328a11942222ba513c27f0426006c12d4a198de20d2c1a6827f1417020c12d49518732465450282b1039a24ac4a8835f12c526ae4eb89ab1416286413891451f0d282e4eb8a0b159a17ac50cd1451f55282e1138fdf1eb23f342f58559173a1a8c7f049d78de21ba436785591f563e1c2f58271168526ae29285231356084c2f1805500ba332c21149ab8a461bc413f828313560d2c1a78c8b1b46063403d8013018602524d5c27f136e1ba44d5823f13ae00ec74e49d78dd209fc4db89ab047e275a502ca6124e62e724ebca0904fe26dc50289d69413149c29182e31b4600741694a059d5e3b5c75a85eb06662d824ebc1ef1f0d26ae34589aa936f26dc1388263200d26de82b82651fed26ae5238acd15a22afc2f5835f20ad1a2e048868b232a2c3449f82ab1581147e232851e93431bc44db4925837244c2487c0af23a124360f09230905b117c416490b8a7a34ea474c7051c1d22be29e8dea915b130c8ab48a5885a480a43bc70724bd21ce0d9927090cf1c248ff44a9836612a2428c5412341212e29e8d4a908f14f486a482b86fe4a7a40ac4c92375142627885088feb1c3c43d47df8e4e441a2bdc1130af5164e01785928f7b08b46cf44e1821a38221f8c4e107e11ebe0d992168f37137c6084771873a21da3b4c1cd10e51d9638b87bc8deb038c37a40bf817e362a3a5c26d04c23fda32dc2970522229232cc659051e0a544524659915a0a34460463586ee052c1a8462b8a822192314c55b228517de932822f047a3a7a2ecc64105bd137626e913a8b6701f403c86d68b57142c3f184188b2310242fd45818dee1bc4310917880af015c0d4457b840e0bd22b4c6790ab2147611d92648a37070405381a88a33253459c842d168113be27f80ab035112d60db8126896307741d385750d1912a6262917a894f20543fa44a594f62fbc0748a0289470d5c53f449f8bfe091c2e9821688e736042fd44598bb214e2220c4d907da30ac287818d032212ec378877e887f026c21785cb0831104e03e825c87cf1c8c70d43cb83860e5a1d0c109026d0bee0d9816284cf06c490c41e58e1e495a0d0c70f0372) (ReplayFast.packedGroup 6 0xc4c6868d7912ca148c6bfc3d909161f4a6bcc293055635e44b24d7d92ea24844c188f30206190492a87130372143440f87530f42216409392610cce206601688189af3178415282930556156c6bc47d38bc21bfc37e83d52232006c3e94d7992ea24844c188f312f6040c3208713037210ac900850d103e1e8442c92610cce28146bbc5eb20c935ce11180bd02e2451414982ab055225e442e8ba282e3451415582a90a4a148c190832512f235cc2f180ab02e135ce15482ab12f202a40b8c0c302e212946b7c0f91ad735b46b5485d848621726b6c5f30be23d3a6b5cf450bd63d0a2b4c6e90dee15a42fb4d698e1e06e42864a2b802628aa05ec0bd168535961fe84229ac70ee42ae4d43855e2cda69dc2b1129932ee0b68094853332ec14c82b11295339601c8ce49a6b2af4695c299164901464f389f513c227b427b837d0c821a0402847d380b647f486782848efb1df43e990b48ef707f43bd82b4957709dc55d4cc785ca085265dc937053e2aea05ec0bd0f65290e2938c388fcb06f469547b38fca17c43d947e599763ee23d9c5eb1f51183693087b3071917d60e785250a464494685458d8682020c8fe40bd9686290c2fa85590dd21bdc05e86790b1a441c693818f039245142f886f71a22409c6638d348b1b02f42fa8a430ab216348a245ef853a2ca22c6c6f70dd219e42f88d3b204d062e4e682af13c9031e185830d158102f62fa8a430446350c687914506260c7c190824305f2156c47980bd1d52277c0ea8ecd073a14ec2f785c5129a2ccc68881b50bc22ce404d80c6817b451418f89df05f24514190831311e614ec2f785c5117222d44a68b331a2202dc05e85e11672031e27b81030c820df4333887b10be21543aa87e503161e7c4178127087e031c2ec858d066f18342b583370851355605591969a87088c2fa91450486350c32b8d549abb01f41424d57832205c430082849aab1a2c59b829d10ba2c926a1d1450be20d4c6a14d4f8382073c52f4d4ba34e14326a1c2f911e62cdc19289df036e34ac69fc495168134f64f282b3123934de8f389609a33346414e82af157534665608299164d290e69b85f492a3437423d45f592a22d0c2fa902f0ab21bdc3748679148634646938d3b91e62cdc14e830b05fe2c944ef86a3166534662ac86f70dd219e4521902f0d16441c8f5818f1a6a346417a4d3591e6277c1828b32948740bc770823b157917d65a185f5016a451477082431fca012c10c90a50a76304242ec5250dee290a2fad1451dc20be42e2868b06420c4c479870d129a34d406085f510b934e616682cf06d2338269acccb166525464a88b42948702a450480c308260cf40c781c7148534be7eb91010ec934ae38b921b0ec934768b1806492a3254468e4d27839a441a567cb71055e2b3a68ec6e90ab21bdc33c85f31a3a23ca690cb710566258268ed0290cba420268cc2011a2130e613f86f10dfa1ba437b837306ee052c0b88c3921a1344e0748b3a9a232c9414f894c9a1f0e3c686c5250a464434685d1dd0bc5340e5a388f319fb189c59d4ce582e603dc670c01f0129336e0d08b3c99a32c9414e8b368eb706b43ad4c3998720d42643cc87053e0a744a94c87964e0acc4a54951a28a090c4a84aef81220dda4a8c5f315dd20de15989628d172cdc159894c844720dc11189510d1609c47c6826504e214947fd807d04b609fc12591448d1720dc11189510d16321c5a1417782ee1432667c117198f080417a4c87990e1ba44a8839525923df2351c20109c11a2e37486f10ab21b3c5a18b470dd2156434583950d464b24818495192a215647c68271168625442ac8cc6998b0ac449549518de21ba43678951198a09c46678b9d0d463eea667c951198d332e3208666998f17c47d44cc592a23e32608c031182132a60608f86993b0a9c1518b0c990f17c47c34c7790922cda637cc6f12a60abc49b4c6f85620acc56049518ab6451410c824312a209c481f8fd31d86012c01882710a7641540608c1180ca2d1688e886492a31bc437486cf12a22d0c89f8b4496b744f42864b458be241fa4a8cb430d1717c482a433382960d32111c83720ba254419986e9072a1bc4367902f0716088c59b8c6f04c60a4c6629008844740bc1c586e9072a1bc43678b4504c640245138fe504461a2c58c4b45a05e0e2c37b86e90cf2423c5b98b710c4e2d9a4a8c5591f710cce41b905d066625447dc405180a2199a504c0a90509254637886e90d9e07b44a8826318de402415482ab14120e648ca81cd0c0128265fd836714f602444bc495183da2d0c4a88b3705662d1c1b2894d012229524a8c6e9073246540e68601031a1bc4374834f06b10cce37886e90d9e20dc82e833318de1ba4152868b18210cce41b833320b921261578abc904320842fac8490be90cce37886e90d9e2d0c55e82af06663f941128ee086672af43748a2718ee4024504895116b60ccc80948378a4a20dc6438d3704e2099464e85591ec601f412d827f048a2d147c34c9d990e20dc69b826504e217ac29286e90dee19e464e8f911eee3d8c03e865d047a096c590827f04893276374826504e217ac1ca853b0ab632746548bf7051e2eb4125821904fe3ab47ff8ff10cba162441d87c70c5532a62ad8c9d0432099413885eb0a4a14ec80a8fe900fa096c13a827f000e)) (q (ReplayFast.packedGroup 6 0x29343898c77036602a429486ff0de21bf4044808f198e07dc2c691fd196e06a457c8101021e2c1c32192630a1a2c2440f880508f210ec25e84010971331e8038a271fbd31de29286f7031e071c8038a2708260cf47ef82f720222be416b832720512e3e42e85e104ea0984137826d1ffa289c7ea821b171e2c7c5278c770de21ba4369905b09a22c8a63bc53b080e4104003905c971f415c43ac2a910e905f66ab817d16c30734686420b839a1ba469380a9198e49da0bec097157a08bc6ab817d18ee2dbc0488a610416099e47a8b9c841706c4374870b06ca0e343dc875d238212fc26c816502822e3a0bec097157a08cc1178d5718ee2dbc5ca8295037a1c5c597820b16c20d4c0be876514c21ee46ec88231fad082e5b78231043608bc577826682fb02a429485230dfe1bf40e08087011a05b41b681a9041605f26edc0911aad37662678b8296c31bc437486cf0da6188c31884bf17364a0c28442678e2e06f45ce86f1012229841b284d1071a1ee43ae826710e62d8409c834f144e3a9a0becdb723f9059e0b3817d02d11b8e27886e310e5082e37f86fd0216323c0d491fd028e082c0144dd583da343a69ccd391a1d37360c08162998f1bc437e86e90dee331c8684d8589a21ebc8a988769aaf343c69c81ed83da2d0a69cc2a51a75343e5798cc5957a0aac49d4c6f98de0a946624c6f92520aac523429992de0a64566895f052e2cba4ebc87918de2b344eb895e9a17462c88c8284989f30144c2842d184126ee11182ab1a1d263e15482ab131d251e15482ab132d15a60bc8376844723cc490830512e902f64a382ab164102ee6cf8ca2812f025c05e82230ad226ec3748d27017635e42adc2ab0526259205dc6e9220e070c693824d0076025403f855b081a07242928d870dee156433c824b031a0e6c1a985270de217142f082011a720d441ba84df07b20ef46278d0f1a1602ec4cf8935136a0cec4d84d0f91e62f7c1828a0e8177342c05d8d849a1740a41328fea989f0aac479898313020cec49749bb8a461ba48838d2712de45142f08275032214943d983b907b2343c2ae89bb050a355c209801306d60f542478636937714945138d0b189e25122b4c097017a088c2b4824d0ab6092c1ec89bb0922462c2f0841f232e26524ddc24d0ab6092c1ec86f70dd2156433c85271b9a360c1a986f10dd217841008c3923162f84366848b1375374e6c18dcf85520a4c5d14dcd85520a4c6e48be104022e8a6e4d09f205217ac8134875960610ac5854569844602f404b914510f2217405483530a521bdc061818f038215a4179885b0112023c48683708ad302a406181c1038e17d413a80b507721ecc2ae83d9214615a443a8f791d3249947be8a051ea915a62b486311b5e2b72631c33b18c536ee4ec830b161936de02c821495bb2c3458f8a4f15ba2c8a6d7c9d9161a0bf457f4cc199820a841528c6a932b26546cfc2a91b230aac4bc4cbb80f632ea6c3c41306d2180264ecd8705560a9449d496f92de0aac14982a5127121e664e887905520aac49f4d7389be1b3256ec4d11a5d217656e82a905260a9456a409790ba025c1118d911ae5290e52186310655364612385250a461bc46cf85e32496359605580c30382071c0e6818d1b2215741eb8d649b3f1bc4054827f221a030c0c681c70382358c6c8c67506e2426c1a84d7f82ae0d426b9cd9110ba025c05e82230a4a148c6b985e315ba02ac1c780c29ae7443405480c3038e0ee46cf855c989f313c11f8d7f1f712b766b98b0d051e2b726d1c05d0425368674a82271d3d367e33a832e9b3744740354cc780b2331a6c8c0970f65217604b885d0f66261242ec0bd012e14946c8824710ba342e0608d0b04fe313a6c8c2a30f662bca6c7c04b182135fe1328f6e9abb02b46ae4d0f8a4a14ec74e8fa910ba3d6411f87778ace17b43bb85829a1703049258c4f9d4228461328e9690bb28440b847d3892a125c195460d8e2206dc30641719f5609947b44097812e088c6878223012e451405e81710fa621746c147d3891e17d42ac855b05f2149429183d9228a44141218c4f0fa6342a627c3530de21ba40e083770d9a26ee25f89ba987728846978a4093772fdc6978c20866f04140818c3a83df171462740cd85f21ba42e288ef17ee23cc4758c21180a47ac18984f103761c3c04d8a0f17be22942868d8506fa040c320881f10361e8439c882f24c217640668595066d07b61518984812f05c4111855b017a148c1ec8ca3071e025c24581ed048635fc6bc41ed83de25bc00985e107a9025e651838f0ab60f6417c86e91b0e090c0f691eb06260c8404b85e11af1025e1de85290a4e149429186ff0dfa178c2c687d3090a11f40d480972312363c6c889b51376249c4d3898b137a06e46c54d918b8a36126c7c36f06d603e416680e09b1719044744d8591e63084602870f037610b46c24d87930a0a8c5794c4f854e31946278c6b0376026c216870f1b0b10643f1850c8b1b06642c6828492df36144a2828d12dd361614882a315b935e66bc8984996f32dc0cf9212996f1bfc37e86f70352483417b4ca397ee0a9c4c24ab7956e32dc6514d8397ee0a3c5d64d7985222eb24cad2d5132a0a3c4b74d7385420a345df4c9d993a21e44a241718446156c17c80bd0dd20aac1499145048605c46b9838f23d6) (ReplayFast.packedGroup 6 0xcc2a98551013e2b2a050c19705ed027e21581bd055e0aa405a86e90b8a1bdc8cb80c307b2062c0e083bd148e1ed440f881b0ea61f8420c81870142027c0638acf0cf20be456280e90969031e45188a7018e494c25a80e701ca019439f8730830701444eb85f50b560a94080805113ae178401988751616178458180a90aa6171406183d9035607041de87b5149a206c40e87e10eb210640c185c116222c6443945ab80a2275c2fa80330aa21bdc37485ab0cf20be408085e116ca01442d485c516da10ac2478499142916ae02889d70bea01445678ac10afe04042f08b65006615542d58b6c942b2b045b68b6903161c4c08281b9240208fc50c49dd83660d6c8e149c589760fdc0a891668b5710ac141cfa904623b52028c5ab0506328c02846ad87b2122c8c54283820200cc2aa82470bc2154c35685f50b56014408080330aaa091c141820104fe07dc12682f90de2170404891970186102c20181ab031a12ec4ee8a15138a0d4c1b1835506c20d3c54949c5938a183465e8ab71a5d27164e28c3a942b31ac6328c571b1631b24eecc35188230fc6218a8d187a0d8c19d49d98e1e1e9243dc63f08f516ae02885ab1b3d215e42788568f4b06e43d245ab820200cc2aa82470bc2154c35685aa8f6b1c4c28645058e2614123d1cf0d04c23bda2d5c0330aa604042f08555048e093417c82010506014415485aa8a43148431645ab83ee17142fa9197018606ac0e083d9077a16ac3d18a2318ce314454e8c5902061c4c215850d01d2469a3d1c70d0c821e8c50d89c3143e2874267842b0f6a14323d1c70d0206498443d87a30be61d543d28127153203a462a45ab942a30bc61b8a8b186630c438684cf01d210ac77e81830b5501465a180510d1522b626d84ba80a301445a1480fa3160f623dac5ab103e061c3d082e080a304040198555048e17842a980510d5b0f64247918a80a304040198555048e0a0c06181c1031a06ac8cb85f5040207dc12682f90bc2154c2d486f10b8a0f641de880f0e2a1704205840309761ab40288a6316fa2e7c5c8842b0f69014638a88ad0be610ac028887b169522b638a87e50a1a207c40d87a110b21f844568a5706ca2d62456c64124c2199c17089e70be6061c20c480f93ca2db45a48b6516e21c4c21587a48f6b0d9445646ad8356353c5c68b9909960d9443487b50d5916364ca8c8712be0a766488b6e83c7163442e8d1916de0a5459741019ba633445a1409793ca277414e89f08067290c295809713b209841378033016a040410c81e3048e07dc583827f101e4024017806b0e7e1db466b4a438a5600cc583910d0a56025c4ec826f03c604041238261160e09fc1368ffd0402093408d8a431ac52c1e295809703c604040198247049a2764130826f04da149429186f10bc6492c6b28ffc945f34749684a198e26208428649d9968614ac04b81e30066040412682f9048e17d410c8b07145e2c2419289ef14322762584c52b0202025c0f18033048e0934583829d145e2c241c485250a460cac6aa91990bc52c2618c820113b928be583852b012e078c0198101049a0be412385f504322c2450c8b4113b327643f24a198de21ba41a98a19145e0d62584cb07053a14ac04b810103c6091c126838902362c2419549d98be227620bec50d103e206c3d087e1083205f45be4b0984022c92583c52b00662d8459b47ab879a178a3c6c0db035114a617e8b32874310ac92a42b78a5614a41d041ef822e0bd20bed2611695048e5b282b312a900ce080809703de05f437491eb071208640f1853b0a46093412382f906260c840fb8b07042e09d413f803304de098440789850182401a019c9f112be2d545cd82b7036a4984081878d0f461db43aa81e7005e00cc091417d8202025c0f7821903c6148c126824706262c1c10b87ab04de09840be4b078dfe1bf437480130036015402c8095232a070c86447ab84fe1eaa407ceb104fe3aaa0bec24704fe05f20f7cb07160a265404b826f04c2078c080824704fe3ac4017826d1ffa4024100824d0bc20864293853b0772203c2ae87c90f821d143998c3925a218c4195811b092e07bc0354b079b3e2c163458b4293b314ec1dc89d9144f00dc6bd49d9a0ca17cc839480f8772211480047ab901e27643d5900693b314ec2f98ee1005e079c3b987c710ca0ee4839480f8a7617c42f58ed5005e079c3b987c70772219483147ab8a763b5c83e802f101e1dcc3e383b910ca41922b5c56b1bc91c2e5a482b3129d163642e8d19159912be2158aca84171ba40e68399010e05b410541019aae2d84080417da00e17cc804410182fa0404194c2a1054a2fda080cd57020205f404b826f04da1ba41948b0d039e02448e091bf149e12fc26c8b2303622c74385848d82821eac35643299aae05f404b826d04de040437482a9039e02448e091bf149a12fc26c8b1116122c14383868102821ab4436875d0f62059c25780e9210a12344ea410182fa217404b8d571bb62e3c080832905422fda194c0971aae05f442e8ddb171e040488581c713b2063c58f885d161a2e3c054826104de09b405a853b0dee02241948a0923fa0cf417b8aff1b5e040c3b287b70ea616341dc92590096304419390228b1b36bc1938fc4865314ec5138eb1005e0ee4194900082031784130826f04da0aa415288751616))) (q (q (ReplayFast.packedGroup 6 0x5a637481ed23d6175c2ed85df0bc200cc398817d24d2070c0b489ef1196297c2fa8b810c5e03e407485c31ad505a60f686e923d61c4c4ef81ed0dd20c841ca835324d2070c0d5850d103a1d6452a8b3b143205a20becb410a0a17840f6873110b61ba48f58389043209d42e284f10e2605f45c589f316fa2d5c08281b906fa190c286881f103620143d0882f08f211ec21d83c1077e0ad44b0877b1a4e0be493d42b589e21bc42e2809b114a1ce41ed84ab027212f45c8417d8e2614142f081ed0e62216c37491eb0712086413a85c510e602d469382b505f21e443a189df03722d3c9008d4b005a0194023804d009605f2439c7130a0a17840f6873110b61ba48f58275119a21cc44b48cd89e21bc42e289e713c224744f5837d020e19040dd809b0a1a229440f881b07b62014417873908f212ac09c843b097a27b2439c7130bc207b4398885b10e6231e4c38b3290e706e4389850d103e21640f6885b0432176c2ef827500660be459986410f4a198c1fc88bb116e188c62b853890b70c4c613820110b5141624788f30bc21cc432b85048e631cc45bd842f221a2572398c42b086244344aa4505968221cc0f686f7118e178413a910d0dd247ac386889713ce27a448e87310a09225e38681b90a1a206c3f08897119a261e4c387a4919b086417c8b39087e35f244bc94f087e2d2a439c47104ea07b410c83f90dee07b446386e923d6277c3868872912b225444b85389197232c4668538918f0c4c66748c5918a231c29c4c578c86041c37886f7100a1e8462b41ed8bae07b45a14c77837203a48d390fa98d7175c5a141ed957a07b46a14c63820a068492b84651a9531860ef81dd1411316650c89de83db44340f64c5788f2464c21d82bd0c41286e30a86388a0b1ed428290fb037213344df913513e9220e5ce913514c105a626781688bef220c43f853883db175c0f685d71435147628e85f6987730ec5e14ad5852a2ca20b8cad502e12c1e58382911779314605981a8942b19045674957942a291a14bc957052e2b12028c05115a12c46040825a95c33144570828f051a2c42570cbc305422b82628cb3115a20a545b94c43897a065c2444ad584de2b52620c0e9187b1a040a086ab10df21bc0b14c3b9782189c5dc4c39986223ca56ad00704c23eaa334c70515aa19a261bc62715d530c63138ba6983b123c4078246961f30741468b0e983b2ef41508ada973723cc5d18b8f86c60c2c4344b618186029c24f49cf939e0a8414689f8939f273c14789d4961f0a3c5854adf95be0a841468bc095bf2b7c1478b0e965f08cc10d8ea8965b1c249004b278cfe2c5e0fd8428961b2cdc18589de961308fc11282311eb5219e1308eb08d5b1ab412346df837223a431386df10cd2c1e4c9828f12d9247e48f828f12452b76074816689c7138c8ea485790ae198a56ac8570d612b3e1bd8b16956f4af43314a9d82ce21bc3584a938e1e14324a5d10f0a0d24fe2de85fa926f2a4c49b893f05420a344b4493f92a60a544a54937952624dc49c828f127d2a4e54982a3055a0a5c5934a93a5820a9c1488ad4951b03a431387a294c7045c17b4033806617ec2de803294bb2974151828d12c9297649d829115a5294e60e8e289487253455e829716492856495829714a501464b18297166100ce0288033142a07246864a15942a014401986e923d63752019c033141e28560288b611429288e0838478942b288c1558051142a1ba48f580331241288e3748051142a47ac01989de943b35748fe4a1b9a76343a073c0e7149d26f659182a3137902f654280e9181d00ce02880bd0066102c93e4a199a2629520f6c1ed159921d65cb830516a5206640c8d4a817b21d42ad887500a20e2401985550aa214ec2f080bd189e37542fa80cd04991466151842d162502f62f08275017a21d402880330aaa154450a85f50a32260c1558b408a3323cc38682190236146415589bb12f610ac6be45198a32468c4394a1590ea34e205ec875017a156e1228d79168509162ad8d10817b00cc2a88051114e21d42aa85e1048a02f46ea42458626080412240bd90ea00cc2d480bc914f1ba437b88a3862e19e2073ca61054624d205ec5c5017a331415282b101ce2574215895481cf0a94158857f01ce257205ecd37054a02f243acb6100a121ce5a087a516651df669a82a50e7f0a4c56940cd819a2612398c7e3087d17d637486f7064219e22d5c5ab05560a7c59645ab92da0a4c4ae43f98efa15aa141c43d08f1062e18582fd188104a686d8128830f13441b28d2e830710ac073c1b91431027e20591c080a301444eb85f501ce027c080805113ae02a40198183054215448cb80c30382293c1b081870b822b720c3c6e90dee0be46dd86791981060e073809f020201444eb80a90066154437886e90dee2e540c3867905f2060a0c3c09f02022e540288acd01ce275c05480330de22e6c1848183818606340e08a610b82102c2018b9d09760d9452e8d2e81cf01444eb85f5013e014408089d7015200cc2a886e90dee3194073867905f2465c2e080911442123c6368a9b18c2315c26880e907f1039e04f8c6516de040402889d7015200cc3788cc101861704048840b080606346368a9b09760d9c63140c7850608fc1198e9c813f01444eb85f503060aa402881010bc20abc56189d70152) (ReplayFast.packedGroup 6 0x96c04284bb087612fc2374757835a1c1414b8b328cb7174c2e888cd117a17de38282978206190455b4051882a44dc1ba88950c6e2864465835307360be408386f10dee0cb44ab829700a206b438284d3257e23242fb82c50c4210ec23787ff0ebe1d5c38545f78ba6174408380330bee196c8bc441593be23cc20a91f9119523261d583a70f1e2322469c61722d1231646288d194aa0d5c59a48c586a6174c2e886f1100d177637f86f10dfa1bdc8bc8c4903be07842ee48078f2212aa20ac41516810bc6162917882270bcc178811304251e46162834b14160d3220ac415100e15e43c8832b0c6e225404880f914323c8a45fcad516cd220e0c38a5a900f0b7c20a8b430ba21e4408380330de21ba404888950c6e2c343878377100e03e450c83591e460cbc8a1924b048e0b8c1a5441593be10544794873833e030a20ac4151681086e77b821b1e0110563748791039a0e6469382df082a220c8fc86e9039a0e641a98d2705f21c3c37485c510e6201a45ec8bf117a45e2439d0a110e51a2e37886f7058a177634582f6882b1e440e681070dd2187c01982df11a2174c8d48d2707320d4c20a849b0ba6174437b811705ee07840be878f074e030c8bc83d1014a0b1c0468028882b1bdc37486f1006617442e98a550e1e0be40ac8d130bba201c3aa88c5097e13145bf85bf0d9a492430a841505ed23463748d27039a0e64441c35305f21c3c5c186df0bba220a466c8d111a614e2465c2df16851e463c8894c82b71c3c0dc84f115261f946a5881b02b61ce23c8c791020e36d2463c36b168d225e3878986910316fc3674819831a0e6232dc65b11611e4647986e90f22070c883919506a6428489a81070b8a2d044ef870f05f221cc18982970dbe01423c8c8f316821e444ef8a550e1e1ba41ca83531676059e26780e921f620743ac81668f230be43be8313168223cc4ef8b3b14aa2ccc387810318ed1df60838a42852f0a5c59442df820e0b7c6684415832e03fa16fc6e9020e0b7c20a877c85bf0b7c44b4595827242da16fc10705be165493c877c8d17065c1a842df820e334447985950122165416f88f510310b7e2ca81cd05be1ba428783991a4e33e444042df8dd216540e6839906a6349c08385c50d161e4417c82df17311e4617c8790918706e447447918f222d0244bc10719a1220601985e50afa046c50c80f91102225667e8b4691033d4c2f88f468afb16642e144298ada0f6216fca5506a60dd41988b47037213c438684d116662c9445a88b922f61d541be81030c82207c40d80e50f42216441782e105be199c33e867f03f615f42144873968e13c467e86df169a28545ae4819968229543748595039a0e6438683531a4e0be42ee8b3a900f1e445c385dd14c91e4636f8b3a8ef707740f082f08ecb16849254755835a45ec40f881d0ea61d64385cdcd024d1a8e93f81a88d171df430fc3131a4d17760dc8d1318ee133c87d818122fd11662ee84588b2b041c12244198a52207a1fcc3f90831141638286270cc50cce17c830b07362dba083c10718d507b608b83330f1d041e083912503d90f0627391c083db07b408383c10d16074493444b5a17212d21e0c107224a041c0f683c10a0a125c69e45058dd210568f589de87830f04345810703da178401986f10dd21bdc42d839b03a244dc5a782f911e61c3428284150be6143c67c8b331996217c42a88070f3e176415e8621087649bc4ac842f16ed10560e886e9082a2cea294c85918ae188c92b4415882a46fc31b45058bb6177c255c8bb116e14e220ac11b22a246fc07c8a191e8e189c5a343c18916041a199c61f05ed041e0838b408247080409141698402045c091ca0905ee0b1420941078666041c24c89de820f0ccc0b483c1020e048c05485e10856465c4f341238066177c2ed81070246105425581bd0f6a207c05487130a0a465c4f9450590b2190417f86630c46315c8cb89ea8957041c05481ed0956465c4f044ab8dee1a8c4ef4415820e02a48cb89e4824702a48cb8894820f07b42ed85df0bc200cc37b8d21024634f43aa86a30e1619042158713020e0acc0de82ff12b21ed440f885918ae188c331410786fa10ac38984f10de217144a98b690376026c45281070f6a0f6c40f881b100a20bc39c8479027212ac21d84bd16d50f06199849113bd0cce0b483c1082a14145a787130bc200cc34580a9066610ac5b28b4b01860bf40e08594866706e438987b5103e318445d9155066614a459b4333969e06e437886e91a962cdc3f2835316660ccc62b8b3c8eab17dc15987319182230c29c4605831e030a282c48f07810cce30b862f06b20ccc50c441583da080418d824a878306e438981690bc20f042bc8415169e14142f9842b16ca048c5be8b4b0152332c061885f10c2070441187550f7629647eb812702be1d9220ac5c504ea17840f6821902d20f042388415015215e438985050856030c5a581c10206165652c8c7716e915e67408d888a0b23cc0f683c10a0a1c4c46344159a421c2c18284148a0b05a41e0811b065510fe3d28819199510560dc871309e23484091870b0c820e84215837d02061ed43d28d4b103e206c0ea83f9009600b442c87e1105e10fc20a80651996198c302859511021cf42be857910510f060f6820100660ad68a1824682fb07841d5861f0a71)) (q (ReplayFast.packedGroup 6 0x2c2c6348c55035a45541b380e90c4e134c43b886b10da1d4c3ae81630302049c182812318650cde02882ab05520744066894713262664498898f035a0d9c074862709a621dc435886d0ffa1d742378163087604fc0a0898d1322136425c41d1819a074419b912514190cde0e885d7141e074402882ab1241074647980cd03a20cdc10883f8866f0cdc89280cd0bae0744610433783a203342eb83f9082a0cda20ccbdf150a30a460783a18e0a0e8219bc39b05f244dc1a9927d091612fc19b8a85017a1d6a20ac85b1ba90fe62eb8c20874306b407483598c4e0a5a0e8d10d00a20aac06686e903a245444c141d1819a0d642eb8051055624bc0e891bf00a20aac019857d131216b44c4897d01f218dc07486271ea50d6602882ab130508463749150841700ec30041f983f209c41318fec83f33fa4132901c819b084406681f90bb600cc37b820b02460cac16f420b8422082c2eb8033065e445428e8af285c31bc437486cf08161b42105c20b11e50b7613782611e15082e105821100a20aa4501420b84161c4c02882a9019a02a42f0821105ba17cc2158c2f060a332c061885f0382208c54a90fb18950b7606682750bc202d402882a50552082c10882e105b90a5663b818105290b86195889717b10b760dc8a93103e21643898b0315f2274c1d08103087d084688680cc8417014415482a5019a07e42ed86f70416084409189d484231ba430f89d0841703340fc85db0dee082c091c0a90186063c091420b8416330c028420b819a177c374861f04161ba406681cd07320d4c30f8051054a17845748a4b085608441b58ae5027e2bac14ac0e923010846525835315ee30dc6c240cd91e60b8406681f90bae178402886f10dd2171438782dd0422249c50b8a2d054e19045109107072a06340e1835313920ccc452833b103e0f6c51e8805097a10ec2268a231471084617085d700a2328c16e870f05c203340fc85d700a21ba488381c30422262c49a8305020631dc4d342118a02175c2f089bb04222f7c62788968423175c2f0829504210b7617085d700a20b7465142e186b201442eb89bb06b2014415282e086b301446cf82dd8bae014442d8c9c819b23cc16e832b06b2175c4c2811306b20b7428085d70bc2313c0dd83890e1e0be428085d70bc22a4c40f885917be190466586630a7e03321acc05105ba044c10c82f905c30aac2f082e1066b10ac4bd42e18556140413a8d7c85bb044c42d80511b3e175c15dcca300a10a5638785d70bc209d42e282a306660a5420c8afe852b1c3c28c82a30666026c57f881b0f4a1f841fc421196260a8c4ce41f983f200cc630915501521bdc1088501093508461d383ab0c0a12220fcc5d700a200cc0fc915500a2175c47882ab111507e647682ab110d044e2eb8c9d00a1039e63780e6820f26f415282ab1291014601980511196041c2ea85fb0812450c60e410780a212640838d3f00a1041e4ef88cb00a21df42fd85a90ba6174408380330dd21bdc0dc81131a4e19e415d82950c4618bc5708709099a45ec40e884f0d620d4c1ac924b2291044e3be82f90226232c2fd91af020e232c02885d304222c9416e81f9091e2cf20fccb33157a190c0fc8b0905c248dc92c42dd80a2123c5a74113919601442e985d1020e00cc37486f705ba349c33c81130c2e0a5216ec10700a20c5c16e4295852a1cc214ed14316c10146028829c85bf450c1264051892e014214ec29d11e50a5614a85390cb222c214ac8b3052a22a214ecb4100a2232c14e8b3b0ba61744083803305be2cdc6e588b7164a22ec25581bd052a2af419a8b330c8247e417f88e9168d0cd60df86ff0dfa1bdc086831905e645b42bd82c701ea14dc3514333837610b428642df8e1e0144465829d1676174c2e8810700661bdc59b8dcb095629540e384cf21f6207c42c82df05f20bfc599810d23c604dc163909285bf295438786f10dd2061c6978b4706a6231459986410cc6188c44042dd966e2c9414a8abc853b23cc02881c90dd2441c16e9135112a42844658b3b07320d4c18a82f90baa041c2e282df168e133414e42df96f62d4c5cc8b5f09ee19043828ace85bb01444658b3b251207243749107020e0e642ea85c514aa0c5417c8b41164a2ce455e8b3309e21c3c87d81b306fe028c0fc8641103e206c47487a10f0a20bc46382dd04f60cd459a405193be23cc20a8051241e232a14ec705164a2ce459a8b3306fe13dc341864110e21aaa133c52f0a62178a04cc6630a7e026209dc1ad02760e32028c267082a23d402881071b95099e20a805104ce174c2e8810700661bc4374829c857722fc562429d961a0ddc07c8a190c6e225479a8f2306b2201c195426785be041c5b7829d14c20ccc5c1895f04ce086e07481b706ca134c434813b8f6e1ee43a9875d0e150266320810306fe1c140d6879f0e7220bc93085d902762c9a028c415239e10540e888cb0ba6174489b838905be041c01980f9143218dc44a837500a20cc405a928524963c3404c821905761e2c3c0912108023cfa04cd1a9222a086c55d8f0080a3105489b8375112a18dc50c80f911960e6c17c81070066014418980991256299452b81b50bed02666988d330ba21bc437b81ad0cb61d5c4b18b31170e2d6404c8103024e1d3c3a8879f0e721fec2ec813902820af41a88b930c42) (ReplayFast.packedGroup 6 0x1444ca827b057a25a44b9830b06c60ce44b6920f125a086c4b5433986161b7c4b542bd80a2265413d82a717861c1415e8bbd241e29ac1b385fb0b522f0c61d8bb901d2134c54e42bd80a209ec1538bc30e0a26542ea8bb7036a0ccc41387bb1735088e066805104460af419c82a717450ce615e80cd12c90af6111829580a20a3c148897884f709ec4b882a7178109ee148828f132d088e47991cf01c907ee0728169019a014401981fb052235e41cd829505f244dc1a9848b24fa12fc2fd8989110e222c4ba897f12fa16a438291790a52189c43586b083f703940b480cd175a483c06680e50736014414a82f917622e8453383a1174d0396066805100661ba40b0828d013203940e681fb04462bc20fdc02301ca1ba469382f9039a026489a805102c20a34066803303f6088e30f829c83f7292c0918aea81cb01440b08291130602642ea8023226a1a7c0288161052203342e284f103721c3c0fd827b06d624bc111812301c909ee89a8051052224bc374839505f207ec38781b909e2175434f805105221714091827b01cb2214444897b12ee25d4127813f0206039213dc6e9073206342ea85d106fe1bc41a7916912f625d412d808521ee028c08184bd066226020fdc5d5226a0144148828d00661ba42e286f703f60a548838395031e0d4c17982f512f624bc4bb82bd03ee028c127813f04f61e1c19c4295862629720fdc5d10de21ba41b583950f220c4c43e85dc8133008c0b480cd013230843748d2705f244d45428123181d0396320837f014620ac3c4885f106609ec66586630d0a1a240fd853f0a41008e07280cd02c2008c14a86e91a4e07340198415053a0cb220ac6e900a20a3430f8af0852b0144148898281cb008c0b48c208047008c0b08169019a039414a912d082a02441ba4415819a05a40728295225a0d4c3748d2705f2428454486df14f90a5602882910dd20a5420a82f914ba0c4c4c481b9052225d46c5897c882b441c1ca81c306e90a5614886e9214224ba072c6e901320734693839905f20d4c61486df181d02666bc805080470564387805102c20a340b480cd00661ba414a81cd1a4e0e6417c8375024603942ea84150046180c04c8c12866313140a090b6813305641ba8331024617140dc870f09a245ec40f8859103613c45ed88e511ce2ff43208ccb01460262011c6f10baa11bc2e8802322f111be1bf81df03c2236447b846f11c1008e1bf8023004e23e446d88e304b60b3c237c4d10206028c2ca8350882b0c4c57540e582b21ba40e6839906ea0cc41a98d2705f21c3c0dc84f106fe171447788eb18522bcc268861f22f61d545ef881f1036039432081030f422164417866324c2176433e867f0c4a2c5a14ac15900a20a440b480cd00661ba437b8d79082a0be411183950ef629744458375052a45e220ac5d50e1e06e42788051052200cc2e2898914ba221c445897b110a22242689179014645ec301881f103621643d4927512ee0a544ba86410132332a14ac6e90dee0c4c1629107031e0bca0b0c0cd1756058489a80cd14ce05a40668415052a0c145d04295819a0a5220ac6e9082a349c17c8294887f3b941328ef4882b1c3c01986f10dd2171437b8bad0ba217542e9829505f2441c1ca8965174a06340c78353114a0bcc19d83db02fa12f45d44161819a05845d542f1812229d20b1c09114d9058606681610dd207341cc83531a4e0be40b142bb8ba6174444d889906ea14e492591a90d150a560918ba682c305a4066816105f20c143748395220e070c0c78051006635e45d086f70ef60bcc46b82f106e9058606686e9052a0aec5d38415232a0d4c0b08baa882b24b453a8a6914e20cde0dd8d8a85772e9c0918bd307422ed214ac0cd00a21ba414a82bb14ba0c4c883839503860d4c53a86df14e10aee4b58a6d0546070c56c8313220d0a560668159174e03a406680f90c6e0a541898f2318722ec214ac0cd048b297402841d197a22f24091c70f024505a606681691b9e01420b4c8f302d2033412288f502d20334122913306a61ba489a80510526349c17c8a670e1a2e9c14a8baa82d323cc0e880510526033415486e9048a05a45e191c1078212fc26c8bb9187629ac5dd81ad06ce03a48a6814110dd07460b4913706a61ba406682451a4e0be401985e50afa014414991c1097e33e45d882930b5a30c484085f30cd105a62f280cd00a2374c0288293175609143748051039a0e641a98d2705f20a4c0b1cba702c31b7c5d841238372133c07490fb18ee20740c0875902c1033602885d7019a07440918163144229041539125124d058e09181d1019a014415482ab143e4494491412382d20aec47a82bb02c6074406685d700a200cc65e8c6505422c7c185871118c2175c48b91550bb61bdc64f81b70152030c09181c1187e2acc081836101d2182a09dc36101d2132409d416982d2449415dc5d702c6074415d416982c6074406685d70bb6014401986f7197a245c48a8cbf18ca1c148aa8363054e0a8418581b7136a2c7c1c687b710b21c1464f86270a0a495c3208caf02d230fa0b1c163066e23d402882a903a203345fa433783a2367c0284211a57a199a0b1c16318e601440e882a90556058c06682111325058e0e88033066e014406682a5055244940b143f98c4e2fba0b1cc610bb61bdc6338a99120a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2932356c07725411a8e7b98f6508c23daa345c46708b63b72344c2770cb11a165848b2f1b4119fe2a58fba846f3c4c79184611e35088637886e9043f101c366421d843e087474f8e9504563a6210ec221046e0874754422184423ae210fc21f048208a411a8f5a843f087c7aa822d1ef9087e11c821f1f8519f62a385411f7119a62a185490a9e41ca32dc0a9235108861108ea48cb308b4502462d8c5a11b4231902c8c5b409423290208c17087c30546258072009a30fc6070c59182e025860482c309fc0b04605805e43ac0f445f790ca00c46cd43a183c20e822eec03508da44422eccec520ba3e3c82085d1806218ac8f48cd68b030d6c6164297852e2a620b4c58102d117163f185ce852f31141ad8b6c851b0c1414b4169851a05a22d6cf4908c23ce21abc357151e0d5452f459587da108a1abc36106ae2d7a2c0c28d036e06c44e3457b8ada1eaa29bc70f16b60792294c627099a4782290c3cd091114661e884888a0b1d3441e44e18be617c484743a1874200a214ac6ff0dfa0a548cd821689570aec69741778e1e18fc0bb449f91e625e41858920891b153c513446f831a143a214cbab053e308220cc5f30fe9105637886f718850fe61b2848c87830d3c16843a18dfe1bf406c878c871b1c541c6433781f20382178c56d07a90b7e82b82c78bd6415215ec2bd0be617ac76b42bd9daa17c477042bb82762fda15ac02f21d90a7650b82ff1441062e0c59206852b0164051428d837a06cc0dc89c2848b426c12341678a46059a0fdd0bd049507460c7887282d3287c0d68a9882cf14942f141638a8e304209dca8506ae2faa051c6ff0de21bf437480a2822701ec03c81a8808700f404a40238086008c089802300860912011c023092e008c09d919902c505964338ea082c700cc01180430bca44546aa8051054a0a4c56d8ad70856465c02880a502c2058c0b8413b8046010c09d919900a22bcc1468bac82c7166420484290bc505862d0825a8277008c0e38d550ba6030c05385fb081203de1ec849107a9026604181a880870144021809901ee0a9c154898481ef0144374802323d602646c8805100861ba401191eb1946026601184970131028e8b782168133008c8cc809900a20aa4147804317590266011919901ee008c37491eb177a3554374802323d6010c5db80a30bc61664019805100461d9402186e923d62efc2158098814700cc05140f78dd2008c8f5804300a20a4c13a8d82814715bc15a40438046125c8fc85d70dd2008c8f5805101ee09ec05185d500661bdc09d84e1049a04542488043101d04ee05185d30bae00cc125824d0247085c066c0130229028e18c82f90bae1ba48f580510246033405141238dd247ac14a40f780660b7c37480330bae008c0e383190539033607b82a7037a033207bc96917862ecc19b8bb8819b25cc4b38d8b12d5028e4b682a7160d008e0518051004603344fb8293141d028e01180cd00a2028c4e8828d13ed028e8fc80cd03f600cc09d409f831a306204cd14302e1008e04f8051019a374c011809f013223ca011c0a3013e0144091828d02d22bcc04f805102d203346c180f7004623ca07bc6e901ee0f040fd40f791e61ba40fd8d2705f2187c04f81690831009e06b80f6804b009c01282c922f1027e04f88f2827718dc2ea86e92286091c2fd81dd0812023c04486ad07b2126c1d3847d07a245e42c0849f058e00a2072c74b1f0e098c7b4409fa3f2027a051c8f503f5027e0fd80a301ca1ba404f85fa8147028c0288123051e07ec0488a7a814707ec09d9285097e03342e8924b0baa0144091828d0dd20584896815d06a6058c57b861f09b2304c0d6837f01d2301c60f8be309ee028c0a081030ec5058e94286e91a4e44b467c85d500a20a340199143151a058c26c8c0a82c71ba42e2816315d6187c5ed41638d0205042798705035a0dfc0818641106620ac5fe416180a2048c1478bfb00a2048c147815902c20ddc31b84a501f20fe479a413b80a2048c1478023027605861b38bfa8277008c0288123051e2fd4028828f17de1c3c0b3412383f6048c066816902760244539413b824605a4066813b17ae07ec47a8169019a048c5ea816103a20c2c5df413b824605a40668bc900a20d9c0b480cd02462f5438281ad03f61ba4269821b01d2189c5df8c3d01ca2f3426c91c0824723cc09180e5239e07ec09180e5250a12fc89683530dd2349c17c81cd019a00cc90784d9027629d45368a6f0e0a189c34086ab10d62164282864114d2214c15d413b83f6048c0729285225a136425f80cd06a606b45d88c39174e2ea43828c40824747e4479812303f60334028813b250a483c25f84d914ea29ac5368a6f0e0a06dc1b18b8f0c4e1a04858413b83f6048c066816302760bc20b1c1fb019a0244538413b824607ec066805117460c2c1b186df02c5048e0fd80cd00a2048c15e9285097e13640b28bc317962f3c388830b027505960d6836707422ee45e28b8f02821ee43ae816487431c140d680e90c4e086c61e8bba857b2ef45e98bc704370c2c10d4123819a0af45e1830b02462f2a15ec051035a1c3c268917b104e1eec5c7881d0eb20d9c56e8bb883f70af40fd80510522248219cc4d124ea1eb43ae89dc857b03340fd89f68447247c14882a713f107ee0668223057a07ec47942bd852a) (ReplayFast.packedGroup 6 0xfe38d85fc800707c401f882700060ebc45685e907fd07c61eb83e4807f0f941eb882700060ebc6fa882700060ebc35085e90a7e09cc27b84f108661fc43f687e90fde1dd440b88411076337412888770b5e351c23585151a2a160c01f821903e10f964138003075e17a427b84f107e60f946f043f3800617a427b84f108661f9c39783c519c6129c3148d4c87cb0f143e787eb08650ebe2f4853f10560ffc3f487c110ca33a41d7846710ca100467a4003904e14fc1f280031c020fcc233846d08c239d46968e6b086a11f471083c510ce21f221ac0d709ea13c422984d909be32cc31284990c4e32c21f9c53f1c0213d427883af0f7e1cbc3f983c5088e3884735847d07d6226c45443eb89e613d4649400388160f940018df50806379c41384f709e60fac1f9858b0a620f8c44488950fb10fce1f28003104e102c6fa83eb08ba37c42358d1501ae100c6f3827309ee13c44298d9700ee1f643e687e9078a10d42198de1016a1794444847d0b86186c22984e307e62fe21f5c3e50006100c205827307d637d46f384f709e613c44298d9700ee1f743ec88170fd21354219869f1cf50fae2018de709ee13cc278858b07d60f8a26bc03b0129000e201840b104e14fc13984f709e613c443483af10f61efc3e487c50f8202d439787f30eea205c3f483c5088e10cc2f280031c62382c71684d709aa11f40ac869f0b861d9c298845119d20fcc12880950076354a001c003104d21a623380031c61219e27b84f311310f9620483e490a713dc27984f509e2104c92591cb084a31ec2458c8487cb13dc2788d0107ae388443783c4800714fc27b84f110d213dc27984f100060f941f5c8530fb101de27b84f300ee165c1f5483f8b1e21cc41f85ae902721cc4098876894f17a427b84f108661fc43ba825087ff13dc278887308661fa43ec42738772129c433888504e60ffc6f342738aaa351c1398dfa910b129c43384f709e2380445887e7110922c63e58873115b10046f344a790ce37ec43384a7104d222622e846b111237c2253cdf5115a149c25384031c0122b62938df5094e38042aa8d4704e6379a44ac7cd078a3782139c4f709e613c42f984330fce1fbc3e5883b07c6145413944a789ee13c42f484a7086637c43f387ed0e5e205c1e288771bc211ac444caed1a29219e41385270a76222444a8867116200d44598467075e1efc45687f3088d22ce293853b1cea349441587e70fd21cbc3e083c5075e385c2308aed1cc522c643385270a7622041d988ad8f7e1f0439787e9078a20ac73a8e6b1c42119c23e8451115313dc27a840d07da31c2415c4f709e220aa433c5550a7613dc2788867108a0ebc2338d5e912b209c29d889508c2111c39a87c5075d2256205889491331f3c39787db0f7e0f9400183b2912b209c44484bf0a4e13dc27a84f111320f1444a846d076e1f043f484330bd239ac710847d08a2226e26c8c94913314ec27b84f309e21f3c39787eb0fb61efc21983b30bd2000c1f2887c912b149c27b84f1112a10cc2f48e6b1a5a2bb471048958a4e14ec27b84f30fce1fa43e587c10766000c1f28895080238b45768e0a9113222441348958802346a445c17517f1222629d8cfb111239c423380c110f5222629d80311102399c29384b3228e34a42368888896712cc71b88650f7e1f2c439840b1cf9222627984f509e2324c2458c98910b17c4219487789e613c443b488188c20ed48d9844690fb39d42008e3c888f13cc27a8607088d21ee27b84f1086a1eb41d744a789e613d4303845d10f6129c223487b89e613c4350845d09a921de35084d490e713dc279858f07c521c603287450fe121be3e787eb018210d21e2c4f709ea0f12434c3b310cf1f04429c7e910cd204e3e58812904f209c741482b8bd210ca413c8271c0a20ac72088530fce13dc27888678be610ca429c4f709e61f2c1f1858f08123a1a415c82b1d0e209c70284f709ea13c474185e907ae10cc6838e250fce1cbc9454833891631ea1e3c04d078d20ae41383fb1c09209e68380c109ee13c421a87e90f8218ac741460f8c1e0afa3dac71f07291e0e2b3804b0f7e1e0c3cc924488f71ed491d847a8a171c4c2854821886210bc601480f839a4772403c3850c921c023ffc5d70eb91ff601985fe8ff7425410b47f58686490a3f1c62711e51f0e22e8f948f7311847d747b78e4e46aa3d6c7eb0f85184e30986110e011eae34983508d531a0426386a88d2f0d34070869b0d2e11423d4c4fd09f613fc5ff8c01087a2ff23d2c6470c8a14e23cfc721231e191431786788f3b18fc333431d863a476a3c8c7250bfd141628280f08f1b041443d40698e2601a23c5c7190d9901ae1e6925080d306ec218850c800301ac00080688ae315c4380478988b6119c844414981ea03cc1c3918903520524905410d821a04da3c3c551256e170a3c2c61508a11e06291852d0b851df659a879d168d1d9e2cd85c28ec71bc437285f88ebf003c027475d8e4217fa3adcc0f17de0acc4be4757809a17ac29e823f145d1d5626784c1155d19f62a7867c8c4b05d4312474f8d2222b20f6c65303d9138e34884e283df194c0f7474b8aea368a1f8c69907e10f0e27983c28e7300dc0f947318a9e1d9a23bc477159912be38988210a1511de2578ac286af041423b429786ae0a5a385c1bd0366)) (q (ReplayFast.packedGroup 6 0x1b8a1aec8f7116e210c0f081df06c60d9c1ae869f113d214e15881db03ba077c7b182771ead211e26988fe814307840ee81df06960d2437780a084d33ef47ab82691fa9210e3ce8827a25a22dc476829305611e763ce8887053e0ac23cec79d11d90bbe0f081dd05dd1e760108019244e025236cc6e924690ac615888ab03ba076c12342b191aa07740ef90f105611ac63d583708563235463088ed0562221a1aec8c112120d7447e43ab875605120abc157104d1abe35886d90d5d1c5616183508c17153c3054671869a0d242d2924a8797052c38a834f0c3a1b94167831307950b063ce82c10f1919ae33586710e012106606843112f920ce26484d3099e32e2415c35f17f5209e0f081df0d360d42222c643088920663908678902b1c248bd47ad80621eb223cc43d08f206048d847ef8c821fba3f8c6ef0da11fbe18288c28e6f121c32a4445887a288a1dfc3bf088a1cda3f6c71f23d51f9e29f87768fbb06e46a547d98a8221442b291388f9b1c7c693471586d21a7a36ec30d11e5147e054844c87f300b429f851e836306c438a83f8895f10ac2e584ae8d3f052c1a4430f86fa0de418745498dba1a7a0f3c02f0a9233240f347bb8e460e523d6cb4500cd1e6e24e92928eeb1bbc367476f89a206cc3848815247245ea39cc3690e711d3e0e19268874f1c7c1b5881922d10e961d283a707b1065e0cb818f02f51ce684c9194862f0c5c32482f3031e4422331c63f061649bc16086628dc306fc64746dd86ca4a3a34fcbed251d1a662a8861a8d2b0734884467f8f5a10da33ecf8d044e3d5a177c31505dd19a62cc859b0e0118ce081830524b1107e0898c5084b30a2c1438191083e096225ac4b507310ab659b894d055a2af2316c27d234a140a30dd1550a72167c36b40bd817a283a307c7f507221c022fec5fb0b1916be5ef8a0f05fa2fda2c9c01f01f5138e334867d1f3614f47cc44dd8c5e18c429c44db89b617cc6bb44dba0c617c483942dfa12e0b7a26ac28b214e00cc2be42598b3e096225ac1910515001e2a08006896711c422444a78dce1bdc2ff42598a060964040828a82530414094878c88df1754178445981520a2a108c0ab0421114e2cf841281db182407641c98ca6298a086c1c902191136100828a863b192418e4447863e4a02191c7230645110627e922885a7186416944358aaa093208bc1170ca6431417b8201065d10ce0c58a44884f1c9c1ca441f86d60e621ffc0a914121b5c0d485df1b6d0f4e39183d28133095c040809887f73c842319022846f18b411b40cf819e183a1fac5470a82152c84741ff8a8219fa0f5c2fd13e1050e8ce81eb1bfe365467f8265028507ae6ba8d9503d609846c08d4483d735d467f8143870e2c92076c56705ae08ac2c288350f321e540ff800d057d032667b80ed1ac201c401681430192013c08f8e4f0dfa069c375819509f613fc2ff80c30be608fc060899d1122224c03289b10e7a1d1439687c9107a0f7c31588af07f638ca076ce4f009e0fd40f58df719ee164c3b7884307fa38cc42380ec83d7153c01b83f503d50fee6fb83fb1ced050e27e84ff009601340a143f5809e0fd41378e7687eb047c2048df70e72393a064c0cb019236cc5c48e6487e71c2452943ab9016200a1c6c3870bbe1c020c4d1790bfd05fe0d991c6800713dc00183ab09e60fd427a883280070fd41d580030c461b8427b817f03121b7427a84d924fa122c24a849718e231346408a2906160fcc55b8663153e038c43081c509ba05340bd87bb18fe0d4c1c643f589e213dc1d58c0282a305540a843f381d22ada0f8c1f109350f960e6839283e30f340f8842684e70f3413943d3862e0f2a1d7c3eb0a720fd425d43ab875e0eac27984f508823052191c32303920e5a1d5c3ab075f0ebc1e983ed20a50f4e24786f707a6067c20f8489000618540cc879b0c66155c1ec43d3875e0f342ca43ab89ea13c460b415182a200a2001c4f309e20fcc0018c1a84e7108421186f703e3067c244400383e2000c41383ff04e60f9421084230de2066425e427387fe07c41d5842103e20ffc1d5843309be09ca1d5c3d30006209c1eb8dfb19f6152c23384b31ce109ce1ff83d307e609cc41384f509e2305c1d5844d091e116448c8627123510ce21084230de22eba20ac15723d90ffe1f984f109ee300a1e9c3f303e209cc1ff84f709e613c463a89111932244c1e683d3082a113422c43ff87e613d42788c9487e7125424584f309ea305424581f1104e0ffc22084f709ea0fca1ffc71d09b611bc3a743d388421dfc23e83d3033212f41f5c6950d3214e2108c5d50efd07c627b84f509e20fac1f683ff18fa07c424a8c8083e307c40018e7107d60fb427a83ff09ee13c463e927d189a209c63884f509e213dc63e862708d6320c0e58a29061608421ffc3eb07da13dc278848b18050fae0f883af07d50846370817f03121b7410843eb89ea13cc2788ca724fa3174001882707fe32ac1f584f309e213d465386e103121b743138cad039613a451a8aa901d20c2c25a866687ff13cc27884f5092a329a0f8c82709e613d427881f107fe329c2728c93195a189c24a8caa87ff13dc27a84f109b20fb463e43f398e232043138c8287cb0f5c67d8dfb1cce00c42a5888083e307c41d7c4f309e2122c60d41f189ee13c426c83ed1805) (ReplayFast.packedGroup 6 0x13f427d8cd51c8a33ca029c05303aa032c08f839f09f613fc42887d90f7e28cc2c587f30e5a112c03683e1075233aa0cec551033903be32b80ee88eb28cc3b8431d803e097217ac5590df2068c17a8617059e005c08a4249844a276a114c0910b1907d62f58e0281e300d451d80f0833b167c36385c281fb2cfc5a084c3168d01ce4498c748083067423a84c50452117c039889b03ea01c402080f901fa007c12442f78eaa32d2124c75f03ee1be40d1855700820c7417b84fb09fe12841eb84990492087431c853107521bcc3b082d71b8237142088dbe8ec336b46d884111b511bce27e84fb15f610f457e44c58452116c22f847503461be468b84a11b7a337c027875f00e208b40fb82f5049242746d282d715c508a623a8e51098a37cc2348d230942371c679804f0ebe08a431544c588ea01cc44d8e511c920ff4717841107ae385223ac6eb0de612fc26286cd080611d2262c073098a1d848fd44c589f213ec41984c50982131c55a44c589f613e44198ab1099a2ab223ac073033a13143cb84751137226c264889c8f2f390c22e8796913b13e427d84ff1542133c6424475882211d422e845b1c4e0f5c70347979c5e392c3cb447588ea119c3cb8e4b1c2a0f5c6f944759cde11d4713489b89f213ec27f8aa309822a82262c4c51c92392c730879788d607d2262c45d1cc1067603984f909f6303460584c514f901ce27c84fb0f2e01cc266842e80e702440ce807309f2226c44e8c2509f20dbc5fa489d89f20a9c4c1489b8f2e024427d84c11302067415384c100e613ec60f836f17e51e5e3b08091033a01cc3cb8bef06de304a3cbc2a712f91d8627c8c0d09f618ee2618c0a885f131c60d419d833a13e45a0419d967613ec2608b3e80e7226c039819d099a130427d8c1e833b226c039819d0986304a0cec4fb181501ce44d8073113a13e421784c7181901ce03984bf032a06740bd8e4b1c9101ce44d84bf032a06740bd8e4b01c6024427c87970c7610bc0398c0c885f13e427d8c1a80e713e427f84c7191a26e42178cbf155610246f9846700e639ba31dc09111361e5c27c84fd09f613fc31d8c850ec231f231dc89b033a12fc0488797032a05ec31d8797113a038c27c84fb098e117422d89af085e32d4555840900e6381a44ec4f909fa13ec6598cb9087a32823cbc4ff0f2e13042618c79085a26a23cbc4fb09fe22742168796913b268c26689b2913712fc0ca819d02f61bcc37586d30de61bac0718073252921b608287dc90d7012c02680048f630e0c27c871d0d2615b223cc86d0f6221ac40284789133190c51148958b6e16f429c4893885a10bc64f431da492035484e831d01f50ec601a83b09123032c2318448911f1a446b9488783920caa07fc0ff0751016e44388b705220ac202bc05b00ad021604285a704b520be1198543005e1e1602680c11a3a33b21e4cd8d0791112e065844a8c371a4436745898972100420a45878d02130c417881b10290ebe37b86e90cf1054630a847d0aea01748c5878502a20eba000c5f3018200043a2883d0ae3162428885868adb15b42b843ab875611121d2c3a50c351a661d2869889bb0e9426e488d874a46d21d7c3a5075d0fae1d283ea82a30e940a84189874a0622444c3a5245d1e7e1d2879e8f4b0e943d24149874a05221d0c3a5074122161d2927e91030e94905487f874a43f243ec3a522a921ee1d2890c90df0e948c74869874a45e2433c3a5212121861d2912890a70e948894847874a43d2346c3a50d19210e1d290ac82170e940854109874a0422087c3a5021d00a61d280288a730e9429c4783820a1c5c900454987121522114c2290f051c560a7871483ff153c0ff410d862a04323fac07d0fe9000e0018d1e904f000c6f6479d800633ba371c0031ca519ee0018e4c8c1b000c6e1453580063672295c0031ab10d760018e5885b7000c715429b8006391a14ac0031cbd09a60018e10849f0e9413a82b12311056e1bc815a830706e463141578b96060a09cc56f0529028617e860c80432a1c685401983be076c0ab82b1004222dc1278f63003202841378138803309a4048801884d30064050913504d20ac443f829f119d055e00c809102ad09e6055877e82af055c13c8355116d09e642188de82af07840ef80a122ea22343ce88fd05360ac2010c1e103be02848ba88dc8033006445b826304c2214a00cc8b703c2077c05091750032008416d88fc804307840ef80a122ea0ac441382911119006605080192266077c0ed802106b63d8c05082b1051e0a4c1378907027316fc7fe402180320ac4010829311410086158912d051e227a00cc02100320252050c021003209e404a8279027212fc05088f7116e0ac433d928502ae093c423889c82af14ac29a88b70b860d740ed81df02ad19ee13c813911ee210c33d889f09a2240a33dc8b705b70a3c1584279812222dc421826985620a3c148888e8273028445b8843056204e414788fc82730d7445b82b103be093c7fc813908163ff209cc1df03b622dc1ae82b1049e09bc7b140a1916e0ac414781df06ba22dc0ed81dd014209a41ae88b703b6077c09c81579ec609bc7fe413984ee0ac2050c1e103be0d240a58843113e23dc0ab89010996028447d818d02720d2c372867b06ba0ac41bf81dd0816143c8068ff91fa2240c16d82790e12))) (q (q (ReplayFast.packedGroup 6 0xbfc131924f1ed23a5c0608f6f126e091c1d6854107b215d494d82d505c63d7c49b82190b1a219460888950f7e0034301825e85ff10247b241d783e608f47c681d71f0e0bfc189824706734a6c37d42ffa26e07cc14c92271d3616fc205823f0182252417f8f8a83af07cc0eb822388123e020ebc1f31f0e08f47c689370b1a3a6c12383ad07b215d494d831b0632008c11185ff0e06109c2a0839d018216342f28937043207cc9278f6303ae350400c859710ca304444a840b0f7e1f0402480470c063e2c3e587e910524a4c21c85630ac206e41e142ff92861344494429186420c4c01183810e3e12f41d3427b8eee160c1488d1c83e707cc137826d047a09ec189824725360bfc9278ec520ae4174417904c85ff098413680e51ff63ab44178ff284f707cc1c0826f04da0ce405a81d1013e0734896811309de014c053827b249e377c762905720ba49b47ea802f0a86159c0258d1d05fd09ee137826104da3ff4756827b0e9610247de860b1fe10ce689b826104da25bc2fd9225244e4844927818d0de203947fd8ead069e16fc11980c1127a252449c8943067224a213dc26f04c209b47fe80e51ff63fcc20185f304663fd42088b1283e709bc130826d047a13e4123827b016a027c0f98ffd1d8a415c82e807d105e095c826867109fb0b8c94d41f3848e0864130826d047a493c0728ffb1d5a150c017882f1fe64a6c16a82e31fce20940f986050ed6145c006825e84f713e4123821904c209b411e82f90b1a17ec92780e51ff63ab441780c11fe64a6c18d8319004609ec11185ff0e361c9427e84ff88123fc227ed1f513061b7c4c444f984c209b449b885d016a17942fd924f01ca3fec75682330a8600bc4178ff30e963ef4025856719cd08f6126823d09fe0f9442e924f0bf510ce925807d0a5a053c12b442788063e1211ec24d09fa08f47b1823d1f1a09947c7842707ca21742f284f9003210cc32b8721092a15c43fe85ff03122c3c41a85d3075e18543e5849908061e7c3118f89139e3e1457081b90f360fca27ec261047a09bc7fe84f908121cc47f84433884e0f9442e823d09f210cc0118adf012217fc32e828f0e361c945708b0f09a21c2c1f9423d849a13fc1f2826304da13f4219838b1ede08f457344ff849a109a27ed24f04e210cc9338765049a13f4213414f803200a410b814f058619c2213c937084e25ba27ec43307160f94048885d007e2c62219c43304da098c1388f61249e3dfa27dc0d500510a3e526828f149113e6219822f047a3e32219cf7704c209bc7f4924f20390fde4be892101d224ba14ec3eb07ed062e0c5829d086513160448028897b034c16744758b460ea20a9c1530051110e090823b0bed107e2e287ae87ff100c10843978322475a0aac01f02aa430425e434b8c6a0d2a1c6c1c70152014a187c321103217d43238645112a4a1a17fd0970b050bd602c805500a5090612083d7209a488c82f853f19da20d43978da707fa104482842d982d6014a16bc2d705b23d2c2338f3685b3116c22e8f3a85af16b47a642d38352020c029422d8c92228a02bc3690d3a1d9a002c00500ad08ae002856c844f001433541f5800a18b20ecc005083d07560028668835f001437041a9800a183a0d3c0051b5502660028098834700141694195800a0ffa0a4c005071904de0028148822700140894129800a184a08fc0050ff503be002880681d7001428d40d3800a1862064c00510fd02fe00290cc813b00148b7408d800a2182038c005108501b600280d280cf00143804053800a06a2027c2f90a390106074828c806b00140468087021206fc1c380a903521b8444482031439003e208804d10e210da002c00519e2001402080c9080e003c027811f10d637bc6ad80370472094490f87730cae1d0c8729172800b01040648407001e13f427f804f07b20ef48c580050d0a102c27180530e6200d2029c11f001e333455f8d48806b047c02080c919be08e4128876d0e66242c2058e02801f1bd40078053035d003e027805300e21bd401a80410192003c2038dbc801f06540d180530dea04dc038803500da01040648e51001e101c6f9400f801e08b4038812110d600b4033873d0f321ef416b87410e9207dc02080c909f213ec06580eb013a056429e84ed0d8a0bd46dc409d81960e8c090800f045a21ac01681d5023e010406486eb09f2065427d80670e7a1d043a287990e5a1d243d3883d0f7a17b404e80eb061e161416c82ff02b204f432f84ed216e1b241cb8a1e80db014c03886f5006a0104064840719bd00d60ca81a3026e003c08f8e5109f213f401a854100da3364679822b08c603bc24d406d806a06540d18137023e13e427e886b045a126c32b915b10761d0c3e380670ee204842318dc680a7014c7289145043201c412180bf03ea013c2a08035073a075408f81a70dfa0a2c27e84fb00da33cc23187a9181630245d3844304ee334c8708ceb07ba44e41da406d8a8200d408f8aa480a7451410c8071048602fc0fa804f0a8200d408f8aa504320be4684846d00a634242a0806d0c123f6c0ec85dc80a7181c0658541006a047c11383b500a62c042ee87bf0f921fcc3a68891217e06b409441f58c5245140d386fd04860a2c05f804f0dd636042fc81f5175a09dc6cc924b0a4a450a113c22708e9128631483d880db) (ReplayFast.packedGroup 6 0x123c245817d1f610396064802b001600341c380191d363e1c7c780c104ca17c47b1827d0c02012477480e507720ff420389a7084a3e2c235899d08be3e4417f81511f1103960058e9b001a0e1c0158f8f04ca3d8c13e80491dd200b47c385f1018209d47c085472256110c3e487c10f261fa421c8f811f0e3a6c0608f8d02be08fc2348d2f05710326015800b001a09d401c803d012603241388ea11f3609c47d580c11f721ecc11f862b126a1f241b0826c81933a6c7c38f811dd23e3c06085470be224d47c38e9b01823e047c6815f047e03a42fb402b801600341c382170b661024072827d08a600ac2018095084a102c0a5804902f6070c1ec918b08fa1352015c03904be00ac072859f001a09f410b840900160064201840b084a0f6425e857523163e4c7d38eed019211f40ff8fad105a3e9226acef10eb512f61ec918b091611f477883b19082303a12fc00b1dd2002c2048f8108163e2c234815f9f0e3a6c0608f8d0be6269a072c00d042e16cc204800b01ca1b5c12f8403033206440af8095049e102c0bd80d7096e10dc1318f671d2e3db41d88f6a886f3a6c7c28f8b1f120ec6060845b093a268a0afc00d150e002c204825f00720ec41318e97018200e4772809308163db40af846912650ec62018f631dd20ec42058f8a87633e1423483b10f7e1f2c356879b05fe3e24208c47d2315085e00c80330046166410b428d88220a32108c0191ee20a1c01980230b32177c108857c85c31bdc3748033004616642be84dd0cf10a3e03e85a722be16241d4428d8cca1f543e7873b0fd615ac15182a5086d088e7c385f304ea19f47ab8007044509b63c982b8847b2c641b0836314a103261c380c883fb19fc31541f383ee25144d6824d04020be46b8898a82fb269c4da8945124e267c2308463040206e4387828d131503262a88699073a170a05fc00f07ae3e0a050c2b9014215c201bc1d705561962005c26f04da002c82e854304663b1401780bf20823b1482e803720ad02fe1d685d8809301f405f816f00b2032201bc78507ae4132005c00d03e6175c2ff86e503fa114c00590a703320d342019187081217942cf826d04ea16f420582e12396091c01b8fc7207e3af42a18776806f00dc42287c90e8a01247618fd320aa0304025806480930a642af856702fa3a9c7e68fd11f963f3c060849d1281011e147888c801707cc00685d70bfe1c8437286e70e06484492081fd08a617942cf826d04ea16f4205840308121094170801900163b0c82a904f005e030400780472095002e00c8543001640e475e802f0f0a40d4023c575074e14e2005c543003200dc14c88450a2a157c2b285630ac21efc3e485390f961e4c1d39047209241146e88ebf018230442fb82b90016012402381b704790e9e02e918b01ee11f431b8621058a426c40842e184da0b82148c019052109ee2f9800683e7003413d80a900320a44006827b074e093410080a921fe10240f943a783fa00341d3827a89632b9c1548af2874f02a48cb83a6884f023c204887b21460f621d3d10d00fa114c00c808f0812100c1ec842500ba462c8518029091e0b0c08b42e1846608c4761429189aa0a2c2e0802310fa18bc17041f588a60e9c14880d903e90fa608481ae8787170c25885390e3e11021cec6bb025109ee0fe840908a609b4006827504f640fc81c82330a8617cc1ec8ebd01821ddc7e3840b080640f48e58425206e26c48c5849d08fa40ea13dc27b193907d603e8387002e07d40e1860083e70f642ba805d080610940f9918a851f03540bd427b84321cc211ec3c307d1085e2be856f0423137417041fd84da09847fd877909fd07ce07b848f0655053e025803100ca1cf43a287990f9207f42888864810b492c298852d00fa095c4b782470626085c009801d0c02364c39c400d83e6003411e85fb0f66084404f814f04c609c47b88ea11f723eac042924b00fa095c11f8fa30a6219c413d824710ba44cc5918091185509ee05a82e309fa18f47cf8ef5005a003a0a7c211013e07cc00687b3047a3e3474d8f8f029e09947b1807d04ae19c427e8f5703ae0f5c7c0421183e600343d985fb047a16344b7824706420c4c011929b029e098c1388f711d423eac7cf808501823e8c2108d50829f00340f98f8d1d363e3c7c38f83018209943ab8f63001209ea006d24f001a07cc072809f029e0734896913307321e0437287230806102c20484bb04be0f64882847d0f0e08441318f6f1eda3dcc35185f30d4a3292108cf8d1f0a3e2c7c485f3093a116c64d414f801a08f400c814f04220a3a19bc47d0fee18dc351428f829e493c0f9828f04c63dbc74b823f001a16fc0488ae106c62c620a7d24f01ca07cc14782631ede17cc006885d048e08a4047840901120f6402e8575029e0aea147c00d047a00641ce828f0423091c04f81d101221644047808908060f64108805d0aea4a6c8c580f700520b8c23e8336851f0e740f98f8d1d3608fc00681f30b7e02442058ae1051e4a147c584d1161d0e760f98f8d249e03942f98d8285ff3e142088f8285331504629427b810a3e1212fcf8104c63d920ebc04b0ace08fc018854104f5003600681d704c607cc11e924f1ede3a5c7b4823f0182097c1238299244e16fc5f3425f84be0c4c19c425f8e961bea006c1d704c607cc11e8019249e)) (q (ReplayFast.packedGroup 6 0xec00786010c52360401bc0010316039c0b4813b006e3fec132905c801f002c0078219000249e40118629228636046eb8459020d062e13182711f7e40247588037200105a676282651d5904ee7f882652081003e09d800f0bfa002c0008163807643e20afcec31d7a09ec7604151829e40fc82190390a7e17cc3bb413b8432003c09d8150806f00dc14981d682a3002c31491431bae041e29d8525249602d4000815101ce0b7c0838ead1b1e3fc20a8c26304e23efc7588d8f200104ee0058001008e1162083c26504ee417476287e720bd039e7de82651fa9039604a801f0226121408c40df8bbe0b82050c3af250d01ee2aa8110804f0f6424780208003002c8a2800b004e090c000914300f6457449f858c80f7002c8a185252496149c291803b004e07dc0cd8095127e006c00f807b132a0e541c986e70dca063c1e090bc8003002c121803b004e011c2d9809522ba080c100820504ea003c10c81f7033617ec8a18dd70c5214ec06f80a101ce109454380b1080201248bb85af017e0002050d0171d6e030405040df801618a400785fb048600ec01380470b6602548ae8203040208140fb819b01ca0e2c0738425150e02c4200804922ee16bc01580de81cf0f6407b918b091e2f82072c2710bf6372481492d71d75037e49182ab1441009e06f800b004e3b6c3a583d8804f002c314800f004e002c01d80df07b2017421989b7212e090c2fd83e51b05037e013800b01be45141f280df1b0202a48cb8275016a07dc10c8201000202fc2fd91431bae18a429d85af01423ada05fc5f1058d02862fd8dc92036405405f88650f921f043c9873301422f7a000c5fb20ae3b1482e901d212e062c32b80010ae2048441d8f330f8e0904315904081bf090c8a240cf8e321b3a023c0332285009e0058629004d00ae15e81211ad5009e005803b013e009c00785fb04e2098c1ec874b00ba090c21983e5136e40240fc85f3071600ac1148a9a80570d9c1ad8c6d22c2311a013c00b0c520f642ba8027239200842478022804f44348928c73013e07440549197001e02d40059145001600ec03e827f07b201740b485fb04e207dc0cd821904860804013825d22be406414b85a5081a462c25f848308fa123c033853309da2a4435e8509103e1e840159261008e02fc26d818b204502fe1fa85f6808f17ec15e818b1d7500ae01582a90b022a2a015c13b1869009e100800b0486086401d807d07b2017400c8029018a09c46eb8027091e462c07c8697084a43dc20086d5017e0b5c11b838b0949009e1ec8be1205237248178ebb204607f43158031081e1efc14c918b0fe6145c238847d205603e41fd8448801f3604005400d8dde1b9433c400b801e1644013802b004e003400790f1048e1a1422990a7032248940cc85d7001649042ff86e5069a033c11e80190816024c02340cf84463e32013c00f0b22009c2fd800e8193121c2b982ed0232126432a40bf83e60d8c1b08aa6804f0034007800b017e3e1c7c08403084a102c2df893f00320f642ba918b112a11f4013829d086d02fe131800d001e100c21285bf0b6e175c2d9800b003217fc1ec92110dce1b9439085752316225405f825d066d02fe2ba83a6804f15d42eb85ff0e421b943739211238a0e9c229400f801a003c013840907fa002c13a80bf1d363e3c7ab8f87044a17c47c6853d0eed02fe204827504e23d747d190ab051a057a013c00f004e00ae005800d04ea00ac1388e9b1f023d5c02582251952058a015cf9b1d423d74112814f01823eaa013c00f0016003413a80271d363e047ab8f87018208940a740278816003400780270b52002c1318211052206640c88281005605ec123887901ce12d41b3871f020d00ae1488453004e357401c8bf9049e035439c824713ad009e0548290801f003401580a9016a023c048809f224a465c067840907fa101c00587b3001e3a6c7c38f8d1f0a08fc06f8027019200b405f40df9f163e1406f8f88801f002c3d982711f563a847dc8fa3047e039401380c9005a003a072cfb51f463ec406fc4b7093a0bdc64d40cf81ca00ac05a800b0f660f6427180cf0192037c74d8f871f023e340188865047e07f414c87bf081e145c3f9918b08e211f44488f8881bf039406780c90056022400c808f07b2017401480c509c6002c3d9800d221a027c04880b504e205447d58ea11f363ee406f803110ca08fc0fe8fb105321efc20784630a2e1fcc259918a819f00ac0448019011e0f6402e802901ca138c00587b3001a443404f8091016a07dc13a80d701aa054474d8f811f1a3e247ba8865047e1efc3e487c10bee1e543c987330142033a0a8c4e30016003413a82711d423e6c7dc8865047e1f243c98151057245a409d40e58056003405491970122006410b86d708a603e407241f398b60d9c54b41519912086415c836306c22ae2072c403084a02a48cb910d013e0744044808f07b201748c5802908fa123c070842721360932064c00b1dea09c4774404980fa01245fc402b8056002c00683870192039413182711ee23a8413e860100923bd40a883fd1f4600b47d580c11f721ecc11f800f801e057e1eb8f9e82a300ac00580e504e23a84006838704c63dc413e80c90c02012477a802d1f363eac75080c11f721ecc27183d9047e1e140fe857500ba07cc20780f708fa) (ReplayFast.packedGroup 6 0x4197837302321bbc19f82f2823322541b982c50695016602c811907ce008c908802700b2011c0b68c9c823301640238027023205b61c381c702d9016602c87b7004e011c02c8c9d070e07340b6c09f03290166023802700b2046643c90f12146009c43c80eb8df617ea02cc047004e09d41588387000202a48e48a0905121bdc37480330046016443e811906e205b40754119813e452c1938678808f009c0ff8119008e0844140886319390846108802703fe429c64e40df81be0f62108c119008e009c13f8863193a07fe8868119815a011c2fd40df891e0bc2056c02703fd020e58e8a4f06762c82023c001008e1b1c35b86c10106167c013827505620e1c2df85c104220dac281801b003e02b410a86f70046037c43e88a7071e0b2c029862109020f9c08c421584ea0ac41c38067051604242b982148423009c02385bf03ff0ca4258404783fe1edc02341ff83fe009c64e41ffa21a011e000837718e6011c15082a312f1011e013800106ee31cc0238ae682fb03043194047854e24ea013c0270bae484401385fb004e011c00085bf06e5054623482d681a70b5c2368fe2808f009c02390f1040a46dc0cc85d704ea0ac41c381510e361eac87380d310dd054601385fb02fa009c02391b721e201540568275056200041bb8881072e0804102840902a107d64d0834a82fb009c02390f10402360412687ff0655058e220864f0a7104ee0dd83f281770f3c2bb4047804e17ec6c080270bae484402340b191e62f6c4ec8c0c80af23cc509926117c5011e01392410002091c101824d0402009c3ff832b040a0ddc1b981f5077602c201ad0192315009e0138057006a058c02380bb10b604ec3a781c3226a008c36b80ad000200ec6eb914302e60adc4dd817d1fde099481940bb804e00d405d8047808e47220b1c035004e09d4158800102c604ec1258205042249a40c681910dae00cc1d7887d03fe452c1ba42118422008c36b80ad09ad08468e486e91a4d058e01a800106ee058c125820503fe472405d41ff84ea0ac401185db09ba0eba0b1c027006a090c5048162810f0b241a8869b08a100d6013803503fe00041b4808683ff009c01a910d0415069e4cd842b134900d605d8027000202a40ff821106e2069c0e3803b006908461b68087810e450a0d3c027007607fc013862900ae04542ac803308b2080c13a82b100020dc4129802901f200cc293800106e20d0419e81d711ea0d0c1a08253067a0e1c0d386c309be019c23f8450834f1b340d38719093507fe054800118be0dda0fec6c300cd075e0e880e0834f09d4158810f01c211f4227840d24a2325a09dc2430642008c14341098ca2193429c40579b02009a01ac27505620e1c12983410212014a013c24d048e08140fe8321004600041c7839110b6009c02b85b3006a05b41b4913502f204ec543863702fa143c0b884e103ae308209dc38f070e09f40d4841300a614c439b403583fa0c8401185b300020c7c0138ce5048e243c02b8035034e04be16e843e806b025401e8017040a0c7c1c783210722216c1c387f504fa06a409d803508020f64212812f231504ee094813a806b15745b1803506e907f601380ba83f31a4c0784027a21a009a09dc6370c720dac043c525082500d613a82b1070e09541a0853900a6110408c4027848e080c10280a900ae09d41588001006a1bc4011827f0bb6009c01e813b06e60ddc1a581c1010d04ee26e8220804f091c01a802304fe08140134087810e0e82057c66d0ce6019a01ac001239216cc1238201049a09d4158813b006a0dc41a0808f015d04ee00091c90fea0e1c09d41f584ea0ac413e825307d107ce2cf853883af075c602842d1309075e1558334834b019c1a880d30ca905f60be818b92fa0aac607417d8fc604d661482ab131104be1ec838f020e120c16940838682020c28140b1870e03dc0a88135025e02c480c814f8682014a02bc40900ad032620c89d880af091c102824d043200040a78391071e0c7c190910d08163394064840300461b5c0cc8a8704ea0ac41c3800107b2143c8c58471090611f40ea8067096e0f0c35b869d00ae154419f81a7031609847458ef31dda3bac77785f3018205f20c5c1a50315069e1fb82ab017906963d18f091d1a3c1c16b87f91e05062e7728f691d2e03041fb40c980020c84011910d0b660e3c10183870b3e09f422981f51b0e06a41a08111002e014c29380c8829f091c1018201040a09340a7815082bf1adc3608066829f09fc0a74151950e009c07b832a829f16cc100838700021fd4281827d0682069c09dc32b01e319bc33b806681db08fc14c40d78906019a057c38702120e32025c367144900de0c981a50185003e1888838801704b409880528003002c0009144800f197429f80ec8003002c314800f02b2086400080190076450c6c08dd70a4614ec2928033006e492c13a91ad08b20a2c44680af018a24fc06b83d907aa11f400382df0096057c0a8877701824152025cea71f9a3bec06089a6800f09c4078804b1dc23b3c15e8006809714ec025814f0eee41cc09d824920f9053e155814f09b503c677f8fd91df603c206bc00b228600ec3148d81006e000401985252496116400c888d235a01f444580d702d30a3c206413ba14a421c230908e820f12141ec40e787b211f424d400f8016)))) (q (q (q (ReplayFast.packedGroup 6 0xc141ac41a9870206a20adc30b02b5060e3878182846f0da41e541b1899606c2116c4250e9508a60008b3a844302cc0294217a0b240e42368f2a82a3117c0a8906c83b321a407741d781b6014a0b1c82b17c9042694d824681a73f8c069906905ad041e58688f2807b17ec01e81d901d73604126409d82c6019a01ec229007a027418c9197015208b204ec229007a085c2ba80ea807b08a40fb819b020e1c9c0e6809d048600f48d5809f1342059204ec1cd0e4e08a48d581f7033646a44d0809c820f08a40ee8221013e041c84d832b040e024408480eb0112023c8c5802908fa308c0eb4107820e08a2110c229065e1ffc110422da53603aa104cb4704122cda114c1d9044b11cc12341d983b2088e0008abc842f071c32d919683b307648cc8217043208863a580ea842f086410b868484270bd410941d980a2076210dcb4111e6336c4ef4217a35e17ea0ecc2190bf646bc10a92110002076419792648393062469781c883fb07f44f240518002014210ac721000201442ff420d861223ca104c36514a907fe38d923f0b7e1bc43694127969e049a0fec9f506ca26fa0fac105037231dc07486db12a107c6358837683b307645b8830713e50766184830d13c9009625c8455004907265cc89ef172e2e0410d8a5e83132db45b889e516e61b7c5b3417194f60d8c544415786b629ea0aac35506c229e20a7c709231904be1a88374824728c48be41198a46467a086c3d1005104261ff85fa820f17ec18d87ff06710396886832a81af070c3ef40838e1a199a019c70f0e0a32fa015c14f0131009e0ea85c2804b1a6c6bf40238b8216e40844001805617ec0008027004a2972000c02b0002009402d80270b7a1c9c0c485ff0a5e008c190830f0066185c18b4001805616fc013802b00020dcc6c08247049a493c4d0834b09fa1bea012c091005617ec01585bf0056020c013924f00020dd40e6893f0112023c04f89a12422030c1a88025014e0784014408380021a1c01540598906126a019c24d04961554091402b80b200ac013808312de0c4c0008033007a0da46eb808502e6070c88386e70496081c10483810076016c045810b217a435c65d81d9021a008c1cd81f0806701640158027010625bc01e8dd700660216391822c806701640158027010625bc01e800109ae450c0198d8100fe18a4206831307360e04042871f015a47ac05dc65309350216041802700b200ac4b7803d09ae01e403f914300661dfc31483130496081c1cd820907b20f54862847d02aa13b2041c08f012201640e6802b0002074406180850626451404140859a4e1b9c38f877b05e60dd4161888481070164015803d0122027c0e6838103a213bc01380010722020c8df91c106ea122c203840b07b207fc083918b0d0a2bca041c02b00b20c5400083910d2a008c013808309360734048809f0702074427786530392019c05d833f21ae0dd43c780d70d6a1a3c1eb8220810700ac02c8315007a073406180a7012202240138ddf0e960f64204810701f202f4097403d86260932015c00100b20e04015802712de03943148247049a0e3c10a803d197604e419080852536020c672805b080e10241fe927d02e204bc08c8421018207641fb819f0936022c4294083863e0932015c0590056039431481cd0702009c048840708120ff424b809f232e055c38f91eb0105055e00083752396055c02c8381004e12440fa831f010507d6126851d163a2c7c5278b23162a1dbc58d4157804e0a4c1528107008e091c569410782e21ecc2f885f304c24022015c0e50c5201640e68381004e027c01592790107083c106402b81ca024404f8059039a0e040e884ef01f2101c93e840901120004314802700560dac12b810680570394048809f00b207341c081d109de03e4203927d07fa1024000862906a60dd48e581571a4e093428e87030056020c58f415781f20004072862900b20e040138391065a091c0fe810782e204bc05e8027052617c42f98bab174a055c4fb402b804e00041a98293005627044fd926313f903960008217004e07d402c896f007632ec1c083d92536092c190838f07220c7c6c0800501ca05e48a8840d0446041c24d4223800a014c20e81d8842f07d402c8001042e450c01985250a4636046eb880f04431c7c1c08089111e0f641d49105090602b4206421780b207d4013809107b24a6c8a281db00760734061888507b2074404f8381000249e4125802307220c7c1ba91430a464414241847d01f2019c19f80e083eb07d4013819512dd08560098cbb05e9084609486390a461952106c6850419035e38f83810d6e16e411585e301ae4412107c2f5041d07fe1c081cd011e024404f83d9000a0744277808903be492c19e80290a5a441407b847d01f2075a0fac1ff0d0a07d4013820d8e7e2bca0ffc1f500b207341c08027041e027c17a41fd8fea0d040b241f5804e0656123929b07b100ae0158dc882cb027408f411982ca09bc50840ad8d7207f2023c3010322011a02cc0271ba5011e588852d023d009e02387b7004e011c8868c9c808f02b42eb875d015a17ec02380ad236e067c0c8805921e2175c9238275056200040ca811906e60ddc09b916d05c607d20cac5d704ea0ac41c385b50e3616ec35b816d8212019a08cc027015a011c8db819f00b243c410682750562) (ReplayFast.packedGroup 6 0x45c2bd816c804f028c00285510c721e1c1c08051073900860d28057014600143c386bb0d66154431c861103a9001601380a3034a122c24b801300421f4c002871d0d96143c0c8808b80a211342c64005804e028c0d2848b092e004c010837722a21b940e287810fa60dcc1bb814b070a0f6400283d50116024c926834b213636041234093840246b2010d27d0e521b2c010402782be009c05181a5063e44d4009809318461b2c1c0805101f608a2049c1a500af0c7c24d403584860f6401a8194804f057c20581a501460e04189831f00260cdc013849b07b2091c23e83cd03ee015c67280d280af281c02b80b0804f098c2aa85c30afa024c1ec40218f02098c1c083130caa009c2aa824700420f640ca80cd04fe06a41f7918a82e309c40b841d580a216341c38066831f07b424d832b05ca12220afc0a3054903ee069847f02bd03360ca81d7048d028e0d280a30e42440c49f83d90eba1ffc06f80cd064d028e0d28225034a0f642ba824900ba03ec121818f1342129c2df863703aa0f3424d8403014507561ec857500ba104407b909b0c41069e0008dca834b069424781a707b106960d28d5683a7000415641a5834a0f6424881a7a35e069c0e1c6850445069e201822c834b0cbc0cbc0512421024e2cd82a103a90086049802107b1052626e87a5029100860108194831f48442eb810881f71e44245846e81a303ec24980d081c73a4479882391dd101d60718075085e3092043c455010d011e0cc80468317078427d417b83be07ca0a6c3a3077d051e1c181a4821f1b9c108410b89e6161a06ec39f0791021e06e808681db00c407641038b8e172441440e385da303202bc1d300ae069a06dcb73106e2e72049c3d90aea091a039c0011662258c14f8b9c80af10c4039401d8f02098c12b40139aae004c89b82a48027102400980f9003a44d4152401d80260074611809280672d1c52a84d11681007604982f904c6004c071805b081600e40b5808b02de051c479803302160e04189849b01f6124c194810f003a01b406d83cd04ee02cc08181bb0a1a0a1440f81f70f420cb402b84cd05c5042e02d832b070a042c0a6849b0622124c3298221061d051e01c924f029a0c4c31e8146829b0cac10083110615051e39c850281b7122437391948127004c07c80131c6a086401c8403093603ec24980d5218a45745f082a704e609da009c4090025010616780db0599004e02d82a50816004c2e0871f0da21a3424d83cf07b1004e20582a500260c4c02d8263093623cc0198093000223cc5a389df14aa2cec59987e30081024e04981970386051c8ca4013854a0e043da839507261b9c372818d031e0644009824c802f062c59d401384c61e042aa811500f6095c0098017069e0b440fd414782f61b9c0a3814d1112115c28c40d181a2122211ec23d05e60c0c17f41a38346019a18cc051050e16320abc95d172a0acc5b6415582aa2f940ab8b368443148411041ef840207ba178c2f11d95028e1218319084a0c74210842300aa028a1a1cbe909462fc21a0cbe517e62f641d58bf086731c748e0433787221caa142c2850db20a1a0f6c49b03da0caa19ac3810626047c12341b5950624bc2188a84820728340da810317b90cb60588a0682130c4c08441b591e60ca41968c0d17ba28340da8c24865b06ec3ee8a071426362c4ff432991e625f44c4897512421fbc4c141d783ae0f62193c24706364a6a18ec24706324a6a18bcf051e4a3cc474886891df10b9e173832a84430bd41728220862304cc51b430f86320c6c185c88709350c261008246860f091c19741638a92058c947430188360f6217bc6e70fe1005600a8592853347dc31e861d1915014e0298347053108f617b823d06010c0e11c82f085e73b2c17b823905e50bfe3c482fe86031f0c7ce42ffa0d6117483a42f79f6e1ee47cb42f3a11641bc230908285e31a2c764845d1da10bb631d8c1280eb130403a42e3a0f241ec2309060847b119c22d8fb2836b06d411e420d841a2af2170c88122d90ac615885b085bb23cc5a08b33112e277a16bd23b0889068e2d28345063a068a169c25f0d510b2e37685fe859301e400542c78e1e2d6c3878660858b005c67042b9957a23cc1818b3280572c4401542b782262fe2025c04b056e270a025c36100950a8624182a083ff13940ff42b786c6272a158d0cb07650aae34983708553215433042a7a03e1cc47bd40d981b20b3a00fcbf9003e424a106c20d166d0a960008b048547023c26242a180ce08ac32a429d8b7214e2116c22d23150a261448abc81b7036c1a7429981b20b42131c53104c50a5e5c38b6706ca296a149c5e105e1075e212918a82a3014422c40d981b2075a069c0d305ae11ac0a842918aa2075435985c28047008c359805100cd0a3e03680fa851b2cdc4ef8307157908be000822f09190a2e38c867885131b744ef426784ce04a2140c0512392078a13dc001168509de627882112f610ac4c1427186ce0d845fd408d8c620232137c5a50b4202ba136c6c50f0d05b61c2816c84cb2e044418b8684c7149c2e1426194aa2d1c1af8b3480930c040244041835a010212fc4c708f108f6382823c84af09041d24137837e04da0aac15511a1011e13e804684ab1c4433142538482219a019c70d0065092644a803d00b50906630805a847b)) (q (ReplayFast.packedGroup 6 0x42fc30f84d101be369c06e87d50fa2004439a813d08960f848e940df887613c445a85cb114a0dec1ed8b35082a2cfc1ef83dd0299035e065802d0aca1cbc3f981031052369c22583dd147e105a05bc4310856253459c85f3015618fc38782c10cce0ef442f80910b2a208c52a84a9167d026e02f8b430cae041c04d8431085625344078b388137017c5a186570512041c4ef83051666216c59285cd06fe0be431f847103721c3c28084f11ad2086c40d843b053e25340e683930f9a2d1c1bd810b166a2cfc1b4841514aa0f6c20f83ed1671017e387865700be0be4144809b020d017e05b803d129a17944ef870f00be26ac59b806101ae2af205bc03d129a140421681151671017e0828783016e056c02f80de81af1c3c4ef8657007a25343939103167210b4199881f10b2026c17c81831675026e01e894d13be0414393910316720ccc40d87e10a0211c4216821b0876026c06b82dd14aa216c592837f0b9e249419883db027e2cfc20a8b34822b175490885d51682277c91f8b470c7e06e458688e91675043e87b84b9242904360a091b881f70144943858c811b07dc0cd81dd011903d63248af480bf041407a87090372143440f88050f1a21640d0863f135605dc43681e511d2017c29f92d10196141207ac061061a2cb206fc7170372068429b81770f060fe443640cd8c7e1a0421e926f100620144058831030a46c205fc6810959021e5b78035007a07ac5aa408190ea27ba024c27d0091002e09680f501e606fc0ef800a8037149429d8131025a00d402d811b075a037c07980f5017e021c005c0cd0036020409b800a817f0eb429d811b01f638d439880be81f7046c29d87ad1dc60eb406f852702e63b1c13581750daa3b7c3538b87092245ac17840df823614ec06f80f7826204b401a82b681bf050c3d68d04819b097412d824f035d02fe7ce87ad1d45021e80187ad1d6501665b2842b16dd00ae0158a0d036e2fd2010c0910042011e01a80f8804b1ec402c40218122011c05f8087004a030c01040bf810e011c01280be8187102420386d4817f00d401e913301ee0caa043c087004a011c93c83710d261c6401080ad8812087a043c025048e021c1898201021d021e04f8025048e0d4c0238035065607341c8910d066a05942b986910162027c0e78339224a04e40564047804a02fc0618087039a0c4c1cc910d21fe091c04f86e52556011c1a74087819a19bc33b831b018602fc01280fb032a091c10180870bc2037a07dc4090219033605f8025006a091205fc0bf08061024012803d022a03ec24780cc817f009401e80bf022b0c4c07bc309020102fe01280c301ee00f407d92790146176405f827a81f700d4195910d032903de06183fd080e00f407d92790002028c07b40fb813e00d419581cd226e0e6488686e50ce212ec000826101f50436051803d000203de16f8b428187030c189837681870d4c012837506ee073493c8391221a091c04f81650d36065420391c10163000407d40998392062404c8264810f068c8e4405989160f52015c1b9037a280a013ca8301d22832012cd81004a00ec12181db006a00ac0e69269062644dc1cc86e50dd2116404f81d10186221431481150a4a149c01380e701c100ae012803b0486016431481150a4a0244051802b02a2492a02cc0250076090c05284590c520454292924b013e45840488155005700d401e80b5014e085c84b80bd062d00960e8809f010e01648a185250c5200ec0ed8aef039a4434061802b09de2214048811306ea10341d48025089e12e2053c03d0161021e02c8569221a450c01e809f039a074427781670076076c061888502f214940158391062649a42008523006a0dd40538375010e038419f848b028d021e2458086814f13b424d844f0829016602c86290076090c0ed809f03a203dc0e68391022613bc053840c81ef0ce401a809101120dc4349878b01ee0f6202cc62909ca00d41ec805100b103de195849b06160b0c08640598d7202b40788058812f000401a803d012d02c6000805116ce2e0c22c85ee814f223c23a86cc814b1ba437886ce806b024401a4093807a0a0201ac15302be00d40e88122806b057c0e380350f9a349c1f286e50186442c04f80a5014e02ac1cb80390316024c07b852d162204ba049c15f013e071c8858153006a0e0406180a71a4e1b941f286e70f9a0e5c01c8093041e08741cd83fd080e12ec24880010161057e0a981c70186029c055815f1db6445429180f682bf027c0e3910b02a600dc01a8315041e070a01ac1c7006a054e0e38153049a092c24891dd231612820a9c1c722160c7c087c03d020103ee4798b41167e0cec52a40998132133c2668a64801f14f42f4800f109503660ee805d005102665cc84d314bd01b60878066800f403c83b90731fb2001c811400b825a077c036800b02a60262069c6cd05561b52058cad1158a2b2c5238ac70ede2b22051c1710411024e05282ef23b622146ef871506e9015e37786e5052101061b887cd06e900d601e910b03c5009e06c8b110081008e56884d11595008624783d90636091c193929d006a017414981f8800b028c0d2800506420a92002c00501461e1c35d826d00b6008493e850f0fa6064c0114021800a028c3c386b30d76154402d8021092218e492485310c221854013832b031e) (ReplayFast.packedGroup 6 0x1f429c402f87ae209a003c7db10e5000e03b829506ba02bc06180c50536032c413846d0006189401a81330f3a001c200860d0a560b6c43987d7005d032e20380ae818b118406240c3815e030c062c407104d030e057807706ba0a543ce80310a8a0ed43df87cb10e6100416d40af852a01dc1ae85450cf602bc061882710ee205c3e283b500621e72061c67b015e01dc1ae829507fa204c16d40af80ee0d7414a86a10a8a119c41386e307fa0b6c2f5883e80ef0a5405784030816102429a82db104e19ec03b84670f961efc1db8d67000638d429540b988060b6a057c001249e13dc2798403084a2de4229840b239502b627b84f5078d029e3b190e2809b02b4026803d00022e0c1578ac4809b02b45d380af00020e240538201169a00d40fb89e9007a2e0c8928b8101922e1433a804c815f02b45d38035007a008405c8201000201445c180af2392005c6e440b98712029a057cb4d05fa27a2056c0ad174d00e601a8039015d02b68868bee803723d427484e50e3a006c287818d03fe02e4056401b803603148df818d015b02b427491cf0186452c1b840c591ea13a405cc3bb0c01006e272871d0172006c369868f0d26104a05cc8f509ca473c38e850f032202e2061c0ad0772125431c40b980a21b5c2c640ad89d21c748e780c3055602b205bd1cf0e3a034a05ac0f9005102ce266813a806f00dc08140af806e0a3a050c03701d9027601b80b6804300dc010406d806e01b202bc03700ad026e01b826e812b00dc1334093806e02ba03ec037045501ee01b822680f300dc0894071806e04a2033c037023d018e01b807080bb00dc033404d9bae0932014cf311e5601347748e9104a2013407180291e663a4477485e90eda1ccc48585150002079a026ce910c523c940148f33009e3cc2014c4091e4a00a4788822f1b023ba2014cf25000a02d474880291e4e013402e821918221504798405d800a3a440148f27009a02d479291af1dd2153c0654029800a3c94014855100ba450c774405d9e4a001474880171e0a02d430588451df21efc3e5840b08063cbc794879b0d5a3cb42078410805300dc74880b500320024010854b235e219477487bf0c161e5477c805d2146445c16a8f0f0112023c3048029057d010636587b4807700dc6eb803b0042451201dc0371bae076c01d8885015206440cc86292286018c291811f07b202ac8c590c5058602440204063a28a00dc010824a80bf48b41ec4029818a00a2029c03701ed012e264810c804713340114017807a005a024c039012a05bc01b82d8808b042412640438e12042a012c04b03f9008e0dc881480371c746ba8017092a125c00d86ef05221adc009401b89ca49f438e85c109d2006c011871d1aea077c028809a80470dc4368401b8806005c274924f00fa010c5158425004a0f6200bc01b249e0e1c00b8035221a0144229869300460084078832e8047360400080eb0a3a2af200dc017249e0e1c03d80df0045005e2a88111033a077c00b924f08a6027c469887c802f154408880170d761acc47a8d75006a167c0ef809d0935005e0ef85510e32167c3598149249d00564bf91e512e9002674980151ea63d44004801a802b002479d8d811dee00042468d811dee08cc7a840099d26005c7a38f5108123d4c1eb8f3d0eae002400a401b809e3cea00bc0c11e8d00561fe8f3e80171a04261814e800f36043148007041605d49108525249601248d68037001600e42498168800f007c0b98053244e005c00f816f006e45140b9805300b6005418f812d02260b8402292210a4e024c11b80630646017c0ba82191b0218a491180790fc6006c83890430d4e001a03cc01f02e6014c91392231b0205d436a8135168d00568a2801f02e6014c03c816f0e9e44dc1cc86e7006e00e400a828f256a126c05983cd01a101e6142805f84864572029cd81003e45140298243026601e406a8051050e03ec02f830a80f3014c09980b880a7007c0b7816b228a016c01b824b05ea014c164888080a7488c3148d812442149c00f817502e645141258053022a046c05082a480a700dc0b5816f05ea05cc01c869f01e6322c0c582e900f2014a08ac6d500021df408a411b8002041a08ad01b202a40740278eb682071b9c37786f7013500de0818037070e0e042c641038dfe0b2a043c03d010d03ce0a58299069103b601a8021065d037e010824c81bb0df41bc8b48802323cc5a080111679035e0d984d107e5032e0008231056900be2a6802f046a07a205bc5510ece15f40578786813319241454093806a03cc162404f806217ac29e800101da145415840239aae1e0413185a900a2000401a809114aa100c20491af081609e4011859f02f6493c209855108b2443489291cb009e2b445668ac103622b22027c001009e0f640eb8411091e08f414b8098804746bc01b809f0f02024c05b8685004502de0288093239207341094023800200d44e680512392073405a8781159a16a404884030812102c52a91a904f249f401181ad15862b2c23b84af1fba418480286891da5026e033822721e6211a032c6e70ee9017e907858c805b0034366401193be06e438785010cae22e445a84710c7e041402f8b43013602dc6b4821b08f614dc4d581770fba206c2b2853f08ca181c026857f005a032c3f0880901ae1cf43a3884d00ca))) (q (q (ReplayFast.packedGroup 6 0x1c01240af800e02ea02bc00700ad005600380148117001c04540ad800e069a055c0070ab5004e003801280e7001c03940a7800e06d2051c007058902860038276813f001c1d8401980320faa04bc0070eb50256003849e8123001c4be408f800e25da044c007131101be003897480cf001c4bf405f800e260a02ec0071241016e003893a809f001c4b1404d800e2532023c00712b901160038960807b006429c403b800e256a01ac00712b1008600389808033016c003c0910032001c0188021017200ec1bb86b500de022401a809f048e07c40b0804c8077001c010803d221a49e44078391008a025402f4019808e001c05c8031004200640e6910d24f20c4c899809f048e04640334019800e00c401080050076101c00c867300ba0b7c0274019800e02e401a80af0076001c05c8031048e027c0e88019004200d4053832b01c2081c151403b800e02e40188247013e0744044808f004200d41ec80d90cea00ec05780e08077001c01880210cea00ec01a80e680bb028c04b86d2807723d401d800700ba00043b48cf9092a00d4004405da26e00ea027c035007a02f405a403b892a001c31b80a0800f00dc04880c1009e02c405680ab00ba04846b5803b07ca00d472b809f05be001c33881628077024401d90ff06ed03060568035007e017405880ab0242013c6b7406580ca0a2a02ec03100ba0f9487f803b049902b6058804f1b9102ae02782bd016102a62fd809b88e6026a02cc00100b2316204ec17d13b1009e0138c0c8137001401b4099854a00f40038100809301248b640058812001204bc1550d26028a043c0010013340c004407da306443c7eb4005809e001203bc4291305013e0478031009e48f412640538c4e1a0432080aa809f013c0108030809f19d404b86c700321b1419c806f0d661aec2a88035007a16e420483d900fa01dc02786110936014c2bd90ff010d025e01e809c80cb0bdc20580648127024c060894b15b9024e07481250ea21d6456e408d86d20f4a043c1170655012601881330092092a00bc05d002d01c618d8098809300d4024405d800e025a001c4c7000501663a782a4809b024c0564037849a00c2004cc59001100360188037065600341008224806f065c006c031006e0034190831f0626000459d8b471682000459988f300731fbc4ef4037800e0a92012c0010186253a00bc0011a7a27c2006c007001a490415240118002055a006c03100a20c84189831f001a00440fb88630002277c59988f3168203245a1401180a2001c143803f0062082c123400d8e3e014412c8007000a154c38f803104820144102868d00ba0a74018831f064200043258010800f00c402880350a3e0034072800d006a000400387cd007e0162006c051239200c422c82050482001c00b851f004a00dc01f9279005a00340678001006a003c0ae8c591ad6021a01bc631006e0232012c02101361372003d10d004a00c4028851f006a0cac0128001000e0144018851f0af2005c01e912518e629546e48070800f00d40034025800200e401a912513de27d413a804d099a00c493c89e5007a27c438380c518e62954012848f13d61dbc7eb817f13da207c09f880513c6226421d8588807302a401c8275009a00c4028851f002e31cc892800114aa03a401892791ad600f45ca8b6f173a021c0c340c580020144018851f1665030e5a482b316a902ee00080da817345146eb802081571c1442b86aa814f155c50d407987b2075c94d400f98b203e4007405981f20162038cb9516de061c5ce40638302047417d405998b2041c007405787ee129415980bc809f015c35d807100ed003e0078e8f00b23c840278f1e80b300047478d8100f20162007c00f1e2501662468ee6801f3a3c20485fb1e3e3c6406085f30002257c20485fb1e423c7c11f8f190be60004048840707fa00c45c18a551e3a3c5c02c84d30b1e003c78a4059849a3c7c74783d71e26013c6c08f20801303e4004403180022af402c8197006101666ab803d00c64434018c1d3016202e40e9803d03c60004018912516d900c6000803100022b04055800103a600f40f18c7314aa029c13a805924a201ac1de8b6903ea013205cc001109102c601e827a8157451406340a783a600d401e800113ca273415789f080f308c411d8ee680c700046958b4280ab04141414017802e472201cc03501f2070401c4053807a02ac0548062809304b4098807900b6014c0248055110101be0538035226601bc3188559015f426c18340a78d6a1afc36480af014e00d48e0805101de02ec05640afa5220db4364810f0d7e1ad41a980a7238202c4028807a814f185c01f82c5059e1afc35a81e1014e02bc31881d8815f029c30b893f0c71029e01f80a7058a185c167836b0d7e1ad405782eb03a902be1b5833d0631029e01f8617058a0b4201fc0a7007e154435986bb0122016c89a85bf0b72211c0ea400380060332056c6bf0d6a017201fc051007e02b2049c24d048e024c17340a789d602b405385bf015900b638c802c815b44d404882a480630a3424c820c805f00045a040078002277a001c00704d200bc3ce80030a56174437140039bae000a003c007104e1e7401880ad0f9e1cbc3ed87bf09ee13cc1d985130a8e0f8c05c835c800f1b8c1e2840907fa1f3c1ae800705b501de2a886bb0b72) (ReplayFast.packedGroup 5 0x2a4003403b8152015a01bc0a904f50076054801c806b02a4055402d8152029a015c0a90141009e05482ba804b02a45074019815201da001c7050c7e0154001825f0d5220042f382a88023000459b400981520262002c0a9000a0004003cb4100320132002c031002202a4114800506de1264247800906a600cc38c8071064200b425f910703560094283881f103a1d4c3ac8001000e277c026812700262952012c0f90012009c6b58c208023085404c4005807e00cc01a8005019e123c018832106361f4c36a84bf0d26029438c861b064a0be4611875d005600dc04b801100ae0d0401287e50e2e01f41a1886d140100de04f83410022015c6b684aa806b0194019c0330cea00da019c631228500960538a7714fe2a0454182d70a0d007e18d80f4801b002c00640038e0a000a00ec08b0061002e00580050bf600c4005831f0131002e24c80a9003a002c04c401d800202640268b4711e60e6c9408b4106a606ec00e8369166a1a0c2948b3a803b23cc0008031003a026442d8b330c822d0c026839b168210c40dd928106a62d1c52a80330f5e20744278d03058e17ac357401d806202b494480aa803310c45a1401781360014004839b0131002e38f911e8013026c0008b430452007c01a8009007e29545a08431099e006400b8c590015006604d8001168600fc52a84cf086203a400580488027133c0318092801700fc002804101f23d02004c09b00022d0c01a829f003e08a401880050b5210d400480fd0032126c3c3801306a600740588b2b166206ec005401d8136098c3c0817b00022d0c01880050b5207bc12981f7003a2e645cb8b8d0102014c5a9401d800201a40dd881f0ea60074012809d16a2002c5ac40259722002c5cf401d93ea002c4f640198136098c3c08031000a10d40bd800116860acc247824b003200741008a87032249a4008802b015e2da45b2802516d603742e586430085006604d800116860a7c00285a9020202c45958b310f7606ec1a9800a8013026c3c082630062001421a803d0b3a014400c8009091e092c03d89c5080a075c03c80850201002604d878104c600c40028435007a0fc4000801f0f0e002201ac0010099007e114809b00022d0c01880050b5212642488435003e011402380350e1a18fc02c85c3009e189c03983f105a600ea039c031000216a452a804901ae0d4c223405980621fb4024401f803e012604d8098803f000401884990452111c8f5871f1a06026c131878106a600045a185a9003e01cc05980b0803f00c4002843504ae067c1cb8049003d001e0038058803f001c00f4077800e01da058c0070b5500460038010804b)) (q (ReplayFast.packedGroup 4 0x1e00287bb11e500160028001166600c4004885b0069001616a802f0cae06cc01b8003099e142c40f8859000200d4003800b0009001e32082d50cae00dc00082b9157a15fc0414005801a0b72001c015000e10c40158003084a0062001c00311e6001c015801508620fb4002880d100a306c015848f0932305c114843d002e0ef49288018800b001c00a843100560fb460d83db000623cc002848f184a305c1148075017d005e60b835714190056048800311e60054044801b0009005600188f3092a0054010802b239a00d200ac00311e61264003805f098e1a0400188f3004a008c40f881b100a202400a848f00ce012c2228145005a01bc046808e802b001c02f80250046207c402802b000623cc00882af00b602b492885e1003e01ac1de8014800f000c24a88f28007009c0148067000e006c044870d0cae125c048863700ba1f8c001802109b2005c93e8011012a06dc12a92bf0be2117c84640298916001a013c027000f000400340278566006c32b8011240a125c31b801d80361254043401b8916006c2728017081a01fc01391bf0322063427491cf0e3a02dc05180330d6a4b2c01e8301003a01b2013c1cb09ca473c27480f9007600a400b922b1ad6009a01dc1cb09d2473c01d403da1e603fc31b4025941a01742188024800f) (q (ReplayFast.packedGroup 2 0x40028b2500062954017800700221d3c89a885b11e62d1c22380391665001e01b800105660132002c2750069000e0048003000a23cc1f38001009a00144798159005e00dc389800f13be0c8409580611579000e004800511e60f9c17c800706a60004026802f036600dc00184cf0a1620743ac801313bd) (ReplayFast.packedGroup 1 0x8007002249f400d84950c6e139c005801c800308a40188001009a000c52a8037005e00141a982b300220dbc3a78369168e340c8978b34800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29680 : (runProg 6 (evenMask 217) (s29680,get4 s29680 0) p29680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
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
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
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
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h68 h70 h86 h88 h90 h100 h102 h104 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,Z7451,(R u1 Z3 1)⟩,⟨Z948,(R (R Z4967 u26 26) u90 90),Z948,Z948⟩,⟨(R u102 (R u70 Z1959 70) 102),(R (R Z5561 u26 26) u90 90),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6563,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3987 u86 86),(R Z7832 u104 104),(R u65 Z232 65)⟩,⟨Z1171,(R (R Z5110 u26 26) u90 90),Z1171,Z1171⟩,⟨(R u108 Z2219 108),Z5826,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3127 63),(R Z6706 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨Z1402,Z5245,Z1402,Z1402⟩,⟨Z2454,(R Z6023 u68 68),Z2454,Z2454⟩,⟨(R u127 Z3263 127),Z7067,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4821 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5399 u86 86) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2668 u36 36),(R Z6266 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3517,Z7238,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,Z7646,(R u65 Z29 65)⟩,⟨Z974,Z5009,Z974,Z974⟩,⟨(R Z2024 u104 104),(R (R Z5581 u26 26) u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2961,Z6595,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z318 15),Z4178,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1193 24),Z5167,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2302,(R Z5849 u106 106),Z2302,Z2302⟩,⟨Z3194,(R Z6762 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z579,(R (R Z4737 u26 26) u90 90),Z579,Z579⟩,⟨Z1438,Z5310,Z1438,Z1438⟩,⟨(R u49 Z2524 49),(R Z6144 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),Z7116,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4883 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5418 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6340 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,(R Z7265 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,Z7695,(R u65 Z70 65)⟩,⟨Z990,Z5051,Z990,Z990⟩,⟨Z2089,Z5650,Z2089,Z2089⟩,⟨(R u63 Z3025 63),Z6627,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4270 u86 86),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1260 u26 26),(R Z5197 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2349,Z5872,Z2349,Z2349⟩,⟨Z3218,(R (R Z6832 u68 68) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z622 15),Z4779,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,(R (R (R Z5336 u26 26) u86 86) u90 90),Z1481,Z1481⟩,⟨(R u49 Z2544 49),Z6189,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3355,(R Z7154 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z786 79),Z4906,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1783,Z5462,Z1783,Z1783⟩,⟨(R u102 Z2796 102),Z6464,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3633,Z7332,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z158,Z3864,(R Z7750 u104 104),Z158⟩,⟨(R u24 Z1077 24),(R Z5085 u86 86),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2144,Z5740,Z2144,Z2144⟩,⟨(R Z3092 u44 44),(R Z6652 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z455,(R (R Z4390 u26 26) u90 90),Z455,Z455⟩,⟨Z1366,Z5221,Z1366,Z1366⟩,⟨(R u102 Z2383 102),(R Z5994 u68 68),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3242 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4797 u86 86),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1514,(R Z5360 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2595 49),Z6220,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3460,Z7190,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4939 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1891,(R (R Z5519 u26 26) u90 90),Z1891,Z1891⟩,⟨(R u127 Z2852 127),Z6535,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3680,(R Z7382 u104 104),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R Z7486 u116 116),(R u1 Z7 1)⟩,⟨Z952,(R (R Z4973 u26 26) u90 90),Z952,Z952⟩,⟨(R u102 (R u70 Z1969 70) 102),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u49 Z2921 49),Z6570,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),(R (R Z3995 u26 26) u90 90),(R Z7841 u116 116),(R u102 (R u70 Z277 70) 102)⟩,⟨(R Z1179 u88 88),(R (R Z5114 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2241,Z5831,Z2241,Z2241⟩,⟨(R u63 Z3139 63),Z6712,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4550,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1412,Z5263,Z1412,Z1412⟩,⟨(R Z2477 u44 44),(R Z6028 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3267 63),(R Z7079 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4825 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1606,(R Z5404 u86 86),Z1606,Z1606⟩,⟨(R Z2673 u36 36),(R Z6282 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3542,Z7242,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R Z7671 u104 104),(R u65 Z34 65)⟩,⟨Z978,Z5030,Z978,Z978⟩,⟨Z2029,(R (R Z5585 u26 26) u90 90),Z2029,Z2029⟩,⟨Z2986,(R Z6602 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z334 79),(R Z4192 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1197 24),Z5178,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2313,Z5854,Z2313,Z2313⟩,⟨Z3198,(R (R Z6776 u68 68) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R Z590 u44 44),Z4751,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1442 u90 90),(R (R Z5320 u86 86) u106 106),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2528 113),(R Z6159 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3300 127),Z7120,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4888 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5426 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,Z6416,Z2753,Z2753⟩,⟨Z3589,(R (R Z7275 u104 104) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,Z7701,(R u1 Z90 1)⟩,⟨(R (R Z1020 u68 68) u116 116),Z5058,(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨Z2107,Z5661,Z2107,Z2107⟩,⟨(R u127 Z3051 127),(R Z6632 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4292 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1280,(R Z5203 u86 86),Z1280,Z1280⟩,⟨Z2355,(R Z5958 u68 68),Z2355,Z2355⟩,⟨Z3222,(R Z6842 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z646 79),Z4783,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1494,(R Z5341 u86 86),Z1494,Z1494⟩,⟨(R u49 Z2548 49),Z6196,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,Z7159,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z790 79),Z4918,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1788 u36 36),(R Z5491 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2811 63),Z6480,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3641,Z7344,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3875,Z7755,(R Z166 u36 36)⟩,⟨Z1083,Z5089,Z1083,Z1083⟩,⟨Z2154,Z5749,Z2154,Z2154⟩,⟨(R Z3097 u44 44),(R Z6664 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z472,(R (R Z4401 u26 26) u90 90),Z472,Z472⟩,⟨Z1381,(R (R Z5227 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2390,(R Z5999 u68 68),Z2390,Z2390⟩,⟨(R u127 Z3250 127),Z7042,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z697 u6 6),Z4802,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1529,(R Z5367 u86 86),Z1529,Z1529⟩,⟨(R u49 Z2606 49),Z6228,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3467,(R Z7195 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4945 u86 86) u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1896 u38 38),(R (R Z5526 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2871,Z6540,Z2871,Z2871⟩,⟨Z3690,Z7423,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R Z7616 u104 104),(R u1 Z18 1)⟩,⟨Z965,(R (R Z4977 u26 26) u90 90),Z965,Z965⟩,⟨Z1978,(R (R (R Z5570 u26 26) u90 90) u106 106),Z1978,Z1978⟩,⟨(R u113 Z2940 113),(R Z6575 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z4037,(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u24 Z1185 24),Z5136,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5836,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3153 127),(R Z6737 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4658 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1418 u26 26),Z5267,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2509 49),Z6112,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),Z7107,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4854,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1645,(R Z5410 u86 86),Z1645,Z1645⟩,⟨(R u49 Z2707 49),Z6292,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3550,Z7247,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R Z7686 u116 116),(R u1 Z39 1)⟩,⟨(R u24 Z982 24),(R Z5039 u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2050,(R Z5601 u106 106),Z2050,Z2050⟩,⟨Z3002,Z6615,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z346 79),(R Z4254 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1201 24),Z5186,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2319,Z5858,Z2319,Z2319⟩,⟨Z3203,(R Z6791 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u108 Z604 108),Z4757,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1447,(R Z5326 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6165,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R Z7125 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z761 15),Z4895,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5430 u26 26) u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2776 u38 38),(R Z6424 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3613,Z7281,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3848,Z7710,(R u1 Z101 1)⟩,⟨Z1048,Z5072,Z1048,Z1048⟩,⟨(R Z2130 u106 106),Z5730,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3062 127),(R (R Z6642 u104 104) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4310 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1286 u90 90),(R Z5207 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2364,(R Z5968 u68 68),Z2364,Z2364⟩,⟨Z3226,(R Z6847 u68 68),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z657 79),(R Z4787 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,(R Z5347 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2572 113),Z6202,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3433,(R Z7171 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4923 u26 26) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1800 100),Z5503,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2834 127),Z6497,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3647,Z7349,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3880,Z7765,(R u1 Z207 1)⟩,⟨(R u24 Z1091 24),Z5098,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2189,(R Z5817 u106 106),Z2189,Z2189⟩,⟨(R u108 Z3109 108),(R Z6691 u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4412 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1389,(R (R Z5231 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6004 u68 68) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),Z7049,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u70 Z711 70),Z4811,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5371 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2634 113),Z6246,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,Z7200,Z3493,Z3493⟩⟩,⟨⟨(R Z913 u86 86),(R Z4949 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u102 Z1905 102),(R (R Z5536 u26 26) u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u24 Z2875 24),Z6547,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3696,Z7434,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7639,(R u65 Z22 65)⟩,⟨Z970,Z4989,Z970,Z970⟩,⟨Z2002,(R (R Z5575 u26 26) u90 90),Z2002,Z2002⟩,⟨(R u113 Z2953 113),Z6588,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4130,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1189 24),Z5144,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5843 u106 106),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3164 127),(R Z6752 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z562,Z4714,Z562,Z562⟩,⟨Z1428,Z5299,Z1428,Z1428⟩,⟨(R u49 Z2516 49),Z6136,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3291 127),(R Z7111 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4858,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1656 u88 88),(R Z5414 u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2727 113),Z6312,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3557,(R Z7254 u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3795,(R Z7690 u104 104),(R u70 (R u65 Z66 65) 70)⟩,⟨Z986,Z5044,Z986,Z986⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5625 u106 106),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6620 u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z360,(R (R (R Z4259 u26 26) u86 86) u90 90),Z360,Z360⟩,⟨(R u24 Z1207 24),Z5191,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2344,Z5865,Z2344,Z2344⟩,⟨Z3213,(R (R Z6826 u68 68) u116 116),Z3213,Z3213⟩⟩,⟨⟨Z618,Z4769,Z618,Z618⟩,⟨Z1468,(R (R (R Z5332 u26 26) u86 86) u90 90),Z1468,Z1468⟩,⟨(R u113 Z2540 113),Z6172,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,Z7133,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z765 15),Z4900,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5457 u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u102 Z2787 102),Z6444,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3618,(R Z7290 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R Z7717 u104 104),(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),(R Z5080 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2135,(R Z5736 u106 106),Z2135,Z2135⟩,⟨Z3073,(R Z6647 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4370 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,(R Z5215 u106 106),Z1349,Z1349⟩,⟨(R u102 Z2376 102),(R Z5984 u68 68),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3232 63),(R (R Z6868 u68 68) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z671,(R Z4793 u86 86),Z671,Z671⟩,⟨Z1504,(R Z5351 u86 86),Z1504,Z1504⟩,⟨(R u113 Z2576 113),(R Z6207 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3452,(R Z7181 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4934,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R (R Z5510 u26 26) u90 90),(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116)⟩,⟨(R u127 Z2846 127),(R Z6524 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3663,Z7360,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3885,(R Z7819 u104 104),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1142,(R (R Z5103 u26 26) u90 90),Z1142,Z1142⟩,⟨(R Z2212 u44 44),(R Z5822 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3119 u116 116),Z6700,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4420 u26 26) u90 90),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1394,Z5236,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6018 u68 68) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3258 127),Z7057,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z4815 u26 26) u90 90),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5392 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,Z6256,Z2652,Z2652⟩,⟨Z3500,Z7228,Z3500,Z3500⟩⟩,⟨⟨Z922,Z4955,Z922,Z922⟩,⟨(R u102 Z1955 102),(R (R Z5540 u26 26) u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6558 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3704,Z7440,Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,Z7452,(R u1 Z4 1)⟩,⟨Z949,(R (R Z4968 u26 26) u90 90),Z949,Z949⟩,⟨(R u102 (R u70 Z1960 70) 102),(R (R Z5562 u26 26) u90 90),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨Z2912,Z6564,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),(R Z3988 u86 86),(R Z7837 u116 116),(R u65 Z237 65)⟩,⟨Z1174,(R (R Z5111 u26 26) u90 90),Z1174,Z1174⟩,⟨(R u108 Z2223 108),Z5827,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3128 63),(R Z6707 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4538,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1403,Z5260,Z1403,Z1403⟩,⟨Z2468,(R Z6024 u68 68),Z2468,Z2468⟩,⟨Z3264,Z7069,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4822 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5400 u86 86) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u36 36),(R Z6268 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3521,Z7239,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,Z7650,(R u65 Z30 65)⟩,⟨(R u24 Z975 24),Z5010,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2025 u104 104),(R (R Z5582 u26 26) u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2965,Z6596,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),(R Z4189 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1194 24),Z5168,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2303,(R Z5850 u106 106),Z2303,Z2303⟩,⟨Z3195,(R Z6763 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z586,Z4740,Z586,Z586⟩,⟨Z1439,Z5311,Z1439,Z1439⟩,⟨(R u113 Z2525 113),Z6148,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),Z7117,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4884 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5420 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),Z6342,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3578,Z7270,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,Z7696,(R u65 Z71 65)⟩,⟨Z998,Z5053,Z998,Z998⟩,⟨Z2095,Z5651,Z2095,Z2095⟩,⟨(R u63 Z3037 63),Z6628,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z4272 u86 86),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1273,(R Z5200 u86 86),Z1273,Z1273⟩,⟨Z2351,Z5890,Z2351,Z2351⟩,⟨Z3219,(R (R Z6836 u68 68) u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z633 15),Z4780,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1482,(R (R (R Z5337 u26 26) u86 86) u90 90),Z1482,Z1482⟩,⟨(R u49 Z2545 49),Z6192,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R (R Z7155 u104 104) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z787 79),Z4910,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1785,Z5463,Z1785,Z1785⟩,⟨(R Z2801 u86 86),(R Z6467 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3635,(R Z7340 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3866,(R (R Z7751 u104 104) u116 116),(R Z163 u36 36)⟩,⟨(R u24 Z1078 24),(R Z5086 u86 86),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2145,Z5744,Z2145,Z2145⟩,⟨(R Z3094 u44 44),Z6659,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z459,(R (R Z4392 u26 26) u90 90),Z459,Z459⟩,⟨Z1369,(R (R Z5222 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2384,(R Z5995 u68 68),Z2384,Z2384⟩,⟨(R u63 Z3247 63),(R Z6883 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,(R Z4798 u86 86),Z694,Z694⟩,⟨Z1515,(R Z5361 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2596 49),(R Z6222 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3462,Z7191,Z3462,Z3462⟩⟩,⟨⟨Z864,(R Z4940 u86 86),Z864,Z864⟩,⟨(R Z1892 u38 38),(R (R Z5520 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2855,Z6536,Z2855,Z2855⟩,⟨Z3684,Z7387,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3735,Z7488,(R u1 Z8 1)⟩,⟨Z960,(R (R Z4974 u26 26) u90 90),Z960,Z960⟩,⟨(R u102 (R u70 Z1970 70) 102),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u49 Z2929 49),Z6571,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R (R Z3996 u26 26) u90 90),(R Z7850 u116 116),(R u102 (R u70 Z282 70) 102)⟩,⟨(R Z1180 u88 88),Z5116,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5833,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3140 63),(R Z6731 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4621 u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1413,Z5264,Z1413,Z1413⟩,⟨Z2478,Z6104,Z2478,Z2478⟩,⟨(R u63 Z3268 63),Z7080,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4835,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u24 Z1617 24),(R Z5406 u86 86),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2700,(R Z6284 u116 116),Z2700,Z2700⟩,⟨Z3545,Z7244,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3767,Z7676,Z35⟩,⟨Z979,Z5031,Z979,Z979⟩,⟨Z2038,(R (R Z5586 u26 26) u90 90),Z2038,Z2038⟩,⟨(R Z2989 u26 26),(R Z6603 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4198 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1198 24),Z5179,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2315,Z5855,Z2315,Z2315⟩,⟨Z3200,(R Z6777 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R Z591 u44 44),(R Z4752 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1443 u90 90),(R Z5322 u86 86),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2529 113),(R Z6160 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3316,(R Z7121 u104 104),Z3316,Z3316⟩⟩,⟨⟨Z758,Z4890,Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5427 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2766,Z6418,Z2766,Z2766⟩,⟨Z3591,(R Z7276 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7702 u116 116),(R u1 Z91 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z5059 u26 26) u90 90),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2108,(R Z5725 u106 106),Z2108,Z2108⟩,⟨(R u127 Z3056 127),(R Z6638 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4298 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1282 u90 90),(R Z5204 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2358,(R Z5962 u68 68),Z2358,Z2358⟩,⟨Z3223,(R Z6844 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z647 79),(R Z4784 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1495,(R Z5344 u86 86),Z1495,Z1495⟩,⟨(R u49 Z2549 49),Z6198,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,Z7162,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z791 79),Z4920,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1789 u36 36),(R Z5493 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2814 63),(R Z6482 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3642,Z7345,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3876,(R Z7756 u116 116),(R Z167 u36 36)⟩,⟨Z1085,Z5091,Z1085,Z1085⟩,⟨Z2155,Z5750,Z2155,Z2155⟩,⟨(R u108 Z3100 108),Z6667,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4409 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1382,(R (R (R Z5228 u26 26) u90 90) u106 106),Z1382,Z1382⟩,⟨(R u102 Z2394 102),(R Z6000 u68 68),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3251 127),Z7043,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u70 Z702 70),(R Z4806 u106 106),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1530,(R Z5368 u86 86),Z1530,Z1530⟩,⟨(R u49 Z2610 49),Z6232,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,Z7196,Z3488,Z3488⟩⟩,⟨⟨(R Z889 u26 26),(R Z4946 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1897,(R (R Z5529 u26 26) u90 90),Z1897,Z1897⟩,⟨(R u24 Z2872 24),(R Z6542 u104 104),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3691,(R Z7427 u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R Z7630 u116 116),(R u65 Z19 65)⟩,⟨Z966,(R (R Z4978 u26 26) u90 90),Z966,Z966⟩,⟨Z1983,(R (R (R Z5571 u26 26) u90 90) u106 106),Z1983,Z1983⟩,⟨(R u113 Z2943 113),(R Z6576 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z4039,(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨(R u24 Z1186 24),Z5137,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 Z2278 108),(R Z5838 u106 106),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3154 127),(R Z6747 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4660 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1425,Z5289,Z1425,Z1425⟩,⟨(R u49 Z2510 49),Z6120,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),Z7108,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4855,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1653 u88 88),(R Z5411 u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2713 49),Z6298,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3551,(R Z7250 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,Z7687,(R u1 Z43 1)⟩,⟨(R u24 Z983 24),(R Z5041 u106 106),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5604,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z3012 u106 106),Z6616,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z349,(R Z4256 u86 86),Z349,Z349⟩,⟨(R u24 Z1202 24),Z5187,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2326,Z5859,Z2326,Z2326⟩,⟨Z3208,(R Z6792 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u108 Z607 108),(R Z4761 u106 106),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1452,(R (R (R Z5327 u26 26) u86 86) u90 90),Z1452,Z1452⟩,⟨(R u113 Z2535 113),Z6167,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,Z7126,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),Z4897,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5432,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2778 u38 38),Z6436,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3614,Z7282,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R Z7714 u104 104),(R u1 Z104 1)⟩,⟨Z1063,(R Z5073 u86 86),Z1063,Z1063⟩,⟨(R Z2131 u106 106),(R Z5733 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3063 127),(R (R Z6643 u104 104) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4312 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,(R (R Z5208 u26 26) u90 90),Z1287,Z1287⟩,⟨Z2367,(R Z5972 u68 68),Z2367,Z2367⟩,⟨Z3227,(R (R Z6865 u68 68) u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z658 79),(R Z4788 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,(R Z5348 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2573 113),Z6203,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3434,Z7172,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4924,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1808,Z5505,Z1808,Z1808⟩,⟨(R u127 Z2837 127),Z6500,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3649,(R Z7350 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3881,(R Z7766 u116 116),(R u1 Z211 1)⟩,⟨Z1094,Z5099,Z1094,Z1094⟩,⟨Z2203,(R Z5818 u106 106),Z2203,Z2203⟩,⟨Z3110,(R Z6692 u116 116),Z3110,Z3110⟩⟩,⟨⟨Z486,(R (R Z4414 u26 26) u90 90),Z486,Z486⟩,⟨Z1390,(R (R Z5232 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6008 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7050 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u70 Z714 70),Z4812,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5372 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2635 113),Z6248,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,Z7201,Z3495,Z3495⟩⟩,⟨⟨(R Z914 u90 90),(R Z4950 u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u102 Z1906 102),(R (R Z5537 u26 26) u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u24 Z2878 24),Z6548,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3697,Z7435,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R Z7640 u116 116),(R u65 Z24 65)⟩,⟨(R u24 Z971 24),Z5004,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2015,(R (R Z5577 u26 26) u90 90),Z2015,Z2015⟩,⟨(R u113 Z2955 113),(R Z6590 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4132,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1190 24),Z5145,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5844 u106 106),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3166 127),(R Z6753 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z565,Z4718,Z565,Z565⟩,⟨Z1429,Z5300,Z1429,Z1429⟩,⟨(R u49 Z2517 49),Z6139,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3292 127),Z7112,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4876 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1657 u88 88),(R Z5415 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2731 113),Z6316,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3559,Z7255,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3799,Z7691,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u24 Z987 24),Z5047,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2083,Z5640,Z2083,Z2083⟩,⟨(R (R Z3016 u90 90) u106 106),Z6622,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z363 24),(R (R (R Z4260 u26 26) u86 86) u90 90),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1208 24),(R Z5193 u86 86),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2345,Z5867,Z2345,Z2345⟩,⟨Z3214,(R Z6827 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4770 u26 26) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1471,(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106),Z1471,Z1471⟩,⟨Z2541,Z6174,Z2541,Z2541⟩,⟨Z3328,Z7136,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z767 15),Z4901,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5459,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2790,Z6454,Z2790,Z2790⟩,⟨Z3619,(R Z7291 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,Z7728,(R u65 Z129 65)⟩,⟨(R Z1072 u86 86),(R (R Z5081 u86 86) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2141,(R Z5737 u106 106),Z2141,Z2141⟩,⟨Z3082,(R Z6648 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4372 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1356,Z5218,Z1356,Z1356⟩,⟨Z2377,(R Z5990 u68 68),Z2377,Z2377⟩,⟨(R u63 Z3233 63),(R Z6870 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z677,(R Z4794 u86 86),Z677,Z677⟩,⟨Z1508,(R Z5352 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2577 113),(R Z6208 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3454,(R Z7185 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4935,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z6528,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3665,Z7361,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3886,(R Z7829 u104 104),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1155,(R (R Z5104 u26 26) u90 90),Z1155,Z1155⟩,⟨(R Z2214 u44 44),Z5823,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,(R Z6702 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4426,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1399,Z5241,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6019 u68 68) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),Z7058,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z720,(R (R Z4818 u26 26) u90 90),Z720,Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5393 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2656,Z6258,Z2656,Z2656⟩,⟨Z3501,(R Z7231 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z935,Z4961,Z935,Z935⟩,⟨(R u102 Z1956 102),(R (R Z5541 u26 26) u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6559 u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3708,(R Z7441 u116 116),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R Z7470 u104 104),(R u1 Z5 1)⟩,⟨Z950,(R (R Z4971 u26 26) u90 90),Z950,Z950⟩,⟨(R u102 Z1967 102),(R (R Z5563 u26 26) u90 90),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2917 49),Z6567,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3993 u26 26) u90 90),Z7839,(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),(R (R Z5112 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2224 108),Z5828,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3137 63),(R Z6708 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4540,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1404,(R Z5261 u106 106),Z1404,Z1404⟩,⟨(R Z2475 u44 44),(R Z6026 u68 68),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3265 63),Z7071,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4823 u26 26) u90 90),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5401 u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u36 36),Z6272,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3536,Z7240,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z7651,(R u65 Z31 65)⟩,⟨(R u24 Z976 24),Z5011,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z2027 u104 104),(R (R Z5583 u26 26) u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2976,Z6599,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z328 79),(R Z4190 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1195 24),(R Z5172 u106 106),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2304,(R Z5851 u106 106),Z2304,Z2304⟩,⟨Z3196,(R Z6767 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R Z587 u44 44),(R Z4744 u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1440,(R (R (R Z5313 u26 26) u86 86) u90 90),Z1440,Z1440⟩,⟨(R u113 Z2526 113),Z6155,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),Z7118,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4885 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5423 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),Z6412,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3579,(R Z7272 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3817,Z7697,Z88⟩,⟨(R (R Z1018 u88 88) u116 116),Z5054,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2096,Z5659,Z2096,Z2096⟩,⟨(R u127 Z3045 127),(R Z6630 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,(R (R Z4286 u86 86) u106 106),Z406,Z406⟩,⟨Z1274,(R (R Z5201 u86 86) u106 106),Z1274,Z1274⟩,⟨Z2352,Z5918,Z2352,Z2352⟩,⟨Z3220,(R Z6837 u68 68),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z634 15),Z4781,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1491,(R (R (R Z5338 u26 26) u86 86) u90 90),Z1491,Z1491⟩,⟨(R u49 Z2546 49),Z6194,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R Z7156 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z788 79),Z4916,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1786 u36 36),(R Z5489 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2806,(R Z6468 u104 104),Z2806,Z2806⟩,⟨Z3637,Z7341,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3868,(R Z7752 u104 104),(R Z164 u36 36)⟩,⟨(R u24 Z1080 24),(R Z5087 u86 86),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2146,Z5747,Z2146,Z2146⟩,⟨(R Z3095 u44 44),Z6660,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z460,(R (R (R Z4393 u26 26) u90 90) u106 106),Z460,Z460⟩,⟨Z1375,(R (R Z5223 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u102 Z2388 102),(R Z5996 u68 68),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3248 127),Z7038,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4799 u26 26) u90 90),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1516,(R Z5365 u86 86),Z1516,Z1516⟩,⟨(R u49 Z2597 49),(R Z6224 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3463,Z7192,Z3463,Z3463⟩⟩,⟨⟨(R Z886 u26 26),(R Z4941 u86 86),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1893 u38 38),(R (R Z5521 u26 26) u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2859,Z6538,Z2859,Z2859⟩,⟨Z3686,(R Z7395 u116 116),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3737,Z7584,(R u1 Z9 1)⟩,⟨Z961,(R (R Z4975 u26 26) u90 90),Z961,Z961⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R (R Z5568 u26 26) u90 90) u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u49 Z2930 49),Z6572,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u70 Z284 70),Z4002,Z7851,(R u70 Z284 70)⟩,⟨(R u24 Z1183 24),Z5124,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u108 Z2275 108),Z5834,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3151 127),(R Z6733 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4637,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1414,Z5265,Z1414,Z1414⟩,⟨(R Z2479 u44 44),Z6106,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3269 63),Z7081,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4838,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1629,(R Z5408 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2705 49),Z6286,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3546,(R Z7245 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,Z7677,(R u1 Z37 1)⟩,⟨Z980,Z5033,Z980,Z980⟩,⟨Z2039,Z5587,Z2039,Z2039⟩,⟨(R Z2990 u26 26),Z6607,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4210,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1199 24),Z5183,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2316,Z5856,Z2316,Z2316⟩,⟨Z3201,(R Z6782 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u108 Z595 108),Z4753,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1444 u90 90),(R Z5323 u86 86),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2530 113),Z6163,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z7122,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z759 15),Z4891,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,(R (R Z5428 u26 26) u90 90),Z1712,Z1712⟩,⟨Z2768,Z6420,Z2768,Z2768⟩,⟨Z3595,(R Z7277 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,Z7703,(R u1 Z92 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z5062,(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2121,Z5726,Z2121,Z2121⟩,⟨(R u127 Z3057 127),(R Z6639 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4300 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1283 u90 90),(R Z5205 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2360,(R Z5964 u68 68),Z2360,Z2360⟩,⟨Z3224,(R (R Z6845 u68 68) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4785 u26 26) u86 86) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1496,(R (R Z5345 u86 86) u106 106),Z1496,Z1496⟩,⟨(R u49 Z2550 49),Z6199,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,Z7169,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z792 79),(R Z4921 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1796 100),Z5500,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2815 63),(R Z6484 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3644,(R Z7346 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z194,Z3878,Z7758,Z194⟩,⟨(R u24 Z1087 24),(R Z5095 u106 106),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2156,Z5751,Z2156,Z2156⟩,⟨Z3101,Z6668,Z3101,Z3101⟩⟩,⟨⟨Z481,(R (R Z4410 u26 26) u90 90),Z481,Z481⟩,⟨Z1387,(R (R Z5229 u26 26) u90 90),Z1387,Z1387⟩,⟨(R Z2397 u106 106),(R (R Z6002 u68 68) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3252 127),(R Z7046 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u70 Z705 70),Z4809,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1536,(R Z5369 u86 86),Z1536,Z1536⟩,⟨(R u113 Z2632 113),Z6236,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,Z7198,Z3489,Z3489⟩⟩,⟨⟨Z906,(R Z4947 u86 86),Z906,Z906⟩,⟨(R u102 Z1899 102),(R (R Z5531 u26 26) u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2873,(R Z6543 u104 104),Z2873,Z2873⟩,⟨Z3692,Z7432,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3745,Z7633,(R u65 Z20 65)⟩,⟨Z967,Z4980,Z967,Z967⟩,⟨Z1998,(R (R Z5572 u26 26) u90 90),Z1998,Z1998⟩,⟨(R u113 Z2946 113),Z6580,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4058 u86 86),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨(R u24 Z1187 24),Z5140,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5839 u106 106),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3162 127),(R Z6748 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4710,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1426,(R Z5295 u106 106),Z1426,Z1426⟩,⟨(R u49 Z2514 49),Z6131,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),Z7109,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4856,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1654 u88 88),(R Z5412 u86 86),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2717 49),Z6310,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3553,Z7251,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,Z7688,(R u1 Z44 1)⟩,⟨Z984,Z5042,Z984,Z984⟩,⟨(R (R Z2052 u36 36) u38 38),Z5605,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z3013 u90 90),(R Z6618 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z353,(R (R (R Z4257 u26 26) u86 86) u90 90),Z353,Z353⟩,⟨(R u24 Z1203 24),Z5189,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2342,Z5863,Z2342,Z2342⟩,⟨Z3210,(R (R Z6811 u68 68) u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u108 Z610 108),Z4765,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1465,(R (R (R Z5328 u26 26) u86 86) u90 90),Z1465,Z1465⟩,⟨(R u113 Z2536 113),Z6168,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,Z7127,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z763 15),Z4898,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1736 u36 36),Z5439,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2781,(R Z6438 u116 116),Z2781,Z2781⟩,⟨Z3615,Z7288,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R (R Z7715 u104 104) u116 116),(R u65 Z126 65)⟩,⟨Z1064,(R (R (R Z5074 u26 26) u86 86) u90 90),Z1064,Z1064⟩,⟨(R Z2133 u106 106),(R Z5734 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3068,(R (R Z6644 u104 104) u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4314 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z5211,Z1341,Z1341⟩,⟨(R Z2369 u38 38),(R Z5980 u68 68),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3228,(R (R (R Z6866 u68 68) u104 104) u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z659 79),(R Z4791 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1502,(R Z5349 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2574 113),Z6204,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3437,Z7176,Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4926,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,Z5506,Z1817,Z1817⟩,⟨(R u127 Z2840 127),Z6520,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3651,Z7351,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3882,(R Z7767 u116 116),(R u1 Z212 1)⟩,⟨Z1129,Z5101,Z1129,Z1129⟩,⟨Z2204,(R Z5819 u106 106),Z2204,Z2204⟩,⟨(R u108 Z3113 108),Z6695,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z496,(R (R Z4416 u26 26) u90 90),Z496,Z496⟩,⟨Z1392,(R (R Z5233 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6015 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),Z7051,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4813 u26 26) u90 90),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5390 u86 86) u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2636 113),Z6250,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,Z7216,Z3496,Z3496⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4951 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1911,(R (R Z5538 u26 26) u90 90),Z1911,Z1911⟩,⟨Z2880,Z6555,Z2880,Z2880⟩,⟨Z3701,Z7436,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,Z7641,(R u65 Z25 65)⟩,⟨Z972,(R Z5005 u106 106),Z972,Z972⟩,⟨Z2016,(R (R Z5579 u26 26) u90 90),Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R Z6592 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4142,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u24 Z1191 24),Z5146,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2300,(R Z5846 u106 106),Z2300,Z2300⟩,⟨Z3175,(R (R Z6757 u68 68) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z568,(R Z4735 u86 86),Z568,Z568⟩,⟨Z1430,Z5304,Z1430,Z1430⟩,⟨(R u49 Z2518 49),Z6140,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),Z7114,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4880,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5416 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6323 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3561,Z7256,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3800,Z7693,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u24 Z988 24),Z5048,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2084,Z5644,Z2084,Z2084⟩,⟨(R (R Z3017 u90 90) u106 106),Z6623,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4262 u86 86),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1235,(R (R (R Z5194 u26 26) u86 86) u90 90),Z1235,Z1235⟩,⟨Z2347,Z5869,Z2347,Z2347⟩,⟨Z3215,(R Z6829 u68 68),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z620 15),Z4772,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1478,(R (R (R Z5334 u26 26) u86 86) u90 90),Z1478,Z1478⟩,⟨(R u49 Z2542 49),Z6184,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,Z7144,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z768 15),Z4902,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1765,Z5460,Z1765,Z1765⟩,⟨(R u102 Z2791 102),Z6456,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3620,Z7296,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R Z7730 u116 116),(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),(R Z5083 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2142,Z5738,Z2142,Z2142⟩,⟨Z3086,(R Z6650 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4374 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1363,Z5219,Z1363,Z1363⟩,⟨Z2378,(R Z5991 u68 68),Z2378,Z2378⟩,⟨(R u63 Z3235 63),(R Z6873 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z678,(R Z4795 u86 86),Z678,Z678⟩,⟨Z1509,(R (R Z5356 u86 86) u106 106),Z1509,Z1509⟩,⟨(R Z2593 u116 116),Z6212,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3456,Z7186,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4937 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,(R (R Z5517 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u127 Z2849 127),Z6532,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3666,(R Z7379 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3984,(R (R Z7830 u104 104) u116 116),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1167,(R (R (R Z5108 u26 26) u90 90) u106 106),Z1167,Z1167⟩,⟨(R u108 Z2217 108),Z5824,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3125 63),(R Z6703 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4470,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1400,Z5242,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6020 u68 68) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),Z7062,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4819 u26 26) u90 90) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5395 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2658,Z6260,Z2658,Z2658⟩,⟨Z3505,(R Z7235 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z940,Z4962,Z940,Z940⟩,⟨(R u102 (R u70 Z1957 70) 102),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6560 u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3710,Z7442,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R Z7472 u104 104),(R u1 Z6 1)⟩,⟨Z951,(R (R (R Z4972 u26 26) u90 90) u106 106),Z951,Z951⟩,⟨(R u102 (R u70 Z1968 70) 102),(R (R Z5565 u26 26) u90 90),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u49 Z2920 49),Z6568,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z3994 u26 26) u90 90),(R Z7840 u116 116),(R u70 Z275 70)⟩,⟨(R Z1177 u88 88),(R (R Z5113 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2225 108),Z5829,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3138 63),Z6711,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4542,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1411,Z5262,Z1411,Z1411⟩,⟨(R Z2476 u44 44),(R Z6027 u68 68),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3266 63),Z7076,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4824 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5402 u86 86) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2672 u36 36),Z6280,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3538,(R Z7241 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R (R Z7670 u104 104) u116 116),(R u65 Z32 65)⟩,⟨(R u24 Z977 24),(R Z5029 u106 106),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2028 u104 104),(R (R Z5584 u26 26) u90 90),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2977,Z6600,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z331 79),(R Z4191 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1196 24),(R Z5177 u106 106),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2312,Z5853,Z2312,Z2312⟩,⟨Z3197,(R Z6768 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R Z588 u44 44),Z4748,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1441 u90 90),(R Z5316 u86 86),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 Z2527 113),Z6156,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3299 127),Z7119,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4886 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5424 u26 26) u90 90) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),Z6414,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3585,(R Z7274 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R Z7698 u104 104),(R u1 Z89 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z5057 u86 86),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2104,Z5660,Z2104,Z2104⟩,⟨(R u127 Z3049 127),(R Z6631 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4288 u86 86) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1277,(R Z5202 u86 86),Z1277,Z1277⟩,⟨Z2354,(R Z5942 u116 116),Z2354,Z2354⟩,⟨Z3221,(R Z6838 u68 68),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z645 79),Z4782,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,(R (R (R Z5339 u26 26) u86 86) u90 90),Z1492,Z1492⟩,⟨(R u49 Z2547 49),Z6195,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,(R Z7157 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z789 79),Z4917,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1787 u36 36),(R Z5490 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2808 63),Z6472,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3639,Z7343,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3874,(R Z7753 u104 104),(R Z165 u36 36)⟩,⟨Z1081,(R (R Z5088 u26 26) u90 90),Z1081,Z1081⟩,⟨Z2153,Z5748,Z2153,Z2153⟩,⟨(R Z3096 u44 44),(R Z6663 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z470,(R (R (R Z4395 u26 26) u90 90) u106 106),Z470,Z470⟩,⟨Z1376,(R (R Z5224 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u102 Z2389 102),(R Z5998 u68 68),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3249 127),Z7041,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z696 u6 6),Z4800,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1520,(R (R Z5366 u86 86) u106 106),Z1520,Z1520⟩,⟨(R u49 Z2598 49),Z6226,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z7194,Z3465,Z3465⟩⟩,⟨⟨Z887,(R Z4944 u86 86),Z887,Z887⟩,⟨(R Z1894 u38 38),(R (R (R Z5525 u26 26) u90 90) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2860,Z6539,Z2860,Z2860⟩,⟨Z3689,Z7412,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3739,Z7595,(R u1 Z10 1)⟩,⟨Z964,(R (R Z4976 u26 26) u90 90),Z964,Z964⟩,⟨Z1977,(R (R (R Z5569 u26 26) u90 90) u106 106),Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R Z6574 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z4006,(R Z7852 u116 116),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u24 Z1184 24),Z5134,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5835,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3152 127),(R Z6736 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4653 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1415 u26 26),Z5266,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2504 u104 104),Z6108,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3270 63),Z7096,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4852 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1644,(R Z5409 u86 86),Z1644,Z1644⟩,⟨(R u49 Z2706 49),Z6288,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3547,Z7246,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R Z7685 u116 116),(R u1 Z38 1)⟩,⟨(R u24 Z981 24),(R Z5038 u106 106),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2040,Z5600,Z2040,Z2040⟩,⟨Z2992,Z6608,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z343 79),Z4212,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1200 24),Z5184,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2318,Z5857,Z2318,Z2318⟩,⟨Z3202,(R (R Z6786 u68 68) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4754 u26 26) u90 90),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1446 u90 90),(R Z5324 u86 86),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u113 Z2531 113),Z6164,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z7124,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),Z4894,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5429 u26 26) u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2774 u38 38),(R Z6422 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3596,Z7279,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,(R Z7709 u116 116),(R u1 Z100 1)⟩,⟨Z1025,Z5070,Z1025,Z1025⟩,⟨Z2122,Z5729,Z2122,Z2122⟩,⟨(R u127 Z3061 127),(R Z6640 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4302 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1285 u90 90),(R Z5206 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2361,(R Z5966 u68 68),Z2361,Z2361⟩,⟨Z3225,(R Z6846 u68 68),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z656 79),(R Z4786 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1497,(R Z5346 u86 86),Z1497,Z1497⟩,⟨(R u49 Z2551 49),Z6200,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3432,(R Z7170 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z793 79),Z4922,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1799 100),Z5502,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2826 63),Z6488,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3645,Z7347,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3879,(R Z7763 u116 116),(R u1 Z206 1)⟩,⟨(R u24 Z1089 24),Z5097,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2159 u44 44),Z5752,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u108 Z3107 108),Z6672,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4411 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1388,(R (R Z5230 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2401,(R (R Z6003 u68 68) u104 104),Z2401,Z2401⟩,⟨(R u127 Z3253 127),Z7047,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u70 Z708 70),Z4810,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1542,(R Z5370 u86 86),Z1542,Z1542⟩,⟨(R u113 Z2633 113),Z6244,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R Z7199 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4948 u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u102 Z1901 102),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u24 Z2874 24),(R Z6544 u104 104),(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3694,Z7433,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R Z7636 u104 104),(R u65 Z21 65)⟩,⟨Z969,Z4988,Z969,Z969⟩,⟨Z2001,(R (R Z5573 u26 26) u90 90),Z2001,Z2001⟩,⟨(R u113 Z2947 113),Z6587,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,(R Z4060 u86 86),Z300,Z300⟩,⟨(R u24 Z1188 24),(R Z5141 u106 106),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5840 u106 106),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3163 127),(R Z6749 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4712,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1427,(R Z5296 u106 106),Z1427,Z1427⟩,⟨(R u49 Z2515 49),Z6132,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),Z7110,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4857,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1655,(R Z5413 u86 86),Z1655,Z1655⟩,⟨(R u49 Z2719 49),Z6311,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3555,Z7253,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,Z7689,(R u1 Z45 1)⟩,⟨Z985,Z5043,Z985,Z985⟩,⟨(R (R Z2053 u36 36) u38 38),Z5606,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6619 u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z359 24),(R (R (R Z4258 u26 26) u86 86) u90 90),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1204 24),Z5190,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2343,Z5864,Z2343,Z2343⟩,⟨Z3212,(R Z6818 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R Z612 u68 68),(R Z4768 u86 86),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1466,(R (R (R Z5329 u26 26) u86 86) u90 90),Z1466,Z1466⟩,⟨(R u113 Z2537 113),Z6170,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,Z7131,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z764 15),Z4899,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1737 u38 38),Z5456,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2782 102),(R Z6440 u116 116),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3616,Z7289,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R Z7716 u104 104),(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),(R Z5075 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2134 u106 106),(R Z5735 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3071,(R Z6646 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4316 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,Z5214,Z1343,Z1343⟩,⟨(R Z2370 u38 38),(R Z5982 u68 68),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3229,(R (R Z6867 u68 68) u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4792 u86 86) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,(R Z5350 u86 86),Z1503,Z1503⟩,⟨(R u113 Z2575 113),(R Z6206 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3439,Z7177,Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4930 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5507,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2841 127),(R Z6522 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3661,Z7356,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3883,Z7768,(R u1 Z213 1)⟩,⟨(R u24 Z1130 24),(R (R Z5102 u26 26) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2211 u44 44),(R Z5820 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3116 108),Z6696,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4418 u26 26) u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1393,(R (R Z5234 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6016 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),Z7052,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z716,(R (R Z4814 u26 26) u90 90),Z716,Z716⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5391 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R Z2645 u116 116),Z6254,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3498,Z7227,Z3498,Z3498⟩⟩,⟨⟨Z917,(R (R Z4952 u26 26) u90 90),Z917,Z917⟩,⟨Z1923,(R (R Z5539 u26 26) u90 90),Z1923,Z1923⟩,⟨(R (R Z2906 u104 104) u116 116),Z6556,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3703,(R Z7437 u104 104),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R Z7645 u104 104),(R u65 Z28 65)⟩,⟨Z973,Z5008,Z973,Z973⟩,⟨Z2022,(R (R Z5580 u26 26) u90 90),Z2022,Z2022⟩,⟨(R u113 Z2958 113),Z6594,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4146,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1192 24),Z5166,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2301,(R Z5847 u106 106),Z2301,Z2301⟩,⟨Z3177,(R (R Z6761 u68 68) u116 116),Z3177,Z3177⟩⟩,⟨⟨Z576,Z4736,Z576,Z576⟩,⟨Z1437,Z5307,Z1437,Z1437⟩,⟨(R u49 Z2520 49),(R Z6143 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3294 127),(R Z7115 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4881,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5417 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6338 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3572,Z7263,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R Z7694 u116 116),(R u65 Z69 65)⟩,⟨(R u24 Z989 24),Z5050,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2086,Z5647,Z2086,Z2086⟩,⟨(R u63 Z3024 63),Z6624,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z371,(R Z4264 u86 86),Z371,Z371⟩,⟨(R Z1259 u26 26),(R Z5196 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2348,Z5870,Z2348,Z2348⟩,⟨Z3216,(R Z6830 u68 68),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z621 15),Z4773,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1480,(R (R (R Z5335 u26 26) u86 86) u90 90),Z1480,Z1480⟩,⟨(R u49 Z2543 49),Z6188,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,Z7151,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z785 79),(R Z4905 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1782,Z5461,Z1782,Z1782⟩,⟨(R u102 Z2793 102),Z6460,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3632,Z7305,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z152,Z3863,Z7732,Z152⟩,⟨Z1075,(R Z5084 u86 86),Z1075,Z1075⟩,⟨Z2143,Z5739,Z2143,Z2143⟩,⟨Z3089,(R Z6651 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4378 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,Z5220,Z1364,Z1364⟩,⟨(R u102 Z2382 102),(R Z5992 u68 68),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3237 63),(R Z6880 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z690,(R Z4796 u86 86),Z690,Z690⟩,⟨Z1510,(R Z5359 u86 86),Z1510,Z1510⟩,⟨Z2594,Z6219,Z2594,Z2594⟩,⟨Z3458,Z7189,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4938 u26 26) u86 86) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,(R (R Z5518 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u127 Z2850 127),Z6534,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3670,(R Z7381 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z3986 u86 86),(R (R Z7831 u104 104) u116 116),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1168,(R (R Z5109 u26 26) u90 90),Z1168,Z1168⟩,⟨(R u108 Z2218 108),Z5825,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3126 63),(R Z6704 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4486 u106 106),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1401,Z5244,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6022 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),Z7066,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4820 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5398 u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2665,Z6264,Z2665,Z2665⟩,⟨Z3506,Z7236,Z3506,Z3506⟩⟩,⟨⟨Z941,(R (R Z4966 u26 26) u90 90),Z941,Z941⟩,⟨(R u102 Z1958 102),(R (R Z5560 u26 26) u90 90),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6562,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3715,Z7443,Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29680 ok29680)
