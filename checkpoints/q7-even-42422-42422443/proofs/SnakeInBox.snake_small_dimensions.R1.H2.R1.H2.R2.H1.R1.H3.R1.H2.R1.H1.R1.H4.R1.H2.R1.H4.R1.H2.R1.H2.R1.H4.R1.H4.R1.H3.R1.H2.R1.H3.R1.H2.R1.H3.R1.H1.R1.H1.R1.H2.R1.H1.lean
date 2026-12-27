import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s31139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (node (lf 11142328850567594819598) (lf 105562780467216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 12214501430) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982863588) (lf 129751499767816) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 42333143965709) (lf 89620667007004) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772813353) (lf 8043699236229295472668) (lf 31339772813353) (lf 31339772813353)) (node (lf 105181121531399715726983244) (lf 136354072559706) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980599027) (lf 134148203970572) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659209) (lf 107214866432052) (lf 10134659209) (lf 10134659209)) (node (lf 1613893) (lf 16912449576) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 107758515421196) (lf 16577798375) (lf 16577798375)) (node (lf 17249050817) (lf 101167015591986) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826971) (lf 1080976073842098252) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339913230) (lf 981902372551442476) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1080994218402152652) (lf 1004410481391730744) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3522871) (lf 8560172056890246201400) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16107552912) (lf 981863889644453904) (lf 16107552912) (lf 16107552912)) (node (lf 8191327264458147414166) (lf 981886979388637242) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880247) (lf 945837291111350284) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 1135014318951071772) (lf 13892706443) (lf 13892706443)) (node (lf 11585104751532957909018) (lf 9298167905236374257692) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12987084341976450695200) (lf 8043744298613848326220) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14020088513050675347548) (lf 7231871355800711905300) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 828750302433935496) (lf 918841538581725238) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12027736546106338197510) (lf 1008926169741606952) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757368004648) (lf 909808494965243924) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293449) (lf 127555697705016) (lf 3293449) (lf 3293449))) (node (node (lf 1319057) (lf 131954482479188) (lf 1319057) (lf 1319057)) (node (lf 16174932113) (lf 12214255668) (lf 16174932113) (lf 16174932113)) (node (lf 16040714415) (lf 945864779774967878) (lf 16040714415) (lf 16040714415)) (node (lf 3227973) (lf 909834883042984004) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (node (lf 1089973376620322978) (lf 1008892084880736284) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 9150503900445091135552) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445145505848) (lf 828753594659684364) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5570224147) (lf 138551552344104) (lf 5570224147) (lf 5570224147)) (node (lf 12886425756) (lf 100059182432296) (lf 12886425756) (lf 12886425756)) (node (lf 1876131) (lf 8265123242996786741326) (lf 1876131) (lf 1876131)) (node (lf 1007711) (lf 909808494763917332) (lf 1007711) (lf 1007711))) (node (node (lf 12550627467) (lf 963872585778118714) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233316286277107722) (lf 12214255660) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255266891) (lf 14966734898) (lf 8255266891) (lf 8255266891)) (node (lf 3490077) (lf 13556744266) (lf 3490077) (lf 3490077))) (node (node (lf 127005875364007) (lf 702640709391581200) (lf 127005875364007) (lf 127005875364007)) (node (lf 102157552558725185994768402) (lf 688180) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952553) (lf 1062964968028889170) (lf 17248952553) (lf 17248952553)) (node (lf 3539279) (lf 9003074065242245660740) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1188972292932182022) (lf 89619861700624) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 101717107957927) (lf 837755298235498524) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294605) (lf 123159127523406) (lf 51133398294605) (lf 51133398294605)) (node (lf 141303956054201) (lf 1044942872669356044) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10182981046450943836164) (lf 136350381572140) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1441222253865320504) (lf 918836583665713192) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7852630117) (lf 9298167939321234718810) (lf 7852630117) (lf 7852630117)) (node (lf 1958111) (lf 108862791794726) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 14362894422) (lf 270359) (lf 270359)) (node (lf 59928551710789) (lf 14630469676) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 14967046232) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506477) (lf 134155988795496) (lf 3506477) (lf 3506477))) (node (node (lf 129205167055019) (lf 918813493921415184) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158341) (lf 1135020364117164084) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 74772964802568) (lf 16309182643) (lf 16309182643)) (node (lf 3539291) (lf 1098993765584699474) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 1138821) (lf 1138821)) (node (lf 11745419407) (lf 9664364560) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215052822) (lf 9150503894947532996662) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 138555110105316) (lf 9002839845076273135624) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 81000834017446539126980612) (lf 107212853116956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524279136297) (lf 927827290783072284) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 138553498501216) (lf 794719) (lf 794719)) (node (lf 16846315739) (lf 93468420816916) (lf 16846315739) (lf 16846315739))) (node (node (lf 14563860617) (lf 113260637044788) (lf 14563860617) (lf 14563860617)) (node (lf 11953940565910645915652) (lf 1080976068271767592) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 122609640030220) (lf 16040911015) (lf 16040911015)) (node (lf 17248952545) (lf 115460666966066) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564815) (lf 963883583041880142) (lf 1564815) (lf 1564815)) (node (lf 13893197967) (lf 1080987063388209196) (lf 13893197967) (lf 13893197967)) (node (lf 1957999) (lf 891820484734795844) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 8707773031077955321912) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3309941) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 8043744265628499492880) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 8855419042361449857082) (lf 1777753) (lf 1777753)) (node (lf 9150697582724241866934) (lf 11140382732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 105564055535656) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16845856947) (lf 105557411594280) (lf 16845856947) (lf 16845856947)) (node (lf 17248821409) (lf 9298140910026889052236) (lf 17248821409) (lf 17248821409)) (node (lf 16980599021) (lf 7748461254658811691028) (lf 16980599021) (lf 16980599021))) (node (node (lf 972878685320429704) (lf 981884785264377910) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 118211393151111) (lf 1135039055815114792) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803301) (lf 1004421474092253204) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375377) (lf 115461874925636) (lf 3375377) (lf 3375377))) (node (node (lf 15101075617) (lf 1008923977362178134) (lf 15101075617) (lf 15101075617)) (node (lf 16175079569) (lf 1008906378532012084) (lf 16175079569) (lf 16175079569)) (node (lf 1657395039200723052) (lf 945866978798223434) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3211591) (lf 7969939303522319876164) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579221) (lf 1008892084880769052) (lf 31339638579221) (lf 31339638579221)) (node (lf 120410684874907) (lf 1008911876090396736) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554745) (lf 828760191729549324) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10403094675) (lf 107214866432044) (lf 10403094675) (lf 10403094675)) (node (lf 16912957596) (lf 117653515960360) (lf 16912957596) (lf 16912957596)) (node (lf 1892515) (lf 1008926169741606996) (lf 1892515) (lf 1892515)) (node (lf 2105595) (lf 8560235087493820203028) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 1116994973108994106) (lf 1286173) (lf 1286173)) (node (lf 113813212455051) (lf 12482723884) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726091) (lf 13154115652) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 14093615186) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981061849222) (lf 702640712344371216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1089990970954113218) (lf 16107044916) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679251) (lf 1062968266563772504) (lf 7852679251) (lf 7852679251)) (node (lf 3293523) (lf 9002956974950468698186) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1138699) (lf 819744752043212816) (lf 1138699) (lf 1138699)) (node (lf 135802102669463) (lf 112160655638556) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398229021) (lf 14630469716) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445854497302812229816) (lf 972888576092618764) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537312389) (lf 878304193596047406) (lf 10537312389) (lf 10537312389)) (node (lf 1581217) (lf 1116994970222805032) (lf 1581217) (lf 1581217)) (node (lf 16443580645) (lf 12818907144) (lf 16443580645) (lf 16443580645)) (node (lf 8658067569) (lf 127554489745446) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 15033172035) (lf 221199) (lf 221199)) (node (lf 59928551710733) (lf 16912449580) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630988) (lf 15570821224) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3457327) (lf 7748515307749944885286) (lf 3457327) (lf 3457327))) (node (node (lf 1053944579064422562) (lf 783705503489703952) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327672078421) (lf 138546787287092) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867061) (lf 7231790284410349322248) (lf 68727597867061) (lf 68727597867061)) (node (lf 3318163) (lf 1098997064119582808) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 136349106503696) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415303) (lf 9298276005921082507318) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 9002893888271801679880) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 10940022812) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023593) (lf 981870486714220572) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 927853679062138956) (lf 1843423) (lf 1843423)) (node (lf 16846119099) (lf 108861583835156) (lf 16846119099) (lf 16846119099))) (node (node (lf 14563942549) (lf 123156241842228) (lf 14563942549) (lf 14563942549)) (node (lf 112163408068740) (lf 117653516222504) (lf 112163408068740) (lf 112163408068740)) (node (lf 9076870068535266164902) (lf 127550328922124) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 129754318340146) (lf 3187075) (lf 3187075))) (node (node (lf 6509830173) (lf 1008919579315667022) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717255) (lf 1135043453861691436) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 972885278027612228) (lf 16175194347) (lf 16175194347)) (node (lf 3408193) (lf 9002956965054864048184) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 63225610002451) (lf 85764860084252) (lf 63225610002451) (lf 63225610002451)) (node (lf 66526963769429) (lf 117660629778496) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306077785) (lf 13153894412) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1224996691971784716) (lf 13086916648) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 102816351084699) (lf 5637505064) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 9298276018015710412876) (lf 942181) (lf 942181)) (node (lf 16980549869) (lf 9002839851673342902292) (lf 16980549869) (lf 16980549869))) (node (node (lf 6107144219) (lf 1080971125167358006) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575395639430) (lf 105557411659820) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080093924) (lf 1099000914557960212) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522833) (lf 129755526299716) (lf 3522833) (lf 3522833))) (node (node (lf 1368227) (lf 1135026965952036954) (lf 1368227) (lf 1368227)) (node (lf 1080987069697327248) (lf 1080966172666970164) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16175194345) (lf 111057050501194) (lf 16175194345) (lf 16175194345)) (node (lf 3162443) (lf 972885277826285636) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 1387172460663054386) (lf 927827290380206108) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 999919527894007962) (lf 119860458373196) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 141303956283625) (lf 101161244229644) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161207443) (lf 112163272884268) (lf 14161207443) (lf 14161207443)) (node (lf 516151) (lf 12214255656) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 1080987063388209236) (lf 1990851) (lf 1990851)) (node (lf 2105535) (lf 9002983966861419020308) (lf 2105535) (lf 2105535))) (node (node (lf 10478164982626875818004) (lf 13087801408) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 120410416439435) (lf 105558753935404) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 14966898758) (lf 16846250187) (lf 16846250187)) (node (lf 3424553) (lf 14496268376) (lf 3424553) (lf 3424553))) (node (node (lf 57727112241161) (lf 79168327188496) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056095482002) (lf 981896874993221684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 129749620613212) (lf 16577896691) (lf 16577896691)) (node (lf 3408215) (lf 1098989367538188362) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11476787339) (lf 918841536031588368) (lf 11476787339) (lf 11476787339)) (node (lf 135801968320663) (lf 119857237147676) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555767837) (lf 16912449620) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 1098989367538040844) (lf 2056315) (lf 2056315))) (node (node (lf 1237139) (lf 927848737299611694) (lf 1237139) (lf 1237139)) (node (lf 565315) (lf 13690830888) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1004418174752014344) (lf 16443547845) (lf 16443547845)) (node (lf 8658034785) (lf 101166478721066) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319067) (lf 16644595832) (lf 1319067) (lf 1319067)) (node (lf 59929625468941) (lf 1008918473160097836) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016824881924623227781164) (lf 15838576735) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3309875) (lf 8707908129171172032550) (lf 3309875) (lf 3309875))) (node (node (lf 59926403964941) (lf 927820693310439440) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327403610133) (lf 1135030259721961524) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434676557187077582389332) (lf 93467615510536) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3473761) (lf 1099008059235991644) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 16174669969) (lf 9150503874056812068880) (lf 16174669969) (lf 16174669969)) (node (lf 118211661586583) (lf 123157785346106) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 8707908112678497615880) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956871) (lf 981891931620196380) (lf 9731956871) (lf 9731956871)) (node (lf 16711688377) (lf 8265105201110486532124) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 1008918473160163404) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419804) (lf 9932865556) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416458889) (lf 138551552344116) (lf 12416458889) (lf 12416458889)) (node (lf 1630279) (lf 136347495596072) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 747678908379611156) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 111063023042616) (lf 3350935) (lf 3350935))) (node (node (lf 1319069) (lf 1135020368882270286) (lf 1319069) (lf 1319069)) (node (lf 16174932173) (lf 112161863598126) (lf 16174932173) (lf 16174932173)) (node (lf 16040943823) (lf 1062957271447494724) (lf 16040943823) (lf 16040943823)) (node (lf 3522881) (lf 8707908139066776682552) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 92487031319406406267060242) (lf 918820090991149084) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16711885015) (lf 136352327729216) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950943320) (lf 753676) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1187977) (lf 123156241842216) (lf 1187977) (lf 1187977)) (node (lf 12953542813) (lf 131948911886376) (lf 12953542813) (lf 12953542813)) (node (lf 1892581) (lf 1135020364117213262) (lf 1892581) (lf 1892581)) (node (lf 1056879) (lf 882786896999645204) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 918841538850160698) (lf 12550643867) (lf 12550643867)) (node (lf 58829979623499) (lf 5637570604) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449976939) (lf 12819185706) (lf 7449976939) (lf 7449976939)) (node (lf 3326229) (lf 129755660517446) (lf 3326229) (lf 3326229))) (node (node (lf 30239724216359) (lf 1135030262339436640) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033618231379) (lf 105558753935412) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177961) (lf 1099000918181838922) (lf 16175177961) (lf 16175177961)) (node (lf 3359055) (lf 1062957271447470148) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339772796951) (lf 1080949679992504348) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332555817045) (lf 138552156323916) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905641238713) (lf 909834881834975244) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7748434236364146507923) (lf 117660831105068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564855) (lf 1080963973643681832) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 8265123247394833252438) (lf 1876069) (lf 1876069)) (node (lf 2056383) (lf 93469628776486) (lf 2056383) (lf 2056383))) (node (node (lf 10537361557) (lf 13691805772) (lf 10537361557) (lf 10537361557)) (node (lf 8634058123378647646346) (lf 13690830892) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1941613) (lf 14093639762) (lf 1941613) (lf 1941613)) (node (lf 3326251) (lf 15570108508) (lf 3326251) (lf 3326251))) (node (node (lf 1400875) (lf 79170474672144) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 113255335444532) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880275) (lf 9126903816) (lf 16577880275) (lf 16577880275)) (node (lf 3359067) (lf 972892974407680082) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13624500363) (lf 981891930814890000) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651826838) (lf 138548935098396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556749) (lf 136353804124246) (lf 68725718556749) (lf 68725718556749)) (node (lf 8389615675) (lf 118753430536204) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 1008913530592428078) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 14630469672) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1826828) (lf 7047274567) (lf 7047274567)) (node (lf 8657838145) (lf 118758665027626) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826977) (lf 112163272949836) (lf 1826977) (lf 1826977)) (node (lf 129756131049668) (lf 119852807913516) (lf 129756131049668) (lf 129756131049668)) (node (lf 139104396091597) (lf 882798991828877354) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359031) (lf 8560235099588448108586) (lf 3359031) (lf 3359031))) (node (node (lf 1433647) (lf 1080943082922737680) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 105565330604086) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187076642734132) (lf 111059801817096) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3162467))))) (node (node (node (node (node (lf 155659) (lf 3178857) (lf 155659) (lf 155659)) (node (lf 11745452199) (lf 864770298930003984) (lf 11745452199) (lf 11745452199)) (node (lf 65426915254355) (lf 131953610063926) (lf 65426915254355) (lf 65426915254355)) (node (lf 138555110105330) (lf 134149546344456) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 42334217707533) (lf 107212853051420) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524279136309) (lf 8265060165114212745244) (lf 66524279136309) (lf 66524279136309)) (node (lf 105180088500219139439820828) (lf 138553095848026) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980599019) (lf 1062977062656868364) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416376981) (lf 105564055535668) (lf 12416376981) (lf 12416376981)) (node (lf 11953940565911115702338) (lf 112155823800360) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638257863) (lf 122608700391436) (lf 15638257863) (lf 15638257863)) (node (lf 17249018097) (lf 107764085456946) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237135) (lf 1117004870861127756) (lf 1237135) (lf 1237135)) (node (lf 100949364644899552838074382) (lf 1008923970718318636) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135039063399416012) (lf 909828286174543928) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3359035) (lf 8707746009480191049784) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (node (lf 131954281660560) (lf 1008885487811330064) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061571222) (lf 1008908577555513402) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 81370034634764) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 10939105320) (lf 11745222791) (lf 11745222791)) (node (lf 11585104751532957843482) (lf 3490021416) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12987084341976450662432) (lf 8265105227498765598796) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 14020102025498824900700) (lf 7748380189865518874644) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 972865490509791368) (lf 927841589735833654) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12027736550504384708614) (lf 1117015860944044072) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044840) (lf 945837291984273428) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326217) (lf 129754720993336) (lf 3326217) (lf 3326217))) (node (node (lf 1581217) (lf 136352529055828) (lf 1581217) (lf 1581217)) (node (lf 16175079629) (lf 918834384642424884) (lf 16175079629) (lf 16175079629)) (node (lf 8855513644349823500462) (lf 108858027245638) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260741) (lf 8560199085085080240196) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 1089971177395601554) (lf 1116978477548240924) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357961242) (lf 927847081992372288) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955257345633878072) (lf 91265639432204) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5570256915) (lf 10939170860) (lf 5570256915) (lf 5570256915)) (node (lf 16913006778) (lf 426024) (lf 16913006778) (lf 16913006778)) (node (lf 1925351) (lf 981902372551442516) (lf 1925351) (lf 1925351)) (node (lf 974959) (lf 8707773011286746021908) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 981891933633462330) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233317385788735498) (lf 918834384642424876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 12819300408) (lf 7181262891) (lf 7181262891)) (node (lf 3522845) (lf 129755928952906) (lf 3522845) (lf 3522845))) (node (node (lf 819750800901554310) (lf 702640710196887568) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102158438002440724053245970) (lf 14362001460) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974505) (lf 1099000918718709842) (lf 1974505) (lf 1974505)) (node (lf 3162451) (lf 9002956972751445442630) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1188972292932182020) (lf 878297594512916496) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 135802102669491) (lf 105563585773596) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605909) (lf 136353267253326) (lf 68725718605909) (lf 68725718605909)) (node (lf 136904835801273) (lf 1062957271447273484) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10182981059645083369476) (lf 138549404860460) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11806492703664705568800) (lf 102260219002920) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693637) (lf 9298276037806919712880) (lf 7315693637) (lf 7315693637)) (node (lf 1958079) (lf 111061815083046) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 14631329882) (lf 270351) (lf 270351)) (node (lf 42336231399437) (lf 15033172012) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 1564764) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359023) (lf 134156257230956) (lf 3359023) (lf 3359023))) (node (node (lf 129204361715851) (lf 79170474704912) (lf 129204361715851) (lf 129204361715851)) (node (lf 46734814781461) (lf 119852807913524) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 1044909887320064008) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3178845) (lf 8707908153360427843666) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 117657408552976) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748167) (lf 981884780365381686) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 7748515291257270468616) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017453136196747268) (lf 819744752848519196) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 35737953542185) (lf 7896134290838605381660) (lf 35737953542185) (lf 35737953542185)) (node (lf 778331) (lf 136355548954736) (lf 778331) (lf 778331)) (node (lf 16846315707) (lf 97866467393556) (lf 16846315707) (lf 16846315707))) (node (node (lf 14564139159) (lf 113262784528436) (lf 14564139159) (lf 14564139159)) (node (lf 97926681115943859833552900) (lf 1117004865827602472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 118753631862796) (lf 16577781959) (lf 16577781959)) (node (lf 17248952513) (lf 118759201898546) (lf 17248952513) (lf 17248952513))) (node (node (lf 8191210140627507527822) (lf 981897979403911246) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16040714439) (lf 1117015860944044076) (lf 16040714439) (lf 16040714439)) (node (lf 7584211023) (lf 909834883244310596) (lf 7584211023) (lf 7584211023)) (node (lf 3522875) (lf 9002920936257845018680) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3342709) (lf 1409392645) (lf 1409392645)) (node (lf 32439284441139) (lf 8265105194513416765456) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332287348821) (lf 112163071557696) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 11408850956) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 1335336) (lf 1187857) (lf 1187857)) (node (lf 12550758555) (lf 360488) (lf 12550758555) (lf 12550758555)) (node (lf 1153045214564909216) (lf 9150593979034708475980) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 141304224719085) (lf 7969822183543728963604) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 972878685320413320) (lf 981891933365026870) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1035945575865442498) (lf 1135043453861691432) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465828) (lf 81370236551188) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408145) (lf 118760409858116) (lf 3408145) (lf 3408145))) (node (node (lf 319523) (lf 1080981571400237142) (lf 319523) (lf 319523)) (node (lf 131956429406412) (lf 1135007169977434164) (lf 131956429406412) (lf 131956429406412)) (node (lf 1657395039200723048) (lf 1004418179181199434) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3260743) (lf 945863680062013508) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864371) (lf 837755296490618908) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003407855771) (lf 1116998268757901376) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456473) (lf 882806686598234124) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013707411) (lf 105564055535660) (lf 12013707411) (lf 12013707411)) (node (lf 16913006748) (lf 119852807651368) (lf 16913006748) (lf 16913006748)) (node (lf 1990891) (lf 1080983764853276756) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 9002956945263654748180) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 12885426211) (lf 51129237020685) (lf 51129237020685)) (node (lf 129207314784459) (lf 102260219002924) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726059) (lf 14966882372) (lf 15906726059) (lf 15906726059)) (node (lf 3162407) (lf 127557442535506) (lf 3162407) (lf 3162407))) (node (node (lf 8486322024707295297670) (lf 8264843985735028801552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981902380672499858) (lf 16643981364) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679219) (lf 1062972122102333528) (lf 7852679219) (lf 7852679219)) (node (lf 3342675) (lf 972888576361168970) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2885787659) (lf 878304191582781456) (lf 2885787659) (lf 2885787659)) (node (lf 100617327796375) (lf 113260167282716) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 15033172052) (lf 68725718605853) (lf 68725718605853)) (node (lf 9187586568371679461560) (lf 111056849027084) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85771907383428) (lf 11678277678) (lf 85771907383428) (lf 85771907383428)) (node (lf 2105537) (lf 12885426216) (lf 2105537) (lf 2105537)) (node (lf 15638241477) (lf 14966390792) (lf 15638241477) (lf 15638241477)) (node (lf 8658067553) (lf 129753513033766) (lf 8658067553) (lf 8658067553))) (node (node (lf 778267) (lf 15033983072) (lf 778267) (lf 778267)) (node (lf 59929625468997) (lf 112155823800364) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016382146554406048989228) (lf 15570108511) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3522863) (lf 9002893904764476096550) (lf 3522863) (lf 3522863))) (node (node (lf 1053937981793255562) (lf 837748699420852240) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133264076821) (lf 1080983764853276724) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306044981) (lf 7748299118475156291592) (lf 66528306044981) (lf 66528306044981)) (node (lf 3375457) (lf 9003056061838852423768) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 8781505959233624260750) (lf 138548129792016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 105565599039546) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 9002956938666584981512) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 13087506460) (lf 5301739535) (lf 5301739535)) (node (lf 12953526455) (lf 1008892084881096732) (lf 12953526455) (lf 12953526455)) (node (lf 1827035) (lf 8265069198701746569292) (lf 1827035) (lf 1827035)) (node (lf 9298289549712696230074) (lf 111060607123476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416360585) (lf 123158389325876) (lf 12416360585) (lf 12416360585)) (node (lf 1026932878448541828) (lf 119852807913512) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 129757338238988) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 134152364916786) (lf 3219847) (lf 3219847))) (node (node (lf 4362346513) (lf 1080977173353726030) (lf 4362346513) (lf 4362346513)) (node (lf 131405532717199) (lf 11677368366) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 107758515617860) (lf 16175194343) (lf 16175194343)) (node (lf 3440961) (lf 9002983986652628320312) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 63225878437907) (lf 85765396955164) (lf 63225878437907) (lf 63225878437907)) (node (lf 12691900407449987498068) (lf 119859653066816) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528306077753) (lf 13288128524) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224996691971784712) (lf 117660831105064) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 138001260109979) (lf 117653515894824) (lf 138001260109979) (lf 138001260109979)) (node (lf 942183) (lf 963883575726997582) (lf 942183) (lf 942183)) (node (lf 1153060609606975724) (lf 7453367392674450538516) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6107389979) (lf 1135007172595253302) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489704943750) (lf 426028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355549880550) (lf 12819152934) (lf 136355549880550) (lf 136355549880550)) (node (lf 3178773) (lf 134153572876356) (lf 3178773) (lf 3178773))) (node (node (lf 1400995) (lf 1080987066810892384) (lf 1400995) (lf 1400995)) (node (lf 131956429406352) (lf 1135009369000722484) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194345) (lf 1044946171204460618) (lf 16175194345) (lf 16175194345)) (node (lf 3195211) (lf 8707836088069808390212) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1387172460663054356) (lf 85767544537116) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1126021967331868826) (lf 123158993305676) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141303956283609) (lf 1044936275599491084) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013756563) (lf 113260637044780) (lf 12013756563) (lf 12013756563)) (node (lf 516143) (lf 918834384642424872) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 1117015860944044116) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 1044916484390486036) (lf 2056439) (lf 2056439))) (node (node (lf 10478164982626875817996) (lf 927847087293972544) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8634058124478226456770) (lf 981890277923356716) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250155) (lf 13557555274) (lf 16846250155) (lf 16846250155)) (node (lf 3457321) (lf 127557845188696) (lf 3457321) (lf 3457321))) (node (node (lf 57728185999369) (lf 819734300642836496) (lf 57728185999369) (lf 57728185999369)) (node (lf 51133264076883) (lf 1008918473160097844) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846332147) (lf 134148203970623) (lf 16846332147) (lf 16846332147)) (node (lf 3424599) (lf 8707908148962381332554) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624270987) (lf 927831143100301328) (lf 13624270987) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 123155772080156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057741) (lf 119861129461846) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615731) (lf 115454895603724) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237127) (lf 107214061338670) (lf 1237127) (lf 1237127)) (node (lf 581699) (lf 13825065000) (lf 581699) (lf 581699)) (node (lf 1099008067021611204) (lf 122605478772748) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658034753) (lf 107763548586026) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319063) (lf 16913031292) (lf 1319063) (lf 1319063)) (node (lf 13758980293) (lf 1117004865827602476) (lf 13758980293) (lf 13758980293)) (node (lf 139104396091627) (lf 15839518828) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326259) (lf 6789203553321033809962) (lf 3326259) (lf 3326259))) (node (node (lf 164933992292394) (lf 79170474770448) (lf 164933992292394) (lf 164933992292394)) (node (lf 64327672045637) (lf 1135039055815114804) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676557187077582258228) (lf 97865662087176) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3490145) (lf 9003074085033454960744) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 16174817425) (lf 927820693713305616) (lf 16174817425) (lf 16174817425)) (node (lf 135804116164759) (lf 131953878499386) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130775) (lf 9932275724) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745239183) (lf 1008895937198424092) (lf 11745239183) (lf 11745239183)) (node (lf 136352328261814) (lf 8265123215508996046876) (lf 136352328261814) (lf 136352328261814)) (node (lf 12987084341976450695256) (lf 1080976068271833164) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 14020102025499227619436) (lf 127553281785876) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14563942537) (lf 837769597188259894) (lf 14563942537) (lf 14563942537)) (node (lf 47834057990151) (lf 138546787287080) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642281) (lf 882786897200971796) (lf 66528037642281) (lf 66528037642281)) (node (lf 3416479) (lf 115461069619256) (lf 3416479) (lf 3416479))) (node (node (lf 10805813393) (lf 117660831105108) (lf 10805813393) (lf 10805813393)) (node (lf 13893214353) (lf 11677630510) (lf 13893214353) (lf 13893214353)) (node (lf 16040943791) (lf 1062972120760156228) (lf 16040943791) (lf 16040943791)) (node (lf 3547567) (lf 9003056044246666379320) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3539321) (lf 2617319431) (lf 2617319431)) (node (lf 102816619585683) (lf 85767544438812) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711950553) (lf 138551351017536) (lf 16711950553) (lf 16711950553)) (node (lf 113643749955258445950943288) (lf 15570108428) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319057) (lf 123158389325864) (lf 1319057) (lf 1319057)) (node (lf 16980123835) (lf 136347495268392) (lf 16980123835) (lf 16980123835)) (node (lf 1925349) (lf 8043744299713359953998) (lf 1925349) (lf 1925349)) (node (lf 1056863) (lf 8560172037099036901396) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 927843788759089210) (lf 14698127515) (lf 14698127515)) (node (lf 99740291233317385855918146) (lf 123151745187884) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255283307) (lf 11409285162) (lf 8255283307) (lf 8255283307)) (node (lf 3375389) (lf 134153707094086) (lf 3375389) (lf 3375389))) (node (node (lf 88859811084653856798556166) (lf 1135030264486920288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 63228026200147) (lf 1008911876090232884) (lf 63228026200147) (lf 63228026200147)) (node (lf 17248952557) (lf 1004421478253002834) (lf 17248952557) (lf 17248952557)) (node (lf 3408207) (lf 1098986069003305028) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1188959098322862084) (lf 117660831105059) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 65424633258007) (lf 1134992876326256668) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332555817037) (lf 13825114190) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905641107641) (lf 945863679390810124) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1220629) (lf 119857706909740) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 1116992771199516712) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 8855446079352376918102) (lf 7315726437) (lf 7315726437)) (node (lf 2023663) (lf 97867675353126) (lf 2023663) (lf 2023663))) (node (node (lf 10805813397) (lf 13826023502) (lf 10805813397) (lf 10805813397)) (node (lf 8634058124478159274122) (lf 13825065004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722712109) (lf 14966997074) (lf 62129722712109) (lf 62129722712109)) (node (lf 3375405) (lf 15838576732) (lf 3375405) (lf 3375405))) (node (node (lf 32438747504683) (lf 1116971880478474256) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995625029) (lf 981897974504865844) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 747672307484426248) (lf 16577880243) (lf 16577880243)) (node (lf 3391835) (lf 9002984000946279481426) (lf 3391835) (lf 3391835)))) (node (node (node (lf 909820593553129611) (lf 1008895936393117712) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 9076653868811560468630) (lf 7600977378459460927516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995575837) (lf 138552827412566) (lf 51132995575837) (lf 51132995575837)) (node (lf 8255332411) (lf 1062968266563715084) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642899) (lf 1080971124630487086) (lf 14429642899) (lf 14429642899)) (node (lf 1630403) (lf 15033172008) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 93464864047116) (lf 7047274535) (lf 7047274535)) (node (lf 17249050873) (lf 11409260586) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269911) (lf 963882483530252364) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 123151745450028) (lf 1695823) (lf 1695823)) (node (lf 139104127590605) (lf 1004421475568648234) (lf 139104127590605) (lf 139104127590605)) (node (lf 3424567) (lf 7453367412465659838520) (lf 3424567) (lf 3424567))) (node (node (lf 11142112669538808283150) (lf 1134986279256490000) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762974726248130400632900) (lf 7527136373262611120182) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028083) (lf 118756383326216) (lf 139104933028083) (lf 139104933028083)) (lf 3228003))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452175) (lf 8265006115321614434320) (lf 11745452175) (lf 11745452175)) (node (lf 65426915254343) (lf 136351656640566) (lf 65426915254343) (lf 65426915254343)) (node (lf 136355885498596) (lf 8707610875103090622472) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 42334217805837) (lf 878297595318222876) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737953558569) (lf 9150503880653881835548) (lf 35737953558569) (lf 35737953558569)) (node (lf 105181121517887267174711324) (lf 131956428636256) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16980599003) (lf 1099008059235991564) (lf 16980599003) (lf 16980599003))) (node (node (lf 14563860629) (lf 1597492) (lf 14563860629) (lf 14563860629)) (node (lf 11953868503918561476612) (lf 963882476215304232) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638257831) (lf 111057050353676) (lf 15638257831) (lf 15638257831)) (node (lf 17249018081) (lf 108863597101106) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564823) (lf 1135019269370642508) (lf 1564823) (lf 1564823)) (node (lf 13893198023) (lf 1008926169741606956) (lf 13893198023) (lf 13893198023)) (node (lf 1135037413930598604) (lf 1004413779926663224) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3391803) (lf 9002893914660080746552) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3178869) (lf 872488965) (lf 872488965)) (node (lf 131954281660560) (lf 1116971880478834704) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061472918) (lf 1135009369000935482) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 1062930883167813644) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 13086654504) (lf 13892706439) (lf 13892706439)) (node (lf 12550824107) (lf 100059182366760) (lf 12550824107) (lf 12550824107)) (node (lf 17248821465) (lf 9298122895628379537484) (lf 17248821465) (lf 17248821465)) (node (lf 139105067245805) (lf 9002758786880050085908) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 972878685320429716) (lf 927848737836482614) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 98531217821735768159698950) (lf 1135030259721961512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860028456) (lf 1004418175557320724) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3178765) (lf 134152767569976) (lf 3178765) (lf 3178765))) (node (node (lf 1843361) (lf 138551552344148) (lf 1843361) (lf 1843361)) (node (lf 15101173905) (lf 100061195714612) (lf 15101173905) (lf 15101173905)) (node (lf 1974385) (lf 1044943972181205062) (lf 1974385) (lf 1974385)) (node (lf 3342661) (lf 8707773037675025088580) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376418857106) (lf 85765396987932) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357895706) (lf 963875879145603136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554793) (lf 1044926379994693644) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5570453523) (lf 13086654508) (lf 5570453523) (lf 5570453523)) (node (lf 138551351525532) (lf 112155286732840) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990887) (lf 1008923970718318676) (lf 1990887) (lf 1990887)) (node (lf 909407) (lf 7969939277134040809492) (lf 909407) (lf 909407))) (node (node (lf 14698373275) (lf 1008908582051905594) (lf 14698373275) (lf 14698373275)) (node (lf 120410416455883) (lf 100061195714604) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960235) (lf 14966784056) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 134153975529546) (lf 3473695) (lf 3473695))) (node (node (lf 1035927981531652258) (lf 7084252365015470014480) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 102158438020455122562727954) (lf 14630469684) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2105585) (lf 118753631895640) (lf 2105585) (lf 2105585)) (node (lf 3195219) (lf 1098987168514932806) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9731907719) (lf 89619861766160) (lf 9731907719) (lf 9731907719)) (node (lf 101717107859607) (lf 8043645193033766928412) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294557) (lf 138552290541646) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445854497302812360920) (lf 1098986069003108364) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 83418980840616371454885892) (lf 107214061076526) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1441222253865320480) (lf 1008908577555300392) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852564549) (lf 122607492390962) (lf 7852564549) (lf 7852564549)) (node (lf 9445859000902036996286) (lf 118758396592166) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778273) (lf 15033172003) (lf 778273) (lf 778273)) (node (lf 59929625469003) (lf 16107044908) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722466349) (lf 778332) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408175) (lf 7305739406784581795878) (lf 3408175) (lf 3408175))) (node (node (lf 129205167022219) (lf 1008885487811002384) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327135158293) (lf 123151745450036) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 1062924286097981448) (lf 2007157) (lf 2007157)) (node (lf 3244381) (lf 9003056058540317540434) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (node (lf 16040452239) (lf 123154966773776) (lf 16040452239) (lf 16040452239)) (node (lf 135804250415315) (lf 1116992771199762486) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147495) (lf 882780299929878536) (lf 8121147495) (lf 8121147495))) (node (node (lf 1171471) (lf 878301993364799516) (lf 1171471) (lf 1171471)) (node (lf 66524816023605) (lf 8265069172313467502620) (lf 66524816023605) (lf 66524816023605)) (node (lf 778327) (lf 138554572243056) (lf 778327) (lf 778327)) (node (lf 16846250203) (lf 101165002326036) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805747849) (lf 13086916660) (lf 10805747849) (lf 10805747849)) (node (lf 125907840311429) (lf 1135019264605519912) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 122610042732556) (lf 16577781927) (lf 16577781927)) (node (lf 17248821441) (lf 11946131506) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214830097) (lf 981897981551394894) (lf 2214830097) (lf 2214830097)) (node (lf 13893165199) (lf 1135030259721961516) (lf 13893165199) (lf 13893165199)) (node (lf 7584210991) (lf 945863680263340100) (lf 7584210991) (lf 7584210991)) (node (lf 3350935) (lf 945857082992246840) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 32439150206995) (lf 9150548910053085855760) (lf 32439150206995) (lf 32439150206995)) (node (lf 66526426882133) (lf 113262583201856) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440295513) (lf 11945787404) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10035172900632860393480) (lf 1597480) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16845856939) (lf 112155286667304) (lf 16845856939) (lf 16845856939)) (node (lf 843877) (lf 9298167931624653324364) (lf 843877) (lf 843877)) (node (lf 17249050869) (lf 828743701471100948) (lf 17249050869) (lf 17249050869))) (node (node (lf 1269787) (lf 1008906383028650038) (lf 1269787) (lf 1269787)) (node (lf 963883583311200390) (lf 11677319212) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621465828) (lf 1044916484390510612) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457297) (lf 13154091076) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 1008926176385433690) (lf 352291) (lf 352291)) (node (lf 123159128408208) (lf 12482723892) (lf 123159128408208) (lf 123159128408208)) (node (lf 132507192107241) (lf 972888576562495562) (lf 132507192107241) (lf 132507192107241)) (node (lf 3293511) (lf 8560235113882099269700) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412501) (lf 10469408796) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407790235) (lf 13690896460) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775456441) (lf 891813885987192844) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161191059) (lf 1335340) (lf 14161191059) (lf 14161191059)) (node (lf 532543) (lf 123151745187880) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 1117012562409111636) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 972858889547218964) (lf 2105583) (lf 2105583))) (node (node (lf 10477894764999764770828) (lf 12886237248) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 120410282221707) (lf 12885426220) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943819) (lf 13289119814) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 129756465823826) (lf 3309863) (lf 3309863))) (node (node (lf 31338833174537) (lf 9150287701274697891856) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089988771729391762) (lf 16912449588) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896947) (lf 1099000919121363032) (lf 7986896947) (lf 7986896947)) (node (lf 3375445) (lf 1044946171204436042) (lf 3375445) (lf 3375445)))) (node (node (node (lf 5033271307) (lf 10939924496) (lf 5033271307) (lf 5033271307)) (node (lf 135801968418983) (lf 10469670940) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767885) (lf 16107044948) (lf 53332555767885) (lf 53332555767885)) (node (lf 9445854497302006923448) (lf 1044946171204288524) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1237015) (lf 13087653934) (lf 1237015) (lf 1237015)) (node (lf 12953526433) (lf 918839882200645672) (lf 12953526433) (lf 12953526433)) (node (lf 16443613413) (lf 1004403881100640264) (lf 16443613413) (lf 16443613413)) (node (lf 8658067521) (lf 134151559610406) (lf 8658067521) (lf 8658067521))) (node (node (lf 188431) (lf 16107462768) (lf 188431) (lf 188431)) (node (lf 51132458639373) (lf 963882476215304236) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824881924623630434348) (lf 15571083368) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3162419) (lf 9002956955159259398182) (lf 3162419) (lf 3162419))) (node (node (lf 1053944578863022218) (lf 9664102416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327403610181) (lf 1135026961187029044) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528305913909) (lf 9002677715489687502856) (lf 66528305913909) (lf 66528305913909)) (node (lf 3408225) (lf 1062977062656868444) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 12953444497) (lf 918813494458548240) (lf 12953444497) (lf 12953444497)) (node (lf 135804250415255) (lf 112162668904506) (lf 135804250415255) (lf 135804250415255)) (node (lf 113038991888536552793096246) (lf 9002983960264349253640) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5301985295) (lf 918841536836894748) (lf 5301985295) (lf 5301985295)) (node (lf 136902151184567) (lf 1134992876326518812) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827031) (lf 963882476215369804) (lf 1827031) (lf 1827031)) (node (lf 2072701) (lf 115458653700116) (lf 2072701) (lf 2072701))) (node (node (lf 14563844233) (lf 138546787024931) (lf 14563844233) (lf 14563844233)) (node (lf 125357547602052) (lf 123151745450024) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642343) (lf 9932890132) (lf 66528037642343) (lf 66528037642343)) (node (lf 3285391) (lf 107764488110136) (lf 3285391) (lf 3285391))) (node (node (lf 6509830161) (lf 1117005968225271886) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 95663149187118) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 122608700588100) (lf 16175194319) (lf 16175194319)) (node (lf 3473729) (lf 1062950674377703480) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 92487031301390908245950482) (lf 819740897712603164) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 136904298930391) (lf 123158187999296) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528305946681) (lf 14093533196) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1224996691971768328) (lf 119857706909736) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 138001260044443) (lf 119852807585832) (lf 138001260044443) (lf 138001260044443)) (node (lf 942187) (lf 981897974504915022) (lf 942187) (lf 942187)) (node (lf 1056891) (lf 7748515297854340235284) (lf 1056891) (lf 1056891))) (node (node (lf 10537361555) (lf 864793393975787578) (lf 10537361555) (lf 10537361555)) (node (lf 1663051) (lf 112155286732844) (lf 1663051) (lf 1663051)) (node (lf 136355549880548) (lf 11140849702) (lf 136355549880548) (lf 136355549880548)) (node (lf 3195157) (lf 111063962566726) (lf 3195157) (lf 3195157))) (node (node (lf 1466531) (lf 1080987068958376032) (lf 1466531) (lf 1466531)) (node (lf 131956429389968) (lf 12885426228) (lf 131956429389968) (lf 131956429389968)) (node (lf 1974511) (lf 1062960569982378058) (lf 1974511) (lf 1974511)) (node (lf 3244363) (lf 9002983993249698086980) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 981870486713958428) (lf 1499191) (lf 1499191)) (node (lf 1126021967331803290) (lf 131955086458956) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141303956283577) (lf 1062950674377408524) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161240211) (lf 10939433004) (lf 14161240211) (lf 14161240211)) (node (lf 1581247) (lf 100061195714600) (lf 1581247) (lf 1581247)) (node (lf 1597603) (lf 1135030259721961556) (lf 1597603) (lf 1597603)) (node (lf 2056431) (lf 1098959680724238356) (lf 2056431) (lf 2056431))) (node (node (lf 10478164980977407000588) (lf 1008911880586788928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8043708269824413548682) (lf 1008911876090232876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772246187) (lf 13556768842) (lf 15772246187) (lf 15772246187)) (node (lf 3162411) (lf 129756868477016) (lf 3162411) (lf 3162411))) (node (node (lf 1333122668064743462) (lf 9664004112) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 48933972369477) (lf 1080976068271767604) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 134155384815708) (lf 16443662547) (lf 16443662547)) (node (lf 3490135) (lf 9003056054142271029322) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11476885643) (lf 927848735286345744) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925158) (lf 131951865233436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555702301) (lf 123159664394326) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389615723) (lf 1044950569250865164) (lf 8389615723) (lf 8389615723))) (node (node (lf 1499287) (lf 963877534318641198) (lf 1499287) (lf 1499287)) (node (lf 614467) (lf 688168) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1564684) (lf 1892455) (lf 1892455)) (node (lf 8657969249) (lf 108863060230186) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 927853686511222860) (lf 1319055) (lf 1319055)) (node (lf 15906480331) (lf 1008919572671741996) (lf 15906480331) (lf 15906480331)) (node (lf 139104127639757) (lf 16375513183) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375413) (lf 7453313361573549899818) (lf 3375413) (lf 3375413))) (node (node (lf 1351139264859291660) (lf 981863889644191760) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 51132995510293) (lf 102266795671606) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434528969722038816768052) (lf 101164197019656) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 12886327440) (lf 8265069165716397735952) (lf 12886327440) (lf 12886327440)) (node (lf 135804116066455) (lf 138550948364346) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130743) (lf 882786895388639244) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 1008913529384468508) (lf 13892722831) (lf 13892722831)) (node (lf 1531963) (lf 9298140883638609985564) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517664) (lf 1117004865827668044) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 14020102025499227619420) (lf 129752305074196) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14564139169) (lf 878304194132918326) (lf 14564139169) (lf 14564139169)) (node (lf 12027736550504854511682) (lf 1008923970718318632) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 1004410478975811604) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178761) (lf 118759604551736) (lf 3178761) (lf 3178761))) (node (node (lf 12953329821) (lf 119859854393428) (lf 12953329821) (lf 12953329821)) (node (lf 16175079631) (lf 918829987132964910) (lf 16175079631) (lf 16175079631)) (node (lf 16040911055) (lf 1099000917779185732) (lf 16040911055) (lf 16040911055)) (node (lf 3178821) (lf 9003074058645175894072) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 133603213631667) (lf 963856087935942684) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354476007638) (lf 918839882737614912) (lf 136354476007638) (lf 136354476007638)) (node (lf 113643749955258445950812216) (lf 15838576652) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3422724115) (lf 131954482479144) (lf 3422724115) (lf 3422724115)) (node (lf 16980074653) (lf 138546786959400) (lf 16980074653) (lf 16980074653)) (node (lf 1990885) (lf 8265105228598277226574) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 8707745989688981749780) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 927848738104918074) (lf 12550627475) (lf 12550627475)) (node (lf 99739700883462732043010058) (lf 138546787024940) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742795) (lf 14966669354) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 115462277578826) (lf 3391773) (lf 3391773))) (node (node (lf 88859811120682653817520134) (lf 1117024662070427760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033618214931) (lf 13690830900) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952557) (lf 115455097012306) (lf 17248952557) (lf 17248952557)) (node (lf 3457359) (lf 8707908145663846449220) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740061023700435124228) (lf 119859854393379) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 93696104730989123407855638) (lf 100066027552796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 117661569302606) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185305) (lf 972885277557686284) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 46732801122323) (lf 119859854393388) (lf 46732801122323) (lf 46732801122323)) (node (lf 1581121) (lf 1135007169977434152) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 9150593984532266614870) (lf 7852597349) (lf 7852597349)) (node (lf 2023647) (lf 101166210285606) (lf 2023647) (lf 2023647))) (node (node (lf 87971467575444) (lf 688163) (lf 87971467575444) (lf 87971467575444)) (node (lf 1679437) (lf 688172) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 14497079384) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391789) (lf 16375513180) (lf 3391789) (lf 3391789))) (node (node (lf 90068884532266470469812234) (lf 79168327221264) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045651) (lf 1008919572671742004) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 828737101985054728) (lf 16846315731) (lf 16846315731)) (node (lf 3473755) (lf 1044950569250947154) (lf 3473755) (lf 3473755)))) (node (node (node (lf 42333143932939) (lf 1135014318145765392) (lf 42333143932939) (lf 42333143932939)) (node (lf 1515577) (lf 918820091528314908) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 123159932829786) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255266875) (lf 127550328897548) (lf 8255266875) (lf 8255266875))) (node (node (lf 12282159239) (lf 107214597963828) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 16107044904) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 97862910623756) (lf 6912794663) (lf 6912794663)) (node (lf 17249050865) (lf 127554758180906) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269903) (lf 981896882039767116) (lf 1269903) (lf 1269903)) (node (lf 61028197556295) (lf 136347495596076) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167116) (lf 1004418177570586674) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3473719) (lf 7748515317645549535288) (lf 3473719) (lf 3473719))) (node (node (lf 11142328850567594852390) (lf 102264245534736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762974726248130400518164) (lf 864791189650931766) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104933028069) (lf 9127559176) (lf 139104933028069) (lf 139104933028069)) (lf 3260771))))) (node (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 16040452267) (lf 112159850332176) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 138550679928886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138554908754148) (lf 9002758780282980319240) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 81000833945388945089052676) (lf 89620667072540) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 66524816023607) (lf 9298077833243826683932) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 136354475212896) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 91269397528596) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416376969) (lf 112163272884276) (lf 12416376969) (lf 12416376969)) (node (lf 11953940561512599404548) (lf 1008918473160097832) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 122609103093772) (lf 16040911047) (lf 16040911047)) (node (lf 17249018049) (lf 111062620389426) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826967) (lf 113262784577614) (lf 1826967) (lf 1826967)) (node (lf 16040714443) (lf 1135026961187029036) (lf 16040714443) (lf 16040714443)) (node (lf 1135039063399366860) (lf 1004418177973239864) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3473723) (lf 909828285973217336) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 1409359877) (lf 1409359877)) (node (lf 16107700368) (lf 1134986279256752144) (lf 16107700368) (lf 16107700368)) (node (lf 9076798001593970114710) (lf 8265105217603160948794) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 1098959680723648524) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 107214597963816) (lf 13892968591) (lf 13892968591)) (node (lf 12550824091) (lf 102258474057768) (lf 12550824091) (lf 12550824091)) (node (lf 15101272225) (lf 8265123241897275113548) (lf 15101272225) (lf 15101272225)) (node (lf 16980599029) (lf 7231952420594004721684) (lf 16980599029) (lf 16980599029))) (node (node (lf 972878684649324680) (lf 107214598209590) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 127008023109831) (lf 1117024657037197352) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 972858889748545556) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326221) (lf 108864805060676) (lf 3326221) (lf 3326221))) (node (node (lf 15100813457) (lf 981902379597906006) (lf 15100813457) (lf 15100813457)) (node (lf 16174915729) (lf 963870381587218484) (lf 16174915729) (lf 16174915729)) (node (lf 13577380161132323242088) (lf 1062958370959122502) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162439) (lf 9002920942854914785348) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 10469343260) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 981890277923520576) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554777) (lf 1062940778772611084) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10134659219) (lf 100066497314860) (lf 10134659219) (lf 10134659219)) (node (lf 138551351525532) (lf 5637570600) (lf 138551351525532) (lf 138551351525532)) (node (lf 1892547) (lf 1135024762163740756) (lf 1892547) (lf 1892547)) (node (lf 115457138689183988937637950) (lf 945837291782946836) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 1008913531397734458) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129206509478091) (lf 1116992771199516716) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846266603) (lf 13154902084) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 118761349382226) (lf 3490079) (lf 3490079))) (node (node (lf 1035923583015338118) (lf 85771570872336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 133605361344659) (lf 15033172020) (lf 133605361344659) (lf 133605361344659)) (node (lf 1990771) (lf 122610042765400) (lf 1990771) (lf 1990771)) (node (lf 3277139) (lf 945866978596896842) (lf 3277139) (lf 3277139)))) (node (node (node (lf 79174032212100) (lf 107212047810576) (lf 79174032212100) (lf 79174032212100)) (node (lf 135802102669479) (lf 8265006121918684200988) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605901) (lf 14362001492) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445854497302812360888) (lf 108857825738764) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537312403) (lf 878301994572759086) (lf 10537312403) (lf 10537312403)) (node (lf 1581241) (lf 1080966172666970152) (lf 1581241) (lf 1581241)) (node (lf 15906709733) (lf 666607518017028104) (lf 15906709733) (lf 15906709733)) (node (lf 8658067577) (lf 11140825126) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 15033720928) (lf 221207) (lf 221207)) (node (lf 51132458688525) (lf 16643981356) (lf 51132458688525) (lf 51132458688525)) (node (lf 68726792233005) (lf 1826908) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440943) (lf 9002839861568947552294) (lf 3440943) (lf 3440943))) (node (node (lf 837765199679471754) (lf 1116971880478507024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51133264076869) (lf 131948912214068) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867093) (lf 81372987424776) (lf 68727597867093) (lf 68727597867093)) (node (lf 3277149) (lf 1062968266563747928) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1597573) (lf 3260781) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 131951059927056) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748119) (lf 1135007169977679926) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 8707745983091911983112) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973579) (lf 878304192388087836) (lf 1140973579) (lf 1140973579)) (node (lf 66524279119913) (lf 963856087936303132) (lf 66524279119913) (lf 66524279119913)) (node (lf 778319) (lf 138555109113976) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 107762072190996) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416458901) (lf 119859854393396) (lf 12416458901) (lf 12416458901)) (node (lf 125358017388738) (lf 1117005965339246632) (lf 125358017388738) (lf 125358017388738)) (node (lf 15503777959) (lf 6376095756) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 127555295051826) (lf 3162371) (lf 3162371))) (node (node (lf 4362346525) (lf 1008919577168183374) (lf 4362346525) (lf 4362346525)) (node (lf 16040714383) (lf 1117024657037197356) (lf 16040714383) (lf 16040714383)) (node (lf 7449731119) (lf 1004418178778546244) (lf 7449731119) (lf 7449731119)) (node (lf 3375425) (lf 8560235107285029503032) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3277175) (lf 4630683653) (lf 4630683653)) (node (lf 63225878454323) (lf 9150593946049359642640) (lf 63225878454323) (lf 63225878454323)) (node (lf 66526963769431) (lf 12885590080) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440295481) (lf 12348489740) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1224988445433233416) (lf 112163272884264) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16845856923) (lf 113254932512808) (lf 16845856923) (lf 16845856923)) (node (lf 876645) (lf 9150666036628746534988) (lf 876645) (lf 876645)) (node (lf 17249050861) (lf 8560117993903508357140) (lf 17249050861) (lf 17249050861))) (node (node (lf 3959660571) (lf 1008913531129298998) (lf 3959660571) (lf 3959660571)) (node (lf 1035941177349128326) (lf 100059182432300) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957033582820) (lf 1062930883168428052) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490065) (lf 127556503011396) (lf 3490065) (lf 3490065))) (node (node (lf 417827) (lf 1080983770423492698) (lf 417827) (lf 417827)) (node (lf 131955221430416) (lf 102260219002932) (lf 131955221430416) (lf 131955221430416)) (node (lf 16175194349) (lf 1004421477716131914) (lf 16175194349) (lf 16175194349)) (node (lf 3342663) (lf 9002956971651933814852) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864341) (lf 918820090991247388) (lf 64325255864341) (lf 64325255864341)) (node (lf 1126021967331868874) (lf 117661435084876) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 136905775325369) (lf 909828284765110284) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013723795) (lf 1597484) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 138546787024936) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 1135026961187029076) (lf 1925283) (lf 1925283)) (node (lf 2105567) (lf 8560262109091584475156) (lf 2105567) (lf 2105567))) (node (node (lf 85837127537679366701088780) (lf 12885450816) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129207314800843) (lf 918839882200645676) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 13288333382) (lf 16040943787) (lf 16040943787)) (node (lf 3326247) (lf 134154512400466) (lf 3326247) (lf 3326247))) (node (node (lf 57728185999399) (lf 79167790317584) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089990970752647314) (lf 112155823800372) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7718199347) (lf 127550328922204) (lf 7718199347) (lf 7718199347)) (node (lf 3424597) (lf 1062960569982353482) (lf 3424597) (lf 3424597)))) (node (node (node (lf 5033517067) (lf 13087408144) (lf 5033517067) (lf 5033517067)) (node (lf 135801968418967) (lf 117658213859356) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057749) (lf 16643981396) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854496202495295672) (lf 1062960569982205964) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5838921751) (lf 918841538044854318) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 105558753935400) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 909801897895477256) (lf 15906676933) (lf 15906676933)) (node (lf 8658034801) (lf 97867943788586) (lf 8658034801) (lf 8658034801))) (node (node (lf 86441664369572614215221262) (lf 16107724912) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551661581) (lf 981896874993221676) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824868412175078228012) (lf 15839256684) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3277107) (lf 9002983976757023670310) (lf 3277107) (lf 3277107))) (node (node (lf 8633913991695749628042) (lf 918813493921480720) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933972254741) (lf 1080987063388209204) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329169461) (lf 91268592222216) (lf 68727329169461) (lf 68727329169461)) (node (lf 3440993) (lf 1099005860212703324) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 16174817455) (lf 8265060158517142978576) (lf 16174817455) (lf 16174817455)) (node (lf 135804116164807) (lf 113262180548666) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 1062924286098636808) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956875) (lf 107212853379100) (lf 9731956875) (lf 9731956875)) (node (lf 16711622839) (lf 8043744272225569259548) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 981896874993287244) (lf 1827023) (lf 1827023)) (node (lf 68727329366109) (lf 118757188632596) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14564139157) (lf 138546787147828) (lf 14564139157) (lf 14564139157)) (node (lf 1026932878448541828) (lf 131948912214056) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500754985) (lf 14966489108) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293443) (lf 108863999754296) (lf 3293443) (lf 3293443))) (node (node (lf 6510092321) (lf 1135020366734786638) (lf 6510092321) (lf 6510092321)) (node (lf 15101190349) (lf 102266258800686) (lf 15101190349) (lf 15101190349)) (node (lf 16175194287) (lf 1044942872669577284) (lf 16175194287) (lf 16175194287)) (node (lf 3506497) (lf 1098979471933538360) (lf 3506497) (lf 3506497)))) (node (node (node (lf 107762072748165) (lf 3473785) (lf 107762072748165) (lf 107762072748165)) (node (lf 92487031319405306755432466) (lf 10469310492) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101272279) (lf 131954281152576) (lf 15101272279) (lf 15101272279)) (node (lf 66527500640313) (lf 14496235532) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187983) (lf 119859854393384) (lf 1187983) (lf 1187983)) (node (lf 9224227823600260169882) (lf 123151745122344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1008919572671791182) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056887) (lf 7969876226739257507860) (lf 1056887) (lf 1056887))) (node (node (lf 10537361547) (lf 13087752250) (lf 10537361547) (lf 10537361547)) (node (lf 50033081294923) (lf 113254932578348) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 14966636582) (lf 1925227) (lf 1925227)) (node (lf 3293461) (lf 13288308806) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 1117015865977405536) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 918839882200645684) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 1062972121162809418) (lf 16175177961) (lf 16175177961)) (node (lf 3260747) (lf 1044942872669552708) (lf 3260747) (lf 3260747)))) (node (node (node (lf 22541129293831) (lf 3506559) (lf 22541129293831) (lf 22541129293831)) (node (lf 31339772796967) (lf 1008892084880834588) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 136353133035596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238745) (lf 1098979471933243404) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14161436819) (lf 13086916652) (lf 14161436819) (lf 14161436819)) (node (lf 1564859) (lf 1008906378532012072) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 1135043453861691476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 9003056024455457079316) (lf 2056415) (lf 2056415))) (node (node (lf 10478164982626875768844) (lf 13691543628) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8634004080183119200394) (lf 1116998268757737516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 14966931530) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309867) (lf 134154915053656) (lf 3309867) (lf 3309867))) (node (node (lf 10920940896786378440712) (lf 918813493921382416) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 64327403610195) (lf 1135019264605519924) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662515) (lf 1062977062656868447) (lf 16443662515) (lf 16443662515)) (node (lf 3277145) (lf 9003074068540780544074) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13624369291) (lf 107212048072720) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651925142) (lf 136349911810076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 131955757547606) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 1098993765584617484) (lf 8389615707) (lf 8389615707))) (node (node (lf 1761431) (lf 981891932828155950) (lf 1761431) (lf 1761431)) (node (lf 680003) (lf 14362001448) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 778252) (lf 7986815079) (lf 7986815079)) (node (lf 8657969217) (lf 115460130095146) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564833) (lf 112155823800355) (lf 1564833) (lf 1564833)) (node (lf 15906480325) (lf 117653516222508) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091621) (lf 16376389748) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424565) (lf 945849386410852394) (lf 3424565) (lf 3424565))) (node (node (lf 164933992292364) (lf 1008885487811067920) (lf 164933992292364) (lf 164933992292364)) (node (lf 64327672045589) (lf 7527109351664846848054) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676543674628493180980) (lf 107761266884616) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3539297)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 16107700398) (lf 963849490866536464) (lf 16107700398) (lf 16107700398)) (node (lf 9076798002144061571270) (lf 918836584202731578) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880279) (lf 909808493555515404) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 1116999920441557020) (lf 11745222795) (lf 11745222795)) (node (lf 11584834533905444192282) (lf 9150593952646429409308) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 106390194929471084095537184) (lf 1135019264605585484) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 14020102025499227553884) (lf 134150351650836) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14564139145) (lf 13087719478) (lf 14564139145) (lf 14564139145)) (node (lf 12027664488512300269574) (lf 1080981565829988392) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282160193960349040680) (lf 891794096455729172) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211529) (lf 12348784696) (lf 3211529) (lf 3211529))) (node (node (lf 15100813469) (lf 123158389325908) (lf 15100813469) (lf 15100813469)) (node (lf 15101190289) (lf 8265105211006091182126) (lf 15101190289) (lf 15101190289)) (node (lf 16040911023) (lf 909835982755938374) (lf 16040911023) (lf 16040911023)) (node (lf 3195205) (lf 7969903274725300846660) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (node (lf 837769598262853778) (lf 981870486713860124) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 8265060184905422045248) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 16375513100) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5570207763) (lf 138549404860456) (lf 5570207763) (lf 5570207763)) (node (lf 16980123805) (lf 11677319208) (lf 16980123805) (lf 16980123805)) (node (lf 1876163) (lf 9298122896727891165262) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 9002893894868871446548) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 107214866645050) (lf 14698111123) (lf 14698111123)) (node (lf 99740291179273090748661770) (lf 864791188308672556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 12819251250) (lf 7315742763) (lf 7315742763)) (node (lf 3473693) (lf 118760812511306) (lf 3473693) (lf 3473693))) (node (node (lf 100617059360903) (lf 1135043458626453624) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222141603906) (lf 13825065012) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974509) (lf 122609640112210) (lf 1974509) (lf 1974509)) (node (lf 3490127) (lf 9003056050843736145988) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1188972292462395396) (lf 89619861667856) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 93696104730989123407757334) (lf 819740899725983772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 119860592590926) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956185273) (lf 107758314094604) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801187861) (lf 123156241842220) (lf 46732801187861) (lf 46732801187861)) (node (lf 1441187619047669792) (lf 12482723880) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7047258181) (lf 8855446081551400173658) (lf 7047258181) (lf 7047258181)) (node (lf 2023615) (lf 107763280150566) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 1597524) (lf 270363) (lf 270363)) (node (lf 51132458688581) (lf 14362001452) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722662957) (lf 14496292952) (lf 62129722662957) (lf 62129722662957)) (node (lf 3457325) (lf 129757942218856) (lf 3457325) (lf 3457325))) (node (node (lf 102816082649227) (lf 9664036880) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995624981) (lf 1080977167783411764) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 882780298318807048) (lf 16846315699) (lf 16846315699)) (node (lf 3490139) (lf 1062964968028864594) (lf 3490139) (lf 3490139)))) (node (node (node (lf 24740957921293) (lf 107212853018652) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737953558581) (lf 7896125283639350624284) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718491165) (lf 131956025983066) (lf 68725718491165) (lf 68725718491165)) (node (lf 8255135803) (lf 129749620588556) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 102265520603188) (lf 14429905047) (lf 14429905047)) (node (lf 1728707) (lf 16643981352) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 122607894986764) (lf 16040927463) (lf 16040927463)) (node (lf 17249050849) (lf 134151828045866) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564827) (lf 1008918479804039244) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339945998) (lf 138546787287084) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135039063399416036) (lf 882806688410271800) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506487) (lf 882806688208945208) (lf 3506487) (lf 3506487))) (node (node (lf 11142328850567594852366) (lf 837748701165731856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 112162400469046) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863588) (lf 127552476479496) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p31139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13a42968ea5898a18023a8c8350ea13a8607b8ea502451f563fa87d48ef720d43bd4a9f9d422a7a88fc20500e207aa88ec7371051446e28685050ccd44660a1902a84231b94108818aa22f01442878332a22b06d43438681048d027e051809f00410c261788308a227131c00b9070a2230b6430e80f504ed3da624486f9093d3a8e75183d707e20fb475a4ea39d460f941f08eb69d473b141fc8fa8879b0bfc1e64ea19d423a8c1fc8f689d430f941f08ea0a21f11c4873510d831e04bc0a8510b87ca3eaa884c3f907ca3eb20b0c6f1091a44041dc87d90fb6214442287eb0fa242540b08406a20f139c29851058de210c423890ef220706443fb81510e871e6c3a150e7832e439a880c1330cfe0ee422150ff834204820a7c07f20de053a87ed0cd1e523a3c1ef8f2c8947122425150fb886210b458e431580660c5287cc495092210f287bc5050a6143d62c9859109ad43ce16c80f504e543c63f78833906a20ca877c489032211c424f50ed840607a2875c20b0b66087a738c36106de39c2874cebf1f6a0f647d74f6d9daa3eec1f18fe09ed71b2c36986b2879b17841e64ea5892a403c86b862308492a7e7528f6d07c63daa1e6c0d707992a168748a9f08da2a12874c47108f632aa873c4890df2127c834900aa1cb131c00b81c8a1c705c40bd81208eb31e343ac50e182f2061c09050df819a0f3a86ed0d321ad436e86d83db07a63caa86dcf4707ce3ca286ccd671ab60f4c6b050d7808a072286ac493092a0f22869c50d0a121b9211ac1af046943460cc8120a19f0bfc06683cca19b433474a83db1d3143361fa83e31e91417637e905ca1970bfc1e650c989f200f429090c780be431640387218fd21c82861c1a1025143060d88505038942fe04882008e3312dc0de8719100142f62aa807903d942ee37385e90d3940a681481dca173137c29050b78b3e166c26b430585e20c120eec1ad00d60772737ca0714d201fc5ac475583e21d5272cce591cde397c1b08e7e9cdf3964737835f1cc542d626f83089cdf0d9472c4e6b870e0d6a72cce6f1cd60dac72c5029a0521c92859c6d30d9219b2858c0f7084542be16b85d30bae0ada7dcc36706c63ee2856c02d214d42ae0b8817b024542a60d6806f03b9429e271830a8eab0dbc271853f05e206b4035802d03ba1d5418550a582e205ec09447378fd21cda851c4ed0d621802072c2f106da052c81a80e521431e9439cc78d0e71427e1b5836d1bc9427626184c50d25426e25d84bd0d25403e287900ea133037c0a850978db21b5436981c104f6060c10950958862127a849c58d05a602440ff48199086211440c42e58dd60b340cb82e4a12316342b185a8a11f1bb4171508d89121bd4250465fa0e61bec372464d8c9a197c372508b842601cc05383568edb20f43b650899e2a073476f412b9e6213847994127824e05cc095508781ae0f4212ec2d104b94216014830700b6420e38f879e9feb0b347fa508180520c1a0e3c1b100a2082c0e3507f827604dc1aa507d8f1e1d8e4288762a0f71224250814f20f31fb439ec8450e7941de0d1907581ee04a2832c61120c941ce341868109ad41c60d881c6a01f06c4807506f82d202c2836c58d0b5541ae24481971fea1284834c7970fe71fd43f9506785a20a147fa506585a206e42c6820102da097a831c0f503460a4c09450618cfe04cc150505f85ae1a3c82ec5910dc9416e24982d70d221b92189c035062541662f080d70485415e2e884d70c321812823c4b7208e15ba072c24d07f202f4072483f89fa00fc191471f907e1c7a82ac5bf075d19be34386e48cd719bc365866aa0a71bf435950518dfa413e34286b2a09b1a5c1b8856ea0971c443ce5049897e12e41975047901220f43fc50458d2e0fdc2fb50438332049281dc7a1101b20b44064755a0761d52820c19903460b0281fc62701fe09da81ec0b900cd1ec63d8903b907a1e7281cc0110012019a81bc10d0202062a81ac4e5005e0fe418550338bbe1a44122503187ca02fc072502f8c4e03fc211502d8c8a1944372502b8d0a114a812c1b31be115c6295856d8c96197437240c985fa0322257c571095e15b2064c55500f20d5a063c0c9018e062a804c2f920491eb624b85a107291d3e0da90088e331c643a7474d8e9a1fa43d647a7907a1ec218bc2f9062d1c4638887a6a03f0be480f5029907a1d52813c01901d540961bb84ef062d0c4617c83108f8f03dc0c547158e2a1f1a402c4f906411c4e3898804a04716dc297476f8e2a1dba3d4c7130f5140862b787b1107a202280fc4f1062d1c6e38d873d0299407606580eaa0370be418a50199c6213ac71d474b907a1d2a80bc0b50e5b1fc42c3c81f0e59160e2c384bb0b0503e607e80f90041405607980f10041404e342813b08a5404604880b2a01f01440e4500d8f062144420500b859a0b92512c0cb0485182603f80ac8c07182425e8602841f06c410781e6943f2894511842f143d402606585d704853dee7bd8f7f06c63e1a7bdc36706da3dea803c19901ea04a2802c13702760d62801d0031f120dbc7bd500386d20d8c7c1500187e60f6c7c84fff877225ea7fec049009a062a7fdc3d507ce3b1a7fcc2f107de0c127fbcff71ff2009470d4ff99bce3fde013802b1bb13f9e7fb8e7b06da3f9a7fbc36f06d639e27fac19705c5) (ReplayFast.packedGroup 6 0x20543c851bb8326020c8cc51b981d2039c01051b783b60a8a8dac43720e946ce09d9170a15b065c85651b1a29216a2405c713101546b603f91aca35f1cb425151ad8122076c058909323571d8c39451a9830604828d3c67f066e11128d2c1a50955468e07c8278a10b421405851a188ee45728cfc18f08ee42b28cec69108ad45760c8807f225e45743f881690b0e02c28cdc0f504ed455e2c59156a333402c8b080b0a32f452c2d451738ac21ba423f81310cee0cdc34f917308891cee3ec873aa32b1d0c4265193826619fc1515191826611128c7c1750306048a8c6c0f504f1462e2829189808a41c23bfc7410efd461e1a28450a30b1bac2398567230742fc250518182be0a8a8bfc50520e145f6277830ea2f74584805473f8e7e02b28bcc13b08a945de2878330a2eb19dc22251738f1a212a8b8c34508a945760c8915ca2df0d2403d51658dd2459489751478cf23ee42c681db102e1d8c3c1914703fd45b61a2916b828a1a4422a5169831e459a8b2c7ed0fe2205440e9164a2cf1bdc80551658d3e1afc2d4516383b607fa8b0c72f0f2d457e37c900aa2bb44bc8add07902a542b637c90aca2b303d414d515781260dfa8aac4e90a61454e40e85aaa2a304bc0a9514f82a641e4250514d8d0a11528a5c7991045452689e84a2a28f05a415151458086019a8a1c1310cee0ee422151418b1616aa89fc4a1227b1fcc410513b8f721ca289cc58f040144de28290d6a26b02cc899d0850b55440605a873f8b0e1cfa876c7150f45206640c869ea1d31f4c20350dd830604a285fc69f216b20543f650ada016429e3cb87f3094142563ac8748a1231ff43f55017832a020c80b84a080870104021818a8e8f00143a3452d89ce14b2837d06f02a5423e80b912ea11702c42d490858e62208a840c093016541ee06b85e1048941ae003801301d5084616d8210829f06340a74e6b85fa39aa750c1b11d4105863078160a0cf06c486e5065832241ea82ec2f12109413617e908aa08b0a2483250119d4643a27fcc6f121293ee6374909090b31384822485789c2413242ac2cd20d5214e245910090a30da47dc484f86de42b2422c0292169210e341905c907b06c4876483585a642fa416c2cd211d207e17890a6900b0bc484040e5805e03923fac2f310091fa637c906683ff0b4c0ff434385ea0d0a3efc1932021128624484a0863b0bcc18e432385e60c8a12fc2d104bd06f60d581bc837706ac0dd420185a608020fdc2d303f50cfe17a833e83fb0b4c0fe4239835e08e211bc1af046d0b8e16682e285c30b3417042df859a0b7a183c2f1060d1e6e0178ff886070bc4181430b85e20c2a1e1c2f707850c7e179831e86430bcc190432585e60c921dfc2f7077d0f0617b83c0888b122c222437f891e0dfa38bc79b0e2d1e663cd87988f171e6c3c547818f361e023b5c79b0ed51cc63cd873082df1fd40b747418fea1d023dfc7f50f7d1e363fa87de8e5f1fd439747278f1a1c9a391c78d0e451dce3c68772800b1fa400247c98fd21f2240ec81f10391ef640f87bc8ed3207c3b4475f903e1d7a3a9c81f0ea51f3e41a87ce8eef20d43bb47d3906a1f4a40ac84510851f6e42287da8f0b21143c2475d908a1d723fec8510ff91f6642887d88f7321443dc478390a21e0a3bcc8510ef1185640a8614904f205441347e7902a1f9a3ebc8150fad1f9641687e48f6b20b43da47f9907a1fe2387c83d0e1d1f0e41e87c28d8f2154363482f90b21b1a400c8530d8d1ffe42b86c68ffb213c3634615905e185225bc7fd096d1fee3fd84b68ff31fe425b4749900212da3a3c7ff096d05be3a3816e8e8b1d140b747178e9205ba002c71700091c3e3878004a2630e141ad429f859e0a7a150c2cf05410a8e16782a28887122c2214407891a101a204c48d08110e0e24783828703123c1c0433d85ea0cf21a0c2f506810cee17a833a878b0bdc1e2449f8912127a24dc48909351276244849c9ff70fbc7fd511f8366447a88cc49322313da60cb8f68862b0be418a502b892640aa86bc1b121ad42c624a90b0a1bf0bfc86f512f832a42327fac6f91fe942a62a190a8a0ff0bf483f50878bc2421a81ac2f1206944b60239048a06706d48195061859e418241fc2f3107d0c4e17c8312a25713ac80d5117806a0c42109c2db04250e5624b839483cf06cc0f341eb836607aa0f4c1b303d1113e249844e861f0be4187435b85fa0d6a1aac2fd06a90d4e17e8352944b06d4512427585b209d213cc2d904f109ee16c827a87930bfc1e442b785ae0ada0e4c1b1039107160d881c4839706c40e541ed836607b2107c071041d08fe0da823e848706d412143d185fe0f421e5c2ff0795070e0d881c286630bec1984427892a109a212c4950849108e24a842284e70b64139427785b209da123c1b5048d09060da8240848b06d412241ef836607ba199c2fb06650cbe17d832e86570bec195432d85f60cb21abc2fd06ad0d6617e8358879f0bfc1e7441f892a107a210c495084112ae24884aa88af124c22b44538926114a228c49308a111562498454a00b0bf4802511185f6445a872c2972221435617f90d4a17b06cc85e44d589aa4392817c495205d41660da9058a07f0b6481f5129806a407a304c18d00fe18240b4814c838f143c0e3512788de439a892c1590315448e0178308a243)) (q (ReplayFast.packedGroup 6 0x38ac3b687730a7e20943a485170be94b9e9738e3e8a4313e429052e7a5ce3d8a974c36918994b9e62683711eb94b961b4833ea5c3098412150199ebe4b8480c52e3a5961f2a970cc4d06e23d62965c73901c54b0e07b8420a4bf189c92f51f3897612e41c2832f23e300441ab502180da14f41b49021067d35be27485d50cae18126a9c18f23e535360a991f1105934fe06285cf078934e6276860690771e6441d4d33904e203a60bc6f30c7a20ec3cc82e297eb1bcc1714b978f460c224fec4bb25ad215e05e802f0ee120d626284bd0a6120261f085f48ad70b6c16a8224846714fc42b423188820d0201ccd33251e00e4674802519e9062627c851e80734b841188d4706ee0b5c16d8d3305b2071426181c3002207bc9708d39046200e49658d69258635346a38cf500d6354c69f81af05e613d41ae86e3031235bc26d853f03e20dcc1ca92e50b4a0e9c1d1856b106a08cc404483585ae0b6416d82d513fa2b7c6098bf5172e306460b858f106a41f43f442338e1e08cc3fc52e1a59635a416d8d3305b207140e184f50072137c118835d251e0c1c3cf871305aa33a49708d4325ca1694971851ca5cb0b6c16a821ea5c718ac14d52e18f4a1c8c0e9805ea183175486542319a66430411850a9a1060c2284ac543212a42a2967c1d300524b3a962c2d705b20b6c960c1e92582079a118d2c5046235a426f8d4684634b14699823105b60b5496fc5bf043d4b76261857ca5b70a1460652d98c662f2a96bc4cb0c014b5635886068abb15743fc423185ae0b6416d82311a7e4b540098247098a071296ac2d905b6070a968c03d00bd354e16b82d905b6090411f84c50026072a118c2311ad12fde0358088846308c49478ce884634b0c16b82d905b6070c0e28d471a9a35bc01c8011098613d401481ef1a7208c46a9835706f61fd4388879d25a108c629f82f1035e0b5c16c836100de0c1c3ce87f90e1e08cc1188bf6a5a74b3c18352d1900a358e1b58d62a59f1e94391805ea59b1c8402f52c59a660b6416d92c509720712965d0c11a654b260038316a58f130c1ab52c5a58a34ca3d5c7150f554b1616c82db062e001c0e152c385b20b6c28780510395430616c82db21814b06261801103954afe277837706254af61c280c8a57713e418e52b9808e0cc295bc06f0a860d0295ac5b90a654ace2dc8582a56313a432b85ff098a14c2957c4eb061d4ab62a4857ca55700cc18b52a9806a44aa953c2d705b64702952c5cb017a1dc4144911d81c644742fa52a38bae0902950c06b01154a7e3588602864713e401e8322a53b102c867529b8a060cc294cc5cf018a0f0a3b8c2350ee21cdc071529789e20c5294ac0b904394a4e2758314a523175486f528f85b20b6c946c04503854a2e2c685a8a5130b3c33c87fca50f1bdc8ccc193233147562ef91d4a50b02040c68152a507069407b84ab0d9610928ebc09523ad4a0607b8122a4ff05a405951c788ba19dc37581912446471a93ec03b0052017c93dd083060949e60a2869108a548963759224a2c345841715277825e49d633c82a0a4e71bac22e84a0a4e3067c255526f8df249aa936c19523dd49ae0ca84a2a4d3184c077825ea387076c8e152678f0a2002932c58b0b51456e0c8813108be456c24f52638a364502930c5630d45497e07f8426a4bb19dc8c1525b8c1e18f27e7ce5910a23e841b78fcea4b30354068818a972315942b08b90a4af11cc23a845b15393f9e7f38fb0a4ab11cc23a846d152930a633c86771851494e16b81390315494609d834b08a945be050916ea43b03bc90e524f83b6464a926d24d2015457e0cb81db0cfe04cc8af82a3249b1e143c8520da41a0c1a925d07d03fd49260cb915ea48f1e0c15152458bae1812921c13108ca42628f2c67f241d14d63fe91e48a6714cc25c8534a0df0634397874120dd4906049818d247f471c91ec72d01611d163a280b0a20344040a65233a46604fc11f523b89da1802919d0592466090291cc0a7075d48de2a981eca46b06448e3469f8cee1a7a919c5df08a548c61398621048948be1159060a44303bc910522d819608fa915c0ff084948a607b8424a44f11bc8b25225893e488e85a869ca44312341678613045609743c0882ea3071bac8c1521f85fe0bf4228520f83b6424c90782a2a43b184c12e521b869a050c22a52198bde037c76a52178dd206342b1921580fe422a909d19502a548463a08788a41f1e143b251658ac64592906c52124171c4c3cf52098062010c010520780660c42902c50b066145c63429170a4071cf40a9520181ea04928ffc4bb099618128fec7d30fdd47ee2748604a3f31cb48e551f78fb61fb28fad1611fe947ce805815323e31d043cb51ef812602c28f6c135026e00828f5c5650b5147a62ea90ce8e8b161c3a247bb8fb61eea8f3c7b923cb205c2d451e389e218128e8c58d01221f043dc87310ed6205c8e851e18b1a02443f587f10ec6161c40e91d1a126474405851df8ade204e3938812a3bb1bb48dd51db8c3e1b928ecc33723af163c1bf51d58bb61b928e9c58f03fd47460f885a8a39f1e5c3f984a2a39b02442c6908aa397024405851c98db6084a8e3c477238b1bac250506d8fe220742c387eb0ec602442c6906d106a074405951c3825e19e415151c18a9607a28dfc4f120351f1e24a87c6a37b) (ReplayFast.packedGroup 6 0xfc46e34dcd87ee0fac6e65327a64e0fac1ef8dbaa64f36fc1ec8dc6a64740c406d83eb07be43846dd4d51892a125c6a8530984c20a6a97bc24f25b120363d0880d0ad1361624a84971b094bd62df8220a5ab13b496a508f818233e239ac3db06be1cd269fc195211d33ce12182b68eab33cc060c0c125ee345c6b980c125fe35b469e8d670eaa4bd46a5475586e214fc0f8806b09b60bc401693091aee421c6ad83db109e1d543ce87a50f420a743e18727101a4bec045856f1a8211ac69f532188d611dc664531f8d2e17c298ad20b060d4c2617883f3046640ec427527d85ce0892888c4ed263d06ee27d803b03a206ea7b4c031207936e630887fc9b57152c0f64d8589f613e46a8cd372222354266bc1970df20b8c8348f6899a742b461540c18182345a666ca7708be321a39bc00b203503060608d6724fa361439b930906ce421c36786dd092619946d58cd308820f4c6664cd38dae1b3c24884931b860fa46668c9d19a6117466b83770d6536ae2498dcd1b760f7499047379ace030493e8d85210e4c24248849509261cdc6e68dc307a64c8a39bcd6d0dae1b3c24986311b760f74220873706ee1acc98a8dca9b0b35b46dc93271b5618cc3188d85022e36ba993c6cf0dba4c243324dab9b72421c6d583dd18dd49f693e9305a10e356a93ed3051aad0ef60e8927c86370ef418d870ea64b024c0ca91afa35e02ca982cd67260a352a991c441199210bc66153218882333298dc0b907654c2636786dd26114c5e358857e818335b468b93110182359a425c7a70f3a0c1a060cd570dae03046a5884b09693396248849308ca11c4653484b87b61cda060c0c1096a15061ed8d4a896b40c46ad4485805a022c39387a5060d03066ab9031018208c62208d5a8187152c2bf40c186f213b46ab836700da40c40608d8f09be00b4976879d0f461e9c3f383410a6e4c842428695262d03066a58497092632d42488cc906f213b42ac8d5706ce01b42f2848709be00b4976879d0f4a1e8c3d387c30e4e1f9c118931b096a15041e280c101864c8424280870d2a1bac04981950d36181c42585d719ca05ba990c491092633241bc814908ee1ac4980531f8bae4b5298ec49118d54386278831521c14c6e2208d3ea633032c12253178b7e15fa190c03f09fa0c821e1c5cf07854c5634b8ccea627125424983cb21aa002c25e901aa1c3438432d90f8a62313c4987c03520354c1622083db26094c360bc81810926036c0a5815d08820f7c548530b86c60c2a984c1170cce43e2983c2e705954c162498c68846707c4119530389960f42965d2cb0f494c062488493152a333c22f8cd4a5ff124c24b92fd80f215541ad52fb81964be62eb8244a5ef0dd479a52f586e64bce249849706aa0d4c978c00909760c5a79bc49509263cda977c2a505814bb61b6830aa5d305e40c0815ca3a702548e952e7832244f42504c45988a42b466250a1a1420382925c0950b1e492a972c491092e0eaa971d15305c5499e37a912f227b44f42d5522f8cfe499c91751bd85ce089a8bbc6f705c1454e8a98794905b065c37c867708ba20b484ad1bd0d39421e24a8493203140c62ea90d4a03303341e54f3785fe421a79ac493092e3c5e2a483529dc7011c19649778dfe49c24aec45d1521216602891769053122423785e71ff22096878863c8feb1c0c336466f8dfa19ba3e5d20b0a3d1f2692c90ca8f8b00fc0dd423180da0d9c11847719be609346f34759899607b2002c005061d1d5e17382c28e6f0edc39b47498d0a113a39bc44f08820d9c64b47358882325a399c54b0b011c7e26281c88e3315241ab45f783d6130c83840e38aaa0d62002c033006a0c0427884ef061a13ac07180048abb080c83840e381c60f7c1ffc3e51eb90bde00481ea83bb0474085818a81c73a7c1ee8e98800b40640028e1b01c63a720d7c2a50489038e62683711d3101f6036853d25c9001625e84bb0046002c0048007017e4b9c2e480051c02376403e87cb0f861d6441280e3049a37cc122829d054a07746f840e39c02172442c8dfc80fb0f1421f835925d237e2002c4bd09b212e438c83ff0b9202fc25d84d909720bdc3a4855d035e093407187370f9240c40a58735007a313403e80048abb12ec2ae87c50f5231341b48f0706ae0e141bd8f0509f200f4190455d878a10fc1ac92e91e0d038e41487490b920bdc2fb85f501c61ccc3e1871f0a2e25742ae8c4c81c702fc07147498b9202fc788824d0e924b8c38f474983a23bac0e482550ee10ffe25c8af503a607441ff8f2325da3baa1ffc5c9017e12f425d84d909721d241ff82448e9312f412143ff83a2074c3fa82f70e921d5c3e483c3078a0ffc21f833106b225da3a4c29d03ba1d24130907104063bc23fac03d189a0da4771835906ae10fc1bd83c50f561fd2771cf1904c23b8a4bbc29d1e2e3ce479a8261054a0da47708ef512ee13ec0f890948e930a7477581dd054a3b620eec53f03e2077239ac3c307fe0cc479b471f8b9202fc1e183c507fe10fc198835901c61cd438f874925a23ce23a4cc4d25a20da479a47198e920bdc2e4871917814bb613081c88e33093c12182451c7a38bc12a8261054a38a471581ab09f6074401d853f0e311d263a492eb849a38b23a4c5c9017e0bdc57a81d11c5238b471e81c920e206bc12a8203046a))) (q (q (ReplayFast.packedGroup 6 0x1bdc17153f18c0a1aca75ec3631d794fbe7b193ed9d3a093478853eb8bae090a9f4cbcd178e11745e253e788be11c463453e58a0e0caa9f1c1a709554f8625c84bb0b454f7e23f846b194d2e9e3078ba6a7bb15341ab53db800e002405453d981a60a9c11f53d780960cba2a7c54f03d54f56115921ca7a711d4581521180ea062a874c4570fde0edc87448258862209214fd211053d4f46008832ea69312249a48daea32b19dc235813123294f3e2a781e8a79b233c46684d6a79713fc29753c988de335a9e3c28d19ad4f1626284cb0b454f0e24791a70cfe20028cac151232a42ea9e0c27704ea03f483853a188fa4e8284cc12f21314efe2a2857ea77b06c40da827490031f6c40053bb8a8a16026bdc59d1af54ee637385e70c794ede2fd86b2a45f1bdc91753b584fe473a9d9c2ff05f6107a9d8c0f5052e430a9d7c24d1e151ade33f81330885190e2ea86048c7f190c35b863ea7571bac9d553ad82760572412c6f10bda11b441250a7832e429a9d5c47309354ea62f685e916354e9e0dc8a9e896b12d424e53a586e239729d1cc8f18e217b45e651d9996217b45eb47bba34e1eec8ec53a18d3a46540a8539f8bde2f2a412c82509354e7615281e8a7371bc425153998102291a9cbc019002602a29cac0ff04f54e4e238849ca72303bc203522f85a248ba881d10309414e3e14a8666a71b3a6c9c68f60896b41e425a538d849a3c3a9c5c2bb04894e26375846f093d4e1e042847522a306448a8538588aa113c09f90caa14f11d48538ff4a7071bd425153818dea126a02ec03d00ba0622801d0031caa392c1b08e4e94f7130425f8a7aa6ff13f4192537d86c2207a9bdc145027a0f3a9bcc0ff04f14dde2788378a6eb0d741d747c589fa1f129b9cfd31d060d8c7de535981a64d629b8d259079d484e09892130d3d4dbe331853282af4d7422a415581be05540af8156a4c3037c882520b88ee48d485a9260a17342e49058302a6db01340e4536b853214ca782c24d1d113a4679d8e91049a3c129b4c5630aca31629b3c145056d4d960289070a107420c0315353809a4d4a9b1c5fd05954d862b1856516194d7e1b78e288ee31dc4701535d828a04ec164535b809e104c1985359854e091276bcebb225e3b5a9a6d34d168e09fc5ab53579dda3a1c1268edaa6ab40ec40f535384ca07228e7c197239d4d4621b832aa69f0aac0f6534d85060a3459f534b85762af28e7c6f9239e3fd202ed0c500b94d2633f909087a349641e85347a1e2128a40dc83310353f5e7e08fd706c63a12594c0cf04852ae655c8b090ace2ca29a2c047065d08de2e580bd046d1f2e3e58306a63f00440f5520d89be48323e4d0310f914a9612792a49cd71534735473788b21cda947c4e1263d20a63738828a4bb117492e52618dd2498290cc47d243105862178160a0cf4a3c833504d85b64132993c4ff264d372e0698dca9b5f06446d74d51832a354298bc4ed262d4c2e016930aa247137c891466f85ae19ba976c02d25d9476604a91d8a34f04cc8d351cb8326472a8a1c46522853fe62448ff899cb11ec6725283886e4a0a8dac1a52369213e178884e908b0bc442250138926404a9a1c1b503664d0616182cb02720ada99fc4df10094cf62728308a677031c075522b8c4e48aa87bc4e90cae43da99cc4ff0a021b922aec5050ab920a62188828a66f184412e53358276114a999c24f1c054cc626384bf0a554cbe027832ca65b05ec0b9815ca65315341ad53278a8a139c26b530d8a0e0cba8adc04b031544be1f983f91da544a68698ffd0391372e0c0817f1b8f47541224dbf83620bec28790729b5f117c24f43c3885e0f0a66ec489091a33726bec3b908ca3b1a6bdc59909ad3546048923d225d215637c88549a83158c37485a88703024c2c583809a6f06a438684aa99b31b3436a86b295331bec3324a7ba02a048239bc42b10a647dc24e44b58322054a1e1c6f124b50c6e1268d408117354417981790302124c24b851322b60f0c81884b51a1a36ec060802b01b605746e3814b0e6e2a6466c8daf25fe0d5479a8d7b00d2372c0d681f106e2022c5408a7b06361c9266cc44106ce2a0239bc5130182371c98683731b5d12d66b38d510786124424a81790302124c28984b508021cdc894815d153234dc651846919b134de24a849308ea117c6504a99892212542498a7f152e116c54c473787a6100424a8179030234dc547815d01b6030439b844106e6341a69bc3d30802124424a873708be331239bc495092610041e98cc28787144c84783c322b635821e1cd37264e01146a5873722b6354426f802f06121e7c389879d0f86036c6c28187092205e424b80b90766019c09285a500161474994862b1b7e35f46a08d5b08020f0a6bec0bf017a35f2510c45f14414cae1498124a653125424985d507a14c9e06d915b02f2061c091515ba2b6352c99384f10a264c3c3aa532781b643828adc4b509be144c67c80c100561cdc05f83090f4a1ce40708cf90296359a86ac4ed0a964c5a851c4ed21461ac4265857e9bab1bc48ad4dcd8802319a6dfc2611b2b0b9c14d47378e6e36546a583f91aed365625a873707c60f7c6ca47378e6e12f486a84f11b7d1cde06d8dcd0e6e43846dfd3271baa0f946df532787ee0f7c6e14737892a124c39b83ca9b9b4c9c8188dcd1baa) (ReplayFast.packedGroup 6 0xfe474c4c9d993e2f3c2f48c9ca94714140e4500da01a0a8aa50c5d30ba21b9241dc1930de620ec171549f831a01fc0a9549d8d0e0ada90ac18d2429526e375846f0bde19e4911d223093544e604a9138a9331cf43c882dea92f186430b84d6a2c3064c8b05495852e46328a0c6f5228145868b080b2a9271bd493554918df61acaa47c1250062517aa46c6ef24d61fbc3f88833103a18e436185aaa5d74bac70d4f059e0a3bbaa44c5fb1531018e20c804f0661018630d84248003018c0008060a90317b42f38bcca8ff0cac9f2947b8a161b929d4d3390a5530a625d84cb18512c7e9d48b1ea8ef42ac0ae546d80220cb2a30d0130d0a47a435952218e0a10ec2554f9187b60fcc7f24f8b81d2039c16d809f031604dc8dc4c298d064fc258fcbcb163217bc5954781874a1e0256cc1b104251e06a3d83a3033e1244a42870d1a6e0afc21d8437072e14cca3b82b905ce52240ae932d024204ec09b813528da2c7c3c08b01191e2f34147947f1e411e060be86030a661e0456c820b008a372c0338c29006652042f4938d051e146c7c28f97200231b256cc2130db64ca413c823f15b230a66378c8108c60ffa56ccad917922f045e2851b0bce3f5256cc5e9271a0a3c7ae851b1f163e442208c7e8f0305f456c8780963f42f40f6854b15cf12ec18a837895b3180c022806715fe00cc57a946115f11e0610986db0b1209e457f8ac30f021b9c5738ad9163e30a414192208f032b0c3748af915be2b4424586770f01522e006801500cd522629982db01ce0414074811502b2062c104809f284a22aaa43d0bd042552161d18226a907064c12f51c9a39209eaa40cbc128c22f12a3fc51b1919012e025832ca8f70e94a3d547d8326402a7eacfd51fde11047f2547b87460882a3cc46307723f82a3bc2fd05f2133425f857f06f151d646788ed126e451c4b95473a2c202c2a38c0f5024151be42c8212a8db0b6c1e583c924b217742ec820d0dc951ae7db83df1f594b5e27692d70afd51a62ea83c8a8cf162c12f517ba2f602d2466c8cd119e0082a32cd37044d518e25c84c30afd206e377851b0bda183c2c5881b0b55518623185e71ed9517e0238066a427063403f9212a8bb15441a941678f261e3c3bd878302ce0972a2dc5290a4e41ca925d24b2491022e0458d6ca32f1bdc8cb82e0a8b3140c29752e78dea4b9aa2bc3f507c639caa29c38701912996238845914c9206e40d863882c311640b0540d8ab25032a0dc68522f14de63139378a6cb143c9b252518d1a494263cd4532836321c2158c78a8ab16842ca821e95a72b4ca2b94551881515e1428291181151561448bfa980b50ec5fccc0505120a445fc4c05980a0a1461c541f87164c322d6c5ad283d3f2e7a981cf1dc939e67d88e7906c63f2a773c1cf1dcd506ea298431283513fe27f84eb0a5d514e6358c6f085e319a779ce3103e23bcaa28c0750562034c0a3544f89fe168aa26d0111d460fbc1ea8ecaa89713bc18a544988be30caa23c0451c211f9624087a18fca1e82a22c46908ea3322a21c0770892051a72dc3e51cb53be677c8f54a85750ac79154419ee2459aa1fc28715a950f628481c4a27f1bd489f85a8a8772bac57f828715a150e631b8b189eeb14f429f8f74a8573bc40f88e2ea21f10c48874f719be250aca074e19969a21545b14de395d6215457d4ddb9bc6073c6ed4ad396162bb41438ad29c0b3dc470c81cf1c093dc60e981cd1ee150de7918e01039a3baaa15c1f1286137c66f88dd89df33be40f88e369be307c46f85167a856380212fc25f22cd452e0cb914aa86b0fcc185514b8322298a12fd14b04bd50ce1ec83eb1fc13b1e1f883e907ae3b1a88cd1190e3150c671d81d11c510ffe7a483ff1d3150be80a90fea85b13947b0542b9dd607447af5429807600f47704ea99d4e3ac41f08ea8a84f0a441448b3ea84b508c6ff8def039e37d2a11d42303a6073477454239dba07447904e1389c6137c7af4e118a1241c2705c509041641c26f6cded07f20f8c7c84ded9f0a0f947be4deb807a41726f4ce0b1bd237ac1f08dec9c17382c1fc83e31c25382e70883e51c1550863ce87a70681442654f81d11ec2442474d44b5832212d2a0fc4ff283b139c297541b885a31d2a0cc43d01ee109aa0bc291185543ee57f90fb15e9505657591cf15f5504e57a8afb08e228daa08caff15ea10c457d53a797fe31349d38b98a81f3bf40e88ed8a7f340540945083900a00a484151df8bc24fe2044c53f03e201ac8ef8088a81b138c095540b850e21528a9c6f722a645a264bc45f192d46c6090812701ee10f23b4c6f523611b8e3c3876923a51b8637186e1281349641e551b18aca46c2a03c1db23a51df676383e11d71097e37b85a883fb097c3be81fca80b1bd48d85403832e500637c84a3268f41a49245337a296459a912c5ef24490f0e378842f268e0f0a8a7c17b030601ec80a478b8a9a0e1c1a94781859e1844141822b105e1e043c58fcfa66e059e0b382a09f4b06548a74e598bce10c4237922490a339647e7885106e20db47d250b5a16a42ea8a7c08108ea453a9ffd07b24bd06f601f81bc8efb1da43be53c388c24f0a41dc83b24b54ff62a2857ca7f7065c2514699902a1a62853c6f9214d4fe606b83cea6ff00fc9bf53f786be0db473653f59f32394c1b78f80a7e7)) (q (ReplayFast.packedGroup 6 0x268449389a5050252e2457c2f905fa04541bc8851284a22ba468c2f905fe43f2444c2bf097e13342bf921f05f20bf417f837910a24cc44c1487f92a2085c43f88d1097e13342bf487f91a25634489855909a2007c17e82ff0d624e2c1738a4510fe22644448dd51e1a3c6c2208f189e1b0a3c140889f21ca22326eacf5d1e1a092c78f4a45919e01fc0c6895b012602c4395875d03ed244e17e82ff0e91234617c82fd05fe0de4428889511a201fc71c8e351c620f6cac1490f920e2224489890f179629146ea5595ab2a11f423b899eab2b225c237889cab2716fc42855918fe2161c9365221834a48829d9c61b086a4ecaac7c017001e019aac6c5a105f60bf40538394ab170be417f926eab133f741f18ed2ab0f0bec17e8595072949be7ec8fb107c23fa2834d26f20d251f2ac2c2fd05fe256c4b18461066e3f1c1dc843712c1487e09d921e936311e423089b0ab070be417e837910a225e2ac0c4bf099a0be417e957512f146ae8d591d28f5b029c3d6557f924e497c4cd4e0ba5f241ec069902a852b0a5430e82d904ee09d40c380fd1c161b920a8c12f03221bc42178daf0fde1fac3f688330f061cf483081510492093492d4fdf9f5645f47ef45dd8bba0f22900c297240155f60cc9252a75b06649d64f8f88fa2a0a7c0c4ed0b01111e37284472a693abe7578f8107c63e3aabdd35d055e4272abcc28d239d55de2858627257155d62c08850aae740dc0ae55718322117c8814a9188b611d42368a90aadf11dc0c89182aadb01dc1ad556b8a16186c95c431786e60c5aab4c47308da2c6aa57d4af1e6515162a285470dc9559e37d866caacb3cac7a383e31d2d558e37d8606aac301c403985569e631b6c366866c9c27384c79884db1e5d557e2fd85fd09ad55767a986331ead4e9e38393a6aab73afc1f48eb88667142c30d8332aab304c433b8444aaaf186c2115555805e0c1aaa9c09d012e0d5aaa8c4df09f61f2aaa7ce3b02963a6aaa6d07b207d00160028310aa9703dc30d8439084555260c8845f0941551e2b28475227d4e6e0ca939aaa8b03d49b653958c4e4e52aa1c1a328e155061019536aa7f4e644ef553d870a4cbaa9dc385296554e62949496aa6f01e42aa81eaaa6b52b41e7553380e60e241aa5531898a12f4295552f8b8614ca18bd1f3070a0c5c0038009258e0cbaa96c5c3076954ae2788606a92b1874a4a552988e221528bdc19300fe45ea8e6c18d010247329ffd3ff207d549e25d84cb0c0d549627385b70af94bb61f992eca3b712548ed471b8e361caaa91c4bd0af954860428d528fbb0cdc33f8133234e11143ee81630f7a0dfa88ec5c9017e4472a8fc20920e1449606380eb020a4492a60c2a7048d02d601894c0815f02bc0b180b4aa3b024c943551b88b60cdc222c4a123ee11126bbc6bd05410d2e1a593848637345c18d8d76aa3312e42628606a63f07140e184c3263d545e2df8582a6e3029ca569370a423079c0389210a74f0a5430e866ca3c316348ecc6f5227a524a8d6c6f523c2524a754c18d235937b66f68ea8993b4e9c5784235993a4e7c8ec41d78a36075a062c0c5046950b636d944704f13f5626784c10b09260e25f84d1115e260c4bc8981130a25f428d85e70bfe3f52671c4e309be13947f94b9189be50b25c7cb91171e159c6715515899e13042be5513898612ec2954ad983662b62a88d22b26ca4de2a87c61d23193bce7798f30a2ab195c8aa550b81ea0b64a85550d81ea0b64313950b8dca09ec1598dcaaa1314fc2b7550794fa327c23b8c988e1f06b4035870eaa0b195c21e550381720882a80c657256953fe27385b90afd0f162e483c49f9f085c1d74775850608ac33c85e91f9e1dd412854fd834a04927e7c7790f063f3aa7dd49320d24fca3edc46310a51cee23292430e76214a3e8c7db0fa153e62e1866c8b3f0b6c2cf86e4a9cf050ca7354f780e60d5aa7ac19902451e863d08482a9e71a24a6a8454a9e31a2426b834f08a929fe246839714fd53be2e985d5266921364268799201553b628192b8a9d713c418754d585fa13b4a6a54e985320892a73c13f004153962ca93caa9c71a1422b519d828a4672a70c48b09123322344c6890d1a135a876c4e521d9537e247848b196953762478489196d536e1f98dc4a9b3052c3db94d78fce120aa6ac54909ad212e016884b298d534e2d786e480df123c245806f0a860d0aa68c4c30b01533e381861b0cc95336019945ea98f123c24594c6a997122c24494caa1db0f8418490ed077f122c24685c9077d532e34b8480a993123c245853d06754aee247848d2575531e036833ca98b052c24143c18916123405f83c0a9870cf43d387e2a9830334010431f807a0c7a11ac5cf0469019603290c2868314f41a052cf80764b3aa5fc58b08e24b9a8fec62b0bce180c7f5406188720182204d38323fa1022a5ec5fb0bfa35eaa5dc2d90c3a1b92a5cc5631e45038e03c80e2a9670144a5954b78a52149c26b4ffd9ffa072aa5ad11702b92916040808314894e660419398a967143c19754b18bd22d9a91bc2ad246d52be747824d1e054e8e8ea8240937f469c39d928493474e8c9cf8bc10bd231ba48cc9a3134a26fc2f6891893474e7c4d185e912194e7e2f3939ea95b17742ec86e4a957187c37285dd084d52a61ee8f28a94f0f847a454a587e6) (q (ReplayFast.packedGroup 6 0x3d02306c39d2b0114564b181ef112625dc30687310a2918360f789630fc2214c4c189608a2b0be417e82ff130656144b0958d073e0ee4476886f1f8e3eac1b191ca87770be417e82ff1f423f1c1f18ec085df25c417d82ff0c1907be4b882ef03de26744d688dd0de20eec4be8399131a14541d388788a2b354c93587eb0fee1d8c3cc947d09aa501c47b43bb8de2354c23683bb10f2065433d84a311ee1fdc28a84d48777086cacc41ef85de0eec4b5862f12a2086c4b582ef077616a431784d512a207bc4b88d5309a2007c25f82f9001e0bfc15f860501d63db42f6890f10cd19ee0ca939b010647e20f7c01d053a13340f7897911e6235c0ed821b10ee020c715462fab7216a622c845b12f114563cc947c87770bbc2bc84d1097e0bec17f95ab283218147b542ef92e2354c17d82ff11120bbc4d089b5135e058422c89ab24be24c424d87ef0fd61dec3b183bb09aa23ec82288bc8777354c2d442ef8ed20d744448695059e25c46a982ef077621744d68981091218bc4c6958d073623dc43c858d032a524c8d691e10fd6501428a85190ffa19ec33e90468c5f18bc3b1858b0e2e354c9a3471789aa23dc04a916311b918be2c58817116229121ddc3bb12d5110e1dc9390877722244b88d53077621bc1cd84430b1616344c388f102c2116426a89250b530a1c66b4443911225c417d82ff088616a4306c60f0c2255fa2d4c67f09160b3c6a987fd26921fac44b93fb2b69110e444867f09160b3c4b88d5302c2116424d87eb0ffa1844221851b1165110e6a9887e877704cc33f848b059e25c46a9819529261fac1dd860f0e6e110a1ddcd5329261fac245897105f60bfc1dd899b24be249c30884438ffa162c2c6959b130d0eee6a994930fd61f640ca848b06ba1a5422c844508860eec38b885b0b5218443fe858b0b1a2624ac688f48b53354ca4987f1103a1fac0ca82ef13261ff42d492670c1a14f428c862f208e53ec8d684d511cd1c5e6a994930fee1fac0ca82fb05fe1f744c987fd0c16109c07687170122024c47749938b161634477c9252b1a239a3eecd5329261fac0ca86110ffa163447684d5050e53ea3b4c3b51e7e264c47787690fba162c2c788fa8fbb22246a987dd133a26b44d7846d27021fc440e91eb11b9260617d82ff0c1e1844acf48ef891e222416789711aa60bec17f897912fe2604477897d02c2116433f897b1b724e023b4cf3f1326123c44482cf12e20bec17f84d50ed225e44bf898111de25f40b0819708b219fc4bd8ff91b73497c3f58db912411da626a8f3f132622246a9940b0fba26b44d781970ed223723eed3c308b61f729e1c2cf12e223449e1899ea8171afc2c589b5135e065c099951a9327222416789711aa6261c4c88993131a12240b084590cfe249424d86110fe61ffc2c688f12816135279fcd5305f60bfcad386db28323cfaaddce5f1ce60f8474055b99aa6439aadbc2fd05fe113aadac2bf12a156ce6a982f905fa56d447691ad2b6625baadacd5327361fdc3cc924909a9054622f8150ab4f0bec17e95a69b5f1bc46d755b38af20de28d6c195235956c61468ff4ab4b0bf417f87fd251219dcad250698dd641a2822c96f208a247a468c2fb05fe183c30888d0a27306dc89c55af891a122c4d3492585f60bfc492925f1311239e17d82ff11ce497c47a40ad812202b2459c2fb05fe22cc92f88a6ab57354c734559f934e497c4955597a1ce254234cc6990fd9354e6a9959f085256acacb896aab3f567c4b043d987b23eaaad5d5ab12c156b61e98eb4ab5725c4216895eab5305ec09255a7813a0e52169c2cd05a6135447c55a5935a46744a355a38dee16aaad0c58b0b1a2644ac688f8ab3f10ac4af559d873e256a6a9c4291aa5566eac688f2ab3342b44a85571826255c26a8c0811aa1564614982dd09aa444c879558f8cee1bb434e52c3831a024404087449aa70bec17f92c2905701fc6a948098432019a3b9c1810dc9172e2df8226818b13942e580c50ee620ac4044f9f8c3a09d27a3d591292539e610c91129cd33c2c05c958f1e15397673c8e691f3e0d9c72e4f3f81723c2a734c35f06da39a2785c2f91e562414268801f05fa0bfc79f8f472b32247c1218f0b045624dc2208f50ab332414acc959b051622b2acdd06312a1566617f8f472b320f844af55999e3a0bfc7a3890505ce2544acc82530eee566c3c9886f249245dc4b583a912dd566e17d82ff24be258414b883b12e156661f1895eab2f1c148d2497592c224dc1dc895e91df16342c588ef2b1a25d2ac1c6d30d9219a29a3d34727f513f622092b6837b13f40de54e385ba089aa26c2f905fe3a8c7da93319da20f8c7ed523d85fa0bfca7151f78852513289ec195016144d60ca923d0941260e07b89829e1b11dc0c886eb0856450c8fb849e89ab135410a8950948b0be417e8378937b1bbc049858b0a3644d24dbc2670391227e4db82bf113d26de268801f057e22349c590e493070bec17f8437084124de17e82ff126e46744b148d1925e497c4d448b18ab216a2457c51b25cd135626a886e90ff44f424d44d592a2135443f4889911226dc37a89bc91131bbc37889b489ab487c268801f097e1334263821705ce0afc2bf82b905d61a4c1228889052a1354458852f09a212fc303866b115e2342458c4bf099a15fc46b88b1121a) (ReplayFast.packedGroup 6 0x19dc0b084d1097e17fc4af89710bce374c306849b05a60df4373848f0d3a21043fe898312be134425f85ff02a625c400f82f9001e0bfc307897b0f021c5a169c2fb1f8905864af89710bce1b9c0b0849b091e057c6a982fd05fe251c16988d1233a26b433b869d108e210441995a52772163c47c87bb09a905864b9816109aa354c893895e82c3354c4b8895f12e611bc0b087ed102a1fbc41989190de2145434c93b88a2b0bfc28a8d5312e2257c4b9846f02c21fb440a87ef1066246437884d1097e17fc17c86990c72444c45281d3039e381c7b78115153d1a6635e869c8a2b354c4b8895f12e611bc0b087f70f321fbc419891902be0bf417f95b112a2145433d891d233a24ac8e382b9111919ee3088283277114566a9897112be25cc23781610fee1e64ad8895109a2007c17e82ff0a2a467412295908a2b354c4b8895f12e611bc0b087ed102a1fbc41989190de21a7435e867727720a3c45b449b92be25c433d849b12d625cc0af8515126d19f60a9815f05fa0bfc49c919d12f914566a9897112be11bc0b087ed102a1bc433b869c8937054c28a43bb92c20ee449b41618de2126a0a9c15302c2134425f83bb0cfa1814306467d85f20bf417f8fa107c23f1a33dc5e712e5183617e8fd082a7057c0a9860d066e24da306c67d073a256a1ddc16102be118423d860d1226250c15e889882a705840a983bb122618320a9c15f05fa0bfc33d919d128e1a6417f82fd233a057c809888f032248f409689710de2354c24d87ed0e7a0bfc17e919d111e232404281528d330bfc33d816109a212fc17d85ff2b6e1b4ca0c87da8cf725ac34c867b06ba12fc26682f905fa1614428467b9aa619f4ac3817d05f65634268801f003a133417c82fd05fe19ec34381eb056e090c34f8e5c8cf719f41d0958d02be25c46a9886b11d219ec464469fa4be10f234cc69f0e8626344b886f102c2354c26884bf05f21f842ff89990bce19dc34c8fba8fc3057c49e816112e2134400f84bf05f2003c17f8605121617b415e87168e870cdc39bc15f126d1a7e4d68337132118361ae860d08f21cdc450462f9ef6394229ac97124c223121ddc46d08c226b20f7cfb71cc20d9c7d1416191ae25c40f786f302c2269417f82fd02be24fc8ce899d05de0af444b42ef826211a4a9041ef82c226940af893f057625420b0c4d1097e1a542ff82ff05fa057c49f919d133a119c48c816082bf18bc0af874303de159c46b41ef82be18bc3a183bb03de0bbc4b886e7112e487c4ce84670cf214d48c887d910821a7a29ac897243e26742458679059e0cdc4c3958d073a23cc4d0858d0a6907be0f784d1097e17fc317815f0e8624644cf847302c11a6623983610d324eaa0b0c35d097e05823eecfd71ce23e9c1b48e648fb7354cac547bb852222ea3a1c15f0c5e11e44b885e706ba134425f81ef0bfe058626682f905fa3f447dd83610b0a3fc20afc9710c5e134425f81ef0bfe0bec17f8161243e057c4bc897d0bce1d0c92f947912f51d0e3ee815f82be1e040b0c3bb1125057e0b083bb12e218bc44e88970bce565437386790e86396434e815f20191d0e1dd89710c5e227444b87bb09aa22140ed888282c325ac90f862f12e205843ed899d08ba1d0c493877512191f6e4b8862f0dce19e46a985e708de488a0b0d21f0c5e25c417d82ff12f225f40b0897b24be1f6a3eec9710c5e1f6e4908775120d1eee33c81971cb11da622187d10fb51d0e4b8862f0dce19e41678d5305f60bfc92f95af0e860bbc4cf8769130e1eec3ff858f11e6439c26a47bb8fe6126a3b4cd532b1a0e6c1cc88f310ee2684a49858d21211d0e17d82ff24be56bc4b8862f0dce19e426884bf03de17fc16782fd0bce1d0c4d488d1135a1f6c1dc878d1f923f0c3ff837d2b4226441cc89b48e8718bc4b885e705f60bfc92f82550dce19e43a189a70266236472c869d032e210426a8783236e239a3a1d5af0c5e25c40b0860f0bce1b9c33c8e590d3a06540cb884110f21354944839b11ee163c4c64737a43e26c231fc2871fe90eee0f78973077611f44af43bb92be134425f81ef0bfe19e44b886e70bce1a74420878324ee211c4198149053a1cdc16282dd09aa18fc17c82ff1bda08a488990f3153e0eec12b828f114d18fe16e84d51aa6513417c82ff04fa047c31e863f24b637a488986110a26442445947378292007c00780ea8e2f03ac7b6462f83de25ca306c60d08fe11ec4d2460d930a11f44bc41ef922607ba1ddc8e511fa06e445241ef92be07bc4b183bb0c1a25c43178959074611944c1867f09160b3c4b789610dde162c307880110a518be1dd81ef12b21e0444945158a2a256a306c95b077607bc28ac39712b10eee0f7851507761834ace93752b1a25c417c82fd10a215644b788ed10de1bbc8e6460d83de0dec6a98e692b0a257a1ddc01d053a007c28a8149028e258c2348133091607bc24882cf002e0e741d483bb05aa085c0d480a9031603b430691a70f761f8443187432509183643a92c311e10eee1d4839d12a218344ad8469066e469c3f08743221a036c1dd460d88d204cc4c389bf10ed14561ae896303de25c428a8461112e0afc46b860d12a2261c379867d075221dc04991ba8a2b258c0f7862f0a2a254415f88928cfb0d7425f84cd05f20bf4aba462f86ba0bf43068987066e))))) (q (q (q (ReplayFast.packedGroup 6 0x218a42fc7f700360eca420d2490f2e1cbc0cb88eb036206cc2cb85bf0b86084c046885f01662104455485f802a003442f88611082019c394484180aa2102431c01b11d61fdc1d9485d88de2352423c431271120eea4e82c09003024c8b0401b80360e9400d87810036522c1d184c1099214bc26984c1099e1324436889111564f3403f885c8e5306cc28a46b989a6130426784c9279919de049875e86ff06d40d881b302f605f48e442598dde485200dc8eb0fee06c40d98957108e200410b8597042602340be886d099e006c1ab8259002a00341bf88cb1152020c2e1806710b90dfe267801b06ae064c33b88a30106477405888bf0e52161c8a687b90f2a22d419b947d0d720dfa33bc015001a019c26984c1099e06c426481b30b7e170c41d4259836a06c40d9887311a6254c0c980830cee0b348ee87290b0e265c3c18795229a52744c5893b091604cc33f947d0e8a0a8437982df04b2265413e8f9f124521760d8885ba8623762429c19328cd200640088478432133c2608581099202e429788ab1083134c26084cf036213240d9883ba2ce3dc49e64801875e1fde05385a115b11f463e888528ed3184c3b447e988ea42b23f0c22b036a0a04780425d9aee0972351c4390d45054e0a281528f0f166c109475f8de64582351c61b245203dc0d1821b0532523c83b401d8a360072350c6a30d6a1a820fac1330cfe0a8c0fa875f0f0d1f7e01784e5254900760cb858b00391f6e0e88ee48f77080c10f47678c8e194c3724699991229cc2358c7c8d1f55dc8c6468b87ea0f8c7c6467d8b2e50b231fc6db0d9a1992288c6190a2102fe01780bf21420c2231ccea3202247dc99844d58066019a268c6ed212a0b82266c6f922c1131e7ef8e7306d23f1a25fc00f0d161a3ca5b43d787da0f5c7d542ff87d20f9c1e98fae85fb119423e847119c10bee34882c4813b029c14c809d04390be60c8818f031a28120a9c1b503661a4415b401f801e060c05080a5025202d4092401d8dee4b8a007c00f1209005e05c8226801f0bf426a82fb0fe220744678017003a003c4d28fb911e5003e26884bf003a181c00b82fd12a213540a9800f0c7e007c17c82ff1bda03ac15c947485fb0bec3fb8799002e18fc8bb415385f61fdc3cc80170c7e054c14c917712a1007617d87f70f32003c00b863f02a6007c00e814922d203ac4a8829905fa037c74642fd82a6134400f801705f61fdc3cc801d22d225449c590e505761fbc3bd82ff2a9618fc4cd893f27aa249a17dc1530cfa0bec4b580171aa606449c142fb919e0bec00b8563097e13342d2801d0afe18fc0a984c705fa465c33e95a085fb233c00b863f05fa054a263c01705f612fc26685a5119e00742bf863f02a6354c8e782fd92a20a64a5c42fb803a12fc00b85a50c7e054c6a984c70d3226ec8e7949309aa254443e82990a5e444c31c88c0803b18fc0a98d53003a0bf444284d5239e0bea17ec01d02a618fc6a982fd28361eec15f8951239e0af40a984d1003e091487282ff2a9656bc00b95a111f226a44d68947125e1354309922e803b233c00b863f02a6354c17e801d12a21bdc8e782e10f1e1e0c3b3941b057a1eec4d6924f128d1eee21d89768ecf054c17dc67d11390076467801d099a07e40f5863f02a618ac268801f0532227c15f82bb2716223c0ed822b1ee5005e4b78017115a0bec3dd863f02a6247c43783a10432256c47680950b1e06e410087670ec61dec3c792690fd225849d9896a8f77254410d886e8c7302e4a12401785f6247c45687bb05f6003c00b80ab00ce131c0e4863909aa23b40dc8dee8c73354c00780170156019c78581530c7210ec4b547bb915a005c17d84c70392257c3ed87bb12dd1f6e6a980551e16054c17c82ff0cb6198c08b91088f7701542d4474388da21521ddc5870f2a0b7a17dc1531aa6005c007949512de0bec7858e7900cd0bee0a9861d052e4394a4a874305f60bfc92f863f1aa6134400f843b2226165c4b5895f048a0a749e483bb12e6361c337474389aa444a221c61308851cde1ca83b28e2f11c484c469982a619f66a9843b1cd118e643781931aa61be425186390fe2256c2c3958d0fbe23b231fc153115a19f426a9113292a18fa33ec28b120919de04180b08c7f247c14089048c73024c8d745a98b86509229ad24d20c114566f88e00893f1c1c38182228937187413c437d8dd6127a0b0c5ed051a20ea0afc02925a5054e1be815302be25c46a984bf099a0bec17f85150a6a18e449c897f0cfa22542d48daf0fee126c3cc925f01ee248421386cb02c2160410d863f12a118e629a8515112618e41d3896e8c730e6c4ad858b12e20df44b5815f126e257c23288af115905860b0868709a212fc9f845158a2a14d61be816102be25c46a982bd057e24044a3957912a1145628a816106fa22740af888f112e244c44c84591aa60aecacb451586fa054c4b882f905fe14544bc897f0cfa21c423286f1026214d403f8e5f28ae419229ac67d0262054c1be897f0a6a25e224dc37d1aa60bfc21e849b1fb1183615d82228a2b1cdc4af813106fa05844b8896b10de56cc29a437d93060df40af89748937054c4bc8fff0cf90df60a9895902be007c00b801d001e0bfc1d2895f126e21bc3c08893119a1194169c07f1ce505864b9816112be118c39b41618e6e) (ReplayFast.packedGroup 6 0x57447cccf901b6030247bc179030252d247acbd108b22f3a479c1171a891cd62498d5b1a961cd46ab48f191de2a1c22e8a8091df117c23b8ca891cf23a424988e711db23b42388c9691db2a0422c8a7c91d7132c25e858091d34b942df88e911d6344c1b38db691d70dc41b28d0691d34bcc4748d9b06e2340a474c36b06da344a473c4910926239c5498a8308c22a6a473c491092633943f08c9891cb10c487748e386220c3c003904891c3168424b82db26e1237e30993908b7b16f4a6948dd8aea15ec44f48dba6ca48aa20fc24f223903ee20f80fb0841236603f923e84f703d413d48ab8c3619a2408ceef03e23c423e0c1f11ec51ee600a88aa8ed73b347fd8eb88e6306348ca4201832a024437a858d0f821ee48e8876b0e621fac40b9093040202cc05884a1251616ac01d802506e214fc26d81d10ade4b3440848d788ea354246ac73d293d1b8e0ed86e32385234e274860691a32f0c5e3842b1781233e273857e919b013c8ad48cb88d6484a464c08120dd231e03f9198918b22040ae48c391460572460c39d044d09761cc822682db05a40b6825c84bf162c2b2825e917f029401048bd832a396245dc1310322111220fc41f2456187c12148b98302543245bc2af058922d69ff94b326f122ce0c8954691631b6c36686668a4b10aca0145238a0a14ba256c525095a148a283c50728f51f163a687c48fa31f4422148af8516429a007c00f2abd22b60079538816b003c05a48a9801e53ca453c00f29e11a260078688914b003ca7348a3801e47b2450c00f28b5227e0079496913b003c7c5489b801e468a44cc00f2979225e00793f8911f003ca17488d801e453a445c00f1af522260079326910f003c8dc4883801e42da440c00f241121a600790f48cbf003c32f4729801e415a298c00f20e503e600780f889af003c80a4021801e008216fc00f09ad09763c9878f0ef61e0c12e4153a5d638fa04ac2331a664a3a00ac729002a006c0fc88c3050221a410f821d11960254160888102a6063c46d82df0a621e5a434c729002a230c173888e90cb0aec303469d8bde11bc34e47658b861cfe260888c8e5300540da81b1118e43cc00a88c3003607e413e82e7052e087c10e88cb11c2025437982c111020b840a9879711b614c63a0875d11a9005600d81f9036a06c4444853121e6225c10e801503721d9415c888f10ca221c03f8e28802b006c00a800d0e52246c0ed806711051ca600d88690122054c15c82bb1252222c4998729031a01fc098846b00aa1cfca4f48978a62222405c8728911f006c0d881b905023b72442ce29111e3baa298c1b3036a0b9c00d81f9043a087c04a82c1059652740c0868705ae130426488850b661934298489589c64172444c01b03f2222417392de9113006c0fc888925e91d9600d81b9036206cc76e8ed905021d92444c0b9098206c426490232849220e0d881b311123b62394c1b1286e06cc3948883039a224e714888f83e23b62446c4c90a5d22260d98ef1039a4092442c01b03f20b9c10f81b1036622147b885bf22cd221600d81f905ce4a52441c1b3285521fe016830490fb00e46b481cf1a851dce0bf87728e2f064438b401d852200721ebc3e907ad21ee2c695a2852b1c1c14a484b86c6212a43cc6f927f521de06994c090eb139497648738526550a032c0f300c921b630b948890bb4c44870409f801e07e400d809e8fef064488147c98baa1f223f0c47b28891e161f894328ebb063c92140958eba02540d881b3074e3f542e180b928811d7604a88e30eba086c465885d21591d761d488de812b006c3ae809503b61ae204ac78507420ea40da82bd057e006c0d88935128a24ec0cb858f012a21b40dc891b272a2504a00842f292a25223c2c2bf0fed15a627185688ecb006c47f81db11851d7615f801b03f2087415e82bf00360ea41d088730eca1d74465924b11a51d7615f82bd07520e844398765003606c40d98ed903721d723b2c01b128a25544c7828b23a61d943b187850f1e1f8416f86b523011d761d0819b0dfa0afc4a681b5057a006c0d892490f1e1e443b1875d23a607cc49d89230ab2457c9ca898b027651840ae487380362444481924b121121c609991e48fef1fdc00d486f886e25da436d24920fa0802435c58d04bd21060c8908c8fef07e410e47e1836a06c4170924904fa21bc45c401b803623ac3fb8841131e21ac4aa821510f6024c46f88b9091e06d40d882e710da0afc15d889b1222251403f812f031a0b3c3f08745125a03b4139486d9082006c435895505ce23ac3fb898f042a21ec04988df1172085c4d9858b036a06c44dc921711360ae4879894512221f84496486b90e2006c42081b111d621b410c88b90b8621ac00a81b3001a019c7b84871803621040d888eb10da086445c85c30b7e0054006806722cd21b6435801b11d61fdc420898f036a06c44d9858b29c602e445c886d232e09f4437c28521e624b2436c841003622e426081b1099206cc2978f7090d7006c46f884189a6130426784c9279a21044758215129a23ac42092490f2a207437c81971156026c56c85890172086443585ab12d921ae2c481b10366144c7b8825f12d9219e7e58f1c90bf0734772406181ee0182420c841129a217c47548638dea162c899926c90bf085c42f48619d3a092478848419082)) (q (ReplayFast.packedGroup 6 0x1c3e5fb870f0e4924d639a824292671134498c55106b524be22587728ff70ad40f647b58d12115217ac685028d058e270853d05ea11042e487fb096e1ed438a8162869b22941a6807a925b0a64383866892570b0433782ca925338bc78f814b1d19249e7198f3903e23bd2492cefb1c7207c47ad492396ce2d7c2178b62924311dc22e8a70923f2ccc5da8bc517262eb48af8bc6883b1074902491d8c564e7c218846f1fd1246e0ba91a892330b6407a818a9227066c389409b8342026c0c5491189ce5162487c2a520f5243690391170245242e37f84aa9213179c23e86a0920f027c109404d809a01240c5405f807a074c013805e920b0ac40c5490386be13f2480c61b087219a23bec77d12023b2c1f98eb492030f6c1ee8ebe8efb1df476a48ff80ea062a47ec61d271d158647e8b6516b215845b448fda6d231542b38c8c919b0d5c1aa855108a516f62768d392a4e17442e985bd0afd022e04588cc8a0f022c28348c5811623122dec08b0b791d9e045876691f7022c9d148f9811655ca2a2c08b0a89111e045844691ef022ca9a48f1811655f2474c08b224915b6045856c83bb022c0ee48e7811648422cfc08b0b3d2276045950a9103022ca04485d811652aa422c08b1b8d210e04593a8907f022c44e4835811652b2411c08b2941205e045947e8ffb022c7fe47bd811645123d5c08b29751e7e045933a8f2b022c81b475d811644a23aac08b267119be045866e8e6b022c8ea47138116494a372c08b24b11b7604588808087022c02142118116084236bc08b10851b3e04590d28d8f022c833464d8116193232fc08b0cbd169e045902c8ae3022c82f4541811615c2063c08b018d14d604586e48317022c0c54497831e52643ae449583324cb409243d1811652b41e84493913e19a2248d25711e1121e0158e8c835f175c0d74403898a12f429743d3978e10bc5e143c59662335c59d43bd898a18121c1d2cf1089022e0458d66868300bc965879a82cf10040b387ab25310c6e15f822685fb4c0c1ad4231999a32020bcd2fb02b9059e200883e82c70d0400183c48183137c017830a8117059c118808b023e05e41c1408b846205e40458d6d02c60bf46c0823102f2022c6b680c106360d741e983bd19d90f4e0bc8d6d05fa360426f82312062361c0b380c1022a1d5405f814b19fd058e0e7816282cf0f4c0b38d6087a705e436786dd0cda0f4c060862b1ada361417e831b06ba352c26f83030f3e1c4c28e85a505ce005a1e9c17904620e0e0458d6d0806058a0c3c29125b505e61e98487030e05e41c18128890f170c248849726350f4e118865909d21814118865910690bf60c3817905fa121c24a812282c703040b1849109260f4a24ad2970461121e98882308807074467543d394762c5422f8b1285fb217411840c18462124424a82fd07be0f4c20180c12a0a13c49878d28818308c420182fd07a60f7c060885d1a19100e2a082fc870723a411842fd846240c418d835d05fa363c1fa83e71a4a36ec08b8d87022a33c429a8d6d01164b3c99f42fd846240c427882fd261e349217ed32304631b3c36b82fd04621aca17ec16305fa100c98042fd8922124c17e838308b2118c55043838926124417e8a9d08de2a6a118c3830d8e121c84385a707ee08c22d3c31b1a620fd42d346c786360f741ed85a786ee3672243c31b1b860fcc1bb8d8e8807058c24884930806257454944038922124c9904383a63a124c9f3816314d906062c586f523ce455a0b1c1790302058c0ae42e58126162c2b1908a846334c41ee83f31a4a4c4c68e41678922125463c416381b6423c47b816302ce421c473831b06ea08c20b1c1630a26124c17282bf188e49243ca881d0b86124c24b8cb52282332a172c493092e32d424a8cc30a26058c0c384870dba333c37583830ab253fc2dc84cb1996162c2d3881710461e641728c4705720b9c6109319251209dc3098c0a8707059c2e18493199e332c2b18d7282c7124447c8163210e124c664816711ce23eca7f85490461058e24a849111f233142498cc9092e32dc84380db02ce0c6c36b86cf090e0af415f8be518463124167867f11fa1acc2bc8cd10b161bdc39a8d5b0882100420187fd0d8e1e3c3de900b02c60e0a39ac491162a0a2c39a48fd8d62239a47cc8f911ef421c98283dd07b643649548d9d11d3195c87c4535a10e43e432b92a91b860fcc6c74167a5d214d40b3849101b6421c47b82bf11d22cec5aa8d09018223f46c3828b156d23f62488495170623f45c586590cc6370c1f48dba91fb10b408b8dba91ef059c47b84630a6a12445c648f78a6a12442498b848a6b059c249846f08b223dc29a8b87057e2d4a47bc49509262e0229ac52502cf124c63488f716fe05e40c0815d057e2d4424a8b77167212445bd86f9057a2d2c33f819702ce2d140c386dd01b623f413b82290a6923f624a8b7716721be433f819702ce2d1413e829716fa10bc39a48f788ba4c7247acb7f08ba2de2479c46f08b22e1a474c491092a124c5c18b8507722dea0b3c61304fe08ac0b382e291cf33e411892ff1ae607c469e42318462355a39acd6111e6345a18dc8e906361244629431b892623a447a88e71a960c6c39a8d5b1e6a4bfc1ed8d731a7a33e40f88b6a8637125424990871e6e51a418d48e791ee239a47dc1790302) (ReplayFast.packedGroup 6 0x329c64c8465150523b654888ec9b87370c51c846d1475370e23893d29b7710a483a90fa9b73208c2ff4d8188fe29022c2c4cb0b0906e62df81b89743313c5d08c569307260c7174d67805e386a6b1c1cf1dbd0f1e1e3902a99ff165ca234ccf856e0b225d0c42f18a5247e16b818a8d331a6449093e714f1225687d8ef891274a5c333441f89723a92013c027083d21f626b8021018e0492225caf1074330ac142949517fd0ad6a158515039a224ca1b41b9856a08642e1887d03720ea41d380b9016e086c2da80bb0e061eac28a82d9074210a46c794411b6e50ac6b0865b04c209940c582af0582056409d891f124a054c1b893ee87431874336866504fa1a9c44a82c3059651041328712856b06e443e8703043216d466587aa83730ea41d383a1015606e410c80b90b86086c28a82b5112a5104a5981c50386112c2618011199e0d5c428489595e2163e5758afb0e862bd215acdb703cb2b0c575827f15a106e643e870307520e9c1d080ab03b202e42e18219016e086c2da80bb1b760ad4665827d037210a44c38d6105ae4b146c091671ac6351a0dcc70303b236ec15a8ccb019206e432a82d7258a359c6c091671a8e33a4a148851112906e638181d91b760ad413e8665299e182c36f86170c320cac0e281e51b0236e467f812301da06e40fec771271a07449ab41b997262e845df81b90b1e07f20f2c6df036613cc16f8dc3055607940c584d7020600da6e1cf6b058536ee5758afb15e6492c55f4cff85ae0ac467f4db98366040c06380350316014c03a80209b6f074c668cf5f1c7607c477e490595ee2bd42158afa8827022c209818a917330bca018c6a90fb02ec2e285b5016e0e8443e82d912322414a5988b919a22272482c0b907420ea410c80b70b8616d42e280bb10fa241448c8db7084e10f242ecbb728062f4a213c0f505b2189c92f885d0a6a03542134db79df236dca59922b18f136dea2088b921f533463698816999f3bcc70985151bd6249a482c905199e0b6466582ab19a136be9ca94b32455333e16c81e911ce154c667490585b2246407a90a511ce10f416c89049b3b3d4c0e98dfa920b03fc482903e90fb086c43e829b1ae5112e0e2844b0385366e2148d8f95d6500c57d444b89724b22213c17b084e112c1e74d73980a50aa43ec0bb0b8a086c2e180b904320ea41d383a105360ad443e943b1ae643ec6c3c43d1e3936165758af115f6429c51b4d73817203dc88b90fe90fb0ad40648d72856b509443e8d6d25820ad46244d8183d24bc40f34cd399a6314a6bdcc2f239e31aa6bbc0f70c5135b6a12887d1ad935ce602900315e135b636781c49ad306fc0104d6783d2079c26193d09ac330ac8e78c529ab7267c8cd4d57a1fa27626a9c1750306028c09481250062019a6a8c075269d345e87194711a2d352e85e84569a8b155c16f4d3d82ee06140904d3380ea07b2698c4e71a0d34a627385808c831bbc3204d2589ca50347b14d1d934a3b5268bc5050ff9344e273852d28c61abc35488429a1b158c92e46cd8db61b343344d038da6340a4c5c98b11cd342635884ed1a0f15142bf41cba236199c30e81ca9997154c6654d038aae267a67fc18b19f3033c49a4cf18d224d9a676c4fb09f23d92675cbd10f5533962bd8575133d335e87182b699a3062c667c2690a69333681f885899970ab40f44cc9906a432a662c11d022e0572661d54d205d23f638388fc996f1c1c88d4cb581160cc2654c0190151325e4118605097218a2624c04d0385311e0cd815c98171a14a2e885097ef1b3c3fe4befa70a0f225eec99f0a692f4636982a904ed2f0e02481c897173c94780824d1d192e1e26290ca97031bec3d54b7d8d9e07225bbc2670a6903ee82c80fa96a70fd43be4b4b8efa0fe47b64623a3b6188c16f4a4f88ee293a373c6e711952a7674b93af1ead20a60ca88bd0d7a20a22c2c4bd0b092a062379182948b003c4584a0583461e7a4dfc1ed1327130c4c949bb9caa393c1b28e5093730f8c1fc8e76936f20d44dac6e5219526ce70e8e2707c238824d8cebd1d8526be70e8e2506c2387a4d6c19902b926ae4d583f507ee3e124d5cf7f07f23e5a4d4c3f31d59269e1fc83f71f6126961f783f107d63eea4d0c507065d267e312862105bd26760fc801b05b6077c15584d70315266e0f682478996091a4ccc6fb03f2006c324859f001d265e91b8986932b154429a4993899618a232ac6490caa14d247cc19911f1264615582c0931f15ec16f498d855601d46d5498b8556062a4c4c6a90d5e14d24c3c64f0cc214d24c2c4110a69107616d84d70135013e027841c930700b43e54981870a41fa4bfcc6b27ce29b24bec89f0ccd25ee0428083138d25e603f8a6292eb0414088818a92e701dc38c49718a1a26da4b7c95d0afd25b6391800092d71b4c364866692c75124531496183321f1a4afc4f90f95257644f865e92b713bc1bb85808827104c19647cb89be1f2a083c119020e062a4acc1090236062a4abc7f50cd613b444f49559c7618cc71f4953a0522fda4a8c19b129b04e40ae49498df6251e29886b2928b2f7452b8bef0b16454a4a1d2210765250626b9042927f4d345978b31050f0a1c5e548a5914a114a49ec689089d24ee36c84549273152c9ce49378fae10ca368c6df0da219a21e9c3d317951c9603b80730f29))) (q (q (ReplayFast.packedGroup 6 0x84a5a3c28f05022d1a833c21703865092832c4510d25417e2d087ad014e521a82bc92f03154126052917e90bf217c78e504786ee45f2822d37906564cbc28582789383021404189c0900b4b3c4025043842616841d9503795fa275457d893b22ca2c02818c5a1205140b61cc832e9b3b367478e4e378336275451b807f1c6d40a605382129c8b28dc4ea8afb160249045794ddb941a01fc539427184e2376c0e981cd1c8936de6db942aa04b080c98f50158a6a141c3144eff8022051c0264275933e09d23e0ce3f0f823bfa02dc02900b509c67298ddd03a23902107c2eb05d2332c96093cf041e14d4138898a9a27089c10e80b7042517e63d18631126d17ce7fc8d12896317e425885f29197158c37488caa023032c9c5500d88de2b1a7ffd0b31e6219b43d58619113e4db40f087868a9f081c2a74d1d8b1a34726dbcdb70a29197e32886450cbd3ff60ac804c9ff7186c3fa465f8cbe208c4694ff985aa0b6c10e4dfb8c3a1fd2674cce909d2194432293cb0a5e14d42828f07286d2ae63838ab890bf217c6fd45019eda139c2bf852f0a02262255cc703044d1dae5a5824487d7170c113421fa6c22ae210ec21d0336087a1eccffb07b20facad643d99ff60f643b54bb7976e269277dc4cb1df53fc661c851b186d3d167a283309faf30ec61a845d18653e8e6358855185d320e22c846f190520de37593248af315e411347e18fc22a4a3a9c1d70a361d4c41b86409ef71bd43748cd49e8b42742834ebd8d4e1d52681c6db1a052d4e12293c510892d2e0678ebc8efb2d2c3be83f716a53c1625c84c52ac53ace5e58fc5158e47f45674e4f9e0a3bfa317cf7b0c5e3e8c1af8e4e93632aac5b3851b16c926be4d789b106d20dbc7594f0789da1514352857e9d273a4c7a2824d1e0d3f564ca83529fa32f1c8e78bb49f971a9c3034fc98bc2497a497c92f11ed3f1e37d8754923f4fac2eb80d381a6033c48f82409f8b2f2c561851b17913e7e4ca83589dcb1bec3334ed79dae3e7c7724fc3a78a208a4cac54d13293ee649893290f5515462a68551130d3ec63538f3e9f5f1eac5be4fab85b218742a24fa789724b727d1cf7b1c953e862a987fa9f3f3b5c89783f51fdd3e2e37d897c9f0f3db46944f73870a4b1c9a24f7182ea0e525eec2d917b90d569ee835706aa1a3432a46258c4a46227b6c4c3097614ba7b2c47108de29e26b3c02d1acd3d5e5bd91cf16a13cfe36986c90cc93ce636d86d50bc6222a79bd04b06413cd64c985349e170f6c7ed4efb897a15fa77acaf118ae146c62a4ee59f7e0fdc7db4ed9a13a0e9a4dec18d13793b5625c94d09d2f132ca914ad79d2e00ac71b402787ca009a45dc45f117505862168160817f0f8c05f469d8dd61a7200fc175003d20fe0cc883e934f11d456b43f187e2269a67cc18519f123be23a88ee8fbf0fe43ef4e2b8bbe38aa04dc2db0135239637888e49d9715dc2b98ec38f720b7a1d3c1b7074d3b062868534898f0d742634eb787ca447210dc0b90435351637792629a3b11d49734c4b833251da620c479154130fe5438ad715252ede1f38bb6934b30fc4d2955a987f3ec47da83f71d6d30263dc8d44830f061c5fe828918952ede1f68d1c9617002c3de45c18b6217043b94aed976e2bb414683a916152bb6576828f18812ede56283a9176d2d4e1ef8b531f5d2fee00890708bc317849bd907a91374ef444d4287987e2fec5d18287176d2fee5fd8c09276a31025fdc28d05062fea61fccab17a60a3461f4ebf963250fc57746d192ba003c3684ebd81a6062a679c019028233ca75cc7030ccd2b961b48f8695af11ec23f8cd48eeb2b5c5928acd16461dd45724eb582a60dc41b48f409d4b32245398bc7243231aa751cc39086230ba49ec835127935164348d449ce311cc7384b4b9eda2d2c885877c950f126492a8a869cf3126463c4e77a38e30ca47bc6e511ed2a1ea83846f08e22a1a738c6eb217e4eaa734cb4d16ce0a345994e5d8c36559a72cc8690a69188e31185349c6755140d0804d013641c2715c2a90481389e03b83549adb013483849138596244c1614b57904647ea3edcb5d16c610c45b343a985160a445e5421b9bf61f6c7a942198de60b820dccb7128062d3a0cdc1b91556170c2e280bb0b6a02dc05c83a90336086c10c81b91ada38945ab80f528e22464861815905960b046a3866e96af2d5c7034e25885241d44914d6d9ada10e46ae4d6d8fea42cc30e8d6c9a8724649ac90f2907720ec1654ce98072350c0e68ce896af509c5ab8285168d38865a6940316c535765a68b6316be14945ae4d478c4e10f267ad279079a33c2367c1b7038a0e9e01c86ce8337066c71286fd04fa06e410d83a90b7e16d416082d70d0e19bc1d3861d0c4e38aa1d3c29b0caa1aca0cdc3a904fa086c0dc8e270752066c13e81b904360e9c05c80b71c42048c0ac818b1aba24346a38cf51c320f9c1b68b6a9c4b086c71282ca8ae3130c26586290ae138ae4918e069c4f10a4703ce0716c5389610d82c3034202dc3898e2182064cb270fc5071969387683f88509c0f473c5a648db91b64e526f8c463170924ee5808afb08ee28da07cc17f127501ee0bd807b01f136062398d809bdf0f3c92f4deb88ee29b228ec4df262a14726e9c2af058e04ec84d4c3d987a500c64c4dc78cce047c54c4ca791da) (ReplayFast.packedGroup 6 0x107e41282270442019410f8f310b6605dc852906321661c1c0d1875d042641dc41280150346387c68e421f843e209411390c301ee03d400a82d1a1f6367215ac99d0581087e00a8aab043e41dc00a8894853f1684a3787ac843f068c09480ed20ee418c00a812701b6429410f8ab7157628c45528ab30de20644308842f053e0854a9b8ccb2ae2128c8748ab4853f10bc30886f11462036c4e7939b2ae21fbc55a87d31066101c1db829f05761a146a5429f957a2ac433d8aa2843f068c09480ed20ee418c412806502ee0054093829f042a087c15d93cf03d2264c42f421f824e00540bb8065104a418c83b81a3025203b414f82b5073636ec10f8f54856b068c093801502ee0194412906320ee04a4076829f042a0b4415a8b2314862c9c5878b2b0322162c2b18477227d0ad603282b514090b4617589fd1f86107c2d1862910bd0a7e0ec82eb01b6088410382d119ba0aec85e87ad1c6e3c145918a4315b6276c5e58ae9032a01fc097822b053e0532782d0fb140938de35388232029337630190fb140a2c8c5218b2713b6468459542d19c6e2c8c5218b2715b633744ed8b0f032201fc8d082d101262cac3a282bb025e2ba271bd0fb140a38ce30186a71c4b325c29a4a05aaba3c72412c06502ee16cc00a8127214a1ee450285951c4a06644b080e9112e20943fa8619196a0e5403c8b04904b049c71281990f7203a444b85b302ee42944b09007140a005487d8e331df245bc55b8abb154a2ab45518ab10c220a0c4124e2580ca00547128e370fea186c5824e379c4a0054555801528223be2712ca050f72019471b821d1c4a19ac3fa861905820b2c0f0800e9c6f16540bb85b30346085c42f81292a6e33a60278394940b019400a8ce90fea186c5828ce900ca049c335819b0f7228140cc80e9112e01e41d691bf06f1281667480650fea1864798866b0f72281410e936320e5281633581770b66049c10b8a05001207ac0f382bb2a4d33a60cd81770b6600548528ce9200e258487d8e331df22adc55d89cf15622a945598aa3032a0a0c2f683c29c6700542d98177214a258487d90071b3a085c38582b9199607a49e78f3499d333a410e85970b663894109801529662aac77c942b21f648ac6024e2599d20874101801525de43cca088d9d980a3c72674c1a3002a36ec71b8aaa8a0343ec6c7406580ca05dc28048ad95f62bf451b8e3315f101960328015115a430c07b8b059556241477c48ad80ca170ca9785b3044e08840d19063025203cca518e25042506165838b0508562c0a032c1850366170ca9781770b66049c8528ce900ca0684712908f1b3a03a44438079072a22b26cecd9d2a5e3c14274958329220b2a782cd9d214a05dc67481a1030a423c2e1952f1c4a3db42d981b3113e3c141cd839501c642f482d86fb05953c162e1840319d2049c86180f1030a3f1c9878f049f8f42f497e90cb24f13c162e183790755367667485c31eda049c86180f1042a07a40f582b91aa700240754ce9830a170ca97812702ee16cc00a90a5044e08840d18207211e33a42758d1d057242f41bc83b49a3b2aac1d98395217a0aec81b4ce988063db438381b30a5e227c2cf892d055a1a9c8f490bd20c906162e180f720ee430c113417782ee061409448d195762a941418aa290bf0bac66585348cbf2bfc5688283158516ce0ba90dc856b43ec00acd9d1ff2005433590b3284a0ad426bd0a5200e0664094875d1e0a4db215ac2b5043a00540938d9d0cd6509410190b31e623fe485284d7044e4ec4032874f1f5e0adc37d82c689af0ad410e8015024e36743359425040642cc79890a50e061eac3a782b7058100566ce8ff9002a156427385b919d23db429795831f8e53fa00ac2b51ff2429483e8127056a087400a8d9d1ff242942d98205040e217c0cc896101d204a484784d703c601e41ca865f115b0eac89583788cbf1c0c2948527115a197c33445b38b66066c7128d1290bf3fe46ce82b5043a081c16582c10d0e169ca4845b3843a089c6a985b304250ad66ce8ff9214a068c8318707056a42cc3ae9424856b049c9548ff9034641dc2809063025203cc42f94a311a20afc15c82b516c62d742158b5e856b50dc15a90bd06f2170c2b048d19ff2140428988d120ce066c10a908b165a2d945238b631a3a2d62847c5031969422e0cd851307362d945238b6316ba421ea5f8b5aa0cf3fe46ce850111a2049c83181a3025203cca5181830e0e41dc06d90a50b8608847128213140a002491b8e1f076a0ecc3d6834516ca291c5b18b611c671bd4ab845018b7216b428048d1834604a40799063294623440cd8215056a3db40d18129024e060c7fc81eb00122812468c1a3025203cc83194a3056a068c09480f320c6049c42f80f10306367438390771ff242942e182211eda081c5028935001207b491b82bb0b4e387c1d987ad076a0d1446886991ba9389636684e9279536768528ff91c4a08748438d9d0416419c0cd8e330a1a422a833ce250b9636721d4c3a918720a3c5da4d9daa5e36743ed8e25043a421c101952f1b6d3896a978ff9214a068c831812901e6419c843902518924db4105850d1c4a422e4c494629c4b36746db8e24a10f54bca12507d8a0a38cc1f5507385820b2c0f086d09def3bdc71a81f11e99217ea51885ea0df50a482e41e383c6)) (q (ReplayFast.packedGroup 6 0x2db43b380f1199207942258d5d1c0a2a7c2b38c708b53242411a80150876066c2d48af112f62aac5168b009213170c11a8ac505720e0ca4a8908958b08d400a843b1a39276e03a87fa870716fc2e19425046a005421d8429282a08d400a81a3042e0b542e194250b6a276c15c8383020a239c5624383802a10e40d182d5024203c41c1885f158b50ac55543838c2e191c5628af4846b0e0c11a8ccf01d2039c15f815916da285604f821c846b16fc1c185c30336333c0738603046a268c5938a1515da39a459180831d0a3a041b58e64942b1c2c2da942514292c9e11a8383199e039c2e185c50b6a50945938a1585aa0ae432f884521e508d630185c3046a0d744d18a14846b1b443018235142b28547ce8f851f363d9c70484db005200ec9694ccf870626e60cc90e302b926ce4d989b91cb63992593c0150852170c0cd83a3284a2c9a0c3c1871d7d0e0e1c1821f13b5258ea018962981b1df445c438393b60e0c2e194250cbe43cc8c68621202221ca28fc03b09f6147a524c5bf0da1276e2e1942513b616fc368819b0b4a30324edd425199d0e0e2df838293a7276c4e9828313a11f2e4f2808114910e0e2e194251556170c3e594250336354c4bd8b0115e2159c1c14d53874634762d483990336347246cc19511b1352e4bc90ad1bb5347620d8e4499bb2a1c7c78cac8f97170c2d294250da21f2c0cd841a999f066c2d2835d0f96106e20d8aaa981b2ab44e087ca96db00545a3cff912e92cae10e85b504252c9e5758b0115f641a44ea48cd8316332403988cc964728444f6828d14012c7e75e9154961f1bac3fb4b05933e4632581c50322a9278659a8b7313c22db45a7816116d52bde6158c4d140e315c62781611779247610b8c04895f4d5425748ff80e223fa468c91d11a12ba6147828118192b86065884492f725ec73743839cfe391c6f28e831cc611e41c14adb86560cb426191f0954f2144578497b92f654fa223c40d088d2a7e6f68de9039a2a7a3b4caa5157a2a9c5588ab50ed22aca56cc01301522d2a562d0cb1bd92aee3538766948b1ee42c88593148925e64bc8a0093af50946c749c1938228e403f89d686fb06541be481f86de38322b4c569103d1f163e28320935326ac75389a91d611f2e3e58e5280f7060c03d47cb9bba392c0148e4109f6394c3e58e4a8da31b44521ca4306da0dbc7ca4a439caa0dac7284a2f810602144e59403138928b62b38d811cfd287e34382c0942b3e6c7b381d11c1115a681d8568940b159c33c8e7080a705f4029451fa18e147a484d42503c9225657d8aeb146e2be4382c45f10a91b467c18f7f06e2392a26bc8350791069e50f81a7145610b4517441d9e06092c79943a99c06092c6f94313800e0cc210fc3a915d62b0c1468afe834f10c42158a2c802b22540d3801528ca242420e41a789ae2aac00a821f034e1c143689425024e04a4484954509720c4a10fc21f002a089c1d18705222e049a3aec0131dfd1c1636884d7002a3fe485285b3034a246450287050eb9281610f85b3214a00540d2891909ae24fc44a821f044e242436884d713624fd45ac4957842a3124456491d968e2cca484c3a500291d76859875d115b50945554895802a20960d2870909551b4600a86d12a5d20162b094368e77063439d44d789ae488400a46d18e0a087c2e193e3044d19ee1d282268c5318a40428083139118a653e807f142914664ea8aeb15e6214c57e44d7802a107c00a91b50a323be4a978db709ad146600a85b32a5e42940d28919204a509432f952f002a16cc85281a51232409478e9425236a135e57f8af7085a2bd220fcd370b7e089c1d2841da7c61bfc2c1441b93aa01fc51b421f9a6e00520f1cb0122e62be20c2c3a71ad905de20d89b480cb52cc822401580ca06140bb8015216619ac35893430cd634e4a9389571df500560f190c3002a03dc87d81771b1d078e0bb81e3044d05de0c2806502ee0054093821f156e10742ac80db15762ac420f8a31057e2af4301891c883f239488287ed025e205455389092695087e0c2806502ee087c15f841f0b7a19aa20fc1e3024e087c15f8603002a41dc87d80e9034604a40799063030a0194a31858303920d748048eb3163e3fac70a8fb51f263dbc57f8afd0a32201210fd063030a019409390a5043e066c20f866b21661ac43a790d5199d107e83b9063002a43ec57f8ad115860a0c78e441d8cd61ac42de421f834604a40799063030a05dc2d9812703c6087c38086a905762df4110879f001236ac82142d1806a1e7a10fc1e3002a40da0f1c5bf030b20940c2822702ee00540328825043e401c2d990a512c2049c0c282d1216619ac26b8f3101d2066410e8d1315b2267420e81e30586559c2fe86190da1061610f85b302ee42944b0900700ca005415f8185042a0ae420f866b2a4e07a45824185843e0afc2d98177214a2584803882500ca005415c841f0cd63cc4859870709ae208c11082130c0e42f4278885106f22b845628185160e2c34a4d8b02883f180c87d8775140a3d4458c846f16550bde56a8aef04fe2b1a10fc065043e3cc433585b3083e430c17b821d15b20b0416586fb0bfa3ffa17bc12700ca087c33590c301ee47a407893b10e9e42cc412801501b6429410a82f7056e0b2481588ac85ef0bdc15d8d5303cd0bdea9382f701d5) (q (ReplayFast.packedGroup 6 0x2d721f2c1a1061e001425e89b51dee2aaa1e2c2cb05820abc35942b180ea2d2c158899a81370b9c04d414184162dda09ec07505621d643b5409b8216087404d82c1028a0a9c15782cb03f2006c0d080b71ff2066c09e84390c9e19844c3865b1102167ca2a859b0d66178c4c783aa827b045c7fb810b043a026c1608141028a0b2c34a82a7055e26440fc801b03423c1405b8ff904fa10a4055829b239204f41058267006e26243b983010d5a258c1e2839b0fc20c3c00284d9097612f41ac86e507ca3f7c7bb84c701110f1616582c1055e0874105829b04ce1dcc3568ff913120514153899104fa066c1d5835d282a2c8c4a28cd1271a29941e24e8397223a0a732cef707ba1f02532d1cf14c913f67278e9309fa3bda4b1cf57124a258c6354d43807a3cb2671c0f32a7a0cc4264888c97af0a4c879918d0bb6350a527cce3149e3efc2708fbc949f136c26e8fc092db39943f74001a18a0002239ca4f08e625b2527cbd7149e2f4a02dc02924f6016a796c05b005242a26fecdfd21063cb2741d4af21061dc217ec9b10ac22d6417e8e829edf42240e6935e9ecf16345784f558cbe50aa2c6cabf146e2bf457d858d1555334e22786a926b9329e6538cd29e6b0144287839b065d3cce0cd839b06f23db4ab64f17827a0a6a785c859042640c49f24e61964650526b4c2fd1cc23a0c1b58e7c85fb0bf47de836d1fd90bf61b8836f1f6d035606a82fc827b0b04155813d02820a9c6b491c89e0f1b4c3648f0685fb01dc22482fc9d833dac1654247854a091c9ce42b5843a0ad441d4e1d85ce0872706cdff1ebe13847b04dff89ba136c7b1496d94b611d45f847af92da1eba6a9c4eb0a464dac9e58d129a0f49e485e81ed0d1a113a5ddc69701112c8e68391cf1fe125167fb819b0a6602ac6838945271a37fc98482a7281e216c8b382c50d2a02242708b22928b25145dd4d07990e146c64248b390aa30ea2c6c58d1165078e5798afd146e078c5784231846210bc537845f18e5097e0c7825e81b3060c06c88be81f748ac07d430389be0c0a49ace0d126932f67fc8d06954316fc8de4053806e4cb40ae805311852a6e1ef8f7c95071224246848f19791246007889f0b3d119e30e8dde87b30f642488a831542119c54d4a57838a50f484e8ec088e711cc23f8a569a2f345c5f28bf108f22f4a68bcd17179e11bc5eb4d1788da11cc5f443d587aa354a1c1c3831bf9302e1ae8e1c976f462c68b48ef86ba302a0b1c36502c50b9637482e488d310a45db43d991de11a21e3c42907b104fe09f83c69e0b170c9b7493380ee24ca64bc6cb192d345e69e8d1698171aa4605416387ba058a1a0c3ef068122a627688a89b8f1bec6e34effa2d61a1490d8daa9bd337a425e90ce933f267c6ef43e59c463a041f28e729db3153c29a4ebfa0023e1275ec2bb1b55377e03d827693c702044f142598126162c12c46e5a3be0f241e7939504121b925dcc5a1014e377a37bc07f16690bbe5298b3917ce2f3c5dc8be30dee0bba759c08313853ac610682229d4f131431093c09d2f3a5c78f4a9f8d962a7a74bcf1506da38ba738c88d025139be5a5823e9ccb1dec90e493d9d8e2c8a234d3df08d103e626280f91279398e02284d49bbb403c3d68ddc93ef270c23a89f697ef38ac9ec8bf69cb74d640ae4e479d9a3fa41f28fd89bd3406409d8de896174f64585823e9c8b056c0ac804297232e4479984dd1e5d38de207840d20ad385627d84df2171383e13182a90a69383616b823e8c270b1416b86129c1331b428d8c6e974f0e7c9a846118c222e9a309c18b116e14d2234ccad08d23382204c613081138160c884a29c07380c634846914d9380e230847b14e137ce0df829a995341ac3cf8ca901d50f5e1eb8c709bdb03342234ccf9d2e3e9c27694d527fa0e52476cfc30c091f864768ccf0fc137a68679019098a1ed26f2c1b7038600e47fe906a8e3301cc38c4ddf85661dcc0c54ddda6ca070ca1e80490729168e2d18534917f028445f427b84f60a6a6edd1191e2d168e1d385a29b3b403c0e38bdc8a5b1d5429642b383160acc3b545dd8d0a17726adced920e12b166ad8ac51b3910d621a832c9b7740c41124d81816e48e241ac835219d0f567c88d8085ff0bfc1ea4d9da9523cca6c0cfad07ba3efa6adcf5d294e3cb26a9cfef1f6e0f847ee4a2d948a089217fc2ff1aa60fcc5164d5385fe3c2c7da47e191da1f8465343d788ba31a21ead26f07ae3eec1ea8fe09a3b3edc73e83631f99333e653846108f62a6a39bc3750e6d30fe61f950696db289412180f102452c9e06a94429647380c7b081d11dd92b161f983db1e9d1d363a681bc953f1b4c36d86df0c45034e0698242948b40c480787ac945b0f747d449099bb2074c71d4713838a0e9c34382f48aef12e426184c52632356a17ac1b7007207140e18c49074e004400982f48ae7427c70783711bbd0e0e0e98f58846b1ee411a87030b860e0c38985770ae61ac44be4713846a170c1c187030b5208d42e18383148a3fe455d80148b533dac333456782b2438a1c1c5c3046a005421d84290706509456f8afb15ea2c04a4d8ac288970e6419543838b7e170c11a8383148a19bc00a82d715763daa1c1c9090b8608d43818015087610e416b8383292a066c2d48199057204e41d68595043a40a405382ad0e26) (ReplayFast.packedGroup 6 0xe4a3890e30ff9000600683a5094a0e7c04d91b5016e06840cd8ff9000245f42c188eb136a376c3d782f5004e2aaa17acac50646380c626402795e22bd451b8e03010a56ea000cff908760e7c04d91b5033602ac01382f5222e0d3400082fc869b216456d9425154d0bd60d0819b0156048499782f50002166a17ac1a10242438ca38819b061e0c4425c84bb097a00249b689b506ae509422881e2804f068435986850d0e0bd488b80c712ea009ca36814685eb1acc3438681034251c4090932f004e251410a82f5284a0f92179c1b70072151427e402781561acc477800116b100360cd800d004e195c2994027801a066c01390a300bb3fe432986471a11009e006809b004e4c44214805d15562d745b18a4708e20c8a02ece13033602ac6db85151de6363c84182150b19009e006809b034204848d88429016e3fe402e85050c5603dc7fb8e13006e143c35c888f111a009c1a8839b0fc2263c179832387063c7a013c05d006e223c0d091b10c563fdc709850f024203dc07990e328e2066c1d5834d004e0c8a287cdb71335141607b803719c501760d0812101ee03c486090e328e202aca75837307361144997802700ba0c8e1799425189208546ae42f3957a2ac455b8a3115663c3455a405d9b6e0c8c5808af515f628dc7868af8804f068409080f7265e438ca3880ab123e5274013895712c5009e6db832315a22b7c57a8afb146e2be49f387d0800336dc000851500523bca000cb91285614547798cd10002249c02e90830c6615947b1400d9ff202dc01389750336003417985330a4614142874557889a0d62287cff90a1e0854835917e8a1f43ac6e9856c8a0b066c29985051ff202dc4ba81a1018e16a4875856d0d0a1a1c0a380090f3d0bce01380db0136066c17992bf0a1e160c77d83750aae10e44b590cf270a2b146348c6b14da31b47bd95708aaf10f4006819b05e6143c2c18f3528c6009c7fc80b712ea026c16582150b3e0712287c02705e64afc0068ff9013610a428784390df622c488d88350b522b1445c450f804e0bcc95f800d1ff202dc4ba809b0852066c21e850f07363b542ab85a90d5e168a2d4c21520d641c22d1d4551b1e109c5fc8e971ac1155e21e81c708222622287c43d03623fe41d5857b0aea2a7c27ec6af0d52262410585a2864736dc19142f383360bcc7fc80b7004e25d409680db013613f46db8b6916ba2d8c5b28a470dd211bc3fb42f3801a3fe405b802712ea026c2d4853f0736445c2798429087a0bcc81f859f03624d94a9d81c70a1e36fc10a855705be08f416045a992ea52cc214853f087a167c179453f8df616a2179d06b038608546b9821f1c0d00367fc80b7004e25d404d819b0112003429f82f31eda53fc387839b100a066c1cd90311ecd1c3e0cd83ab26ba3cca179c09b03361c3c1d5903105e51c3e04d8089001a14fc1ae80ab284a2e4449d8dfc8a7f026c044800d1ff202dc0138975025a036c954942509fb2c0457d8a3712762c3a15bd4251b3502269bc9495087900360138ff9034202dc3cf8035001a00244ba812d018e026c0cd80ab0112085415d8701028e1a1415b83ab05e614cc2018f6d1f0e15b43aa82df07160e1c26c8f6709fa2d645998b410502400a27ed4372856145477994291ede41721e2cc4d16ba159463642f3a84a3d9a15bc6850342066c1cd904f06ea113c02d84390a6650945618af515fe2bec9308a368113009c7fc81a1016e1e7c01a906b013610a40cd80ab043a344c818930d07560d740448439116216b49e584d91aba14548378ef2839b0a2c1408b3e811314cc4eb405b936a4f146644001a856334428a81d30001009e04d81a10242066c013805b1eda1d947c3895b06ea0f1202dc1a1236204840cd88b100b61c1c37d8d1328c6551202dc1a1236225ac458812101e651c47fc80b703363ebc67c8213284a3d9c02cc0ab06ba0ddc7418ac2804f06848d8812101ee03c487194711ff202dc0cd8a65042a1c1c624805905920224201908f01a6432c6788027255e1f843be892516b9009e0d0812101ee03c40cd8403219602ac1ae80270efa016c5ae402787360d740d0812101ee03c40cd84032196144c8d8862b01560dcc0138ea516ba2d948438a46811322c44b58cf9056d01660d091b1033602dc532947121c63fe410a8c490e0e048407b80f10d2a0aec11f8b7708061d9484790cb011200dc447888d00b20eac1a887e10efa24945b58ab1168a2ce414086d080b302ac1ae877d00b6016459c405b8a2a3bcc493803d00b502260d0812101ee03c40cd8403219646c431580ab255e0d741b98027166601667fb87711c9e3a441798aab007a50dc29f815301121c3c4a984e1045a3c4a013cff728561454493803d00b250dc0e687c11dee3a1c270802680b32b0c02c89250e3a1e9c27e4b77834251c409090e3189246c431580f7015625ac70f942500022aaa532c21d03f2006c4a282cb099612f42018f8a877b12e41de499b99a214548648926931f226455d4963a8e2438c48f883a928b51c487180d310751ebe34293848eb32deca018b508b3f3f2481f400199a214544938dff00021482191ccd10a2a249c3d78322878b00dc446409b85ce3fe405b809b074a129421d821d03ba042c08b8759078a53ac2cf4759a2fa167e01b81f900363c5a2cdc9b11dae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87405b81a1003a411c66c805324be52cc095821280a717849c68fd0803b0b9c76b801c80430b9c10e810b034202dc0c5829b06fe000409d8137122623c413e802110de0e7c252888120fe0854a7583bd0d4e2e9c0a08052842b066c0f7830f22fa00147fb84d9097607b410a8f49048e26c473281e283df097c3be81e303dd008610e837f000204d409b8429033610f41d5862728aa262415a87ad08160ca473080210046086ca7580368437066c10d830f000a136425d824703da085215ac13b026a40144c084cb1bdd086e4288ef51dae30f20a8c159031501d635e863a80b309cc312919a80033fe405c80590002005202dc66b2ace181a02cc19b00b2016c275901b279614cc004864d246e354a02dc0b900b2068402d837700ea02dc16840758002068409180f52156463c173821d03f2006c14d821d05960ad47d8886d061a5244441865480b70b9c02c81a10002243407b8183061e12f44da805b073e0c3c25d831100120d5c0d08001121a12e49a980f502f612f488b94eb03362db414d8f3f08ae01d40a8821b03fa24f41774075955607f4599405b80b20684000890d043a03dc0c1830f097a26d40bd84b9196a4d4c25d83110012066c1d590310f5a07b493c80e280b302e4000819b00b214cc9d881a108062db432c80ab00b6040c05b818b03364dac00085330cb24ec483594a313224c1c68985ad19b1016e940918f2156423c4da86391782319c03a8a9d295e3a4420084e51e9d016617380b7000206840cd805b0a02040c0c5855d020606840c5821d0536264402c4501816e00040d08123215600dc07a82b5000206848ac812280b702dc00081a103361404081818b00b615769d8906b0ab9163628383308abb087416082cb13220abc37d8b7d0f0e344c4cc863e80b702dc0d085010206062c000819b0aba0a6c915902f0c4e178413d953b1e6a09ec3dd82c100b605144288ca68abb09f4000819b0b1a1572280c27d000206849408123215600dc07a8501056b0b2c15a886d16d91406280819b0b1b31e45918f528abb504c6f1407580ea2f022abd53123f5148e87886408a234a4c449440981de1022287c24f1d6d07be68e93f703dd14168358e1089fb0e1c1ea43e5872a0f5603b85570ee50e0e6bd835198020a1461742b792620de2156ca3714ee146c53a4247848e3f7212fc5331dea3b5c62642479cea0dc47f14215833614cc0558ef51cea3de47ee8fe517763f8a00ec01d15e9078e7048af4830f50ac66881cf1109000605c800082a32bc45758a3715e6097c57e413d828a42f2095c13d04f5016616582c10dfe0abc02c409b9a4a04aa03ad4af0ee2350c748405d958e2c445718b19162a28ec0a88b1280b7387417382cb05820a6c35786a900b30a9c02c401d985e31ac6378c6d003a316a02cc141239101460d880510041003635782f28003066c0068001087614ca000c00d000202dc0cd805b0002003402c854b29fe4a9c04d81a12362192c2d6898880b3003400080b70336016402dc10500b6192c32e805d05aa0ada02ecff9043a3db44ba820700ea1fec29a405b833614ca02cc00d000206cc05b809b0342066ca38812121c634f48d880f301ee423c32b864b0cba157402c92af075600dc44780790f5a100c4da8851193901660cd8d3d0736016410a885f27c24f2a006c001016e026c0d0819b001a46d41cf843b074a032402d92a70e6645f42c188eb09da078c02e87af079251c43be8c4d030e18ba0f1c2150576470202dc001001a0e941cf80c9094a10ec04d91b5016e068402d911710a2078c8f48ff9018e25d403a8d070556051a0f1c19b189a06847fc8ef5018e25d41ea80750a9e332202dc001001a0e941cf80c9094a026c8da80b70342066ca38812121c634f40788247042a016c8128ccb08a250940f194eb154d078e35981e2848f026c0d0812101e234f4a388001001a0e941cf80c9094a10ec8da819b043a081c664805929d621446268ef515a63aba02cc2cb0d660ab4160400d800202dc7fc800d00b201764c6897480b30034000809b0336091c10a91c100b20aec2c14059834251c48128215284a066c8d8805d12720162123c09b03420004a3890e3001a066c2a5895b016e091c475803701a60ad2123c001043a081c04d81a1024203dca389025001a066c2a58ff903660e6c99791b10a2225bc2bd82ca801b00347fc8001016e091c1a8897500ea153c7d0876686a33fe400681a1048e179400081b30136066ca388121204a50941a8839b29d600dc447807910a22ab451c8b09160e482c4c78b0c86a3000481286530c8e10e47fc819b265e0d4410a8fc310be4f3c9f0886486a33fe40d9821d040e1d9c2888553069b003c16542479ff2000405b8247020a25d44c882b7834208544c54247801a026c4b588b108723fe400080b7085206840cd947121c6091c1d582b7042a1c1ca9b8e1f07290ade81282b6848f0684a389025284a04840788ff70c560e6c997834d042a091c561938d0ee23a446ff90c8869b0684a38902513ad0bf67bf868b1d5900367fc8001016e026c0d091b112ea003410a8990801b3fe400642f5986e500c642400d820a262a000c19b001a10ec299800d013600041d2843b0336428c17a8b5915562d74523847b06450bd66db8af115ea28dc57e847b010a159473f4027836e) (ReplayFast.packedGroup 6 0xee01d84e303a2057a4a8c5310a810d4e2c183af076a0d4c4bd494d86e6481a4a3c04520792516aa78f58927b05f40ba815c92730b0416482d51311025e2ea809680972164818804b1e1524c638582171ab5244e79c839481fb03f4139490d846a088247cc8f91d7e3e5a47cc8f91f1a0f847bf48f9a0020f747be48f38e0619a2477c70924e122e636586d30db60bba44bc0010449224e59582268cbb23cc6f88b8c8a57139ca31865d0a5521c600094e8897f0f1cab24141833205044a6449f944642b450142d7853215720a0c14101d2039c08188f1013e38720a0c0e901ce21c409c82d7033200043dc888f002222e43128141292a18748c5849f0cd9050616b813911721e540cc887101ce03a444782b900021ee445f80110c4a224c15e889711de560c25f814091df33cc9a085d70bb6127c33448b990e2005244bc66b216642bc679489383320b5c09c887101ce03a4447807111f20052447c7b90dba225a32ec65d0c9634c2438c13905ae0ae443880e701d228544ba488daa32446a443c1cf1dc121ee6b18f1490e304e44d641cb85320004a4a90e510e601145db81cb0bae21be033824490cb05ec0bf898a84bf1b4c36583a704bd214e8598f311f5d20360ba81830249077e00c800903be241a402c3bd065d01ee03d8d0304f11fee0228341806640f205ec249017a0d02394c0b928bd1b9630e8ee48cf7045433544f381722a82263c07712b10d46311858c866f0a6c92f907b27290c0e02694a285ef52c45b442ef8a6a1d9c8ff872885b74de49b293fe842b0d4417b409b80ce0482010c977087604ac33d83a312ee026ca75819b073a3f3c3fd82ef094e0574605802115da00dc10a811f10de50ac4f0402181360bbc33d819b0f7225dc25388c3073a0e8c0ae907f0ff604dc0be86a70b2e1bfc16d88231f9e085410983a7008a008453d8c08842b1ee43fd86ff107e214a04dc67b0b2e0bbc4bb84a70dfe0af404d8dcb02b9026e3fd8215013619ec16d8f6b0dae214c37f86b312ee129c177839d100a066c1d18fcf0f72169434a85c309e6251c84b829b180a26a48018bcf295e4e3479183031eea203210ac67b073a0e8c4bb83010ff60b6c7b586d710a61bfc35984a705de1a14402868103363f3c19b821f28560a6c21b86e515ee001410a84c7178211845e2433796662d645ad8b61066e3ad47a14313861e0c4425c83128cf719ec1cf831a8cf719ec3b94215924a3ad410a485385de25dc25387fc907f130c25d91ff128d204e246848b19412016499815c8ffb35440ae47fb8b7e0afc1a98773074a15e23fbc88304451dce00083ae86a70e7c1ce835305de1bfc4bb82bf0d521dcc0bf898d04461f463d690310b42261442c4773894e05723b8cb3913e62e545f18be710e22eba1a9c2ef12ee129c2a48375200a0572177c77306a60dd42a4900512ee129c2df800105de23ac3e887191bb615ae04b818a86a71dcc2a6800106a515361b99116881f038c1cb92fc86a71dcc4bb84a70dfe05642b58771057e16d41c3854d1d620d4c0c59013081e51823b8c7730dfe25dc3b890131bda51822b5c0390ad606dc08b811504691dc60ac87730dfe25dc3b88f6b157647fc1a987d1871225d21a9c78106a51dc629a87710f0251723b8c4a7072e0e243b88f9e8f771a0435947738ee60afc35e47b58b6e3b54883477392ee10ec3b9911710a20afc000886f15ed0196032925e8ee70e941d1831a8cf70afc33d4771801223a23b2d2a11026542239fce2702b91cb60c18ce88e1f0004550870e8e3b278c5b5470f800216fc25c80150e1e160c1ba841f07661af40d182210f5a4ae4a2f80f700620492387c0010b7e15ec1da8d370b951af600085ca8d73063403f91008cc33c7c7738f588cb3432c17f464185ce005231dcfa307ae31aa312c101107d17867558ed11d9e19ac96c45a9a0b249e491945a3a46e52422cfc00108760ed20fbc07f03ed166e2db8d2887571684111424d849a0eaa2aec001044d140637a91491a8911962a48f8082c713ec0b14457a46e3b62200d33710f50e0e1c18fe6875b45348b582c887070e0c9d28fb2815f1cb4057438386da0dac73d437fa196433c06881248653284403f8a76849b066c1d64237849a08da177c5bf0ad5019e005801300cd0b9602080a881b305f406c42b5831a0b9212fc2670389091e6368c2f18b6214c504421b95f22bd42328a36842b38f41b38f428343117c5f14151971e32c42b18cae81334534a3187b4812f103c4da40019ff2000200ec8870249000605c8151002a00040cd801d0e7e054404b81a10216312a04bc001012e0264443918e82a30074000819b0a66198c2b380b712ea311a0a0d12111a619447e1412b857e087200ec0b9003900866f9821c803b008400e80b7002a00040d0810b82060542010c001003a03a40d080b711d100760008c4b0002007401040538972009a00ec01d087610e421480010342066c13e8299052e196c9d6895102ba0b0c0be81371102014c60683772922505491b8d5d070639944924053843a198432783ab1f3e51544cb8a44803b068400e8123024e0b9c8ac401d80020074010d0e3188d007608584290002068405b82e7043a23c40c58913053604d40108781087a007497c86ad0d4e05049ca401d85ce0a6c313819b04fa00043c08e610736)) (q (ReplayFast.packedGroup 6 0x3fe44ae404d9ff201321e8cff907a1022e7fc808a8a0f3fe428348819ff223123b3cff90ecd21167fc88fa8a8b3fe42a248439ff223a22b6cff90ad907767fc81dc90473fe4473481b9ff2220240bcff910891f267fc88428f8f3fe441147bd9ff2205a3ddcff90f791e7e7fc879e8f2b3fe43e347559ff21e5239acff90ea91c6e7fc87c88dcb3fe439a46dd9ff21b72021cff900851b5e7fc86d68c9b3fe432645a79ff2169a2a0cff90a81031e7fc80c68a6b3fe429a418b9ff2062a2b5c20527b514167fc89b6855b3fe45858f0084eb28245ae807f14d906c66df81b084e73fe42b5415f868a1eb204dc1a9121600841d2809b05ce14141cb83a30e1a10dc1398220807b3bcc01e815e84e741ac08a80db057610a429987b904e609d45ae8b5f16662d945ad881b16cd09ce20d827284eb3fe4a128203041636dc49c86a919ca2df2139ca3715e62b7c4ea818d012604bc38d80b084370fd44cc409b8436026c38681a9074a0e8c01083970a0a0b9c47e87bb04ea4e34a5781e304e60ab213ac21b013623f428283a31f8a3b5c5e0427381be529474f421b81361c340d483a507460e5c28282e711fa1eec372809b0e1a06a41bb86b30ec20e941d18021072e141417388fd0f760aec13981530436080c91b9039284909ce66588988437086c20d8e3881373fe438681a9074a0e8c48583970a0a0b9c47e87bb0f721ac4353809b252e13c48df91ff11da22e4177800908ae082ca1282751eaa2aaa04dc6a70d62026c38681a9074a0e8c010890b072e141417388fd0f760aec8ff8273001207b401b843706f2430451c90f3128a219477990cd03c5251652389b1128928e63638a3884e7141404d870d03520e941d1890b072e0b9c47e87bb077a47fc35882bb004206a421b90c104e651c409090e32a8a40aca12821b0cbe3c7a139c109207240f40f6804504e628e651c88d113623c8251cc1871ea9026e38681a9074a0e8c01083970a0a0b9c47e87bb0f72002c00c80131472299435391bf06f247fc1ad88a501a2026a09fc01923fe181409f835a94cb1c340d483a5074600841cb850505ce23f43dd8a3900321acc91b86e502a733440a98fc49133054c44c4a398032002c15d87b906ea15d42bd86a91b56267c7fc801300ce2df4a12865f15862b4420d8adf045639223ddcff905761ee450a87bb0aea15ec3548a39169608345ee88fa94733fe4422823f04162c123ddc2bb14724e2c97c87ba94733fe45a58067123528567fc8b5300322b6247ec505074614ca44cc9ed179229345d68ea9172516f62de8b648dcb2ccc4d8938c8b7b01fc53a456796ba2d7c6be8b608a0b06a421d890a8397002481341798062407201cc17914623fe401c861d039505e67fc80390c3a05e40e5c6b1131216b437241799ff21c1c7d594ff0b7a23f201cd49500721c1c0bc81cb0f560e9c2b3820b2312141443941cb83461c1c07a949521ca177c15982090395159e7fc81a30e0e525414b87ab074e082c8c48567030905e67fc803903461c1c07a949521ca0a5c1538bd103160e9c3ad403981ea525487282970c3a00040bc8141047a2f441658b81244200e487586e480731ee42fe889900720eca0bccff901ea439414b800105860b0437d8199147205f40bc86d5142a2114033947082f31bec0bc86b294733fe437d876b05664eda0e5c1a321ca4c640e546e5852e1b9447e8a31859605041614a159ff233ac5704a03870a2b6a4f1c24d0aee0e524f0c0330e51275e7fc800102361ef2001c36d0296000a4cdcff916ad26661f98e9e932f1c3c2c0498f800225ea4c6c39b0732088a4c2cff90406332c10e82e905d6217c0c2471d80020882314c6290e3a291a4c0c7550cd925de28d8b008f0b0de41cc92fc83a307443c283f707be3f6a1f8c9a507e211a41fa8fe88b0315242df83750b01206603383ce84cb099462442d5a79e0b52374cd410ac61ba440c41539c9e1f040a981f127d925d64288c4c8d6b0b9c7cc42d985b2189c36b40758d6a01d24b7cf6b1531258e009800b207924be03988bf06ad2196aa08cd086cb21941b283691cf9219673683711f9915de2da83b482ff05fc2bb45318db614c242fc17d10c90a7e053829e8db3068c5eb42b38db20aca0bbc17302ed1d8637f904e8eb70124a8f472d8db61cb23a6c54b223d00e63dc81b700721bf472c46e7a77a377a0d8c1b11b39111e2238cc88dbf545466745b98d5a2c7a16ac2d510bd15de0b8892e8a631b7c64b42b38bbe0aca264c4c90aed05de0c1817686431d34190400f801e52421ffcb2706f107ee5e689ed149a2ccc3738bc483ef0ffc0fb8e9f07be3d3a0fbc3dd07ee3a520f9c70f0e65076e00083b4829b015409440ad800202b460a814d0b062d6450382e70b72085c5cc91c10122076c5788b590ab23bf40f98ef10eb6073c3b181fa815b2bc40a6858316b2281c2ac82b914d225ec0c681f70ec20b9c2dc82170e5e38bc71d8b9903a602b20a6ca070d620afc15d8a6912f63054097818d177a2d642ac81f70ec238fc3a082e7029a093c71744238af614c4311432f88461084285832e91870664461495792ae1bc43798c3492af321c37c8c3892a7337461f4739973a326c64f8b6b228e307a242c9ed00fe29320e8c7851c8d03865e582891751000e01583070f4a1ce4242800301c1) (ReplayFast.packedGroup 6 0x531c3db87d7086618ac31892b51b2d08de034904704e635d46828d8b1a4208dc6d8429d89ce16dc9598ed52776254211bc87506da0fcc3ce8711046e367c18f8cef0226045431a423786a60fcc43a879d0f860efc6d48695005a030c3878dad046e36cc2db945881874a7420584c51df6112c2c24069a08e09cc6ba848b091201a40618d8b07f236c443a836d096108de24684890901030e6ba8273208e01a406184dd07c213bc06184dd00d20f8411b87b7298e0d9c6c9423780d2030c26e83e10fce364c037c48b09120d9ca6240698186123c2458d011a0a0d0c1ae90350f3a1db43d3806f067a0cec67d80690a6e07b414e82a5046e33f21a1c3f9005e13745cb85bf0fce0fe42c1869506be343a061c48d091216041a18d011a0a344427385b70186166c76a87332776151ca898cfb0a8218ac0378d0b126e1eda061c35d206a343c3ce87a30f4e1f9c037835f19f61a5406143438b02122c24483431b1636cc326835d206a36c4258c4b10f451936959869506a636c22c0c3f909df0fdc6c943438686139439c434380da122c2448d9706860d74a6394d91b2512c60a594d6868716dc273848f09164acc2cd93bb0d2a14dc2a39513068618ac32687b71afe209c12784b087c30fe439c42738a9235d41ba859b0b0213bc2df85830d2a09cc6888d971b9e0d4e245848910ea0db41f987e484e70dd46ba89970b0213bc8f984bd1a9209cc1a983f307c236f21a9ccf7005a1b848768da084e733dc1ba85bf0b061a542458489005a09cc3708da310ea0db43f2427386ea16fc2a4868d21be11241a99553017609ca39cc363298e1ec49854635891a1224272802d06161e743d187a70fae531c6c18dad0c6a10ca370d33d0bf3412c95d44818bf24cf21afc48b09120d7c240468d87e60fe4695431f891e123418f436186c25322263c073098d0ace36982b304ed164615290f287430e8400081ef2a590e862c8827d07422c2c43d836b0cc10e8613e83a10572130c0f38187166a0a041478b432a1e2dca261c00120710b560f482d51046130c26580f51aed0e861d08aec8b230004a6692ab09aa06640f784bb0082010c80289e289af169c4cd860283df066400087810b2207bc370868d073a135c9038311061e4cb4090800909760d643d6927c89af164400081990f0223bc21b84a50dc2135c010843b0e7e180c3be868d073a160c0f7815d057204dc39c878b081e0d646e5951302a62d7239cc5830f5a214439c473f8d1a0004460468d804216440cc815d02721d5c2c888ef0332057437087810e7e000421b84a509ae10ec01090e3240e00041d786030efa564c62644d79036135c1c783af0b2e1a32370c59127591a363709397079507be4778437033207bc0be838d148507be2c8819902ba23bc2528437004204e409d81ef065642743de41ef873a16440bd819911de129421b8021027204ec532804702421e0400383111036280c21d860326de07ba2c8c15911de2d1c07480e7086e1e043dc8b81125e1644498868d08a516460cc88ef086e24bc07480e7168e00043dc88bf0f02445c082843b075e12942c888cd172524be00087b90f0223bc21b80e701d22d1c5c0892f08a224c445f911708760ebc5c9c5bf171b214457b493181ce03a400087b911de2d1c45f8781222e045c08a802103320ae41d78235009a24c25c0d0cf1bd2132c4974b7d832651ca5bbcb8b153a4e345749438937f50cc74f40a1937e115a00ec1990f72060c02080a1003923be00088ef28c9290e045832c91a7290c43d46458c8a234c27486510ba6539429a401f81ee108400f839496db10a4a014b578a6a1a144c34b53809a23a25a5c563227d266e2ab86fd13352cfe35385348827129c2094b2b8416088a587cb0f03a23b1c74f4b27a71a2f02591ce1b03e23a22220cf191e36110478f4b1f9c7e052c7ae4b199e92052c74a4485890a27b45da8bc92a3a2efa588c12f0541287e50f86b2961f07447238e9f07ba3b121d2c09b074a5212586cb0d023e512c330887b06da2c265848e2e961b0d7408f8b0d240e21ee43d8f2e961b047c521ca4316120dbc585cf5f039e3baa584ce3b039e38a2211cff9084509967fc826493033fe44c041079ff2041a04bcff9012d223e7fc888e8a573fe429549519ff22542392cff90e492c167fc8e44898f3fe426348ff9ff223fa570cff91c650bbe7fc82ee86a33fe41a848539ff2214a107cff9041d0c0e7fc83028fa33fe43e844579ff2115a56dcff917ed16367fc858c82173fe40854ad99ff23892158cff905610b467fc82d0957b3fe47374abb9ff2383a55acff91ad92ace7fc8bb894af3fe452b4aad9ff238da296cff90a5920d67fc8834954f3fe465444479ff2111a54fcff915c12a667fc8aba89af3fe426b45b99ff216e2466cff9119905de7fc8176830b3fe40c24a659ff23d1251ccff9202926de7fc8cc88ed73fe43b549b59ff2423a3aecff90eb926867fc8f9e93333fe45a545519ff215424cacff91e0d262e7fc89b493133fe44ca49879ff23f521aacff906a925867fc8fae92bb3fe468448f79ff223da4accff91311188e7fc8622928b3fe44c549399ff236e2209cff9082521f67fc887c91fb3fe465a48fb9ff22562476cff9134123a67fc8b7c8cab3fe432a48e79ff2261a462cff9189122e67fc89609133))) (q (q (ReplayFast.packedGroup 6 0x531c3d3879d064a0cac13981651a5a137c4254165807e4ac4358816484e70264195803f07ea0f8c6de82731b9e0c7421b946884e70d8c139431d8baa129427492b10cae453434287af0f9210342e042df864a0cac67b8dc51a4e0fd403742738656137caaa416b864a0cac19d8d20813302641f04165864a0cac67b8d211a5e138c4254099863a122404c816b02ca29ca0b5c19b091228320b2ccf704e612240408c9902ca037c5e94165891233dc0408273063a02640cd839b05be32642468ca30b2a0c94195803f0bca1b040b581650d7634ac9d083e7195a17146938685081a14d216fccf701020c94195848919320b7c69583db1a450b7e1958cf702960b7a1cdc48f09122a34649808114390b7e1f18dbc84e70264247839909120c745468cf70336287403f8b7481330c741958301007e0fa4232827322da0d141cd83790f7213b44ca80992436113c0be8dab0baa222c1ca82df0902105c96b8cbd0e0e0b1a240c6c102d612342448c271456336c14f920f173d0b7e27686ab0aea141c16f44658912314c01f836308ca0dba1f4c00106560c0401f848d09120fa424083b3068a0de42768b83132a113c2ea86b1247615fc30d87070a89120618e8cf709121f2c5b843e9863a0cac1808cf70d8a123c2448b7517122d543e589e516e20d141bc855929050d861928cf71a5e052c6e8431d807e0fa41b08399063a12049289316890300fc18e83610d6215641f483990bca1b14360848b0d76122466f8ce10d36212440e8d4117090c761f4836106560c042458489063a0de21b0c48906c20dbc629436186c200fa209c5c50a690fa6244848f0916330419293ac86770fbc6d6432587d20d8c192803f08260fa4195830107960de2192c33b0649104e19d832507d2104c1958301007e1d2422783790ba634e2209c3e1067700fc247848b091a069419d8413252232ecaa584370901104e01f81a508261754867843709a51206485860288270fa419d80db03de1d2422784810da610dc858433b86760e5c0f783e9007e104c26e843723d21d2425844dd834a00fc269c90b086512c606d803f0bca1b040b581650d76123464a8a7f27423292209c3e906c50cee1cb81ef034a000467b803f25220cec21b90b10d9612aa1b1c32b19ee0d8c1b68db087d30cf41b783e908260e141cb848d2506313a240c03f0bca1b04247816b02ca1aec2468cb315164e8465f441387d200fc247848d0896104c9418c5c889707bc8354433a442180a209d22110090fa624483e9091e31821f6d4b324bd0fa619e836f09120f841a28c5287c3122c2448c7c87bf13b435585bb0af90dbe1958cf706de0db46e843cb8baa4b52036cd2f1ba201b46da43c19eda4c5a1dfc37506110e7e9df876725ad0d7e1ba83850e3225cc209824c86a70f7c1e043438d4e195219dc48b091a2a5c409808114510cae1958cf7091e122c2468489067631cc63a8c5d072e0e7c6278a0b010229bc0cfc13b033e057219dc32b06a6346c67b803f091e122c246848906be364c0a5834314d629cc538889114d20e7c1ce836706e2362c6cc834f09da4ab4355868506750d7e1a98cf7007e123c24584891b260d7c1df8c7d18c2259ca77813b070a0c9c6c588a906ce0de462943bf86a6364c1958cf7091e122c0cf815d0276317c1cb838518a20d9c6c5435f86a6364c1958cf7007e123c245835f0042067c0ae817d0276317c1cb839d18a21b7c1b88d9886bf0cac2458489275a31f21a9c32b007e123c245848d091213c41af8353077e31f46308c7512ce53bc09d88a7111605741938f70877f0d7c0cf815d027600fc278848f0916317c1cb830e86a70dcc1a943618b7e1ac42c1435f99ee0d4c68a8343029635921a9d4eb007d0d0e247848914d60e5c539432b8656352219ec5bf06ea119401f433b876a0ebc01083870c4629ba195d311007d0c262a486b12a4908de26f8308846717e4891403f807e33da034c3610f624df201fc03f00d208dc061c36f00fb123c2448c4d18d60e5c62d406980fa0cac03483731aa901a603e8d551aca00fc11b80691aea122434b837101861f9c40782331a76038c64f876119310cae03e8d8b007e08dc0348d75091e364c34b837129961f9c40782331af20cac2078761193e0d1465c432b89125384a6e8345193101f601f8d75046e0da4247807d0f6e1f9ca658d64864b1224629431f891e12349bf431d868a31f2139c48f0912318201fcd651aea0fcc1ee83f704e600fc6ac427387d2357a01fc23706e235d434b803f04e6345498784bd253a353a139c069091a12246c48d1b01aa102c1bc901919461d84652403f8d2e13846a4803f0a9a345201fcd15091e1234954930f097612f486f916b1aaa35ac03e902109f21ecc0f887a91a760c9441e803f1a6901b6036848f09160d9ca61806e846f01a46b840f9870a316a06ac40b070a0cb454180d5094e022a061c371299501a6823833b063e35d413982371a0201a468d8d9306ce531c3db87b30e2a1ea40618d8d07ba0efa061c0c31b1203e427392bb1b2d03e60618d89091e123495d831d1b2e13d481140c3819a4a7420580c3098a132c25e84d306560f2c1c580f91132129421e433b846e35d4272884b19ed0c7e11b90471aea0c7c272833b0e7233da19dc3ed29b50c7e24684891a0236446c9836707d2) (ReplayFast.packedGroup 6 0x2a405b86ad0f5601cc2eb85fd036a21a4441821d27964e9a05bc0a90bfa1a9c35885d70486002c80d92a30d5a004c03990591652555c2c682bb054a16a43a7815b0002469405b83c70176249c6e6897f14120b4c53640bb948e2d145bc8b3916a22dec13f8704816f00641c18ef9016e39ac1bc80c2816f000432a80ba815301cc35686b10bae06d405492a3048616a415e82bb003202dc302883f09e20e0c06b822306f244c473580fb15c102de2eb86050152175c12180190b524164594874f00e61ab435884bb09e20f1c8d28c79084244c41bc8974815301cc2eb93590d5a1ac405480b702d6098c92283cd205600541198179027e469463c413f879a12ec06b8a4716ba2ccc06f856681af3be415292ef223e0ba43b540bb80ce049a05bc0a900021ac419682330bae4d641e6902b016e0aec0dc40b78bae091400c8e6b06f2214460a8a07189e29a45de8c510e763132054c0010c4e05ac039922b205e41ec2eb80d7079e45ac1c886a70d5a52cc28393d72716243c449407380021ac419680a90bae4d6435681b5027e01cc1bc800900164be40d7938b007202dc05d816b0c4e09b4860902b063a40c44c64037968e23ec01b41b98b6a089a09fc0a90bae4d6409f82bb2716068c14992fb0016275ca38413f815200e4358832d0466175c9ac86ad25de0b0405b80bb02d6189c1368cf5044e08d447d9533171902ee36d85b51656463205bcabb03ba16d475840a98bae090c05480bb016e2662061ca47169e2dbc59a8b6b0186125a054c5d70d62090c00592a300e604fc15d86a701521d9c0dc40a98bae090c0098019015216d448f84a7076106e635686a702d62b840dc92830499088e49f8a47169e2dbc59a849716d506e62088a38827f175c121801925460aec15285a90d5a1a9c0da81b9027e0e743e882228373175c121801925460aec15285a9065a06d421486ad0d4e04fc42881b9047616541d5423b88521ab4353816b0ece2b84143841128561eb470e413f86b21e2c25d82ee80e70cb42eb8379063e12ec03992a3048616a415d801904ba0d6a039c31f0bfa0cb41bc85d726b201cc8b88397070a477c34f4073863e12ec19683790bae4d64356813f054a08ec1978abb02d6111c137826d2056241c1ad80730316046c486432f865a0de4197813f8d5a175c1228e0b027d0cbe18f85d726b216d411d93e10766027c2538918863f0cb41bc86ad0d4e175c0da832f063e49143d5888310d20ecc253860d14290cbe19683790bae1ab435381b5048616a400c8e6b05dd0cb62eb832d065e0912196c32d065f002c8df432d857613c42eb81b5065a1fdc19685d704860aec15284f126b21ab435381b50f5605ac5ee864304da340c81583732a661e1c111432d8bae090c27886ad0d4e06d443487ab107e2f72195c4e90e6a14ba192c3a720e104fe00c835b1f7212ec09f431f91160d1c5ee431d907e0d6a054c20d01523ac2184c20503cd08ce15e92fb0bae09140058013036a230a054c5950151056e35885fb0bfa08cc0ad42738f7221a20adc2730d4e17f40b5865502b6125216fd01f001643020adc15b02b2039c074888f0f72227cab081030315022e045833284e71a9c2fd85fd0ece08ce095801b83f2006c441421b840e4f3a081c1030202041400a403b80761d120b7c03b02dd084601d882e839b00ec3ff416b8d5a2cfa06ace6901aa00e40e68aa904fe2a9207cc2110309013602681c881ab2a8c5988e69050a00e459740c3969e09fc5a140c188d226941f8821b1d9902664b5896080fb0be46a590ad1876280491a88d90fda05a4901406f991228345398c3516c61bb44638169105501b60348c8914e611f463540699eca37ac638403f865e0cb201dccf706560c9401d8d2b06da01bc03e403b80de0cac67b80c300de01a4195848f00da030401d8dcf046603e46d1403b813200ec01f806906ea15241ef927100de0cac67b836d029629f2060c06f19ee0cac016848b09120dbc6e88dd706c21e8411b406d807601bc034832b007e122c24483bf06de37446e4836100d900ee037806919ee0cac01f848b091235941b682730076052c24187e30fce1f0c3d18353109e030406a837506be0c246d240d580d2369c06a8dc0807701a4192832b007e347ca9d835f02d634646978ce700762c0c696427399ee0cac1b68069064a00fc13982df1a5a0efc697884f063a1e7216fccf706560db4016848b0912052c24187e70f460c120b5c099094a01a401f8385008e507c896843511da1f1ca6f86850bfd01be034832b02d60fd40378dc507c636f416f8da3063e373c139833d06dd0c7e195816b07ea01bc6e283e31b7a35bc01f416b80de0c941958cf71a56349c1b683db1a460b7c68f827302d634b218ec711063e43dc68c42df81aa01a2139c32b09be33dc01685f9060d05ae01f832500de349c0b2c5b9256101be1928165065501a6192832b00d201bc0b2c3ef07ce34aa037ccf706c601bca6387a70f3a21fc195406f80d210a41b18325065633dc24584891b6234840b5814b00db120c3f387a30f3501a61b1832519ee0cac01f848b091201a46d88d211b5a052c1fa84830fce1e8c060884f1b6654046da406986c60c9467b832b005a00fca6387b70fce0b7c0b2806900da54041958cf70e72137c1928dcf00de34b20b2ccf706c6)) (q (ReplayFast.packedGroup 6 0x3c741f78e8c878343cc310931886df269c6208c3e86db092c716433f8df61a9c185c5fd092109de3698bd1153e09da10dd3db154d031606280b90e0e0faa062d2210b8602e41d980c506561a9c32240c58b8602e40628299044d0316179821b0b8602e41d983b5018a3db403387b9101a124cac186cd0cd212e427387ab126a55ac1ca8335068a125400786991baa27cc5f28be717c6294c5f4818d0dea5562179c0b905e3019c157c031207a2c14075421b8172170c062840300ce4a4c060811311561962062c5c3080602e403392930852045432b843b0cc604240d583b304361684a1682430efa462c94980b90a262e6c1788b8b018a276458a91e1162d086e05c80670b86100c0d58657022a4a4c21d856d05e61a4434381410efa1a6421c94ed0766198c2148513055e0e24053821b05e2525449a8dd4855f0abc47d42f38ada02e421c94ed0b8610ec1d980670806167c32b8f6d20720914872913705e61a4ca8180a720621cdc2d142f185e22e6a179c0b929da057c11042f193e62f948f08be682cf059c0168e3b1c2a38a2014c0291bee009471841ad890e38ba015c2f315ae10ec7fb8d6701ca481c1b98315097a4a5c178929312d610e49c284c1097606b425c800f00561a6408d93e906761ff41b7402b9c7200ac74c42f39ace03947fb929305e210a46b380e501f63fda178cff701720bcc178894285e70bcc6b380e51fee4a4c011830b0f72019c45f89e1067e25341ca433fa52e18fa185c0b91fed0bce08f8ff685e33fdc6b380e5240e3fdc6b380e5252606b40cd8023023240f402094cd00c20a6408f827d06e60e8c80d84bd09e2262c79f8b0f20a6113c31d41ad9ace0394011900881cb38c40158e8e819b3bcc6688927030e13e490640b78b2e164c2ca8bfb27b902ae2239334810f165c2ca939680d738bc778806b285603941ba8f190a863c7c2df8087257e3c541b680ab1e360f2c79288750f3a1e9c19f837b0f46209c1f984e5035a0bc406684c50b8e3bec2ec86950d5e1fe42f8862b05e6441c76e84fb1e4102ae1b6802d07b6240c3d3879d061602dc26f80ab1e4903361b680cd07963c941e78875087e5082072cf1f285616fc04392bf1e2a160c3588f2507e650ac78f8e2f257e3c541b68c4c810f021c823942a810f50ac2df83e9010d02ae1e08f20810f3c547178f1f06da3bc40358929090e3a34a158f25016e03943ce87a51e021e9c3938087015616fc1f883751e324adc21f91df08810fc62c1831b14d10fa698b84cb25a90f9e376884d2b1d0f8e5608add0bde2b521f0c9891c220c941ea839912650f7e1b9824c87a744ac33543d18b7e234a061c04701850d261d983b506920e5205ac0f7016a10921dfc5d700e6181a1d8c50326b50eae07a8b28873729a47598a468723452c17c8a66870b41ac7b442fd85fa1a2c54d415f8766057c1da41679e563ca47938f0302ce3b7a1b7c3632856093c3e0436396463a7201fc38d007d0d860a58a6886bf0d947f643538a6a0aa440b4317aad22c9423c8b14862745f41898317000a3d32189c40b06250c5ea75800511c60dec18784b90622001c198840b1e9e002425d84d9222e156471a83171e7a0da40fb8b191e9229a434b9021193e3bdc15e81ec867b01e468380e28677197447a8b7a86671d740e4432f918a04ec52b41ab8872432a062c77d018a3a1c76f8eed0fbe3b6a062c0c51e0652bc12b8ba4818b031474f8f4f1e26173c12b824910ad03160d58e8b1d2a54bc12b824b0c5603120d5c4e5005e093c3ef8f092a5e18ac75b4163a52e3c947468f1f12520fdc18a84bd02c602e453693ad1031058e94b832f0172398c9498f25240e0dcc78d8f1f1e423b7478c81ab02c50cbea258f22865b0a945c5431fa53e194c32385bf12b90c7648d92a904690bbe71593d916a50b4e324816b0bf617f444142a3838a2314abd86ce805300b40148dd8852737d49998de683eb085ca9b41df82e256a20d9c3cd26f2416202ec2870b7e000411082070406172c2a5895b0e9a354486a82e905d6062c02e8583119e0dd40d981df057245ac22b841507a223eca1280370f3e1df46ab8ab1162e28ec58d88cb162506ce2df854b12b600042e5828700ba35443a682e91b560024164884302b901762a58d510e9a0ba40c58001057636ac00481090442081c85e86a908aa0bac4ac841507a20afc86a820303b21564421877d00ba139c2bd94250c522c4c57181f51561017615f80010442080c2a581b30e66227c04d852d284a0172143c5bf0002172c2a5870f002a15fc15d90391b55098e37f91a483a3068c13f81250306097475090d7098a262c28684b9226e085c02a81b701a6016c1de81d107a6098c7638b7683a312e4262805b077a2a745e585e10c2207445d28be7158e0a243a9427f808a3da2137c2b90991098e214825d251a435c2628209226e068c75082e70346262c214825d07a6034c4df8b7684bb068c07a932a84771fac3f887830b0e49fc15140b580021ee407b9075216204940239039016908ce4c5863884472ccc5e68563179102be057939a84231e64108421b872a1eb482441b98cce25ac30e86ce836b16d429a413f8da6186c2c640fba52e19aa06bcecb0d65030e02083948177069448c40b789ca50d200cc21b102e006418489988153417c11040738d4e) (q (ReplayFast.packedGroup 6 0x314584426599aa31b4214843902be331c18c8408815348840a4829903461c1c15d834704ca0ecc2d08a990a7e168421c8039018a15b405483e321c640c4835911b039102a64da830301510d1e910833f853200543dc80c510da0f8496a9297067e0ed41d9834706f1134e91084d318d5135e282927889a731b41fb8b5c89a3022c86844cfa2d645e416044ab822e098a24ac00115410ebe023858c853b166c267829c84cb0994a0e85ad0c322562132c6fb044209942a585750a8a152430d829f075d09963dc82210df6099433388dd0b3e19aa132c6a504c90c6e18d808b0b7e056c0cc85c320a63cfc214853f04fa0afc34286fb0b6a00840ae817d11ee07dc6bd449385ce014a03ec08b189501e60d28437250101c60388079072901be036806f1c3201f442a8a62809b082448c804c8917261477c447fa572429447e4479834639c223bc7070925104e1da85770825021e043884488cb022c24a443588ee10d221fc6170bc510662188c70810f08fc0438abc87e3022ca7a43e38aa6276a1f0c29900720884383866b12d6199c363956b0766417c0539031055623ea1eec0c50cf50e6e02c928c813f170c04f436f944628844e440eb8196022c07543618cf2134218ec39b087e119218bc5930daa1bf403980d6861741ec6d7426f9716122c20c4227950e0dbc4a94151971e0542029c1a90e1a12ac0d4821700a604240cd8017073a40e4172894504de0e8c1134289924a0d8c1fa8ef284df014c0cd81a9042e1c3469b839d0b860e8c2da85bf240e045481c806705ca07bc08788fb04de4a348c4804500b2131428683e127160a9c97c88510efa29a45cd8c91193e2dac3718c1e84df19841e881cf06c22c22125d28d091e0162029c1ef00a5089e5558af10437056449241778eba0c92029c3a3042e086c02981770469014e02992af2849086e0d482170c8205dc11a821b10e610ec57f8ac3146e2b441418e8d01be2bd210dc19b05a20e7410d41778352085c386846910e603d48358e1104ee0c920acc15902ce0afc0ac81670042092c58a845b1626008458a800113b2404c09d868515de1be4113821d15621bf42cb80830a6a05dc8cc808d0332062a125c15902ce11b40108afa82cf2c0423c8af482b328dc23d8af4821753ac8be8760817742942d980ba82070e6455740e9911215b2073c0451125038623f8d4c819b0b0418582ca815715cc6f0881f1c2d027e06285328117039c0748103011623c404f82b90439022e1f8810b0206039c0748199000205640c5809f058609bc110808b0f764c4411a408b81161384081819901ce03a40ac818b013e208c272892507e20b0c0008221090e042c13784e3245a07bc04a80ab1796033414480e1175611bc5d240cd8eea403456740ab80023ae43dd831c812b0db43e0824b1021022e1f882c309c2040c0cc80e701d205640c5809f10461394243810b04de138c0458603015602543e08aff05022ba49cf8c1081571b6c36984e10206066407380e902b2062c04f882309ca24941f882c305d6042c0f793e909a602ac0ab409585060a3c1f187c081171b6c36984e10206066407380e902b2062c04f882309ca24941f882c305d600041108487021609bc271922d0f7222fc0f7862b0d46022c41a933527d23bdc04a864709ae46fc066818721b60c5c0b3409586da1f0412583dd0b923bbc04a8f10819b18ac36d86d309ae46fc0c38317019913960738103021603a40cc81590316027c1f882c304de000411087bb155608d4954942489c748c48c643f18206039c0748199057e087404f83f082170b9c07380e9043a027c085426f82b206646f2826f1569138607380e9020606640ac818b013e0f0600092f484f30f0413c44d381ce03a40f7819927d2345c09d921b111d009601284d286173dac33742658df60c2a00ec01d0b6505ee0bd826487ab18644c041f38b7e07ca107c203041d05fe4c483d481a305f40bf406381a2018a072cd6701c90c26038830889bf16c427f44dd89e2190a0b8c17110bd0ac60be82b0810f066c04341778bb205da211c5750845134e0f887648983334c22843e582fa0f92118c499046112c65858f2289231ee431242b3931213f202cc0f500b1043e5568504812f060c04b410b821e042a158c1710561005e2df801709e60aca247c93504da0d4a246c2eb057e0ae440b82450b5e12f49df448b8496093c745431f8d3219820e7ce8d1d36073c74342b38b7e00040338115063e015424482b3087610dc0f7944b0916432c3be81e3091a160c1cb8af518de29b46368c5b137a2822246d38b164d122e475809b1df512262f985ad0a56192c4ac44199d3e3c4c1248b8a8567000411082eb0212046c1da83b306ea017452280a705661f421edc4191da63aec1ed8ec8883351ac1fa958880c710645c38062890f0b9ca15448385ce3942240c2e700d511f6173836d9c5e0db471f44698e260a8a232c6f713dd10fe21f839a88834e644f38085139910fe9cc808513b905460a88b72886b236491a816911aa1fb2212c07f22ae105e89d926c882b4e1c83c8840881b06548c24403840e07b4341853487ef064423b856316961afcab743f182b2062a029c1a5222e014c18743ef95e2481c8be92af284a0c441878007097241c41018db716b10fae09392930cd504fe09f86648797) (ReplayFast.packedGroup 6 0x3c72021c331049a00742df8043001250ac1c6923703d203dc3ca8125128a35441558411042e1b5c16341e9808e17142c640438336517a00ec043240e010c00e85bf28562614198824d04f606640f48009246e0e34196807111f61e5427d88d321f63c72196c5950116077c2e280d883d316fca158043003a011c13d8331049a06643dc88a3101254dc801838d00e323ec3ca8ba11e39010e035804309760c54038404383320cc488f8d5111f61e540218f1d18f205040f481ed00122022038c5bf00d615541bc401d8332022c198824d04f6007478e810900d6058c2ca8071066216fc1c180a70712079c80182b9057a2174301832c8707062c1cf8394803b022c214801d03be0e0a1a7c429003e20340ef8331069e0e0e45c8c78869f066c1a6897b1c5d0d360cd90390b7e50ac91b8399008e1714476401f833600c4a2f810d0062066c3dd8067020210a419887b90b7e31e491484210db6187c1e78449003e4dec1268379261e50ac25d8d3285e316fc1d58cd084f7170c06b41f587c626bc97b87dc81af481c06b810f83360bc206bc0d70662043c23287f50c2e42cc7fd819b03be019c62690cb078e114c3f08f50821f035c6268439022a0cc4381819b0aee019c4db90fc81af16fc06b821700724a3442881f507a2039e0ac89251555035e1988703033615dc12685bf0c56039c21481150236564c1c488fb021e0acc05c86d30c8e186430b8a4f0efa035c3ac827b145e089c7118e5f1d0239cc017850e84f700e4381819b028242f4363889281cf0cc40738ffb0b7e0e0c428954107a22412073c7f52ad642cc38183d50cd63fec198819b0aee09342df87b901ce077c40683950706119413d83af069e0d321d7c7f50cd617447fd83c884f7114c1e387e10c5239cc6e68e6681cf214413d838901cd0eae2df85a51de655444424221844231321b0c031154d0cc602983312442087a1a4caff15e62bac33b89d4866307bc1d1898f1c5d0c360008c85061a29d418d8c8d09ca42b2186cc85215a11c46364251810247ba11cc2dd01bb07bc1654075a902064c13e8bf50f2220543c988330eee09544b4896515f62f1c18690bb0d420d8403a86750ce6136c28b84b70ede094c12880dd04710c365e3827d00da03ec1868c6b08c631f2186c5e9105220b4634430194ee29bc539842f10f10b5e42c83310a1646320eec08b137103ee04593ac81e706340c98a6281b314d420883ae814b125495f826f00bb16fc1f44027892a0172007c2d7014a488400083b506ee0dcc007808b2622009c21c930f2552045425e896b0a7e4e1434c83231baa0c32013d311006a0f4a007c0fb244200041da83730766029406c800f252e13f2007c439001e2164000922107660e2c05283b506e60ddc09090e3265a0ec4031942508a2009c32987670d4e03ca013c26f0a7e0c32007c0a5000248841d983b506e6036421c842906ee0c043dc87ad072a1b542cc859d001e07742f28165252e1c6c09090e3004e114c99694250d322bf418683ab06921f343e787d90fde4e045208b1d164a450c590434987fa0d2406f8a3c8757000405484e086930ff41fd80df077228fa186cacb14662b345648ac71e1a2b3a0eed22100020ed41b983b3014a03641ca86d508721ee418684fd1226438c22a881a81b310e43dc891b00660c5494b929301b212f427a40f38f8e54aa052c225045248843dc80a501e648040ee83eb04fa125414c80d3157a16a482c84c5097a0504aa58b0f129231b46358699215a452c8468c4512da2ff20eed201123d03ce07984f1077d03ce2cf8373000248841d98439079a02944cc84fd03ba03cc0a0932d09a20a5c55e41dda066113a079c59f06e6000491083b3014a03cc14c829703ba514451640f3814a167c0009221076613f41b984390242438c07989b509be0e52079c00124420ecc07988b1072a0cc426283aa861b167c0009221076613f48718439097213ac18688fd11620d2453d44fd86e610e408f8315252622c425c839501860cc2052c00124420ecc05280a7030621c41a0812089f7066445c89b481f7049c94980fa89eb25ac5f744f398f2361a0d5c067035513be3198afe89db01b485644e9927642b2272c46f18d9138658a90ad15dd134e132866c87c70d949b943e18da22d621cfc06b055642f21a3c50d0eb50cfe34488a48657125400a4225806a03aa0f9cf411eb60da471c40b981721b441ae90550da2005c524835d0da218bc1da8d3703e636ec1da8d37008a089413d81a504c6077c7d3804c86072654276839e85fb218479142ad921238ba13dc10d0062044c08a87b90e4a0e2443e4265aa5e170c32884e90a5e0cac353951884430bf474641d18f7222842d34181a0f609ea062c335030102a69108b5d01520afc045814118da03146128c2313fe459422e93ad1841031601c8c0101520afc0458c6d018a2c6c58a89d922ca11749d68b12818b02a45e082990116050401c81a3050208ac156891b157a3c02054cc6d015200e414c87071392297c54986f5032a088451d80c50576294c530828103a21fbc2518429067d074611587770ef609449ea85e512022a3a062ca93148e2a542b19165150e1a64164916b22da0cd40c08a888153088405481492442134c5bf8a2718da33548ae869900fe064401c8c0f16360a64132801503a2))))) (q (q (q (ReplayFast.packedGroup 6 0x4265e480bd14ea040461b8001141e322c03c8c6d01be0a340b08e8d18ee46d4018872925050406645810117920a3c57e4101817a29d46458c6d020232340848c8511ca1fb439e82bb17921c5c60d41098202323405e8a7518da026c5b28c5508f602142414101817a322c03c8c6d0d2a179c0008a0f0b7a180c72b40bd98da322c0f78c85086202f464682bf05e902f66368c8b03de32142188001141e11bc45e90e70cf230dc15c8c1a80f331b403c8c8505ce02f4645843105e902f65e4810114ea09f403c8c8505ce30dc7fa8791102a1e5c3f98001017a0c6c646410184fa01e464282e7186e54a4636407983de29d403c82e7186e125413e8c6d0f722f2416582c1092e31fc3b0814522d601cc1699537107501e603c80d783de4c1a03cc02114ea2d9417384ab01ae322c13e8c3704321e5c397874118da2f2406f81610c1231dc02a807881af000450740bd8002283c0f78c85032a31b434e88470cf2322c0a08c1a817316fc1cb873680f7320c1eb407195f613a4575402f805e01c40458163017101c6017835d04f601ec00f807080f7066c03d80bd07364624262886e817b085c00f80d480f702f4095807a817b066c10b80bd180901ee017835d066216fc0cd8055074201ec05ec0f500ce138a03dc16715fe066c3ba89d30de2405c46840438332010c60287030282021a021c70b0572021a017c02f0336007c033807b00e2010a03dc01f005e0cc40cd807b02820c6c87280d5042e1a8c1cd846501f6170c21487690676198203dc01f005e234406a821700b101c615c80d48087007c017823f048a03d433e86e50e160352017c02d005e11940cd806720720e64045816303321ee42df888101f60de409c89331cd60d6c265824504de1d9c8ff402f80aa0cc400f84650852066c4ee8b3b239e2cc415f8399167a20dc59b402d803e2d62015c19523ea420200fc02b0b8600bc2df8cd1003e035c1cc819b011600c4080810d037a06240f08217058100ae01785c31d36007c01585bf19a21c0c315802d033640e491b854f08ae185c021807103561d9c7a58f61271a383475b40438336019c01785c31d3616fc668801f01ae0d7400e866b1ea64a5c0d78f2f017a3c3a00fc02d005e007c2e1801d0b7e066c03d81090236045466880711e1e3d7c7748e9b04ae092402182172a6e06241b28399174501ee01685c3005e066c03390390f7216fc0218217034633440b886dd101a07a2021c21f003900be08781ad00f6066c81c802f0086007401681ea80f7066c03390390b7e022c018810d0f7605c41558147042e01ea0f5c80d03be30140f4c70b042e068c16a81eb0f2a15c2017c10f0b7e07b43e085bf022a07a40f68ef306c60074021824f0c6616fc00f810f03d2170c52785a5005e0fe40fa90350f46209c2fa84b30a3907d65868afe83db07a408a811b0086043c2e1801d0b7e066c0f688fb0f760814184856b2a6e0a941cc826f03ea2ef20f6c043003a05c410b802d180907a608d8043003a066c01981ad005a1eec48e8170835b170c021810f003e00742df813d830e13bc3e04043821e007c2e185bf01ae010c0308eb90cd625ac30b8115027a00cc18a837317de12ec0d681f715e906f647f8189223e26740f641ad830e35444eb413d821e170c3358115035a007c2e185bf005604f20d6c10f0b8619ac08a811b02123ae430b80d707320d7402180390c56007c00e819b0b4a062410288fb10ee00ac13781bd1585062647f82e51289043e087818900564a5c0d681d9005a043c0c485c301ae0e641ae802b008618ac00f801d0b4a06f40cd8331003a015457981e515f627540498217032a02cc8d58abe837b21ec44384f90a3906b600f85c30b7e04f60c3813c8313066c81c802d003a301410b81a303120b540f582bb13f90626016801d003e170c2df81870cbd04f600f85c301ae0d74178407ba0a20b1a038c10902360ac41528309031500b62df85c3003e463436590f30d1e03d424d8255003a0cc40cd87b90b4a00b46688187110a249c0de874b10060c840c4821f06f6136470982170db20f7c9ed807a805b0a948208019854a006200fc19b1cc601142e185bf0b4a007c31580d700860d740168cd11de6249c27c903d00461472016c19b008a080c81c85f6803f066c2da85c500ce092c00e8217043d0076035801f1e2a00740b1931107b9007e03885c31e422614676801f06ba16944c18b09003a00b4315851c803b007c0cd90390732171400e821703460b54172817103d61e5448c8570803b16fc0cd9039246e153c2e285350c16261400f821d040a04f434a801d1aa20e7c573401d803e0e642df85c306ba0074198819b0b4a015447d875502c606b478a895706920f2c58484b112f215a416682e10a7614e4108413d803a0cc40cd806e80e30d3400f4043aad60e643fa84391dc5007e13d801f02363c741a7801f023604340ba8331049a16541bd827b003a066c1ca816300d654bc746897b1c9a392c7299541005e0f2c11b8f371c81007e00f8e8d00860cc4126859504f6066c2df8071021204f402080a709aa50ac88f8309043a54dc25d84cb0576400c30089ab189904f61ca818b00d604f40714071803e0cc413d85bf1e3a077c406879500e224640b1806b21f640942e188d2803f09ec00f404384f6010c00fc115003e) (ReplayFast.packedGroup 6 0x11a416d843c80eb41ac264907080e31bf40cd8089010e2ccc1378115046a00d488b8399154d015e17382bf002a0e1417382bb002a068c37e825d010e09bc00f8b32807f3654002c001000a00fc1ce83a3092628046158c2d092603cc0f78a63010247bc395873d176a30bc23d8154807f00fc01c805715562d9c1478b3280af00fc13e8039043e068c2da870b01ea007c094887304ee351c29a40518002275451b8afb086a2aaa01fc00500ea000450080f3186a00e461c8bb5007e30c41e185ed185d00fe0028075169a01c45da80390162304c61c8957000228040798c35007e22e409d8c330cfe01440808c3a80a3001409d8c330cfe04dc09a812d0c4e2ed45758001140203cc4a7894b0dfa0b642da889d084e06dc0d880512966136401183991856020c22d9017226a12842228057011e1fbc3f583390ea21e0c0ea82a10a2e08bc1168746807f189c095803901ea05f410e82090146060419b8cc5007d02c615e80bc80eb01c4173812a80e300e403a807105ce068c10b80b116c501d6038807505ce068c10b8a47016303442404075832201c400082e70346085c2e180750fd61fc43b1858701a2120455589df165a024405980b100aa263c1cc8b5b22725092068c0f5130a1644411407585ce085c03a8191093a381423886f118dd01d621480152a22007c4914071800a000461a8a63072201c42c387f101a2255c03a40d1800a187414b819708524e4c6174071800200145318c35140201c4616926d00fe2d3203acea31c0901c60028a63000230d450083991856020489e81690072255c7d24005800a034413e8001052e01c403a89c7142227b40c7823901c2282450585ed021101d6038839d0746034414b800504fa064c03a80e1021e1bcc08640e1886e098a03ac00505ba0b2a038c0d1052e01c40008a0d190e038403a8c8881c3034414b8071178e31ac37e8071000a00045068c8701a209f453982dd12ae058424b8c7518fa189c34285350b2a059c630400581a209f40388001052e07bc0458c87178e28340c98bf50f2e1e3407085950732314c08d8c890dfa0af460c8c6b02c231d431385350d0a31f423086b7076e00140b5877c823707bc14b8c870002046c50640e1800201c40f78a0d05ba034414b8957190e03d413e8c61100201541f8842901c2046e34a807580ea31aa070c1ef05ba255c64481390235034609582dd031218ac10f86f301a201c4000919b02e208a40c98bf50f1e1e0c1988a7301c23184049814681c3064c2ca839918a602045be816901c2322437e866f0a6a30643388b10831301c40c4410d877604320c4c0390311065e38194f881a301c4000861d02e203440c4c331190d05c61988a0c81a30b7430e821f0c4e03441ce84f2825703d40c440d185ba187410f86f30c4e03441d184f281a3043c126407180e203d40c481aa80e30a5c0b891cf08522154038849905ba16fc000812b01a2065c2cb8cd900e6236c73c419788521bf424c866f0a6a1a145488231194e40bc1cc830a81a31bf42da84290f7203d40cc83f12072019c63c888101a240ba095c1970df205c417187970fe6473c214807109320004313826704d2069c08d83991742429c18082bd02560fc4abb905e8357065c37c817105c61e5c3f991cf085201c424c8001035606b431381a70602046c3f48399174106b621481ab233606b411e83170cdd06b62148cc31cf106ae2e18dfa82e30b7413e821f0b8618740b8407180e203d403d827d031300bc268417196da1fd2038c07109320b7410f806d10a901c600086f9005601c449090ac80e301ec13e80010df200ac8cf84990f7203ec038861d16da05c2038c2dd00e20a1452e41718e0619b447985290a4e16c434485a680f7126442a817100f62152015c02b142505c607d806c82cf024c5398147918e2d8a09cc2dd043e1bf48e78c61012620045be80551c0e01fc539808b03320af449e81dd02ba03ec2da88f7026a205c14d83ed2729046e08782dd043e31e48e78c8718ea31ac0b08fd0821f064c16e821f05c61e5c39783a303de043c62d8a6d04a23132087c19305ba087c17187970e5e04340cd819305ba2bdc08d8251021e317208dca6f02c22932087c161177d043653b8c5704a2318a015cb0100560a2c5e6402b805631640c982e30f2e1cbc0868c890e8631c2086c39d03de31941288a7880572c041cc83a3191204340158c7b0a4a31c2015cc6500c203dc21c8c712966525460382850056215402a83f11ec904360c982dd043e323c17187970fe604341d18c89083249aa086c10d191e0b7410f81ef191210648e7410d98b229e4086847b18e104360c98c5905ba087c1718797119229e2084c60f085a305a037c19b074601ba079c19501e607bc61a40bd987630e40cd8a01043e02f2080cfd7216a471205ecc35105230ba03cc079244202f203cc0bd020232140008a0f18da04240878a7508e201e4646837d0fda1cf45e485bd02a901e66428c6d021e29d42388079017a02d463b8001141e043415d8c1b007216f45e48c0322a21dfc9ea410f98da02f4000831b191a11bc0a08c1b0cf2283c0ca8109244a2f22086cbc9017a2bf41408039180502d60d18439016904260d180bd00f231b4214842b18ee02d630d80b482030c3461b40bd98da322c05e8a75020230dc084910f1909)) (q (ReplayFast.packedGroup 6 0x5da05ac299016905ce0b9817a812f05cc04b41938b7e26520c4c5bf11d5054e299815281331c0c04c400387ea000a0c2c6d504ed05e61d48df482e316fc3c2416d86c60fe43e040e9845605b205dc03f05ce02e60a08245058502962e281b48097022c0934011802208dc006802700961c0405285bf01721c72052c327071607da025c2370312009a008c011004d011e05d85bf0ece428a008c495046e1ac42df800d0022029c44b82bb030605d402380bb0d5215ec2ba80a5024210f480c81e101d200e4916843e802300342df80110b421c72008c6a90d5e08dc2bd85750b7e08b40f480110e3a157475e804a826304c422f84b480b305c402c40cf88be4572052c2370b7e1c74052800d068a3bfc14f40a58b7e518c77d8237092a011ca0e801504d210f44b58375270901668a580590461009e05d85bf06060034a8b8397004e0294023837706ea16fc05d852b092a0f0405c829f0816014406782ac81a70bac1a9406585d60192052c00d2a2e0e5c023849503b901761e6877c801b017488885bf001a0552032c20b091d003605d85bf091216fc3b9837706ea01742ac800d01363bec9ac80a5075a0b248ef82a901a601943be80a918da2f640a38b3914a609645e5406580ba16fc00680a50ee6026c16482a901a63bec9ac8375075a477c24a8a2500ca05e2052c48d01960292069c0bb087602ec02e85bf0ee60dd4006809b1df64d6422a84a7094a034c05d8495002e0614a12826d05dd061657f8a3715f22c042f4846b1eb9034e2df8773001a026c05d84a700ba3bec9ac84a5197a14d49f0820d031603d4069400d8b7e01740c985db1df600340c241938b7e1dcc05d84a501ba1aa42bd85751d860e9c0c2c0bb002e16fc24a8559284a0612052c0bb094e16fc0108efb1cb5017614580a50176017421b81798b7e1dcc04d8efb06ea05e41e490cf22d6067c16441798b7e1dcc04d83750176156426081ef087607d45e540a58516017406e85bf0516008410c8b3280bb0a2c2df877306ea01740bc86a90136133c24a826f017602942df8559086e406456281d482f30a2c02e8495017616fc1b680a51df609bc21b81ef219e033e5628238817702ec2df8533083e02ec27385bf00ba12544888f6d04aa225c05c8154817702ec2df8897092a34dc14640bb80ba02ec24a832b008e033c137808b1a6e098c16540cf819e125414340cf80ba12543358bcb0656011c69b85bf00f22ed410f8139032601549f987930f2e1d443979081177e40c40db81d7158502ee05d80cf048608fc2df8efb05761572067c0cb092a033c093849529fa011a05dc291234a125425480bb03de03d40bc812485231254146c04700290a2e2df8154808f16fc0238017046e12540aa83750e1e1af49df82e905d6030c65e872d1ed20492023c5bf02aa0f0435486af046e15d42bd80b90b42011c0f442859d2e23e462642378b7e076a068c23714d22dcc03f80d084eb11748b242698b7e0c0a028c051160106c60d88b66817316fc2d080a70172076a0f3c40303cd059638384d2826b174c7e5408785ce04d4043415d861208240c3413585ce00ba05fceef03e238b2043c55901160ae40ce815d026a05240f7846505d6076c0b292971c260de40aa8387217a111c1b18ef3017e3bda02cc193010d000600080588057000401540b9800202e212bc7b9067d09563dc847684a31ee423c42478002104a054c00101510916000831a847b00041b740e98f7203a211cc00104e908de0008440846300041c8422f80020c720afc00102bd08b6000873684330004242421180021dc20fdc001157107de3dc842283eb00040fd41ed8002127a0f5c001112507a63dc835083c31ee47c541d58002091a0dec00105c906c60008328835f1ee44cf41ad8f72119a0d5c00113ed069e0008aa6833700044e041978002106a0c8c00113a5063e0008af6831300042bc4185800214620c0c7b912f905de3dc894082e3000417c416b8f72227a0b4c0010f75059e3dc888a82c300048de415580020eca0a3c00113e5050e00089ea827b00044fd4139800227b209bc001139d04a600089d0823700044f4410f8002284a086c00113a9042600089de8203000450340f78002286a079c001139103860008a1681a3000450c40bd800227c2058c00113f1028e0008a10811f00044f740898002270a043c0011395021600089f481071594626407593760dc4572407193120d6c1cb89a080cf322461a83e718f9016622089c12732021414889c480af085c02b82e700e6019c02c821700ae01cc17380671d4e0aec353829505d20afc37e91e3046a05dc0c283250286001c302906b14f5019e02b826500e2174436d82e7057e1bf410b82e90e26066c03a8a991ff6005494b837f003e019c1578aab16ba0f1c433407580ae01c42e885bf05ce0afc37e821705d21c4c30284f1046a01d41cc801f11a20f8203ac07100ae14c417382bf042e1bf407b82e90e26174430284f1046a066c03a8361024901d617382bf0dfa085c174871300ae01c42e8860509e208d408a801f148e234449440718dfa015c35381b480af170c2df82e70a7e0b9c0d182170b7e0aec16a8057090e334409e82e70346085c2df82bb05aa015c6688487057e1bf4234807506c64bdc3e0405780ae0b9c15f84930346085c15d86fd00e2) (ReplayFast.packedGroup 6 0x2ec4c740338006059ca12858e800300b40648003217a038c34881450712514ca9b827d002a085c000856d2a8250940a0819a8003000c13e8015168e064c0cd8001282e0342016c0c92a6e4af4016800304fa00cc0fc837b0b86550413881591cce1f14721403384fa000c1018166805b00b4001803315e100b601680030067170caa0885a805b54dc10b815901920e746f14003805e000c0198041005a3a5c020827b003e013c02388d0809f010413d821e805b00b4020c4c3005e000c0188033023e010412680c3011a01841738c2b14d209f402a804f01c1018608c8703013a041c7b982b300c2185c324823318990236020824d0b2a0b9c08f802f0006001c04681010e0602742e1813f2ad614d4083801b116d05b62188c4c82030b9c061802f14d2010402a810101c330ac65580e10de645ec5ac410185ce030c615802f14d209f4027408d85ce030c6158041049a165413e8055072a023404e816d099a04020b6ccab0ebe0382061c02f000600cc2df80c310a105a60608fa2818701041268389020e0b9c01780030066001c2e28171056625c40f54041823e2092001c5c3207a05b41268595018617140c7801f04f6000c02b81a3008e05a4261896326ba2ccc49a835907b227f46ea4003a07a0104188816d049a030c0da81710eaa063c13d801f0b7e384c02a821f020a3a3471780031c3106d681e8045008207aa0b8c1712179063e81e8041020e0b9c022899103d505b60b6882481871654061402f817600ba015cc3b19121be4015417b9bb20da46fc4171828a05c4071417780ea26ec1b38f8882c753ac7b5415f8036287a0abc0bb03b901960d28064809f54a4626401d9bea0dcc2618157003a01ac85e871d0aba26141038205246e0e7c15c82bb05d6068c29a8169006e062c02791a502be1a64330805082af37d4082837306ea384c78f8e2f00060bcc74641059e2a37d40b181151bea058c01984c302ee0e1207ec4b115fd019607a80d70241011e023800503b5011e02980471b021c72023c6d900a61c340238065054e372c105871c80cb06a4029804704d6062c104871c808f014c032871d037e07bc023834110e5011e029871d0416082407e81a90e1a01944c780470a66099405485051365011e4c780530e3a082c4c28065008e48847e28e3a81ff0ab4561404784de38c402382fd1c720dac1e2828916b103f60d4870d01f340fc07f862701f20aa42ef88b515660b6a07cd03f01fe189c29a80f9038e0a9c9ff406581fa189c07f903f26f2032c082870d035205ec07c8065054e0b6a082c0fd01fe189c0bd824681fb0414029803901f9041606b81da81fb10f40d190630062130c81e8169128e226c07e85db26b102ae05581d31d2d03be1b28e3b06be0d9c7e940d7807a045c13180d7007902b6a7b818a807b0bcc8da803d092603bc056818e81df00f424981ef0876039e2e181d1059502b601e9117036a3a5a01ec2f3236a06940f781d50876041401e80e7015a545c4d1898f0ac23a12056c773222e02b44c787b503120ab486780ef0e92380c71c40ef8312263c3b9838903164d641b68ac2815b129461488511ed6336450183890159039e0ea9117007a3a5c21d82f3236a47a42ab86030d6221440558d6903a60cf4073403d807a2ef2056c3e5031500f60ea8c4d03de29a42259117020a10ec214877305e646d406d80790202313c62b818f0dde02b40778bff05ae05ec0ab8c1504f204bca97820f1c26263c1568b59124e00f435c415781b60aec0eb935d02ae0e245a340ef8bda183c080818d01de0a0c31e883910621d043ea87792486101c9ea8c51076e49e460a41d798b2040462b873118a10756179801483a3006c335407180e2264c1ac41b78f8224941f98ef2836b124c10f419f88fe140c285866c82db047c198416b886e46920b3c3ef0469056e8ec93830d86148a098c417070103de74b822081e70bcc83583bd262208d400281c88167006c37d904e804b2ccc21482450022006c37d8139149a2f1c01286b30d0a2f1202dc16d1de5009603f81308037006c012801505ce016a048c3a5061d016e2ae805b0bf617f413981d100363ec432a801480b717ec2fe82731531006e00d8025953217f42fd816704e648840aa401b804a016c01285fb0bfa09cc00d8870804b09941a1802502b6397494b838512c6430425f405b84ca3cc2012c6a70df600940cf87ab042a17f435380250caa1d9c37d85350c32056c30d805b0bf6433c83580b301223c7a059c45304ae00c4852409182b648844bf405b82b61a9c01286552442016c4bf8f1e80b71a9c37d80250caa14d430d876703be17ec2fe816b08a6313416f8e96804b48842fe85fb02ce1a9c0da819f003609cc6368b9b0b121b6c5e0815b0bca1a5402c8c6b0dea06dc02d900b10d6100407987970f1e136c04892870e5e1d8c05981ff06e2009202dd403085245a48a987970a261efc02d81d5047a03dc8eb8335099d075613e91690f261ddc04892870296094a0dbc19f185d06d60cf85fb0bfa006c1398c6d1736059c2c4815b0c561a540da922100b231ac85681ed0402235c37a9267108244fc8ae8c4322ae0e0426d906d0a7a1484405856e836b056c536416b8c360d2c0b5419f80ae02a20c9c19903de46c20c2c0f509c5011e0c9804682f71b240c241778116))) (q (q (ReplayFast.packedGroup 6 0x204603828100a63952034c04b191207bc53c8b01021e0e5c5b4807f00d248846474069821e012c64481ef14f206340008c65012642146a2404b8932012c0368a79021e00048ae8b688097043c0ca8001009610a49c187ef0ef602a421c8c7b0282307401c8bcd180e4f541408b00809702a4034804b00f242b461d407985321192025c10f0096015400080691a7e29e403f8b6880d3126403684650096015403c8c070152000437a810f04fa0a640348c3b179a05047fa916101d23072025c04b093201f4036404b8152012c13e82991165012e0878195000242343f885870fda1cf4025812714f2036c0a78b6880f302a424c80f5052e01e405684ed187502b614b80ab8c3a059449640a9991e10640878001191e0654054897702b502a66478b01051e2f3203cc19901160492000c00100f1003e000800e814b0004054409d800231b204cc00115f9025e0008150811b00045b2407b8002088a03bc001042101d6000815280df0004a2740678002078a030c001136101660008ef480af00047e2405380021582027c00102c1013600081548087000452c404180022ec201fc00117bd00f600080b0805f00045f9402d80021dca015c00117a9007e0008bea8027000438e400580021572001c1db0003004c0158005000600b4000870b00ae068c10b82a301f210f2000c21d0002010401580050b7e165c4c282c10596033434380f300e6335a000c5c50056258c01e87fb005a00bc08a80e5003e33fc02a848f00020d742df85a5148e035416581051d1a2ccc34a80df095e0bf201eccff0e16085c125402d805600b438580570346085c00a8947054600c412e402d805600140018015005e33fc00f82cb0582035437e86870cde3c743638627124500ae00980050006170c015801f005a2aac3ed8866805b000c00280130b8600ac00f802f148e01540008429022a00b457f8137156e1bc49928102805b2c240e7814b0cc100ae2e18013284a2b0c0098235002a00b4000802b011604441128035261e0b4425d817d223e20ec10b8399034d00b600280030002478c8df84dd098a1744a0c8007205900ae009891b000a170ca128aff0b7e09bc015828312aa00b48c6812b0db23b02016c8d10322010c03f8a348057004c1498ff7000a170ca128aff0b4a3c942f58f210a3e3b72009c03f000b001417385c3000a085c38180130056068c01c846880571c0c00282170026015c15c819d00720cba009c0410006004ca12800500ae0142009c00500060004261802f0b86007c10b8039073206f4555928d0b6a1a8c0d180570e060b2426b831e800b02e4029803d0b86001400985b5040600ac214802d000616fc04c80451b6e388201ec02b0b6a193c4954005802600ac2e185b50e0600f40dc864f02e600140e18049023a1c4c309403d802600ac381801b0cb6001444681c4802700ac01685c30b6a000c0028013007a5094473942504fa10a47e881171c5607f201ec02b0b8616d4381800312c6047ca4a82cb004a24d401e4013805600b42da85c300261c0c00085bf0cb61d9c32394250a22130c15b876700360bea015c04d00b20054324801b0bca013c2da8703058a416c015404d8b861c0c3328617009a19ac13e94cf009e000c7d180c1219e0bfa02cc04f009a170c00180530cd609f4089816880a7006c165404f8b7e170c027801b12dd013e001806c809b170c38185bf01ce013479f86b304fa01bc000404d81ce000c00983df0bca006c162916b0d3200ae13e800300b2019c015807b1cee298a020c02f02ad00f60e8801b1b8e0454323826e805b00b400281e4805b00b40018aeb00f62bea016c703000616fc00d8245209e2252009c3990001000e1d18001802600041738003003628c2009c00105ce02ec2da85bf0199000e01f80018002000c0098167007a00b4126403d8006004c1f78053009a129c020803d189a03dc09080971351010621d806515a5004e0008013008101360018014808316fc0bb80751f29004e00085bf00262142016c0051bb9004e95780010b7e03bc00980010b7e074c0ac81f28027000c00085bf02f63802000c5c30026000c0268041005a00045ac404d809a004c00181dc809b004c1f78003000216fc88b8041055a0c8c1b88e9d0296291a009c2e70002004c1ce827d0176291c6c28b3316c62d644578b4c806706940904013809a004c126870913120d5c00483108027004c026824d0066014c2df816305950136009824d00a6000406a801300023a5c5ac404180022aaa019c1ef0499004e06480131c3a165c826821302ea060c12680d70006048c2a8803e802702dc009870b05da085c12f8173131205fc0564013816e16fc020829b002601dc83f83550199004e020829b043a0324026861912e2185c019801325c220ea026c04105361c0c05b898716ae416c1614041843a03241338261038200cc0528933107500ce83f8199009900b62df80ab1ad10006001802d000216fc10e81f90b863344020862b006601ac2d285151b6e12b440188070e961c840dd88852a76249c02f8363222e00a4779821b12bd0106019802d0002087c03540338b7e17140168005053602ec0af8a30805b085c70e85c300ae00042df8053000600546db8429160201445788afb140a0ae456f4001aa6e085c000802d01920e742e195410066) (ReplayFast.packedGroup 6 0x6ba010c2eb05ce00841d380ab006f0b9c86b8250800f001417482eb05ce26140148007006e00fc07581ad039212e41d38135223500fe00880030052010201bc00505d20044001802905ce261401b803f008300d41bc403f81d61b9c1a38842800f001c0248842806f00141748037178607240038842806f00144c280110a120ef401b403d9b6e13bc668403384de007a014c03306ea00a4019835d2a8200ec1b1803f0a2a3fdc1b98ef305120014a9d8927060a1e94391805f007a219201fc0052a8200a40198373013e0a2466880a500cd00a613f803306ea550401f803b06e60d74a9d8ef319a2145499f87a50e4600a413e8db725a2249a01fd54100660dd41b98265036e001401ec0a52a5d00de17382eb0076007c01f80cb012900ce00282e7007a010402180130412082c13280332a8200dc6db80450c0600244928159160e022c6e14045800a0b9c009820b05d60ba4439812121c655145a984b90d4e24e201bc2eb05ce011494b8047207a23a401b86d302fd010602180130412082c002803d04ca00ccaa082e705d600543e38045091600ec668863700a6010406880091c7a38e4542806880a7001417382e900260ae4248801f0ed6021c17e4043800a00f413281fb00860b9c00a804510a5010e91081fb007a006c009820b00665504323817f124a01f4113403d800a550401e803305d60ba4009820b0412031c01f40418066034404b8e3c807f00ec13e801f091e025201ed541006600ec3e08363049e007a01dc487000900ce00880092a2d00be1048012805b029c009402b946e02645798b01056a0432012c35d0005007e5e0801f244200949cf8009004e180ca97805700f63fca012c01f0012012a010d0b304ca560a00fcb33178e007c0a4800107ee008409e82c922ba11cc22f8bed22da45ac5f083350849008600f8149000a0bac00882bb004a00ac010802d011e0d1401d9171209e1d2426e83fe805b001415d80210286000400f8149178e06ac20a402180562f1c000801101662f2c342800505d61acc2f280210852015ca46402180562f1c00f800122ba11d400880b3179601fc012800505ce005402a80af004204b435c80db03bd00868b880208057009400282bb178e000437a801f005e0bac17482e702860214097867f2a9222ec3f583350f0646dc8c9811b03b21eb48188a4501f22162012c0050002007c1738bc7005600b42c5802f010a04a422f92e70a26146c5e5802503a100be8ae8471034100b605e80cf17b500ae00f802b00fe00b2015c02b005b02f4008800505d62f1c00f800100762f2c094851b297e051a015cbc7003e00048ae801108e202cc5ec805710c5007e00282e9178e00b401f803d00860afc15c802f008219e4206802b0026029c00f813b068a461c0c580630f59007e009803f007a2f1c00282e700860afc01782b9008200b400f845d026600cc214837d0fd61e0c3ec9275232645d411481d9066a40c45228ccd0f5900ce5e3803f000a010c15f802f003e117401e82b9008219e43758033005a0b9c00a808b00aa04cc00984a1088a08ec19a825d03b2291201fc03f000a293415f8052807f00cc0168bc70d2a158c92e803f22ca016452a82c922da11ca02ccbc7007e459434a80fb27d100fe0198bc70ac6001404482b9028619e4540814680672f1c0ca8138805b00145e3802d007a02f4044858b057e0ae409e81430cf21ba42378146805b00b407d8a51178e010c0ca800505d60044019803b14b60b242b180c522d500ee00d904e8067010c5e38bcb00661404519403397962f1c2188a52805b2f1c0ca8005005a00cc15f803b008200fc00f802f0cf204cc04986eb24e6117492e87eb226a07c4923403b978e00ec5f0827517b500ee2c58059104200ec6a08bec80b32f1c37a81950fe64fa4250403b8126162c5e386f5032a1e244108d4124ca16ac48a89171766157c2ad82cf026619fc8c99061039a07c42e684f700f204c401d84b70c5a101412d861480672f1c0028195005a0ba417380110592010c5288a5514961bd42c58133059e28cc01988210b5635142898075179500ce04980430dea06543f9872f02de128c84080ed08520532016c2b90576010c52a8d0d14b500865e3816d1795005e04a806a8013008400484950d62098c01682bb0136035c0c4829d002e011c120826f045e03fa016c6bd0013013c019802d074a0022016d0f3231a01cc7b5400980ca069437f91a5005a035c004816b2442016403b8389098e23ec038844d15b21d8203bc851189a2b840404059813e00b466c838f070e1c6c4288c4d00b20f6a032c02d00ee01942d0801280cb1bfc0b5806524422b8203bc1a501ae0484078806500121bfc0b580330d6633643b080810d0e4454626885101ae246c207821304de01da004c6ff234a05ac91083a5240e445ca7583130622042c0168065123633640048071072901d600d853e8067020c37f802100ea1a9c1d388e90d8e4db4835803280eb020c37f80210d661d8434186870d0200140d4809b041e1c4c1998241005a291425c8cb711c20d6404881cb050a01d44684083800a026c02340818d6617743be407d811626b203cc02f027a2fc47a38be080db012c2b1800080d3020c04e404b80a6012c06e8c8880a70b9c5e680271602012c64481ef14f2043c0348c59008e)) (q (ReplayFast.packedGroup 5 0x2d9c013d0e5004e2d02015c02116c6022c5238b5d003e023437a84290212063425187ed0e7a1c5c5a484710c564f1c30182bb1699002e00c800716ba022c83580110016045c0158005005e4bec15d8602805f007c0038b670bda00bc1478f24805f001c555402b80721c7c1214029a94600e4a9740198022002c0458115022e007c2148001005206cc0068a4702122d740c68019087210ec01c8b5f16c61d3c121922d16821bd425193b5099612f42ed87ef169a1f4c3838443054e034c0c08b61168e08340378393233900a6006811721e604545a08019004f022c5238109031a2d740008429087210ec5af8b630dea128c3f787ed0fa61cf422188df0e2e2d841db927916910046088808b0f3e004421d802d009900460088115022e0066a978017801a22b2008c111011600bc3cf400381ae000a006c013002218ac002800d00da002400c804f002d0066002800d00da002457d810d00020afc51b915d08e22bd2006c0050052009c173801f001a068c1758e552856065c00c808b05f900a6008862b000a54bc000800d000e146c58586b4804f004431580052a5e00340038b0b0cbe1b64053804d001207bc015401b883a3c5200bc1a32a5e003400387010576509417984c312c6061c0ae9237030a013410380a10f2a417c06c81de802300440279221001201b400680072a5e03f2008c011002e0914036800d000a007c17382b90036258c0458039047e0bf200dc245000a012c0368001004e043457d92270149005e0088029000a0b9c00d800d057600c400a801f05d207ec0038039006e48b40e5847d002e065c0f3864b284900de019891b157900c600d896305e600e411f803280530014006800700da01440148299013e12c2014c05100da0014013c00d000e0b9ca1b401198de009c0088c87000a54bc17380a30002001c15f81b115fe508c69f4027990e028c000922700950046643846d08b211c462b8c8114ee1a148d9804c801b009c0084007800e002400680288057065c0154029930a00ec0188029006e001c910952f007900c601485e5000e261491087fb128e027c0188cd100b6019a006d517072e003201bc27d092a004c101803a8053001c01489850f8200242194029800e009e00480268043002421d8602800f001400f8007130a004417382eb05d200a401d83630492093c01087c115b6082448f402985d20b9c00f8007130a004401d83630492093c01087c10bae09ac9ac802f0315008605f82fc800f00141738007004200c400a4021800e0014173898500060044014802100820ef401f803680832614002801100760b9c00f80eb012900fe8ff80eb26ee) (q (ReplayFast.packedGroup 3 0xca97806116ce0a3c7904007800a0b9c17582e9003e00e405a8007033e005402a802516b2000c5a08281009a027c00e800a800f0014174800f016a0b9c00080a5000e0004026802d0e3643f2005c7ad0025001e02e80328007003455540018006022c8358115022e007c003800d00020c642148a4702122d740c6800b16ce10e421d803916be2d8c2048b408017042400085ed002e144c94d948d236a2d8a003c003022e001c42c8b5d08722d9c015802e8007022c835800306ba045408b801f0022008c01a8019000e00a45ae800b006205e400d8b91060e1e94391802716ce17b4792828f25a23cea018c01f0056) (ReplayFast.packedGroup 1 0x3400280031a6e000c00f8001244200240f78021148e0bdc58f8e9e8007001400382e7003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31139 : (runProg 6 (evenMask 217) (s31139,get4 s31139 0) p31139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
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
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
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
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h70 h76 h82 h84 h86 h88 h90 h94 h100 h104 h106 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1154 u24 24),(R (R Z4849 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2191,Z2191⟩,⟨(R Z3013 u90 90),(R (R Z6762 u18 18) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z262,(R Z4126 u86 86),Z262,Z262⟩,⟨Z1396,Z5160,Z1396,Z1396⟩,⟨Z2369,(R (R Z5781 u36 36) u100 100),Z2369,Z2369⟩,⟨(R u127 Z3151 127),(R (R Z7033 u70 70) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4376 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1712,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2622 113),(R Z6063 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3294 127),(R (R Z7215 u18 18) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4612,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2002 u40 40),(R Z5403 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2802 u86 86),Z6456,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3579,Z7649,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4884 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2237,(R Z5688 u106 106),Z2237,Z2237⟩,⟨(R u127 Z3057 127),(R Z6895 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4188,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1470 u30 30),Z5189,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2478 u40 40),Z5802,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3202 u30 30),Z7058,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u76 Z612 76),Z4436,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1788 u36 36),(R Z5303 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2671 u36 36),Z6139,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3357,(R (R Z7235 u18 18) u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4664 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 Z2066 104),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2852 127),Z6579,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3635,(R Z7744 u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1283 u90 90),(R Z5069 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,Z5723,Z2300,Z2300⟩,⟨Z3096,(R Z6920 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z421 1),(R Z4252 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R (R Z5222 u84 84) u90 90),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2529 113),Z5828,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3239 63),(R Z7148 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4490,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1896,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1896,Z1896⟩,⟨(R u49 Z2717 49),(R (R Z6184 u18 18) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3456,(R (R (R Z7268 u18 18) u82 82) u110 110),Z3456,Z3456⟩⟩,⟨⟨Z961,(R Z4751 u84 84),Z961,Z961⟩,⟨Z2105,(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),Z2105,Z2105⟩,⟨(R u104 Z2902 104),Z6667,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3688,Z7768,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z3986 u86 86),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1369,(R Z5131 u106 106),Z1369,Z1369⟩,⟨Z2353,(R (R Z5764 u36 36) u100 100),Z2353,Z2353⟩,⟨Z3116,(R Z6998 u70 70),Z3116,Z3116⟩⟩,⟨⟨(R Z481 u12 12),(R Z4306 u86 86),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5249 u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2546 49),Z5865,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3260 127),(R (R Z7179 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4568 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1930,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1930,Z1930⟩,⟨Z2767,(R (R Z6216 u18 18) u82 82),Z2767,Z2767⟩,⟨Z3533,(R (R Z7291 u18 18) u82 82),Z3533,Z3533⟩⟩,⟨⟨Z1064,(R Z4790 u86 86),Z1064,Z1064⟩,⟨Z2144,(R Z5565 u90 90),Z2144,Z2144⟩,⟨(R u113 Z2958 113),(R (R Z6727 u70 70) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3741,(R Z7839 u110 110),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2214,Z5623,Z2214,Z2214⟩,⟨(R (R Z3017 u90 90) u106 106),Z6828,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z270,(R Z4136 u90 90),Z270,Z270⟩,⟨Z1403,(R Z5165 u106 106),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5785 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3162 127),(R (R Z7038 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4390 u90 90),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1736 u36 36),(R Z5282 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2633 113),(R Z6080 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3298 127),(R (R Z7221 u18 18) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4628,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2007 104),(R Z5412 u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2806,Z6535,Z2806,Z2806⟩,⟨Z3595,Z7665,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,Z4889,Z1235,Z1235⟩,⟨Z2242,Z5699,Z2242,Z2242⟩,⟨Z3068,(R (R (R Z6901 u18 18) u70 70) u82 82),Z3068,Z3068⟩⟩,⟨⟨Z349,(R Z4210 u84 84),Z349,Z349⟩,⟨(R u94 Z1480 94),(R (R Z5197 u84 84) u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u104 Z2500 104),Z5810,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u94 Z3212 94),Z7112,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u76 Z616 76),Z4450,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1809,(R Z5311 u84 84),Z1809,Z1809⟩,⟨Z2684,Z6152,Z2684,Z2684⟩,⟨Z3392,(R (R Z7251 u18 18) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z794 79),Z4680,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2076 104),(R Z5517 u90 90),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6607,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3644,Z7754,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1291,(R Z5084 u86 86),Z1291,Z1291⟩,⟨Z2339,(R Z5734 u106 106),Z2339,Z2339⟩,⟨Z3101,(R Z6959 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z437 65),(R Z4268 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R Z5229 u84 84) u90 90),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2533 113),(R Z5843 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3248 127),Z7160,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,Z4506,Z671,Z671⟩,⟨Z1901,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1901,Z1901⟩,⟨(R u113 Z2732 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3467,(R (R (R Z7279 u18 18) u82 82) u110 110),Z3467,Z3467⟩⟩,⟨⟨(R Z967 u84 84),(R Z4761 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2130 u106 106),(R (R (R Z5548 u36 36) u90 90) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2920 49),Z6683,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3704,Z7807,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z194,Z3998,Z194,Z194⟩,⟨Z1377,(R (R Z5148 u36 36) u100 100),Z1377,Z1377⟩,⟨Z2357,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2357,Z2357⟩,⟨Z3120,(R Z7011 u70 70),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z496 76),Z4324,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5256 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2569 113),(R (R Z5962 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3266 63),(R (R Z7185 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4575 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1934,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1934,Z1934⟩,⟨Z2774,(R (R Z6222 u18 18) u82 82),Z2774,Z2774⟩,⟨Z3540,Z7356,Z3540,Z3540⟩⟩,⟨⟨(R Z1071 u86 86),(R Z4799 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2148,(R (R Z5571 u90 90) u106 106),Z2148,Z2148⟩,⟨Z2978,Z6738,Z2978,Z2978⟩,⟨Z3756,(R Z7845 u110 110),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1174,(R (R Z4866 u36 36) u100 100),Z1174,Z1174⟩,⟨Z2223,Z5652,Z2223,Z2223⟩,⟨(R u63 Z3025 63),Z6847,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4150 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1412,(R Z5173 u106 106),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5789 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3166 127),(R (R Z7044 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4406 u90 90),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5292 u84 84) u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2645,(R Z6091 u70 70),Z2645,Z2645⟩,⟨Z3318,(R (R Z7225 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z762 15),Z4636,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2015,(R Z5417 u86 86),Z2015,Z2015⟩,⟨(R u127 Z2834 127),Z6551,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3615,Z7677,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1251,(R (R Z5057 u84 84) u86 86),Z1251,Z1251⟩,⟨Z2254,(R (R Z5711 u36 36) u100 100),Z2254,Z2254⟩,⟨Z3085,(R (R (R Z6907 u18 18) u70 70) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4228 u84 84) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1490,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1490,Z1490⟩,⟨(R u49 Z2511 49),Z5816,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3221 94),Z7117,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4460,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1815 u100 100),(R (R Z5329 u86 86) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6168,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3399,(R (R Z7255 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4708,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2080 104),(R Z5529 u90 90),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u104 Z2891 104),(R Z6615 u110 110),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3661,(R Z7759 u110 110),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1310 u18 18) u30 30),(R Z5107 u90 90),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨(R Z2343 u110 110),(R (R Z5756 u36 36) u100 100),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3108,(R (R Z6978 u70 70) u110 110),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z447 65),(R Z4280 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),(R Z5847 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3252 127),Z7166,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4516 u36 36) u100 100),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1912,(R (R Z5366 u86 86) u106 106),Z1912,Z1912⟩,⟨(R u113 Z2743 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3510,(R (R (R Z7283 u18 18) u82 82) u110 110),Z3510,Z3510⟩⟩,⟨⟨Z980,(R (R Z4770 u84 84) u90 90),Z980,Z980⟩,⟨Z2135,(R Z5554 u90 90),Z2135,Z2135⟩,⟨(R u113 Z2940 113),(R Z6695 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3718,(R Z7814 u110 110),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4016,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1387,(R (R Z5152 u36 36) u100 100),Z1387,Z1387⟩,⟨Z2361,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2361,Z2361⟩,⟨Z3124,(R Z7015 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4340,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5268 u36 36) u84 84) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),Z6008,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3270 63),(R (R Z7190 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4584 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1944,(R Z5386 u86 86),Z1944,Z1944⟩,⟨Z2779,(R (R Z6227 u18 18) u82 82),Z2779,Z2779⟩,⟨Z3560,Z7395,Z3560,Z3560⟩⟩,⟨⟨Z1086,(R Z4818 u90 90),Z1086,Z1086⟩,⟨Z2152,(R Z5583 u90 90),Z2152,Z2152⟩,⟨Z2986,(R (R Z6749 u18 18) u82 82),Z2986,Z2986⟩,⟨Z3761,(R Z7851 u110 110),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1218 88),Z4874,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2230,(R (R Z5668 u36 36) u100 100),Z2230,Z2230⟩,⟨(R u127 Z3049 127),Z6881,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4172,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u76 Z1439 76),Z5179,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2454,(R Z5798 u106 106),Z2454,Z2454⟩,⟨Z3198,(R (R (R Z7049 u18 18) u82 82) u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u76 Z608 76),(R Z4420 u90 90),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1765,(R (R Z5296 u84 84) u106 106),Z1765,Z1765⟩,⟨Z2658,Z6107,Z2658,Z2658⟩,⟨Z3328,(R (R Z7230 u18 18) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4648,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 Z2059 104),(R (R Z5464 u36 36) u100 100),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z2846 127),Z6563,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3619,Z7685,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨Z1261,(R Z5064 u84 84),Z1261,Z1261⟩,⟨(R u76 Z2278 76),(R (R Z5715 u36 36) u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3092,(R (R (R (R Z6913 u18 18) u70 70) u82 82) u110 110),Z3092,Z3092⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4238 u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u94 Z1529 94),(R (R Z5205 u84 84) u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2525 113),(R Z5822 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3234 63),(R Z7133 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4480,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1879,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1879,Z1879⟩,⟨(R u49 Z2701 49),(R (R Z6174 u18 18) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3420,(R (R Z7263 u18 18) u82 82),Z3420,Z3420⟩⟩,⟨⟨Z922,Z4718,Z922,Z922⟩,⟨Z2084,(R (R Z5535 u90 90) u106 106),Z2084,Z2084⟩,⟨(R u88 Z2898 88),Z6628,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3680,(R Z7764 u110 110),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3886,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1344,(R Z5112 u90 90),Z1344,Z1344⟩,⟨Z2349,(R (R Z5760 u36 36) u100 100),Z2349,Z2349⟩,⟨Z3112,(R Z6993 u70 70),Z3112,Z3112⟩⟩,⟨⟨Z455,(R Z4292 u86 86),Z455,Z455⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5244 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,Z5853,Z2541,Z2541⟩,⟨(R u127 Z3256 127),(R (R Z7173 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4556 u36 36) u100 100),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1922,(R (R (R Z5373 u36 36) u86 86) u100 100),Z1922,Z1922⟩,⟨Z2753,(R (R Z6211 u18 18) u82 82),Z2753,Z2753⟩,⟨Z3525,(R (R (R Z7287 u18 18) u82 82) u110 110),Z3525,Z3525⟩⟩,⟨⟨Z1023,(R (R Z4777 u84 84) u106 106),Z1023,Z1023⟩,⟨Z2140,(R (R Z5559 u90 90) u106 106),Z2140,Z2140⟩,⟨(R u113 Z2952 113),(R (R (R Z6714 u18 18) u70 70) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3733,(R Z7833 u110 110),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4032,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1392,(R (R Z5156 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2365,(R (R Z5777 u36 36) u100 100),Z2365,Z2365⟩,⟨(R u63 Z3128 63),(R (R Z7027 u70 70) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4356,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R (R (R Z6036 u18 18) u70 70) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3274 63),(R (R Z7197 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4596 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1975 u70 70) u110 110),(R (R Z5398 u86 86) u106 106),(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨Z2793,Z6311,Z2793,Z2793⟩,⟨Z3572,Z7476,Z3572,Z3572⟩⟩,⟨⟨Z1129,(R Z4823 u90 90),Z1129,Z1129⟩,⟨Z2156,(R (R Z5598 u36 36) u100 100),Z2156,Z2156⟩,⟨Z2991,(R (R Z6756 u18 18) u82 82),Z2991,Z2991⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3793,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1156 88),(R Z4852 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2192,(R (R Z5614 u36 36) u100 100),Z2192,Z2192⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6763 u18 18) u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z263,(R Z4128 u86 86),Z263,Z263⟩,⟨Z1398,Z5161,Z1398,Z1398⟩,⟨Z2370,(R (R Z5782 u36 36) u100 100),Z2370,Z2370⟩,⟨(R u127 Z3152 127),(R Z7034 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4378 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1733 u36 36),(R (R Z5278 u84 84) u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2623 113),(R Z6064 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3295 127),(R (R Z7217 u18 18) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4616,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2003,(R Z5404 u86 86),Z2003,Z2003⟩,⟨(R Z2803 u86 86),Z6463,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3589,Z7650,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3832,Z35,Z35⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4885 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2238,(R Z5689 u106 106),Z2238,Z2238⟩,⟨(R u127 Z3061 127),(R (R Z6897 u70 70) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4190 u84 84) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1471 u30 30),(R (R (R Z5194 u84 84) u86 86) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2479 u40 40),Z5803,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3203 u30 30),Z7062,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u76 Z613 76),Z4438,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1789 u36 36),(R Z5308 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2672 u36 36),Z6147,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3359,(R (R Z7236 u18 18) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4668 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 Z2070 104),(R Z5512 u90 90),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2855,(R Z6587 u110 110),Z2855,Z2855⟩,⟨Z3637,Z7745,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1285 u90 90),(R Z5071 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2318,(R Z5725 u106 106),Z2318,Z2318⟩,⟨Z3097,(R (R Z6928 u70 70) u110 110),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4258 u86 86) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2530 113),(R Z5838 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3241 63),Z7150,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4496,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1897,(R Z5343 u86 86),Z1897,Z1897⟩,⟨(R u49 Z2719 49),(R (R Z6186 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3458,(R (R Z7270 u18 18) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R Z964 u84 84),(R Z4754 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2107,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2107,Z2107⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6672,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3697,Z7786,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3992,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1371,(R (R Z5138 u36 36) u100 100),Z1371,Z1371⟩,⟨Z2354,(R (R Z5766 u36 36) u100 100),Z2354,Z2354⟩,⟨Z3117,(R Z6999 u70 70),Z3117,Z3117⟩⟩,⟨⟨(R Z483 u12 12),(R Z4310 u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1629 u30 30),(R (R Z5251 u84 84) u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2547 49),Z5872,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3261 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4572 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1931,(R (R (R Z5378 u36 36) u86 86) u100 100),Z1931,Z1931⟩,⟨Z2768,(R (R (R Z6218 u18 18) u82 82) u110 110),Z2768,Z2768⟩,⟨Z3536,(R (R Z7292 u18 18) u82 82),Z3536,Z3536⟩⟩,⟨⟨Z1065,(R (R Z4792 u86 86) u106 106),Z1065,Z1065⟩,⟨Z2145,(R (R Z5567 u90 90) u106 106),Z2145,Z2145⟩,⟨Z2961,(R Z6728 u70 70),Z2961,Z2961⟩,⟨Z3742,Z7840,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1162 88),(R (R Z4862 u36 36) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2217,(R Z5633 u106 106),Z2217,Z2217⟩,⟨Z3018,Z6842,Z3018,Z3018⟩⟩,⟨⟨Z272,Z4138,Z272,Z272⟩,⟨Z1405,Z5166,Z1405,Z1405⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5786 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3163 127),(R (R Z7040 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4392 u90 90),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1737,(R Z5283 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2634 113),(R Z6083 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3299 127),(R (R Z7222 u18 18) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4630,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2009 104),(R Z5413 u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2814 63),Z6539,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3596,Z7666,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3849,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1236,Z4890,Z1236,Z1236⟩,⟨Z2243,(R (R Z5708 u36 36) u100 100),Z2243,Z2243⟩,⟨Z3071,(R (R (R Z6902 u18 18) u70 70) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z353,(R (R (R Z4214 u36 36) u84 84) u100 100),Z353,Z353⟩,⟨(R u94 Z1481 94),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2503 u110 110),Z5812,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3214,Z7113,Z3214,Z3214⟩⟩,⟨⟨(R u76 Z617 76),Z4452,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R Z1812 u100 100),(R Z5312 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2694 u100 100),(R Z6155 u110 110),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3393,(R (R Z7252 u18 18) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4684,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z5520 u90 90),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6608,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3647,(R Z7755 u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1292,(R Z5103 u90 90),Z1292,Z1292⟩,⟨Z2340,(R Z5736 u106 106),Z2340,Z2340⟩,⟨Z3105,(R Z6972 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z440 65),(R Z4270 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R Z5230 u84 84) u90 90),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2534 113),(R Z5844 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),Z7162,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,(R (R Z4513 u36 36) u100 100),Z689,Z689⟩,⟨Z1905,(R (R Z5356 u86 86) u106 106),Z1905,Z1905⟩,⟨(R u113 Z2733 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3498,(R (R Z7280 u18 18) u82 82),Z3498,Z3498⟩⟩,⟨⟨Z969,Z4764,Z969,Z969⟩,⟨(R Z2131 u106 106),(R (R (R Z5549 u36 36) u90 90) u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2921 49),Z6684,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3706,(R Z7808 u110 110),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4004,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1381,(R (R Z5149 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2358,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2358,Z2358⟩,⟨Z3121,(R (R Z7012 u70 70) u110 110),Z3121,Z3121⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4330 u36 36) u100 100),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2570 113),(R (R Z5964 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3267 63),(R (R Z7186 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4576 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1941,(R (R Z5383 u86 86) u106 106),Z1941,Z1941⟩,⟨Z2776,(R (R Z6223 u18 18) u82 82),Z2776,Z2776⟩,⟨Z3543,Z7361,Z3543,Z3543⟩⟩,⟨⟨(R Z1072 u86 86),(R Z4814 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2149,(R Z5578 u90 90),Z2149,Z2149⟩,⟨Z2980,Z6742,Z2980,Z2980⟩,⟨Z3758,Z7847,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1181,(R (R Z4867 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2224,(R (R Z5653 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u63 Z3037 63),Z6873,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4152 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u76 Z1426 76),(R Z5174 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5792,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3175,(R (R Z7045 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z605 76),(R Z4408 u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1761 u100 100),(R (R Z5293 u84 84) u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2647,(R Z6096 u70 70),Z2647,Z2647⟩,⟨Z3320,(R (R Z7226 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z766 15),Z4640,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2019,(R (R (R Z5421 u36 36) u90 90) u100 100),Z2019,Z2019⟩,⟨(R u127 Z2837 127),(R Z6555 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3616,Z7681,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1254,(R (R Z5059 u84 84) u90 90),Z1254,Z1254⟩,⟨(R Z2263 u36 36),(R (R Z5712 u36 36) u100 100),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3086,(R (R (R Z6908 u18 18) u70 70) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4232 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1492,(R (R Z5202 u84 84) u86 86),Z1492,Z1492⟩,⟨(R u49 Z2515 49),(R Z5817 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3224 u110 110),Z7129,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z634 15),Z4466,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1817,(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),Z1817,Z1817⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6170 u18 18) u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3412,(R (R Z7256 u18 18) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4710,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5531 u90 90),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u88 Z2892 88),Z6619,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3663,Z7761,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,⟨(R (R Z1314 u18 18) u30 30),(R (R Z5108 u90 90) u106 106),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨(R Z2344 u110 110),(R (R Z5757 u36 36) u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3109,(R Z6979 u70 70),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z449 65),(R Z4282 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5238 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),(R Z5848 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),(R Z7167 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4522,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1918,(R Z5368 u86 86),Z1918,Z1918⟩,⟨(R u113 Z2744 113),(R (R Z6202 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3512,(R (R Z7284 u18 18) u82 82),Z3512,Z3512⟩⟩,⟨⟨Z990,(R Z4771 u84 84),Z990,Z990⟩,⟨Z2137,(R Z5555 u90 90),Z2137,Z2137⟩,⟨(R u113 Z2943 113),(R Z6697 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3719,Z7815,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4018,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,(R (R Z5153 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2362,(R (R Z5774 u36 36) u100 100),Z2362,Z2362⟩,⟨(R u63 Z3125 63),(R (R Z7023 u70 70) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4344 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2593 u82 82),(R Z6032 u70 70),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3271 63),(R (R Z7192 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4588 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1951 104),(R Z5388 u86 86),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2781,(R (R Z6228 u18 18) u82 82),Z2781,Z2781⟩,⟨Z3561,Z7411,Z3561,Z3561⟩⟩,⟨⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R Z4819 u90 90) u106 106),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z2153,(R Z5585 u90 90),Z2153,Z2153⟩,⟨Z2988,(R (R Z6751 u18 18) u82 82),Z2988,Z2988⟩,⟨Z3762,Z7852,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1228 88),(R Z4876 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2231,(R (R Z5669 u36 36) u100 100),Z2231,Z2231⟩,⟨(R u127 Z3050 127),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4174,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5183,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2475 u40 40),(R Z5799 u106 106),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3199 u30 30),(R (R Z7050 u18 18) u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u76 Z609 76),Z4422,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1783,(R (R Z5297 u84 84) u106 106),Z1783,Z1783⟩,⟨Z2665,Z6131,Z2665,Z2665⟩,⟨Z3331,(R (R Z7232 u18 18) u82 82),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z786 79),(R Z4652 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2060 104),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z2847 127),Z6564,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3620,Z7686,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1273,(R (R Z5066 u84 84) u106 106),Z1273,Z1273⟩,⟨(R u76 Z2287 76),(R (R Z5716 u36 36) u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3093,(R (R (R Z6914 u18 18) u70 70) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4240 u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u94 Z1530 94),(R (R Z5206 u84 84) u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2526 113),Z5823,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3235 63),Z7134,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4482,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1892,(R (R Z5336 u86 86) u90 90),Z1892,Z1892⟩,⟨(R u49 Z2705 49),(R (R Z6175 u18 18) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3451,(R (R Z7264 u18 18) u82 82),Z3451,Z3451⟩⟩,⟨⟨Z940,Z4720,Z940,Z940⟩,⟨Z2089,(R Z5538 u90 90),Z2089,Z2089⟩,⟨(R u104 Z2899 104),Z6656,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3682,(R Z7765 u110 110),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3950,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1357,(R Z5114 u90 90),Z1357,Z1357⟩,⟨Z2350,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2350,Z2350⟩,⟨Z3113,(R Z6995 u70 70),Z3113,Z3113⟩⟩,⟨⟨Z459,(R Z4294 u86 86),Z459,Z459⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5245 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),Z5857,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3257 127),(R (R Z7175 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4560 u36 36) u100 100),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1923,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1923,Z1923⟩,⟨Z2757,(R (R Z6212 u18 18) u82 82),Z2757,Z2757⟩,⟨Z3527,(R (R (R Z7288 u18 18) u82 82) u110 110),Z3527,Z3527⟩⟩,⟨⟨Z1025,(R Z4782 u84 84),Z1025,Z1025⟩,⟨Z2141,(R Z5561 u90 90),Z2141,Z2141⟩,⟨(R u113 Z2953 113),(R Z6715 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3735,Z7836,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4034,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1393,Z5157,Z1393,Z1393⟩,⟨Z2366,(R (R Z5778 u36 36) u100 100),Z2366,Z2366⟩,⟨(R u63 Z3137 63),(R Z7029 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4360,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6043 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3291 127),(R (R (R Z7198 u18 18) u82 82) u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4600,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,(R (R Z5399 u86 86) u106 106),Z1977,Z1977⟩,⟨Z2796,Z6332,Z2796,Z2796⟩,⟨Z3575,Z7644,Z3575,Z3575⟩⟩,⟨⟨(R Z1150 u24 24),(R Z4825 u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2157,Z5599,Z2157,Z2157⟩,⟨Z2992,(R (R Z6759 u18 18) u82 82),Z2992,Z2992⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1158 88),Z4855,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2197,(R (R Z5615 u36 36) u100 100),Z2197,Z2197⟩,⟨(R (R Z3015 u90 90) u106 106),Z6777,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z267,Z4132,Z267,Z267⟩,⟨Z1399,Z5163,Z1399,Z1399⟩,⟨Z2373,(R (R Z5783 u36 36) u100 100),Z2373,Z2373⟩,⟨(R u127 Z3153 127),(R Z7036 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1734 u36 36),(R Z5279 u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6071 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3296 127),(R (R Z7218 u18 18) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4620,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2004 104),(R Z5408 u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2804 u86 86),Z6464,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3591,Z7651,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3842,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4887 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2240,(R Z5692 u106 106),Z2240,Z2240⟩,⟨(R u127 Z3062 127),(R Z6899 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4200 u84 84) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1478 94),(R (R Z5195 u84 84) u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u104 Z2497 104),Z5806,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3208,Z7067,Z3208,Z3208⟩⟩,⟨⟨(R u76 Z614 76),Z4440,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1791,(R Z5309 u84 84),Z1791,Z1791⟩,⟨(R Z2673 u36 36),Z6148,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3372,(R (R Z7237 u18 18) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4672 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 Z2071 104),(R (R Z5514 u90 90) u106 106),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2859,Z6591,Z2859,Z2859⟩,⟨Z3641,Z7746,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1286 u90 90),(R (R Z5074 u86 86) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2319,(R Z5732 u106 106),Z2319,Z2319⟩,⟨Z3099,(R Z6929 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4260 u86 86) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5226 u84 84) u90 90),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2531 113),(R Z5839 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3244 63),Z7158,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4498,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1899,(R (R Z5345 u86 86) u106 106),Z1899,Z1899⟩,⟨(R u113 Z2727 113),(R (R Z6188 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3464,(R (R Z7271 u18 18) u82 82),Z3464,Z3464⟩⟩,⟨⟨(R Z965 u84 84),Z4757,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2108,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2108,Z2108⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6675 u110 110),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3699,(R Z7793 u110 110),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z3994 u90 90),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1375,Z5143,Z1375,Z1375⟩,⟨Z2355,(R (R Z5767 u36 36) u100 100),Z2355,Z2355⟩,⟨Z3118,(R Z7000 u70 70),Z3118,Z3118⟩⟩,⟨⟨Z484,(R Z4316 u90 90),Z484,Z484⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5254 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2549 49),Z5902,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3263 127),(R (R Z7183 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4573 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1932,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1932,Z1932⟩,⟨Z2769,(R (R (R Z6219 u18 18) u82 82) u110 110),Z2769,Z2769⟩,⟨Z3538,Z7334,Z3538,Z3538⟩⟩,⟨⟨Z1069,(R Z4795 u86 86),Z1069,Z1069⟩,⟨Z2146,(R (R Z5568 u90 90) u106 106),Z2146,Z2146⟩,⟨Z2965,(R Z6729 u70 70),Z2965,Z2965⟩,⟨Z3745,Z7841,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1165 88),(R (R Z4864 u36 36) u100 100),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2218,(R Z5636 u106 106),Z2218,Z2218⟩,⟨(R u63 Z3023 63),(R Z6844 u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z300,Z4140,Z300,Z300⟩,⟨Z1407,Z5168,Z1407,Z1407⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5787 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3164 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4396 u90 90) u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1757,(R Z5284 u84 84),Z1757,Z1757⟩,⟨(R u113 Z2635 113),(R Z6084 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3300 127),(R (R (R Z7223 u18 18) u82 82) u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4632,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2010 104),(R Z5414 u86 86),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2815 63),Z6547,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3613,(R Z7674 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1241,Z4892,Z1241,Z1241⟩,⟨Z2245,(R (R Z5709 u36 36) u100 100),Z2245,Z2245⟩,⟨Z3079,(R (R (R Z6904 u18 18) u70 70) u82 82),Z3079,Z3079⟩⟩,⟨⟨(R Z374 u24 24),(R (R (R Z4216 u36 36) u84 84) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u94 Z1482 94),(R (R Z5199 u84 84) u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2509 49),Z5813,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3216 94),(R Z7114 u110 110),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z618,Z4454,Z618,Z618⟩,⟨(R Z1813 u100 100),(R (R (R Z5317 u36 36) u86 86) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2695 u84 84),Z6159,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3395,(R (R (R Z7253 u18 18) u82 82) u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4696,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R Z2078 u100 100) 104),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z2886,Z6611,Z2886,Z2886⟩,⟨Z3649,Z7756,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1298,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1298,Z1298⟩,⟨Z2341,(R (R (R Z5754 u36 36) u100 100) u106 106),Z2341,Z2341⟩,⟨Z3106,(R Z6973 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5231 u84 84) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),(R Z5845 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),(R Z7163 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4514 u36 36) u100 100),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1906,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1906,Z1906⟩,⟨(R u113 Z2738 113),(R (R Z6198 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,(R (R Z7281 u18 18) u82 82),Z3505,Z3505⟩⟩,⟨⟨Z978,Z4766,Z978,Z978⟩,⟨(R Z2133 u106 106),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2927 49),Z6688,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3707,(R Z7812 u110 110),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4010 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1382,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1382,Z1382⟩,⟨Z2359,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2359,Z2359⟩,⟨Z3122,(R Z7013 u70 70),Z3122,Z3122⟩⟩,⟨⟨Z512,(R (R Z4332 u36 36) u100 100),Z512,Z512⟩,⟨(R u88 Z1649 88),(R Z5259 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2572 113),Z5984,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3268 63),(R (R Z7187 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4578 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1942,(R Z5384 u86 86),Z1942,Z1942⟩,⟨Z2777,(R (R Z6224 u18 18) u82 82),Z2777,Z2777⟩,⟨Z3553,Z7387,Z3553,Z3553⟩⟩,⟨⟨(R Z1074 u86 86),(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2150,(R Z5580 u90 90),Z2150,Z2150⟩,⟨Z2981,Z6747,Z2981,Z2981⟩,⟨Z3759,(R Z7849 u110 110),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1216 88),(R Z4869 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2225,(R (R Z5663 u36 36) u100 100),Z2225,Z2225⟩,⟨Z3042,Z6877,Z3042,Z3042⟩⟩,⟨⟨(R u15 Z320 15),Z4156,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1427,(R Z5177 u106 106),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5796 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3177,(R (R Z7047 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z606 76),(R Z4417 u90 90),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5294 u84 84) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2652,(R (R Z6103 u18 18) u82 82),Z2652,Z2652⟩,⟨Z3324,(R (R Z7228 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z767 15),Z4642,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,(R (R Z5424 u90 90) u106 106),Z2029,Z2029⟩,⟨(R u127 Z2840 127),(R Z6556 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3617,(R Z7683 u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1259,(R Z5060 u84 84),Z1259,Z1259⟩,⟨Z2274,(R (R Z5713 u36 36) u100 100),Z2274,Z2274⟩,⟨Z3087,(R (R (R Z6911 u18 18) u70 70) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4234 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1493,(R (R Z5203 u84 84) u86 86),Z1493,Z1493⟩,⟨(R u49 Z2518 49),(R Z5818 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3232 63),Z7131,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4470,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1871,(R (R Z5331 u86 86) u90 90),Z1871,Z1871⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6171 u18 18) u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3413,(R (R Z7257 u18 18) u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4712,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R Z2082 u100 100) 104),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6623,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3665,Z7762,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨Z1341,(R Z5110 u90 90),Z1341,Z1341⟩,⟨(R Z2345 u110 110),(R (R Z5758 u36 36) u100 100),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3110,(R Z6980 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4286 u86 86) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5240 u84 84) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2539 113),(R Z5849 u106 106),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3254 127),(R Z7169 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4538,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1919,(R Z5369 u86 86),Z1919,Z1919⟩,⟨(R u113 Z2745 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3517,(R (R Z7285 u18 18) u82 82),Z3517,Z3517⟩⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R (R (R Z4774 u36 36) u84 84) u100 100),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2138,(R Z5556 u90 90),Z2138,Z2138⟩,⟨(R u113 Z2946 113),(R Z6700 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3722,Z7816,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4020,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1389,(R (R Z5154 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2363,(R (R Z5775 u36 36) u100 100),Z2363,Z2363⟩,⟨(R u63 Z3126 63),(R Z7024 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4348,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R (R (R Z6034 u18 18) u70 70) u82 82),Z2594,Z2594⟩,⟨(R u63 Z3272 63),(R (R Z7193 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4592,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1953 104),(R Z5393 u86 86),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2787,(R (R Z6231 u18 18) u82 82),Z2787,Z2787⟩,⟨Z3563,Z7426,Z3563,Z3563⟩⟩,⟨⟨(R (R Z1100 u24 24) u30 30),(R Z4821 u90 90),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2154,(R (R Z5588 u36 36) u100 100),Z2154,Z2154⟩,⟨Z2989,(R (R Z6752 u18 18) u82 82),Z2989,Z2989⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4879,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2235,(R (R Z5671 u36 36) u100 100),Z2235,Z2235⟩,⟨(R u127 Z3051 127),(R Z6891 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4176,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1447,Z5186,Z1447,Z1447⟩,⟨(R Z2476 u40 40),(R Z5800 u106 106),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3200 u30 30),(R (R Z7051 u18 18) u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u76 Z610 76),Z4424,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1786 u36 36),(R Z5299 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2668 u36 36),Z6132,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3351,(R (R Z7233 u18 18) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z787 79),(R Z4656 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2064 104),(R Z5474 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2849 127),Z6568,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3632,Z7687,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1274,(R Z5067 u84 84),Z1274,Z1274⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5718 u106 106),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3094,(R (R (R Z6915 u18 18) u70 70) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z414 1),(R Z4244 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1536 94),(R (R Z5207 u84 84) u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2527 113),Z5824,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),Z7135,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4484,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1893,(R (R Z5339 u86 86) u90 90),Z1893,Z1893⟩,⟨(R u49 Z2706 49),(R (R Z6176 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,(R (R Z7266 u18 18) u82 82),Z3452,Z3452⟩⟩,⟨⟨Z941,Z4724,Z941,Z941⟩,⟨Z2096,(R (R (R Z5542 u36 36) u90 90) u100 100),Z2096,Z2096⟩,⟨(R u88 Z2900 88),(R Z6659 u110 110),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3684,Z7766,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3954,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1364,(R (R Z5117 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2351,(R (R Z5762 u36 36) u100 100),Z2351,Z2351⟩,⟨Z3114,(R Z6996 u70 70),Z3114,Z3114⟩⟩,⟨⟨Z469,(R Z4296 u86 86),Z469,Z469⟩,⟨Z1606,(R Z5246 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2543 49),Z5858,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3258 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R (R Z4561 u36 36) u100 100) u106 106),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1924,(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),Z1924,Z1924⟩,⟨Z2761,(R (R Z6214 u18 18) u82 82),Z2761,Z2761⟩,⟨Z3528,(R (R (R Z7289 u18 18) u82 82) u110 110),Z3528,Z3528⟩⟩,⟨⟨Z1048,(R (R Z4785 u86 86) u90 90),Z1048,Z1048⟩,⟨Z2142,(R Z5562 u90 90),Z2142,Z2142⟩,⟨(R u113 Z2955 113),(R Z6719 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3738,(R Z7837 u110 110),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z256,Z4048,Z256,Z256⟩,⟨Z1394,(R Z5158 u106 106),Z1394,Z1394⟩,⟨Z2367,(R (R Z5779 u36 36) u100 100),Z2367,Z2367⟩,⟨(R u63 Z3139 63),(R (R Z7031 u70 70) u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4372 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6051 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3292 127),(R (R Z7199 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4604,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1989,(R (R Z5401 u86 86) u106 106),Z1989,Z1989⟩,⟨Z2800,Z6428,Z2800,Z2800⟩,⟨Z3577,Z7646,Z3577,Z3577⟩⟩,⟨⟨(R Z1151 u24 24),(R (R Z4839 u36 36) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2162,(R Z5601 u106 106),Z2162,Z2162⟩,⟨Z3002,(R (R (R Z6760 u18 18) u82 82) u110 110),Z3002,Z3002⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1159 88),(R (R Z4859 u36 36) u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2212,(R (R Z5616 u36 36) u100 100),Z2212,Z2212⟩,⟨(R (R Z3016 u90 90) u106 106),Z6778,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z269,(R Z4134 u90 90),Z269,Z269⟩,⟨Z1401,Z5164,Z1401,Z1401⟩,⟨Z2401,(R (R Z5784 u36 36) u100 100),Z2401,Z2401⟩,⟨(R u127 Z3154 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4388 u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1735 u36 36),(R Z5281 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2632 113),(R Z6072 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3297 127),(R (R Z7219 u18 18) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4624 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2006 104),(R Z5411 u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2805 u86 86),Z6472,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3594,(R Z7663 u110 110),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4888 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2241,Z5694,Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R Z6900 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4204 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1479 94),(R (R Z5196 u84 84) u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u104 Z2498 104),Z5807,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u94 Z3210 94),Z7108,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4444 u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1808,(R Z5310 u84 84),Z1808,Z1808⟩,⟨Z2678,Z6151,Z2678,Z2678⟩,⟨Z3380,(R (R Z7248 u18 18) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z793 79),Z4676,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2072 104),(R Z5515 u90 90),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2880 u40 40),Z6595,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3642,Z7747,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1287,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1287,Z1287⟩,⟨Z2338,(R Z5733 u106 106),Z2338,Z2338⟩,⟨Z3100,(R Z6930 u70 70),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z434 65),(R Z4262 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2532 113),(R Z5842 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3247 63),(R Z7159 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,Z4500,Z669,Z669⟩,⟨Z1900,(R Z5350 u86 86),Z1900,Z1900⟩,⟨(R u113 Z2731 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3465,(R (R Z7278 u18 18) u82 82),Z3465,Z3465⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4758 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2128,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2128,Z2128⟩,⟨Z2912,(R Z6676 u110 110),Z2912,Z2912⟩,⟨Z3703,(R Z7804 u110 110),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z3996 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1376,Z5144,Z1376,Z1376⟩,⟨Z2356,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2356,Z2356⟩,⟨Z3119,(R (R Z7005 u70 70) u110 110),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z486 76),Z4320,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5255 u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2568 113),Z5959,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7184 u18 18) u82 82) u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4574 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1933,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1933,Z1933⟩,⟨Z2773,(R (R (R Z6220 u18 18) u82 82) u110 110),Z2773,Z2773⟩,⟨Z3539,Z7342,Z3539,Z3539⟩⟩,⟨⟨(R Z1070 u86 86),(R Z4797 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2147,(R (R Z5569 u90 90) u106 106),Z2147,Z2147⟩,⟨Z2977,(R (R Z6731 u18 18) u82 82),Z2977,Z2977⟩,⟨Z3746,(R Z7844 u110 110),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3814,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,(R (R Z4865 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2219,(R Z5637 u106 106),Z2219,Z2219⟩,⟨(R u63 Z3024 63),Z6846,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4144,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1409,(R Z5172 u106 106),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5788 u36 36) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3165 127),(R (R Z7043 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4404 u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5290 u84 84),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2636 113),(R (R Z6087 u70 70) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3317,(R (R Z7224 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z761 15),Z4634,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2013 104),(R Z5415 u86 86),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2826 63),Z6548,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3614,Z7675,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3855,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1242,Z4899,Z1242,Z1242⟩,⟨Z2248,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2248,Z2248⟩,⟨Z3080,(R (R (R Z6905 u18 18) u70 70) u82 82),Z3080,Z3080⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4220 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 Z1483 94),(R (R Z5200 u84 84) u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2510 49),Z5814,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u94 Z3218 94),Z7115,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z621 15),Z4456,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1814 u100 100),(R (R Z5327 u86 86) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6163,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3397,(R (R Z7254 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4700,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R (R Z5525 u90 90) u106 106),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u88 Z2889 88),Z6612,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3651,Z7758,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1304,(R Z5106 u90 90),Z1304,Z1304⟩,⟨(R Z2342 u110 110),(R (R Z5755 u36 36) u100 100),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3107,(R Z6974 u70 70),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5234 u84 84) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),(R Z5846 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3251 127),Z7164,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z693,(R (R Z4515 u36 36) u100 100),Z693,Z693⟩,⟨Z1911,(R Z5364 u86 86),Z1911,Z1911⟩,⟨(R u113 Z2739 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3506,(R (R Z7282 u18 18) u82 82),Z3506,Z3506⟩⟩,⟨⟨Z979,(R (R Z4768 u84 84) u86 86),Z979,Z979⟩,⟨(R Z2134 u106 106),(R (R Z5552 u90 90) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2932 49),(R Z6691 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3710,(R Z7813 u110 110),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4012 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1383,(R (R Z5151 u36 36) u100 100),Z1383,Z1383⟩,⟨Z2360,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2360,Z2360⟩,⟨Z3123,(R Z7014 u70 70),Z3123,Z3123⟩⟩,⟨⟨(R u15 Z531 15),Z4336,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1659,(R (R Z5261 u84 84) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2573 113),Z5999,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3269 63),(R (R Z7189 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4580 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1943,(R Z5385 u86 86),Z1943,Z1943⟩,⟨Z2778,(R (R Z6226 u18 18) u82 82),Z2778,Z2778⟩,⟨Z3559,Z7391,Z3559,Z3559⟩⟩,⟨⟨Z1075,(R Z4817 u90 90),Z1075,Z1075⟩,⟨Z2151,(R Z5581 u90 90),Z2151,Z2151⟩,⟨Z2984,(R (R Z6748 u18 18) u82 82),Z2984,Z2984⟩,⟨Z3760,(R Z7850 u110 110),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1217 88),Z4872,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2229,(R (R Z5664 u36 36) u100 100),Z2229,Z2229⟩,⟨(R u127 Z3045 127),(R Z6879 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4164 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u76 Z1430 76),Z5178,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5797 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3194,(R (R Z7048 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u76 Z607 76),(R Z4419 u90 90),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1763 u106 106),(R (R Z5295 u84 84) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2656,(R (R Z6104 u18 18) u82 82),Z2656,Z2656⟩,⟨Z3325,(R (R Z7229 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z768 15),Z4646,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2058 104),(R (R Z5444 u36 36) u100 100),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u127 Z2841 127),Z6559,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3618,(R Z7684 u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3862,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1260,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1260,Z1260⟩,⟨(R u76 Z2275 76),(R (R Z5714 u36 36) u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3091,(R (R (R Z6912 u18 18) u70 70) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4236 u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1499,(R (R Z5204 u84 84) u86 86),Z1499,Z1499⟩,⟨(R u49 Z2524 49),(R Z5819 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3233 63),Z7132,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4476 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1873,(R (R Z5332 u86 86) u90 90),Z1873,Z1873⟩,⟨Z2700,(R (R Z6172 u18 18) u82 82),Z2700,Z2700⟩,⟨Z3418,(R (R (R Z7261 u18 18) u82 82) u110 110),Z3418,Z3418⟩⟩,⟨⟨Z917,Z4716,Z917,Z917⟩,⟨Z2083,(R Z5533 u90 90),Z2083,Z2083⟩,⟨(R u104 Z2897 104),Z6624,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3666,(R Z7763 u110 110),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z147,Z3885,Z147,Z147⟩,⟨Z1343,(R Z5111 u90 90),Z1343,Z1343⟩,⟨Z2347,(R (R Z5759 u36 36) u100 100),Z2347,Z2347⟩,⟨Z3111,(R Z6981 u70 70),Z3111,Z3111⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4288 u86 86) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5243 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),(R Z5852 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),Z7171,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4554 u36 36) u100 100),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1920,(R Z5371 u86 86),Z1920,Z1920⟩,⟨Z2750,(R (R Z6204 u18 18) u82 82),Z2750,Z2750⟩,⟨Z3524,(R (R Z7286 u18 18) u82 82),Z3524,Z3524⟩⟩,⟨⟨(R Z995 u24 24),(R Z4775 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2139,(R Z5558 u90 90),Z2139,Z2139⟩,⟨(R u113 Z2947 113),Z6703,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3729,Z7817,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4024 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1390,(R (R Z5155 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2364,(R (R Z5776 u36 36) u100 100),Z2364,Z2364⟩,⟨(R u63 Z3127 63),(R Z7026 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4352,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),(R (R (R Z6035 u18 18) u70 70) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3273 63),(R (R Z7196 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4593 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1962 104),(R (R Z5397 u86 86) u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2790,(R (R Z6232 u18 18) u82 82),Z2790,Z2790⟩,⟨Z3566,(R Z7475 u110 110),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R Z4822 u90 90),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨Z2155,Z5589,Z2155,Z2155⟩,⟨Z2990,(R (R Z6754 u18 18) u82 82),Z2990,Z2990⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4883 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2236,(R Z5673 u106 106),Z2236,Z2236⟩,⟨(R u127 Z3056 127),(R Z6893 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4184,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1468 u30 30),Z5188,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2477,(R Z5801 u106 106),Z2477,Z2477⟩,⟨(R Z3201 u30 30),(R (R Z7052 u18 18) u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4432 u36 36) u100 100),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1787 u36 36),(R Z5300 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2670 u36 36),Z6135,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3352,(R (R (R Z7234 u18 18) u82 82) u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z788 79),(R Z4660 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2065 104),Z5495,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2850 127),Z6571,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3633,Z7743,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1282 u90 90),(R Z5068 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,Z5721,Z2295,Z2295⟩,⟨Z3095,(R (R (R Z6916 u18 18) u70 70) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u1 Z415 1),(R Z4250 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1542 94),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2528 113),Z5827,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),Z7136,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4488 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1894,(R Z5341 u86 86),Z1894,Z1894⟩,⟨(R u49 Z2707 49),(R (R Z6182 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3455,(R (R Z7267 u18 18) u82 82),Z3455,Z3455⟩⟩,⟨⟨Z960,Z4732,Z960,Z960⟩,⟨Z2104,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2104,Z2104⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6660 u110 110),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3686,Z7767,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z3982 u84 84),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1366,(R Z5120 u106 106),Z1366,Z1366⟩,⟨Z2352,(R (R Z5763 u36 36) u100 100),Z2352,Z2352⟩,⟨Z3115,(R (R Z6997 u70 70) u110 110),Z3115,Z3115⟩⟩,⟨⟨Z478,(R Z4298 u86 86),Z478,Z478⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R Z5248 u36 36) u84 84) u100 100),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2544 49),Z5863,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3259 127),(R (R Z7178 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1929,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1929,Z1929⟩,⟨Z2766,(R (R Z6215 u18 18) u82 82),Z2766,Z2766⟩,⟨Z3531,(R (R Z7290 u18 18) u82 82),Z3531,Z3531⟩⟩,⟨⟨Z1063,(R (R (R Z4789 u36 36) u86 86) u100 100),Z1063,Z1063⟩,⟨Z2143,(R Z5563 u90 90),Z2143,Z2143⟩,⟨(R u113 Z2956 113),(R Z6721 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3739,(R Z7838 u110 110),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z261,(R Z4124 u84 84),Z261,Z261⟩,⟨Z1395,Z5159,Z1395,Z1395⟩,⟨Z2368,(R (R Z5780 u36 36) u100 100),Z2368,Z2368⟩,⟨(R u63 Z3140 63),(R (R Z7032 u70 70) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4374 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6056 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3293 127),(R (R Z7201 u18 18) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4608,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2001 u40 40),(R (R Z5402 u86 86) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2801 u86 86),Z6455,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3578,(R Z7648 u110 110),Z3578,Z3578⟩⟩,⟨⟨(R Z1153 u24 24),(R Z4842 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,(R (R Z5608 u36 36) u100 100),Z2189,Z2189⟩,⟨(R Z3012 u106 106),(R (R Z6761 u18 18) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31139 ok31139)
